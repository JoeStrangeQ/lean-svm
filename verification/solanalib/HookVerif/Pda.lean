/-
  HookVerif.Pda
  Item 5: lean-svm's PDA syscall models agree with Solanalib's address model, and the
  soundness argument for the hook's sha256-only `pdaMatches3` binding, as theorems with
  explicit hypotheses.

  Solanalib's primitives are parameters (`CryptoPrimitives`): we instantiate `sha256` with
  lean-svm's executable FIPS 180-4 `Sha256.hash` and `onCurve` with the state's curve oracle
  `SvmState.isOnCurve`, which upstream lean-svm defines through its Ed25519 point decoder
  (`!Ed25519.isOffCurveBytes`).
-/
import HookVerif.Steps
import Solanalib.Runtime

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes CryptoPrimitives createProgramAddressBytes findProgramAddressBytes
  PDA_MARKER MAX_SEEDS MAX_SEED_LEN PdaError)

/-- Solanalib's primitives, with lean-svm's SHA-256 and its Ed25519 curve test. -/
def primsOf (s : SvmState) : CryptoPrimitives := ⟨Sha256.hash, s.isOnCurve⟩

/-- The seeds named by `n` `(ptr, len)` descriptors at `p`, as Solanalib's `List Bytes`. -/
def seedList (s : SvmState) (p : UInt64) : Nat → List Bytes
  | 0 => []
  | k + 1 => s.readBytes (s.readU64 p) (s.readU64 (p + 8)).toNat :: seedList s (p + 16) k

theorem readSliceVec_eq (s : SvmState) (p : UInt64) (n : Nat) :
    s.readSliceVec p n = (seedList s p n).flatten := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => simp [SvmState.readSliceVec, seedList, ih]

theorem readBytes_length (s : SvmState) (a : UInt64) (n : Nat) : (s.readBytes a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp [SvmState.readBytes, ih]

/-- Every non-empty seed has a non-null pointer (upstream `decodeSignerSeedGroup` rejects a
null pointer with a non-zero length). -/
def seedPtrsOk (s : SvmState) (p : UInt64) : Nat → Prop
  | 0 => True
  | k + 1 => (s.readU64 (p + 8) = 0 ∨ s.readU64 p ≠ 0) ∧ seedPtrsOk s (p + 16) k

theorem seedLensOk_iff (s : SvmState) (p : UInt64) (n : Nat) :
    s.seedLensOk p n = true ↔ (∀ x ∈ seedList s p n, x.length ≤ 32) ∧ seedPtrsOk s p n := by
  induction n generalizing p with
  | zero => simp [SvmState.seedLensOk, seedList, seedPtrsOk]
  | succ k ih =>
    simp only [SvmState.seedLensOk, seedList, seedPtrsOk, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp,
      readBytes_length, ih]
    constructor
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨UInt64.le_iff_toNat_le.mp h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨UInt64.le_iff_toNat_le.mpr h1, h3⟩, h2, h4⟩

theorem seedList_length (s : SvmState) (p : UInt64) (n : Nat) : (seedList s p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => simp [seedList, ih]

theorem pdaMarker_eq : pdaMarkerBytes = PDA_MARKER := by decide +kernel

theorem pdaHash_eq (s : SvmState) (p n prog : UInt64) (extra : Bytes) :
    s.pdaHash p n prog extra =
      Sha256.hash ((seedList s p n.toNat).flatten ++ extra ++ s.readBytes prog 32 ++
          PDA_MARKER) := by
  simp only [SvmState.pdaHash, readSliceVec_eq, pdaMarker_eq]

/-- One candidate: lean-svm's `pdaHash … [bump]` is Solanalib's address bytes for
`seeds ++ [[bump]]`, and it is rejected exactly when the curve oracle says "on curve". -/
theorem create_with_bump (s : SvmState) (p n prog : UInt64) (b : UInt8)
    (hn : n.toNat ≤ 15) (hok : s.seedLensOk p n.toNat = true) :
    createProgramAddressBytes (primsOf s) (seedList s p n.toNat ++ [[b]]) (s.readBytes prog 32) =
      if s.isOnCurve (s.pdaHash p n prog [b]) then .error .invalidSeeds
      else .ok (s.pdaHash p n prog [b]) := by
  have hl := ((seedLensOk_iff s p n.toNat).mp hok).1
  unfold createProgramAddressBytes
  rw [if_neg (by simp [seedList_length, MAX_SEEDS]; omega)]
  rw [if_neg (by
    simp only [List.any_eq_true, List.mem_append, List.mem_singleton, decide_eq_true_eq, not_exists,
      not_and]
    intro x hx; rcases hx with hx | rfl
    · have := hl x hx; unfold MAX_SEED_LEN; omega
    · simp [MAX_SEED_LEN])]
  rw [pdaHash_eq]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, primsOf]

/-- **lean-svm's `sol_try_find_program_address` bump search is Solanalib's
`findProgramAddressBytes`** (bumps 255 down to 1, first off-curve candidate), for every memory
and every curve oracle, whenever the seeds are within the syscall's limits. -/
theorem findBump_eq (s : SvmState) (p n prog : UInt64) (hn : n.toNat ≤ 15)
    (hok : s.seedLensOk p n.toNat = true) (k : Nat) (hk : k ≤ 255) :
    s.findBump p n prog k =
      (findProgramAddressBytes.go (primsOf s) (seedList s p n.toNat) (s.readBytes prog 32) k).map
        (fun x => (x.1, UInt8.ofNat x.2)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.findBump, findProgramAddressBytes.go]
    rw [create_with_bump s p n prog _ hn hok]
    have hb : (k + 1).toUInt8 = UInt8.ofNat (k + 1) := rfl
    rw [hb]
    by_cases hc : s.isOnCurve (s.pdaHash p n prog [UInt8.ofNat (k + 1)]) = true
    · rw [if_pos hc, if_pos hc]; exact ih (by omega)
    · rw [if_neg hc, if_neg hc]; rfl

theorem tryFind_eq (s : SvmState) (p n prog out bump : UInt64) (hn : n.toNat ≤ 15)
    (hok : s.seedLensOk p n.toNat = true) :
    s.findBump p n prog 255 =
      (findProgramAddressBytes (primsOf s) (seedList s p n.toNat) (s.readBytes prog 32)).map
        (fun x => (x.1, UInt8.ofNat x.2)) :=
  findBump_eq s p n prog hn hok 255 (Nat.le_refl _)

/-- `sol_create_program_address` likewise: lean-svm returns `0` and writes `h` exactly when
Solanalib's `createProgramAddressBytes` returns `.ok h`. -/
theorem createProgramAddress_eq (s : SvmState) (p n prog out : UInt64) (hn : n.toNat ≤ 16)
    (hok : s.seedLensOk p n.toNat = true) :
    createProgramAddressBytes (primsOf s) (seedList s p n.toNat) (s.readBytes prog 32) =
      if s.isOnCurve (s.pdaHash p n prog []) then .error .invalidSeeds
      else .ok (s.pdaHash p n prog []) := by
  have hl := ((seedLensOk_iff s p n.toNat).mp hok).1
  unfold createProgramAddressBytes
  rw [if_neg (by simp [seedList_length, MAX_SEEDS]; omega)]
  rw [if_neg (by
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    intro x hx; have := hl x hx; unfold MAX_SEED_LEN; omega)]
  rw [pdaHash_eq, List.append_nil]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end HookVerif

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes CryptoPrimitives createProgramAddressBytes findProgramAddressBytes
  PDA_MARKER MAX_SEEDS MAX_SEED_LEN PdaError)

/-! ### Soundness of binding by SHA-256 without the curve test

`pdaMatches3 expected lit litLen key bump prog` accepts exactly when the 32 bytes at
`expected` equal `sha256(lit ‖ key ‖ [bump] ‖ prog ‖ "ProgramDerivedAddress")`, i.e.
`create_program_address([lit, key, [bump]], prog)` minus the off-curve test. The hook only
applies it to accounts it has already checked are OWNED by `prog`. The argument has two parts,
both stated with explicit hypotheses:

1. `binding_or_collision`: two different seed tuples cannot both bind the same address unless
   they form an explicit SHA-256 collision (no injectivity axiom; a collision is exhibited).
2. `binding_is_pda`: if the address is off-curve under the curve oracle, the binding IS
   Solanalib's `createProgramAddressBytes`. For a program-owned account this holds because the
   only way the program obtains ownership of a fresh address is `invoke_signed` with seeds,
   which runs `create_program_address` (off-curve check included); that whole-program fact is
   argued, not proved here. -/

/-- The preimage hashed by `pdaMatches3`. -/
def bindInput (lit key : Bytes) (bump : UInt8) (prog : Bytes) : Bytes :=
  lit ++ key ++ [bump] ++ prog ++ PDA_MARKER

theorem binding_or_collision (lit k1 k2 prog : Bytes) (b1 b2 : UInt8)
    (h1 : k1.length = 32) (h2 : k2.length = 32) (K : Bytes)
    (e1 : Sha256.hash (bindInput lit k1 b1 prog) = K) (e2 : Sha256.hash (bindInput lit k2 b2
        prog) = K) :
    (k1 = k2 ∧ b1 = b2) ∨
      (bindInput lit k1 b1 prog ≠ bindInput lit k2 b2 prog ∧
        Sha256.hash (bindInput lit k1 b1 prog) = Sha256.hash (bindInput lit k2 b2 prog)) := by
  by_cases h : bindInput lit k1 b1 prog = bindInput lit k2 b2 prog
  · left
    unfold bindInput at h
    simp only [List.append_assoc] at h
    have h' := List.append_cancel_left h
    have hk : k1 = k2 := by
      have := congrArg (List.take 32) h'
      rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this
    subst hk
    have h'' := List.append_cancel_left h'
    simp at h''
    exact ⟨rfl, h''⟩
  · right; exact ⟨h, by rw [e1, e2]⟩

/-- With an off-curve address, the SHA-256 binding is exactly Solanalib's program address. -/
theorem binding_is_pda (P : CryptoPrimitives) (hP : P.sha256 = Sha256.hash) (lit key : Bytes)
    (bump : UInt8) (prog : Bytes) (hlit : lit.length ≤ 32) (hkey : key.length = 32)
    (hoff : P.onCurve (Sha256.hash (bindInput lit key bump prog)) = false) :
    createProgramAddressBytes P [lit, key,
        [bump]] prog = .ok (Sha256.hash (bindInput lit key bump prog)) := by
  unfold createProgramAddressBytes
  rw [if_neg (by simp [MAX_SEEDS]), if_neg (by
    simp only [List.any_cons, List.any_nil, hkey, MAX_SEED_LEN, List.length_cons, List.length_nil]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false, not_or]
    refine ⟨fun h => ?_, by decide, fun h => ?_⟩
    · have := of_decide_eq_true h; omega
    · have := of_decide_eq_true h; omega)]
  have : [lit, key, [bump]].flatten ++ prog ++ PDA_MARKER = bindInput lit key bump prog := by
    simp [bindInput, List.append_assoc]
  rw [this, hP, if_neg (by rw [hoff]; decide)]

end HookVerif
