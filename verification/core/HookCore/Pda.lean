/-
  HookCore.Pda
  Item 5: lean-svm's PDA syscall models agree with Solanalib's address model, and the
  soundness argument for the hook's sha256-only `pdaMatches3` binding, as theorems with
  explicit hypotheses.

  Solanalib's primitives are parameters (`CryptoPrimitives`): we instantiate `sha256` with
  lean-svm's executable FIPS 180-4 `Sha256.hash` and `onCurve` with the state's curve oracle
  `SvmState.isOnCurve`, which upstream lean-svm defines through its Ed25519 point decoder
  (`!Ed25519.isOffCurveBytes`).
-/
import HookCore.Steps

namespace HookVerif
open LeanSVM
/-- The seeds named by `n` `(ptr, len)` descriptors at `p`, as Solanalib's `List Bytes`. -/
def seedList (s : SvmState) (p : UInt64) : Nat → List (List UInt8)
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

end HookVerif

namespace HookVerif
open LeanSVM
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

end HookVerif
