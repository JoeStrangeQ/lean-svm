/-
  HookVerif.CpiSymBase
  Tools for reading back, symbolically, the CPI request a helper builds on the stack:
  a decoder of the request lean-svm hands to `sol_invoke_signed_c` (as Solanalib's
  `CpiInstruction` plus the signer seeds as `List (List Bytes)`), and byte read-back lemmas
  after word writes at symbolic addresses.
-/
import HookVerif.Cpi
import HookVerif.ReadBack
import HookVerif.Pda
import Solanalib.Specs.Core.Instruction

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes Pubkey CpiInstruction CpiMeta leBytes leNat)

/-! ### The request, decoded from a state -/

/-- The 32-byte key at `p`, as a Solanalib `Pubkey`. -/
def keyOf (s : SvmState) (p : UInt64) : Pubkey := .ofBytes (s.readBytes p 32)

/-- `n` 16-byte `SolAccountMeta`s at `p`: key pointer, `is_writable` byte (offset 8),
`is_signer` byte (offset 9). -/
def metaList (s : SvmState) (p : UInt64) : Nat → List CpiMeta
  | 0 => []
  | k + 1 => ⟨keyOf s (s.readU64 p), (s.readU8 (p + 9)).toNat, (s.readU8 (p + 8)).toNat⟩ ::
      metaList s (p + 16) k

/-- The 40-byte `SolInstruction` at `ix` (program id pointer, metas pointer and count, data
pointer and length), as Solanalib's `CpiInstruction`. -/
def reqOf (s : SvmState) (ix : UInt64) : CpiInstruction :=
  { programId := keyOf s (s.readU64 ix)
    metas := metaList s (s.readU64 (ix + 8)) (s.readU64 (ix + 16)).toNat
    data := s.readBytes (s.readU64 (ix + 24)) (s.readU64 (ix + 32)).toNat }

/-- `n` 16-byte `SolSignerSeedsC` `{seeds, len}` at `p`, each a list of seeds (`seedList`). -/
def signersOf (s : SvmState) (p : UInt64) : Nat → List (List Bytes)
  | 0 => []
  | k + 1 => seedList s (s.readU64 p) (s.readU64 (p + 8)).toNat :: signersOf s (p + 16) k

/-- `reqOf` is the decoder `decodeReq` of `HookVerif.Cpi` (used by the oracle callee) applied to
what `sol_invoke_signed_c` hands the callee. -/
theorem memBytes_eq (s : SvmState) : ∀ (a : UInt64) (n : Nat), memBytes s.mem a n = s.readBytes a n
  | _, 0 => rfl
  | a, n + 1 => by simp only [memBytes, SvmState.readBytes, SvmState.readU8, memBytes_eq s (a + 1) n]

theorem memReadU64_eq (s : SvmState) (a : UInt64) : memReadU64 s.mem a = s.readU64 a := rfl

theorem metaList_range (s : SvmState) : ∀ (p : UInt64) (n : Nat),
    (List.range n).map (fun i =>
      ({ key := Pubkey.ofBytes (s.readBytes (s.readU64 (p + UInt64.ofNat (16 * i))) 32),
         signerByte := (s.mem (p + UInt64.ofNat (16 * i) + 9)).toNat,
         writableByte := (s.mem (p + UInt64.ofNat (16 * i) + 8)).toNat } : CpiMeta))
      = metaList s p n
  | _, 0 => rfl
  | p, n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [metaList, Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
      keyOf, SvmState.readU8]
    congr 1
    rw [← metaList_range s (p + 16) n]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.mul_succ]
    have : p + UInt64.ofNat (16 * i + 16) = p + 16 + UInt64.ofNat (16 * i) := by
      rw [UInt64.add_assoc, UInt64.add_comm 16]
      congr 1
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
      omega
    rw [this]

theorem decodeReq_eq (s : SvmState) (ix infos n sp sl : UInt64) :
    decodeReq s.mem (decodeCpiInvocation s.mem ix infos n sp sl) = reqOf s ix := by
  simp only [decodeReq, decodeCpiInvocation, reqOf, keyOf, memBytes_eq, memReadU64_eq]
  rw [metaList_range]

/-! ### Read-back after word writes (no wrap-around) -/

theorem readBytes_writeU64_self (s : SvmState) (p v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readBytes p 8 = leBytes 8 v.toNat := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := mem_writeU64_self s p v hp
  rw [readBytes8, b0, b1, b2, b3, b4, b5, b6, b7]
  simp only [leBytes, Nat.div_div_eq_div_mul]

theorem readBytes_writeU8_self (s : SvmState) (p : UInt64) (v : UInt8) :
    (s.writeU8 p v).readBytes p 1 = [v] := by
  simp [SvmState.readBytes, SvmState.readU8, SvmState.writeU8]

theorem readBytes_writeU32_self (s : SvmState) (p : UInt64) (v : UInt32) :
    (s.writeU32 p v).readBytes p 4 =
      [v.toUInt16.toUInt8, (v.toUInt16 >>> 8).toUInt8, (v >>> 16).toUInt16.toUInt8,
        ((v >>> 16).toUInt16 >>> 8).toUInt8] := by
  have n1 : p + 1 ≠ p + 2 := by addr_ne
  have n2 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  have n3 : p + 1 + 1 + 1 = p + 2 + 1 := by rw [n2]
  have n4 : p ≠ p + 2 := by addr_ne
  have n5 : p ≠ p + 2 + 1 := by addr_ne
  have n6 : p + 1 ≠ p + 2 + 1 := by addr_ne
  have n7 : p ≠ p + 1 := by addr_ne
  simp only [SvmState.readBytes, SvmState.readU8, SvmState.writeU32, SvmState.writeU16,
    SvmState.writeU8, n3, n2]
  simp [n1, n4, n5, n6, n7, Ne.symm n1, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7]

/-- A `u64` copied from `q` reads back as the 8 bytes at `q`. -/
theorem leBytes_readU64 (s : SvmState) (q : UInt64) :
    leBytes 8 (s.readU64 q).toNat = s.readBytes q 8 := by
  rw [readU64_leNat, readBytes8]
  generalize s.mem q = a0
  generalize s.mem (q + 1) = a1
  generalize s.mem (q + 2) = a2
  generalize s.mem (q + 2 + 1) = a3
  generalize s.mem (q + 4) = a4
  generalize s.mem (q + 4 + 1) = a5
  generalize s.mem (q + 4 + 2) = a6
  generalize s.mem (q + 4 + 3) = a7
  have h0 := a0.toNat_lt; have h1 := a1.toNat_lt; have h2 := a2.toNat_lt; have h3 := a3.toNat_lt
  have h4 := a4.toNat_lt; have h5 := a5.toNat_lt; have h6 := a6.toNat_lt; have h7 := a7.toNat_lt
  simp only [leNat, leBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt8.toNat_ofNat'] <;> omega

/-! ### Reads past a write elsewhere -/

theorem readU64_writeU64_ne (s : SvmState) (p q v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (h : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_congr hq (fun x _ _ => mem_writeU64_off s p x v hp (by omega))

theorem readU64_writeU32_ne (s : SvmState) (p q : UInt64) (v : UInt32) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (h : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 4 ≤ q.toNat) :
    (s.writeU32 p v).readU64 q = s.readU64 q :=
  readU64_congr hq (fun x _ _ => mem_writeU32_off s p x v hp (by omega))

theorem readU64_writeU8_ne (s : SvmState) (p q : UInt64) (v : UInt8)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (h : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 1 ≤ q.toNat) :
    (s.writeU8 p v).readU64 q = s.readU64 q :=
  readU64_congr hq (fun x _ _ => mem_writeU8_off s p x v (by omega))

theorem readBytes_writeU64_ne (s : SvmState) (p q v : UInt64) (n : Nat) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat + n ≤ 2 ^ 64) (h : q.toNat + n ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU64 p v).readBytes q n = s.readBytes q n :=
  readBytes_congr hq (fun x _ _ => mem_writeU64_off s p x v hp (by omega))

theorem readBytes_writeU32_ne (s : SvmState) (p q : UInt64) (v : UInt32) (n : Nat)
    (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat + n ≤ 2 ^ 64) (h : q.toNat + n ≤ p.toNat ∨ p.toNat + 4 ≤ q.toNat) :
    (s.writeU32 p v).readBytes q n = s.readBytes q n :=
  readBytes_congr hq (fun x _ _ => mem_writeU32_off s p x v hp (by omega))

theorem readBytes_writeU8_ne (s : SvmState) (p q : UInt64) (v : UInt8) (n : Nat)
    (hq : q.toNat + n ≤ 2 ^ 64) (h : q.toNat + n ≤ p.toNat ∨ p.toNat + 1 ≤ q.toNat) :
    (s.writeU8 p v).readBytes q n = s.readBytes q n :=
  readBytes_congr hq (fun x _ _ => mem_writeU8_off s p x v (by omega))

theorem readU8_eq_mem (s : SvmState) (a : UInt64) : s.readU8 a = s.mem a := rfl

theorem mem_writeU8_self (s : SvmState) (p : UInt64) (v : UInt8) : (s.writeU8 p v).mem p = v := by
  simp [SvmState.writeU8]

theorem readU64_stackSp (s : SvmState) (b q : UInt64) :
    ({ s with stackSp := b } : SvmState).readU64 q = s.readU64 q := rfl
theorem readBytes_stackSp (s : SvmState) (b q : UInt64) (n : Nat) :
    ({ s with stackSp := b } : SvmState).readBytes q n = s.readBytes q n := by
  induction n generalizing q with
  | zero => rfl
  | succ k ih => simp only [SvmState.readBytes, ih]; rfl

/-- Byte-range side conditions on `base + literal` addresses: `toNat`, then `omega`. -/
macro "rb_bounds" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.reduceToNat, UInt64.reduceAdd,
    Nat.reducePow, STACK_LO, STACK_HI, OffStack, OffStackRange] at *) <;> omega))

/-- System data `u32 tag ‖ u64 value` written as two words, read back as 12 bytes. -/
theorem readBytes_u32_u64 (s : SvmState) (p w : UInt64) (v : UInt32)
    (hp : p.toNat + 16 ≤ 2 ^ 64) :
    ((s.writeU32 p v).writeU64 (p + 4) w).readBytes p 12 =
      [v.toUInt16.toUInt8, (v.toUInt16 >>> 8).toUInt8, (v >>> 16).toUInt16.toUInt8,
        ((v >>> 16).toUInt16 >>> 8).toUInt8] ++ leBytes 8 w.toNat := by
  have h4 : (p + 4).toNat = p.toNat + 4 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  rw [show (12 : Nat) = 4 + 8 from rfl, readBytes_append,
    show p + UInt64.ofNat 4 = p + 4 from rfl,
    readBytes_writeU64_ne _ _ _ _ _ (by omega) (by omega) (by omega),
    readBytes_writeU32_self, readBytes_writeU64_self _ _ _ (by omega)]

/-- System `Assign` data `u32 tag ‖ 32-byte owner` written as a word and four `u64`s. -/
theorem readBytes_u32_4u64 (s : SvmState) (p w0 w1 w2 w3 : UInt64) (v : UInt32)
    (hp : p.toNat + 40 ≤ 2 ^ 64) :
    (((((s.writeU32 p v).writeU64 (p + 4) w0).writeU64 (p + 4 + 8) w1).writeU64 (p + 4 + 16)
      w2).writeU64 (p + 4 + 24) w3).readBytes p 36 =
      [v.toUInt16.toUInt8, (v.toUInt16 >>> 8).toUInt8, (v >>> 16).toUInt16.toUInt8,
        ((v >>> 16).toUInt16 >>> 8).toUInt8] ++
      (leBytes 8 w0.toNat ++ leBytes 8 w1.toNat ++ leBytes 8 w2.toNat ++ leBytes 8 w3.toNat) := by
  have e : ∀ k : Nat, k ≤ 32 → (p + UInt64.ofNat k).toNat = p.toNat + k := by
    intro k hk
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (a := k) (by omega)]; omega
  have e4 : (p + 4).toNat = p.toNat + 4 := e 4 (by omega)
  have a1 : p + 4 + 8 = p + UInt64.ofNat 12 := by rw [UInt64.add_assoc]; rfl
  have a2 : p + 4 + 16 = p + UInt64.ofNat 20 := by rw [UInt64.add_assoc]; rfl
  have a3 : p + 4 + 24 = p + UInt64.ofNat 28 := by rw [UInt64.add_assoc]; rfl
  have b0 : p + 4 = p + UInt64.ofNat 4 := rfl
  have h4 := e 4 (by omega); have h12 := e 12 (by omega); have h20 := e 20 (by omega); have h28 := e 28 (by omega)
  rw [a1, a2, a3, b0]
  rw [show (36 : Nat) = 4 + 8 + 8 + 8 + 8 from rfl, readBytes_append, readBytes_append,
    readBytes_append, readBytes_append]
  simp only [Nat.reduceAdd]
  simp (disch := omega) only [readBytes_writeU64_ne, readBytes_writeU64_self, readBytes_writeU32_self]
  simp only [List.append_assoc]

theorem ofBytes_bytes_of_len (bs : Bytes) (h : bs.length = 32) : (Pubkey.ofBytes bs).bytes = bs := by
  simp only [Pubkey.ofBytes]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- The 32 key bytes at `q` as four little-endian words. -/
theorem readBytes32_words (s : SvmState) (q : UInt64) :
    s.readBytes q 32 = leBytes 8 (s.readU64 q).toNat ++ leBytes 8 (s.readU64 (q + 8)).toNat ++
      leBytes 8 (s.readU64 (q + 16)).toNat ++ leBytes 8 (s.readU64 (q + 24)).toNat := by
  rw [leBytes_readU64, leBytes_readU64, leBytes_readU64, leBytes_readU64]
  rw [show (32 : Nat) = 8 + 8 + 8 + 8 from rfl, readBytes_append, readBytes_append,
    readBytes_append]
  simp only [List.append_assoc, UInt64.add_assoc]
  rfl

end HookVerif
