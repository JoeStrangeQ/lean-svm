/-
  HookCore.CpiSymBase
  Tools for reading back, symbolically, the CPI request a helper builds on the stack:
  a decoder of the request lean-svm hands to `sol_invoke_signed_c` (as Solanalib's
  `CpiInstruction` plus the signer seeds as `List (List Bytes)`), and byte read-back lemmas
  after word writes at symbolic addresses.
-/
import HookCore.Cpi
import HookCore.ReadBack
import HookCore.Pda

namespace HookVerif
open LeanSVM
/-! ### The request, decoded from a state -/

/-- `n` 16-byte `SolSignerSeedsC` `{seeds, len}` at `p`, each a list of seeds (`seedList`). -/
def signersOf (s : SvmState) (p : UInt64) : Nat → List (List (List UInt8))
  | 0 => []
  | k + 1 => seedList s (s.readU64 p) (s.readU64 (p + 8)).toNat :: signersOf s (p + 16) k

/-- `reqOf` is the decoder `decodeReq` of `HookVerif.Cpi` (used by the oracle callee) applied to
what `sol_invoke_signed_c` hands the callee. -/
theorem memBytes_eq (s : SvmState) : ∀ (a : UInt64) (n : Nat), memBytes s.mem a n = s.readBytes a n
  | _, 0 => rfl
  | a, n + 1 => by simp only [memBytes, SvmState.readBytes, SvmState.readU8, memBytes_eq s (a + 1) n]

theorem memReadU64_eq (s : SvmState) (a : UInt64) : memReadU64 s.mem a = s.readU64 a := rfl

/-! ### Read-back after word writes (no wrap-around) -/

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

end HookVerif
