/-
  HookVerif.RAW
  Read-after-write for `SvmState.writeU64` / `readU64` without `bv_decide` (lean-svm's own
  `readU64_writeU64_same` uses `bv_decide`, i.e. the `Lean.ofReduceBool` axiom).
-/
import HookVerif.Frame
import HookVerif.ByteArith

namespace HookVerif
open LeanSVM

theorem mem_writeU64_self (s : SvmState) (p v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).mem p = UInt8.ofNat (v.toNat % 256) ∧
    (s.writeU64 p v).mem (p + 1) = UInt8.ofNat (v.toNat / 256 % 256) ∧
    (s.writeU64 p v).mem (p + 2) = UInt8.ofNat (v.toNat / 65536 % 256) ∧
    (s.writeU64 p v).mem (p + 2 + 1) = UInt8.ofNat (v.toNat / 16777216 % 256) ∧
    (s.writeU64 p v).mem (p + 4) = UInt8.ofNat (v.toNat / 4294967296 % 256) ∧
    (s.writeU64 p v).mem (p + 4 + 1) = UInt8.ofNat (v.toNat / 1099511627776 % 256) ∧
    (s.writeU64 p v).mem (p + 4 + 2) = UInt8.ofNat (v.toNat / 281474976710656 % 256) ∧
    (s.writeU64 p v).mem (p + 4 + 3) = UInt8.ofNat (v.toNat / 72057594037927936 % 256) := by
  have n1 : p + 1 ≠ p := by addr_ne
  have n2 : p + 2 ≠ p := by addr_ne
  have n2' : p + 2 ≠ p + 1 := by addr_ne
  have n3 : p + 2 + 1 ≠ p := by addr_ne
  have n3a : p + 2 + 1 ≠ p + 1 := by addr_ne
  have n3b : p + 2 + 1 ≠ p + 2 := by addr_ne
  have n4 : p + 4 ≠ p := by addr_ne
  have n4a : p + 4 ≠ p + 1 := by addr_ne
  have n4b : p + 4 ≠ p + 2 := by addr_ne
  have n4c : p + 4 ≠ p + 2 + 1 := by addr_ne
  have n5 : p + 4 + 1 ≠ p := by addr_ne
  have n5a : p + 4 + 1 ≠ p + 1 := by addr_ne
  have n5b : p + 4 + 1 ≠ p + 2 := by addr_ne
  have n5c : p + 4 + 1 ≠ p + 2 + 1 := by addr_ne
  have n5d : p + 4 + 1 ≠ p + 4 := by addr_ne
  have n6 : p + 4 + 2 ≠ p := by addr_ne
  have n6a : p + 4 + 2 ≠ p + 1 := by addr_ne
  have n6b : p + 4 + 2 ≠ p + 2 := by addr_ne
  have n6c : p + 4 + 2 ≠ p + 2 + 1 := by addr_ne
  have n6d : p + 4 + 2 ≠ p + 4 := by addr_ne
  have n6e : p + 4 + 2 ≠ p + 4 + 1 := by addr_ne
  have n7 : p + 4 + 3 ≠ p := by addr_ne
  have n7a : p + 4 + 3 ≠ p + 1 := by addr_ne
  have n7b : p + 4 + 3 ≠ p + 2 := by addr_ne
  have n7c : p + 4 + 3 ≠ p + 2 + 1 := by addr_ne
  have n7d : p + 4 + 3 ≠ p + 4 := by addr_ne
  have n7e : p + 4 + 3 ≠ p + 4 + 1 := by addr_ne
  have n7f : p + 4 + 3 ≠ p + 4 + 2 := by addr_ne
  have e7 : p + 4 + 3 = p + 4 + 2 + 1 := by
    apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have ob : ∀ (b : UInt8) (n : Nat), b.toNat = n → b = UInt8.ofNat n := by
    intro b n h; apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat', h]; have := b.toNat_lt; omega
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [← e7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp (config := { failIfUnchanged := false }) [n1, n1.symm, n2, n2.symm, n2', n2'.symm, n3,
    n3.symm, n3a, n3a.symm, n3b, n3b.symm, n4, n4.symm, n4a, n4a.symm, n4b, n4b.symm, n4c,
    n4c.symm, n5, n5.symm, n5a, n5a.symm, n5b, n5b.symm, n5c, n5c.symm, n5d, n5d.symm, n6,
    n6.symm, n6a, n6a.symm, n6b, n6b.symm, n6c, n6c.symm, n6d, n6d.symm, n6e, n6e.symm, n7,
    n7.symm, n7a, n7a.symm, n7b, n7b.symm, n7c, n7c.symm, n7d, n7d.symm, n7e, n7e.symm, n7f,
    n7f.symm] <;>
  apply ob <;>
  simp (config := { failIfUnchanged := false }) only [UInt8.toNat_ofNat', UInt16.toNat_toUInt8,
      UInt32.toNat_toUInt16, UInt64.toNat_toUInt32,
    UInt64.toNat_toUInt16, UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_shiftRight,
    UInt32.toNat_shiftRight, UInt16.toNat_shiftRight, UInt64.reduceToNat, UInt32.reduceToNat,
    UInt16.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow] <;>
  omega

theorem readU64_writeU64_self (s : SvmState) (p v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU64 p = v := by
  apply UInt64.toNat_inj.mp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := mem_writeU64_self s p v hp
  rw [readU64_toNat, readU32_toNat, readU32_toNat]
  have e3 : p + 3 = p + 2 + 1 := by rw [UInt64.add_assoc]; rfl
  rw [e3, b0, b1, b2, b3, b4, b5, b6, b7]
  simp only [UInt8.toNat_ofNat']
  have := v.toNat_lt
  omega

end HookVerif

namespace HookVerif
open LeanSVM

/-- `readU64` only looks at its eight bytes. -/
theorem readU64_congr {s t : SvmState} {p : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → t.mem x = s.mem x) :
    t.readU64 p = s.readU64 p := by
  have b : ∀ x : UInt64, x = p ∨ x = p + 1 ∨ x = p + 2 ∨ x = p + 2 + 1 ∨ x = p + 4 ∨ x = p + 4 + 1 ∨
      x = p + 4 + 2 ∨ x = p + 4 + 3 → t.mem x = s.mem x := by
    intro x hx
    apply h
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [UInt64.toNat_add, UInt64.reduceToNat]) <;> omega
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [UInt64.toNat_add, UInt64.reduceToNat]) <;> omega
  unfold SvmState.readU64 SvmState.readU32
  have e3 : p + 3 = p + 2 + 1 := by rw [UInt64.add_assoc]; rfl
  rw [e3, b p (by simp), b (p + 1) (by simp), b (p + 2) (by simp), b (p + 2 + 1) (by simp),
    b (p + 4) (by simp), b (p + 4 + 1) (by simp), b (p + 4 + 2) (by simp), b (p + 4 + 3) (by simp)]

end HookVerif
