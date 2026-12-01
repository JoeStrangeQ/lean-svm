/-
  HookVerif.ByteArith
  Little-endian loads as `Nat` arithmetic, and the 8-byte round-down mask — proven from core
  `Nat` bitwise lemmas (no `bv_decide`).
-/
import LeanSVM

namespace HookVerif
open LeanSVM

theorem or_shl_eq_add {x y k : Nat} (hx : x < 2 ^ k) : x ||| (y <<< k) = y * 2 ^ k + x := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]

theorem u8_toNat_lt (b : UInt8) : b.toNat < 256 := b.toNat_lt

theorem readU32_toNat (s : SvmState) (p : UInt64) :
    (s.readU32 p).toNat = (s.mem p).toNat + 256 * (s.mem (p + 1)).toNat +
      65536 * (s.mem (p + 2)).toNat + 16777216 * (s.mem (p + 3)).toNat := by
  unfold SvmState.readU32
  have h0 := u8_toNat_lt (s.mem p)
  have h1 := u8_toNat_lt (s.mem (p + 1))
  have h2 := u8_toNat_lt (s.mem (p + 2))
  have h3 := u8_toNat_lt (s.mem (p + 3))
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.reduceToNat,
    Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (a := (s.mem (p + 1)).toNat <<< 8) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := (s.mem (p + 2)).toNat <<< 16) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := (s.mem (p + 3)).toNat <<< 24) (by rw [Nat.shiftLeft_eq]; omega)]
  rw [or_shl_eq_add (k := 8) (by omega)]
  rw [or_shl_eq_add (k := 16) (by simp; omega)]
  rw [or_shl_eq_add (k := 24) (by simp; omega)]
  simp; omega

theorem readU32_lt (s : SvmState) (p : UInt64) : (s.readU32 p).toNat < 2 ^ 32 := (s.readU32
    p).toNat_lt

theorem readU64_toNat (s : SvmState) (p : UInt64) :
    (s.readU64 p).toNat = (s.readU32 p).toNat + 4294967296 * (s.readU32 (p + 4)).toNat := by
  unfold SvmState.readU64
  have hl := readU32_lt s p
  have hh := readU32_lt s (p + 4)
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.reduceToNat,
    Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (a := (s.readU32 (p + 4)).toNat <<< 32) (by rw [Nat.shiftLeft_eq]; omega)]
  rw [or_shl_eq_add (k := 32) (by omega)]
  omega

/-- The stride mask `~7` rounds down to a multiple of 8. -/
theorem and_mask8 (x : UInt64) : (x &&& 0xFFFFFFFFFFFFFFF8).toNat = x.toNat / 8 * 8 := by
  rw [UInt64.toNat_and]
  have hx := x.toNat_lt
  have hm : (0xFFFFFFFFFFFFFFF8 : UInt64).toNat = (2 ^ 61 - 1) * 2 ^ 3 := by decide
  rw [hm]
  show _ = x.toNat / 2 ^ 3 * 2 ^ 3
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
      Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hi : 3 ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    have : i - 3 + 3 = i := by omega
    rw [this]
    by_cases h64 : i - 3 < 61
    · simp [h64]
    · have : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h64, this]
  · simp [hi]

end HookVerif
