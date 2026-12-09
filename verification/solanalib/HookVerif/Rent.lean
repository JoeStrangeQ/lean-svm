/-
  HookVerif.Rent
  The parts of `HookCore.Rent` stated over Solanalib.
-/
import HookCore.Rent
import HookCore.Steps
import HookCore.RAW
import Solanalib.Runtime

namespace HookVerif
open LeanSVM LeanSVM.PdaCPI
open Solanalib.Runtime (RentParams mainnetRent)

/-- Threshold `2^k` (`k ≤ 1`, the integer thresholds Solanalib's `RentParams.WF` admits): the
hook's formula equals Solanalib's `RentParams.minBalance`, without wrap-around, for every
account size the helper accepts. -/
theorem rentExemptMinimumOf_eq_minBalance (L space k : UInt64) (hL : L.toNat < 2 ^ 32)
    (hs : space ≤ MAX_ACCOUNT_SPACE) (hk : k = 0 ∨ k = 1) (burn : Nat) :
    (rentExemptMinimumOf L k space).toNat =
      RentParams.minBalance ⟨L.toNat, 2 ^ k.toNat, 1, burn⟩ space.toNat := by
  have hs' : space.toNat ≤ 10485760 := UInt64.le_iff_toNat_le.mp hs
  have e1 : (128 + space).toNat = 128 + space.toNat := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have hb : (128 + space.toNat) * L.toNat ≤ 10485888 * 4294967296 :=
    Nat.mul_le_mul (by omega) (by omega)
  have e2 : ((128 + space) * L).toNat = (128 + space.toNat) * L.toNat := by
    rw [UInt64.toNat_mul, e1, Nat.mod_eq_of_lt (by omega)]
  unfold rentExemptMinimumOf RentParams.minBalance
  simp only [Nat.div_one]
  rcases hk with rfl | rfl
  · simp only [UInt64.reduceToNat, Nat.pow_zero, Nat.mul_one]
    rw [UInt64.toNat_shiftLeft, e2]
    simp only [UInt64.reduceToNat, Nat.zero_mod, Nat.shiftLeft_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp only [UInt64.reduceToNat, Nat.pow_one]
    rw [UInt64.toNat_shiftLeft, e2]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.pow_one]
    rw [Nat.mod_eq_of_lt (by omega)]

/-- **Mainnet (Solanalib profile: 5,080 lamports/byte, threshold 1.0).** When the Rent sysvar
holds Solanalib's mainnet values, `getRentExemptMinimum` returns exactly
`mainnetRent.minBalance` for every size it accepts. (The lean-svm model's DEFAULT sysvar,
6,960 = SIMD-0194, is only the default of `SvmState` in proofs; the program reads the sysvar.) -/
theorem getRentExemptMinimum_mainnet {space : UInt64} {s t : SvmState} {v : UInt64}
    (h : getRentExemptMinimum space s = .ok v t)
    (hsp : STACK_LO + 24 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI)
    (hL : s.rentLamportsPerByte = 5080) (hT : s.rentExemptionThreshold = 0x3FF0000000000000) :
    v.toNat = mainnetRent.minBalance space.toNat := by
  obtain ⟨rfl, hs, _, _, _, _, _⟩ := getRentExemptMinimum_ok h hsp hsp2
  rw [hL, hT]
  rw [show ((0x3FF0000000000000 : UInt64) >>> 52) - 1023 = 0 from by decide]
  rw [rentExemptMinimumOf_eq_minBalance 5080 space 0 (by decide) hs (Or.inl rfl) 50]
  rfl

end HookVerif

namespace HookVerif
open LeanSVM

end HookVerif
