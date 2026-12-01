/-
  HookVerif.Rent
  Item 4 (rent part): the hook's live-rent helper `getRentExemptMinimum` against Solanalib's
  rent model `RentParams.minBalance`, for whatever the Rent sysvar holds at run time.
-/
import HookVerif.Steps
import HookVerif.RAW
import Solanalib.Runtime

namespace HookVerif
open LeanSVM LeanSVM.PdaCPI
open Solanalib.Runtime (RentParams mainnetRent)

/-- What `getRentExemptMinimum` returns on success: the pure formula on the sysvar fields, and
which sysvar values it accepts. Only its own 24-byte stack buffer is written. -/
theorem getRentExemptMinimum_ok {space : UInt64} {s t : SvmState} {v : UInt64}
    (h : getRentExemptMinimum space s = .ok v t)
    (hsp : STACK_LO + 24 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI) :
    v = rentExemptMinimumOf s.rentLamportsPerByte ((s.rentExemptionThreshold >>> 52) - 1023) space ∧
    space ≤ MAX_ACCOUNT_SPACE ∧ s.rentLamportsPerByte < 0x100000000 ∧
    s.rentExemptionThreshold &&& 0x800FFFFFFFFFFFFF = 0 ∧
    (1023 : UInt64) ≤ s.rentExemptionThreshold >>> 52 ∧ s.rentExemptionThreshold >>> 52 ≤ 1030 ∧
    Agree s t := by
  unfold getRentExemptMinimum at h
  obtain ⟨hspace, h⟩ := require_bind_ok h
  have h1 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned24] at h1
  have hb : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 := sp_sub s.stackSp 24 hsp
  have hbne : s.stackSp - 24 ≠ 0 := by
    intro e; have := congrArg UInt64.toNat e; rw [hb] at this; simp at this; somega
  obtain ⟨rc, s2, h2, h⟩ := bind_ok h1
  unfold getRent sysGetRent at h2
  rw [if_neg (by simpa using hbne)] at h2
  cases h2
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hl, h⟩ := require_bind_ok h
  obtain ⟨hm, h⟩ := require_bind_ok h
  obtain ⟨he, h⟩ := require_bind_ok h
  cases h
  -- the two words read back are the sysvar fields just written
  have hb8 : (s.stackSp - 24).toNat + 24 ≤ 2 ^ 64 := by rw [hb]; somega
  have r0 : (((({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64 (s.stackSp - 24)
      s.rentLamportsPerByte).writeU64 (s.stackSp - 24 + 8) s.rentExemptionThreshold).writeU8
      (s.stackSp - 24 + 16) s.rentBurnPercent).readU64 (s.stackSp - 24 + 0) =
        s.rentLamportsPerByte := by
    rw [UInt64.add_zero]
    rw [readU64_congr
      (s := (({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64 (s.stackSp - 24)
      s.rentLamportsPerByte)) (by omega) (fun x h1 h2 => by
        rw [mem_writeU8_off _ _ _ _ (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega),
          mem_writeU64_off _ _ _ _ (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)
            (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)])]
    exact readU64_writeU64_self _ _ _ (by omega)
  have r8 : (((({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64 (s.stackSp - 24)
      s.rentLamportsPerByte).writeU64 (s.stackSp - 24 + 8) s.rentExemptionThreshold).writeU8
      (s.stackSp - 24 + 16) s.rentBurnPercent).readU64 (s.stackSp - 24 + 8) =
      s.rentExemptionThreshold := by
    have h8 : (s.stackSp - 24 + 8).toNat = (s.stackSp - 24).toNat + 8 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    rw [readU64_congr
      (s := ((({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64 (s.stackSp - 24)
      s.rentLamportsPerByte).writeU64 (s.stackSp - 24 + 8) s.rentExemptionThreshold)) (by omega)
      (fun x h1 h2 => by
        rw [mem_writeU8_off _ _ _ _
          (by simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega)])]
    exact readU64_writeU64_self _ _ _ (by omega)
  simp only [r0, r8] at hl hm he ⊢
  simp only [decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true] at hspace hl hm he
  refine ⟨trivial, hspace, hl, hm, he.1, he.2, ?_⟩
  refine Agree.trans (t := { s with stackSp := s.stackSp - 24 }) (fun _ _ => rfl) ?_
  refine Agree.trans (agree_writeU64 _ _ _ ?_) (Agree.trans (agree_writeU64 _ _ _ ?_)
    (agree_writeU8 _ _ _ ?_)) <;> addr_bounds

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

/-- And it does accept them (no spurious `unsupportedSysvar`) for every size ≤ 10 MiB. -/
theorem getRentExemptMinimum_mainnet_accepts (space : UInt64) (s : SvmState)
    (hs : space ≤ MAX_ACCOUNT_SPACE)
    (hsp : STACK_LO + 24 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI)
    (hL : s.rentLamportsPerByte = 5080) (hT : s.rentExemptionThreshold = 0x3FF0000000000000) :
    ∃ v t, getRentExemptMinimum space s = .ok v t := by
  cases hr : getRentExemptMinimum space s with
  | ok v t => exact ⟨v, t, rfl⟩
  | err c t =>
    exfalso
    -- every `require` in the helper holds for these sysvar values
    unfold getRentExemptMinimum at hr
    have hb : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 := sp_sub s.stackSp 24 hsp
    have hbne : s.stackSp - 24 ≠ 0 := by
      intro e; have := congrArg UInt64.toNat e; rw [hb] at this; simp at this; somega
    rw [show decide (space ≤ MAX_ACCOUNT_SPACE) = true by simpa using hs] at hr
    rw [bind_eq_of_ok (require_true _ s)] at hr
    have h1 := hr
    simp only [Bind.bind, SolanaM.bind, stackAlloc, rawStackAlloc] at h1
    rw [aligned24] at h1
    unfold getRent sysGetRent at h1
    rw [if_neg (by simpa using hbne)] at h1
    simp only [Pure.pure, SolanaM.pure, SolanaM.require, beq_self_eq_true, ite_true,
      loadU64, rawLoadU64] at h1
    have hb8 : (s.stackSp - 24).toNat + 24 ≤ 2 ^ 64 := by rw [hb]; somega
    have r0 : (((({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64 (s.stackSp - 24)
        s.rentLamportsPerByte).writeU64 (s.stackSp - 24 + 8) s.rentExemptionThreshold).writeU8
        (s.stackSp - 24 + 16) s.rentBurnPercent).readU64 (s.stackSp - 24 + 0) =
        s.rentLamportsPerByte := by
      rw [UInt64.add_zero]
      rw [readU64_congr
      (s := (({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64 (s.stackSp - 24)
        s.rentLamportsPerByte)) (by omega) (fun x h1 h2 => by
          rw [mem_writeU8_off _ _ _ _ (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega),
            mem_writeU64_off _ _ _ _ (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)
              (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)])]
      exact readU64_writeU64_self _ _ _ (by omega)
    have r8 : (((({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64 (s.stackSp - 24)
        s.rentLamportsPerByte).writeU64 (s.stackSp - 24 + 8) s.rentExemptionThreshold).writeU8
        (s.stackSp - 24 + 16) s.rentBurnPercent).readU64 (s.stackSp - 24 + 8) =
        s.rentExemptionThreshold := by
      have h8 : (s.stackSp - 24 + 8).toNat = (s.stackSp - 24).toNat + 8 := by
        simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
      rw [readU64_congr
      (s := ((({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64 (s.stackSp - 24)
        s.rentLamportsPerByte).writeU64 (s.stackSp - 24 + 8) s.rentExemptionThreshold)) (by omega)
        (fun x h1 h2 => by
          rw [mem_writeU8_off _ _ _ _
          (by simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega)])]
      exact readU64_writeU64_self _ _ _ (by omega)
    simp only [r0, r8] at h1
    simp only [hL, hT] at h1
    simp [SolanaM.pure, SolanaM.fail] at h1

end HookVerif

namespace HookVerif
open LeanSVM

/-! ### The shrink refund of `UpdateExtraAccountMetaList` (arithmetic core)

The handler's tail on a shrink is, verbatim:
`cur2 ← lamports validation; excess := cur2 - rent; pl ← lamports payer;
 setLamports validation rent; setLamports payer (← checkedAdd64 pl excess)`. -/

theorem checkedAdd64_ok {a b r : UInt64} {s t : SvmState} (h : checkedAdd64 a b s = .ok r t) :
    r = a + b ∧ a.toNat + b.toNat < 2 ^ 64 ∧ t = s := by
  unfold checkedAdd64 at h
  obtain ⟨hge, h⟩ := require_bind_ok h
  cases h
  refine ⟨rfl, ?_, rfl⟩
  have := UInt64.le_iff_toNat_le.mp (by simpa using hge : a ≤ a + b)
  rw [UInt64.toNat_add] at this
  have hb := b.toNat_lt
  have ha := a.toNat_lt
  apply Nat.lt_of_not_le
  intro hc
  rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- **Conservation**: when the account still holds at least the new rent-exempt minimum (which
the System transfer before it guarantees) and the checked add succeeds, the two balances after
the refund sum to the two balances before, and the validation account keeps exactly `rent`. -/
theorem refund_conserves (cur2 rent pl : UInt64) (hge : rent ≤ cur2)
    (hno : pl.toNat + (cur2 - rent).toNat < 2 ^ 64) :
    rent.toNat + (pl + (cur2 - rent)).toNat = cur2.toNat + pl.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hno, toNat_sub_of_le' _ _ (UInt64.le_iff_toNat_le.mp hge)]
  have := UInt64.le_iff_toNat_le.mp hge
  omega

/-- Robustness note (not a vulnerability): the refund relies on `cur2 ≥ rent`. If a callee
left the account below `rent`, `cur2 - rent` wraps and a small payer balance passes the
checked add, minting lamports in the program's view; Agave's post-instruction lamport-sum check
(`UnbalancedInstruction`) then rejects the transaction. -/
theorem refund_wraps_without_system_guarantee :
    let cur2 : UInt64 := 100; let rent : UInt64 := 150; let pl : UInt64 := 10
    pl + (cur2 - rent) ≥ pl ∧
      (rent.toNat + (pl + (cur2 - rent)).toNat ≠ cur2.toNat + pl.toNat) := by
  decide

end HookVerif
