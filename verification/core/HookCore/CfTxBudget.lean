/-
  HookCore.CfTxBudget
  The transaction's data-growth counter (`txDataAllocated`) across `sol_invoke_signed_c` with
  the built-in callee, for the three System requests the hook sends. `sol_invoke_signed_c`
  adds the call's clamped growth (`cpiTotalDataIncrease`) to the counter and rejects the call
  when the sum wraps or passes 20 MiB (`cf_invoke_ok`).
-/
import HookCore.CfDefaultCpi

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI

/-- **System `Allocate` with the built-in callee: the budget.** For the request the hook sends
(one account, `u32 8 ‖ u64 space`): when the callee accepts, the account's growth is exactly
`space` and `txDataAllocated + space ≤ 20 MiB` without wrap. So the commit check of
`sol_invoke_signed_c` (same sum, same bound) always passes after an accepted `Allocate`, and
the counter rises by exactly `space`. When `txDataAllocated + space` passes 20 MiB the callee
itself rejects (`SysModel.lean_allocate`), so nothing is committed. -/
theorem lean_allocate_growth {mem : UInt64 → UInt8} {inv : CpiInvocation} {acc : CpiAccountInfo}
    (hk : CfSysKey mem inv.progKeyPtr) (hl : inv.dataLen = 12) (hop : memReadU32 mem inv.dataPtr = 8)
    (hi : inv.infos = [acc])
    (hI : (acc.infoPtr + 16).toNat + 8 < 2 ^ 64) (hL : (acc.lamportsPtr + 8).toNat + 8 < 2 ^ 64)
    (hD : acc.dataPtr.toNat + (memReadU64 mem (inv.dataPtr + 4)).toNat < 2 ^ 64)
    (d1 : SysModel.Apart (acc.infoPtr + 16) 8 (acc.lamportsPtr + 8) 8)
    (d2 : SysModel.Apart (acc.infoPtr + 16) 8 acc.dataPtr (memReadU64 mem (inv.dataPtr + 4)).toNat)
    (d3 : SysModel.Apart (acc.lamportsPtr + 8) 8 acc.dataPtr (memReadU64 mem (inv.dataPtr + 4)).toNat)
    (h0 : (defaultCpiHandler mem inv).1 = 0) :
    cpiTotalDataIncrease mem (defaultCpiHandler mem inv).2 inv inv.infos =
        memReadU64 mem (inv.dataPtr + 4) ∧
      inv.txDataAllocated.toNat + (memReadU64 mem (inv.dataPtr + 4)).toNat ≤
        MAX_TX_DATA_ALLOC.toNat := by
  have hlen : 12 ≤ inv.dataLen.toNat := by rw [hl]; decide
  obtain ⟨hiff, _, heff⟩ :=
    SysModel.lean_allocate mem inv acc [] _ hi hk hlen hop rfl hI hL hD d1 d2 d3
  obtain ⟨w, c3, c4⟩ := hiff.mp h0
  obtain ⟨e16, _, _, _⟩ := heff h0
  have w' := w
  unfold SysModel.allocateAuth at w'
  simp only [Bool.and_eq_true, beq_iff_eq] at w'
  obtain ⟨⟨⟨_, ww⟩, z⟩, wz⟩ := w'
  refine ⟨?_, by show _ ≤ 20971520; simpa using c4⟩
  rw [hi]
  exact cpiTotalDataIncrease_alloc _ _ _ _ _ (SysModel.metaAllows_of_calleeWritable ww)
    (SysModel.sysOwned mem _ _ wz hk) z e16 c3

/-- **System `Transfer` and `Assign` with the built-in callee: no growth.** When the proposal
leaves every info's length word at its old length, the call adds 0 to the counter, so the
commit check passes exactly when the counter is already within 20 MiB (always the case: it
starts at 0 and only a passing check raises it). -/
theorem default_noGrowth_commit {mem pm : UInt64 → UInt8} {inv : CpiInvocation} {old : UInt64}
    (h : ∀ info ∈ inv.infos, memReadU64 pm (info.infoPtr + 16) ≤ info.dataLen) :
    old + cpiTotalDataIncrease mem pm inv inv.infos = old ∧
      ((old + cpiTotalDataIncrease mem pm inv inv.infos < old ||
        decide (old + cpiTotalDataIncrease mem pm inv inv.infos > MAX_TX_DATA_ALLOC)) = false ↔
        old.toNat ≤ MAX_TX_DATA_ALLOC.toNat) := by
  rw [cpiTotalDataIncrease_zero mem pm inv _ h, UInt64.add_zero]
  refine ⟨rfl, ?_⟩
  simp only [UInt64.lt_irrefl, decide_false, Bool.false_or, decide_eq_false_iff_not, gt_iff_lt,
    UInt64.lt_iff_toNat_lt, Nat.not_lt]

end HookVerif
