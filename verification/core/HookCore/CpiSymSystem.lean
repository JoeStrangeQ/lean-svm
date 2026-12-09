/-
  HookCore.CpiSymSystem
  The System-program CPIs the hook makes, for every input: the request built on the stack
  (program id, metas with flags, data, signer seeds) is Solanalib's constructor value.
-/
import HookCore.CpiSymBase

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI
theorem aligned200 : ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 := by decide
theorem aligned128 : ((128 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 128 := by decide
theorem aligned152 : ((152 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 152 := by decide

/-- Unfold a CPI helper's stores into one chain of word writes. -/
macro "cpi_unfold" : tactic =>
  `(tactic| simp only [Bind.bind, SolanaM.bind, stackAlloc, rawStackAlloc, aligned200, aligned128,
    aligned152, storeU32, rawStoreU32, storeU64, rawStoreU64, writeMeta, storeU8, rawStoreU8,
    writeInstruction, writeAccountInfo, AccountView.dataLen, rawLoadU64, rawLoadU8,
    AccountView.keyPtr, AccountView.dataPtr, AccountView.ownerPtr, pubkeyCopy])

/-- Discharge a no-wrap / disjointness side condition on `base + literal` addresses. -/
macro "cpi_disch" : tactic =>
  `(tactic| (simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega))

/-- Bytes outside the helper's buffer are unchanged. -/
macro "cpi_frame" : tactic =>
  `(tactic| (intro a ha; simp (disch := cpi_disch) only
      [mem_writeU8_off, mem_writeU64_off, mem_writeU32_off]))

end HookVerif
