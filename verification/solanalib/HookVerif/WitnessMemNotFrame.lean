/-
  HookVerif.WitnessMemNotFrame
  The memory-level "failure writes nothing" is FALSE for `InitializeExtraAccountMetaList`: with a
  CPI callee whose first call succeeds and changes a writable account, and whose next call
  fails, the handler fails with that change in memory. (Agave discards it: `procTx_frame`.)
-/
import HookVerif.WitnessInit

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- Validation account's lamports byte in the Initialize witness. -/
def flipAddr : UInt64 := iA0 + 72

/-- First call: succeed and set the validation lamports byte to 1. Later calls: fail. -/
def flipCpi (mem : UInt64 → UInt8) (_ : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  if mem flipAddr = 0 then (0, fun a => if a = flipAddr then 1 else mem a) else (1, mem)

def iStateFlip : SvmState := { mem := segMem iSegs, cpiHandler := flipCpi }

def failedWithChange (r : SvmStep Unit) : Bool :=
  match r with
  | .err _ t => t.mem flipAddr != iStateFlip.mem flipAddr
  | .ok _ _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **Initialize can fail after writing**: memory-level frame is false for it. -/
theorem initialize_fail_after_write :
    failedWithChange (handleInitialize iA0 6 iProg iIx 50 iStateFlip) = true := by
  decide +kernel

end HookVerif
