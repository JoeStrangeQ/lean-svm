/-
  HookCore.ChecksPdaInit
  Item 2, address part, for `InitializeExtraAccountMetaList`.
-/
import HookCore.ChecksPda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
theorem agree_sp (s : SvmState) (v : UInt64) : Agree s { s with stackSp := v } := fun _ _ => rfl

end HookVerif
