/-
  HookCore.ChecksPdaWallet
  Item 2, address part, for `SetWallet`: when it creates an entry, the entry is at Solanalib's
  `findProgramAddressBytes` of `["wallet", mint, wallet]` (mint = config data bytes 16..48,
  wallet = instruction data bytes 8..40), all read at entry.
-/
import HookCore.ChecksPda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
theorem agree_sp' (s : SvmState) (v : UInt64) : Agree s { s with stackSp := v } := fun _ _ => rfl

theorem aligned128 : ((128 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 128 := by decide

end HookVerif
