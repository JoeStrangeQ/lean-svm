/-
  HookVerif.CpiSymHandlers
  The parts of `HookCore.CpiSymHandlers` stated over Solanalib.
-/
import HookCore.CpiSymHandlers
import HookVerif.CpiSymSystem
import HookCore.ChecksPdaExec
import HookVerif.Rent

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (RentParams)
open Solanalib.Specs.Core (Instruction.systemTransfer)

/-- Those rent minima under Solanalib's mainnet profile (5,080 lamports/byte, threshold 1). -/
theorem created_rent_mainnet :
    Solanalib.Runtime.mainnetRent.minBalance 96 = 1137920 ∧
    Solanalib.Runtime.mainnetRent.minBalance 88 = 1097280 ∧
    Solanalib.Runtime.mainnetRent.minBalance 51 = 909320 ∧
    Solanalib.Runtime.mainnetRent.minBalance 121 = 1264920 := by decide

end HookVerif
