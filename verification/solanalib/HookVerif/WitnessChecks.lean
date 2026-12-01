/-
  HookVerif.WitnessChecks
  Non-vacuity and a negative control for the account-check theorems (`HookVerif.Checks`), by
  kernel evaluation.
-/
import HookVerif.Witness
import HookVerif.Checks

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- SetConfig input: config (writable, the hook's, authority `wAuth`), authority (signer flag
`sig`), instruction data `[disc, 0, 0, 0, 0, maxAmount, walletCap, newAuthority]`. -/
def cSegs (sig : Bool) : List (Nat × List UInt8) :=
  let c0 := 8
  let c1 := c0 + recLen 96
  let c2 := c1 + recLen 0
  [(WBASE, u64b 2),
   (WBASE + c0, wRec false true wCfgKey wProg 1559040 (wCfgData 0)),
   (WBASE + c1, wRec sig false wAuth (List.replicate 32 0) 1000000000 []),
   (WBASE + c2, u64b 60 ++ u64b 0xafd3d82e0fc1c198 ++ [0, 0, 0, 0] ++ u64b 777 ++ u64b 0 ++ wAuth ++
      wProg)]

def cState (sig : Bool) : SvmState := { mem := segMem (cSegs sig) }
def cA0 : UInt64 := UInt64.ofNat (WBASE + 8)
def cIx : UInt64 := UInt64.ofNat (WBASE + 8 + recLen 96 + recLen 0 + 8)
def cProg : UInt64 := cIx + 60

set_option maxRecDepth 100000 in
/-- Non-vacuity: the real SetConfig accepts the signed request. -/
theorem setConfig_witness_ok : okB (handleSetConfig cA0 2 cProg cIx 60 (cState true)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Control: the same request without the authority's signature is rejected
(`MissingRequiredSignature`). -/
theorem setConfig_witness_unsigned :
    errOf (handleSetConfig cA0 2 cProg cIx 60 (cState false)) = Err.missingRequiredSignature := by
  decide +kernel

/-- Verbatim copy of `handleSetConfig` with the authority signer check removed. -/
def handleSetConfigNoSigner (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 60) Err.invalidInstructionData
  let config := a0
  let authority ← AccountView.nextCursor config
  AccountView.requireNonDup config
  AccountView.requireNonDup authority Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable config) Err.invalidAccountData
  checkConfig config progId
  -- `SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature` removed
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + 48) (AccountView.keyPtr authority))
    Err.missingRequiredSignature
  let paused  ← loadU8 ixPtr 8
  let sMode   ← loadU8 ixPtr 9
  let rMode   ← loadU8 ixPtr 10
  let limitOn ← loadU8 ixPtr 11
  SolanaM.require (paused <= 1 && sMode <= 2 && rMode <= 2 && limitOn <= 1) Err.invalidArgument
  let shape ← AccountView.readDataU8 config 7
  SolanaM.require (shape != 0 || (sMode == 0 && rMode == 0 && limitOn == 0)) errListShape
  let d := AccountView.dataPtr config
  storeU8 d 5 paused
  storeU8 d 8 sMode
  storeU8 d 9 rMode
  storeU8 d 10 limitOn
  storeU64 d 80 (← loadU64 ixPtr 12)
  storeU64 d 88 (← loadU64 ixPtr 20)
  pubkeyCopy (d + 48) (ixPtr + 28)

set_option maxRecDepth 100000 in
theorem control_noSigner_ok : okB (handleSetConfigNoSigner cA0 2 cProg cIx 60 (cState
    false)) = true := by
  decide +kernel

/-- **Negative control**: `setConfig_ok_requires`'s signer conclusion fails for the variant. -/
theorem control_noSigner_breaks :
    ¬ (∀ s s', handleSetConfigNoSigner cA0 2 cProg cIx 60 s = .ok () s' →
        s.readU8 (nxt s cA0 + 1) ≠ 0) := by
  intro H
  have h := control_noSigner_ok
  revert h
  cases hr : handleSetConfigNoSigner cA0 2 cProg cIx 60 (cState false) with
  | ok u t => intro _; exact H _ _ hr (by decide +kernel)
  | err c t => intro h; cases h

end HookVerif
