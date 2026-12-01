/-
  HookVerif.WitnessPda
  Non-vacuity and a negative control for `execute_ok_validation` (the validation account of
  `Execute` is the derived address), by kernel evaluation.
-/
import HookVerif.Witness
import HookVerif.ChecksPdaExec

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- The allowed witness satisfies every hypothesis of `execute_ok_validation`. -/
theorem validation_witness_hypotheses :
    (∃ t, handleExecute wA0 wN wProgPtr wIx (wState 0) = .ok () t) ∧
      (wState 0).stackSp.toNat = STACK_HI ∧ ExecRegions (wState 0) wA0 wN wProgPtr ∧
      OffStackRange ((execAccts (wState 0) wA0).validation + 8) 32 ∧
      OffStackRange ((execAccts (wState 0) wA0).mint + 8) 32 := by
  obtain ⟨h1, h2, h3⟩ := witness_hypotheses
  exact ⟨h1, h2, h3, by unfold OffStackRange; decide +kernel, by unfold OffStackRange; decide +kernel⟩

/-- Verbatim copy of `handleExecute` with the validation-address check (`pdaMatches3`)
removed (private offsets written as literals: `offMint = 16`, `entSent = 72`). -/
def handleExecuteNoPda (a0 : AccountView) (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let amount ← parseExecuteAmount ix
  let source     := a0
  let mint       ← AccountView.nextCursor source
  let destRaw    ← AccountView.nextCursor mint
  let authority  ← AccountView.nextCursor destRaw
  let validation ← AccountView.nextCursor authority
  let config     ← AccountView.nextCursor validation
  AccountView.requireNonDup source HookErr.incorrectAccount
  AccountView.requireNonDup mint HookErr.incorrectAccount
  AccountView.requireNonDup validation HookErr.incorrectAccount
  AccountView.requireNonDup config HookErr.incorrectAccount
  let dest ← AccountView.resolveDup destRaw 0 source HookErr.incorrectAccount
  let mintKey := AccountView.keyPtr mint
  requireTokenAccountOfMint source mintKey
  requireTokenAccountOfMint dest mintKey
  requireTransferring source
  requireTransferring dest
  checkConfig config progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + 16) mintKey) HookErr.incorrectAccount
  let count ← checkMetaListCount validation progId
  let lit ← stackAlloc 24
  writeValidationSeed lit
  -- `SolanaM.require (← pdaMatches3 …) HookErr.incorrectAccount` removed
  let cfg ← loadPolicyConfig config
  let srcOwnerPtr := AccountView.dataPtr source + Token2022.accOwnerOffset
  let dstOwnerPtr := AccountView.dataPtr dest + Token2022.accOwnerOffset
  let srcOwner ← loadKey srcOwnerPtr
  let dstOwner ← loadKey dstOwnerPtr
  if count == 1 then
    SolanaM.require (!needsEntries cfg) errListShape
    applyPolicy cfg
      { amount, srcOwner, dstOwner, srcListed := false, dstListed := false, srcSent := 0 } source
  else
    SolanaM.require (count == 3 && n >= 8) HookErr.incorrectAccount
    let srcEntry ← AccountView.nextCursor config
    let dstRaw   ← AccountView.nextCursor srcEntry
    AccountView.requireNonDup srcEntry HookErr.incorrectAccount
    let dstEntry ← AccountView.resolveDup dstRaw 6 srcEntry HookErr.incorrectAccount
    let srcSt ← readEntry srcEntry mintKey srcOwnerPtr progId (cfg.senderMode == MODE_BLOCK)
    let dstSt ← readEntry dstEntry mintKey dstOwnerPtr progId (cfg.receiverMode == MODE_BLOCK)
    let srcSent ← if cfg.limitOn then
        SolanaM.require (srcSt != 0) errTransferDenied
        SolanaM.require (← AccountView.isWritable srcEntry) HookErr.incorrectAccount
        AccountView.readDataU64 srcEntry 72
      else pure 0
    applyPolicy cfg {
      amount, srcOwner, dstOwner,
      srcListed := (srcSt &&& FLAG_SENDER.toUInt64) != 0,
      dstListed := (dstSt &&& FLAG_RECEIVER.toUInt64) != 0,
      srcSent } srcEntry

/-- The allowed input with a validation account at a wrong address (`wkey 40`). -/
def wSegsBadVal : List (Nat × List UInt8) :=
  [(WBASE, u64b 6),
   (WBASE + wOff0, wRec false true wSrcKey wT22 2039280 wTokData),
   (WBASE + wOff1, wRec false false wMint wT22 1461600 []),
   (WBASE + wOff2, [0, 0, 0, 0, 0, 0, 0, 0]),
   (WBASE + wOff3, wRec true false wAuth (List.replicate 32 0) 1000000000 []),
   (WBASE + wOff4, wRec false false (wkey 40) wProg 1246800 wValData),
   (WBASE + wOff5, wRec false false wCfgKey wProg 1559040 (wCfgData 0)),
   (WBASE + wOff6, u64b 16 ++ u64b 0x1a66fb4bc5652569 ++ u64b 100 ++ wProg)]

def wStateBadVal : SvmState := { mem := segMem wSegsBadVal }

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The real handler rejects the wrong validation address. -/
theorem badVal_rejected : okB (handleExecute wA0 wN wProgPtr wIx wStateBadVal) = false := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The check-removed handler accepts it. -/
theorem control_noPda_ok : okB (handleExecuteNoPda wA0 wN wProgPtr wIx wStateBadVal) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- On that input the conclusion of `execute_ok_validation` is false. -/
theorem badVal_not_derived :
    wStateBadVal.readBytes ((execAccts wStateBadVal wA0).validation + 8) 32 ≠
      Sha256.hash (valPreimage wStateBadVal (execAccts wStateBadVal wA0).mint
        (execAccts wStateBadVal wA0).config wProgPtr) := by
  decide +kernel

theorem badVal_regions : ExecRegions wStateBadVal wA0 wN wProgPtr ∧
    OffStackRange ((execAccts wStateBadVal wA0).validation + 8) 32 ∧
    OffStackRange ((execAccts wStateBadVal wA0).mint + 8) 32 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | (intro h; exact absurd h (by decide))
    | (unfold OffStackRange; decide +kernel)

/-- **Negative control**: the statement of `execute_ok_validation` is FALSE for the handler
without the address check, on an input satisfying all its hypotheses. -/
theorem control_noPda_breaks_theorem :
    ¬ (∀ s s', handleExecuteNoPda wA0 wN wProgPtr wIx s = .ok () s' →
        s.stackSp.toNat = STACK_HI → ExecRegions s wA0 wN wProgPtr →
        OffStackRange ((execAccts s wA0).validation + 8) 32 →
        OffStackRange ((execAccts s wA0).mint + 8) 32 →
        s.readBytes ((execAccts s wA0).validation + 8) 32 =
          Sha256.hash (valPreimage s (execAccts s wA0).mint (execAccts s wA0).config wProgPtr)) := by
  intro H
  have h := control_noPda_ok
  revert h
  cases hr : handleExecuteNoPda wA0 wN wProgPtr wIx wStateBadVal with
  | ok u t =>
    intro _
    obtain ⟨r1, r2, r3⟩ := badVal_regions
    exact badVal_not_derived (H wStateBadVal t hr rfl r1 r2 r3)
  | err c t => intro h; cases h

end HookVerif
