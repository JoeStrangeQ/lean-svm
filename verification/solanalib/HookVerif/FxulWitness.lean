/-
  HookVerif.FxulWitness
  Witnesses and controls for `fxul_updateList_ok_frame` and `updateListEffect_holds`.

  * Two concrete runs of the real `handleUpdateList` with lean-svm's built-in callee
    (`defaultCpiHandler`, the default of `SvmState`): grow 51 → 121 (top-up Transfer of the exact
    shortfall 486,240 from the payer) and shrink 121 → 51 (refund of 266,960 to the payer). Each
    meets every hypothesis of the frame theorem, and the final lamports are the ones it states.
    After the shrink the old list bytes 51..121 are still in memory past the new length 51.
  * Control (frame): the handler with the refund line changed to keep the payer's balance
    (`fxul_handleBurn`) also succeeds on the shrink input but the lamport sum drops: the
    conservation conclusion is not automatic.
  * Control (effect): rewriting the list account in place into bytes that are not a list (a
    config for another mint) is no `HookAcctStep` and breaks the invariant: `listKeep`'s
    "again a list" is what keeps it.
-/
import HookVerif.FxulEffect
import HookVerif.WitnessInit
import HookVerif.WitnessEntryEffect

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (findProgramAddressBytes)

/-! ### Concrete inputs -/

/-- Accounts as in `ulSegs` (WitnessInit), with validation data `d`, validation lamports `lam`
and instruction list shape `shape`. Record 3 is the System program, record 5 the payer
(system-owned, signer, writable, 1 SOL). -/
def fxV1 (d : List UInt8) : Nat := 8 + recLen d.length
def fxSegs (d : List UInt8) (lam : Nat) (shape : UInt8) : List (Nat × List UInt8) :=
  [(WBASE, u64b 6),
   (WBASE + 8, wRec false true wValKey wProg lam d),
   (WBASE + fxV1 d, wRec false false wMint wT22 1461600 []),
   (WBASE + fxV1 d + recLen 0, wRec true false wAuth zeros32 1000000000 []),
   (WBASE + fxV1 d + 2 * recLen 0, wRec false false zeros32 zeros32 1 []),
   (WBASE + fxV1 d + 3 * recLen 0, wRec false true wCfgKey wProg 1559040 (wCfgData 0)),
   (WBASE + fxV1 d + 3 * recLen 0 + recLen 96, wRec true true (wkey 30) zeros32 1000000000 []),
   (WBASE + fxV1 d + 4 * recLen 0 + recLen 96,
     u64b 9 ++ u64b 0xaef15566922a699d ++ [shape] ++ wProg)]

def fxState (d : List UInt8) (lam : Nat) (shape : UInt8) : SvmState :=
  { mem := segMem (fxSegs d lam shape) }
def fxA0 : UInt64 := UInt64.ofNat (WBASE + 8)
def fxIx (d : List UInt8) : UInt64 := UInt64.ofNat (WBASE + fxV1 d + 4 * recLen 0 + recLen 96 + 8)
def fxProg (d : List UInt8) : UInt64 := fxIx d + 9

/-- The grow input: list of shape 0 (51 bytes, 1,246,800 lamports), new shape 1. -/
def fxG : SvmState := fxState (shapeBytes 0) 1246800 1
/-- The shrink input: list of shape 1 (121 bytes, 2,000,000 lamports), new shape 0. -/
def fxS : SvmState := fxState (shapeBytes 1) 2000000 0

/-- The accounts as the handler walks them. -/
def fxSys (s : SvmState) : UInt64 := nxt s (nxt s (nxt s fxA0))
def fxCfg (s : SvmState) : UInt64 := nxt s (nxt s (nxt s (nxt s fxA0)))
def fxPayer (s : SvmState) : UInt64 :=
  if s.mem (nxt s (fxCfg s)) = ABI.nonDupMarker then nxt s (fxCfg s) else nxt s (nxt s fxA0)

/-- Every hypothesis of `fxul_updateList_ok_frame` except the run itself. -/
def FxHyps (s : SvmState) (ix : UInt64) : Prop :=
  s.stackSp.toNat = STACK_HI ∧ s.cpiHandler = defaultCpiHandler ∧
    OffStackRange (ix + 8) 1 ∧ OffStackRange fxA0 209 ∧ OffStackRange (fxPayer s) 96 ∧
    OffStackRange (fxCfg s) 96 ∧ OffStackRange (fxSys s + 8) 32 ∧
    ((fxPayer s).toNat + 80 ≤ fxA0.toNat + 72 ∨ fxA0.toNat + 209 ≤ (fxPayer s).toNat + 72) ∧
    ((fxCfg s).toNat + 95 < fxA0.toNat + 72 ∨ fxA0.toNat + 209 ≤ (fxCfg s).toNat + 95) ∧
    ((fxCfg s).toNat + 95 < (fxPayer s).toNat + 72 ∨
      (fxPayer s).toNat + 80 ≤ (fxCfg s).toNat + 95)

/-- Validation lamports, payer lamports, list length after a run (or zeros on error). -/
def fxAfter (r : SvmStep Unit) (s : SvmState) : Nat × Nat × Nat :=
  match r with
  | .ok _ t => ((t.readU64 (fxA0 + 72)).toNat, (t.readU64 (fxPayer s + 72)).toNat,
      (t.readU64 (fxA0 + 80)).toNat)
  | .err _ _ => (0, 0, 0)

/-! ### Grow 51 → 121 with the built-in System Transfer -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem fx_grow_ok :
    okB (handleUpdateList fxA0 6 (fxProg (shapeBytes 0)) (fxIx (shapeBytes 0)) 9 fxG) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The grow run ends with the validation at the rent minimum for 121 bytes
(`(128 + 121) * 6960 = 1,733,040`), the payer down by exactly the shortfall `486,240`, and
length 121. -/
theorem fx_grow_after :
    fxAfter (handleUpdateList fxA0 6 (fxProg (shapeBytes 0)) (fxIx (shapeBytes 0)) 9 fxG) fxG =
      (1733040, 1000000000 - 486240, 121) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem fx_grow_hyps : FxHyps fxG (fxIx (shapeBytes 0)) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold OffStackRange
  decide +kernel

/-- **Witness (grow) for `fxul_updateList_ok_frame`**: the run succeeds with the built-in callee
and every hypothesis holds. -/
theorem fxul_frame_witness_grow :
    (∃ t, handleUpdateList fxA0 6 (fxProg (shapeBytes 0)) (fxIx (shapeBytes 0)) 9 fxG =
      .ok () t) ∧ FxHyps fxG (fxIx (shapeBytes 0)) := by
  refine ⟨?_, fx_grow_hyps⟩
  have h := fx_grow_ok
  revert h
  cases handleUpdateList fxA0 6 (fxProg (shapeBytes 0)) (fxIx (shapeBytes 0)) 9 fxG with
  | ok u t => intro _; exact ⟨t, rfl⟩
  | err c t => intro h; cases h

/-! ### Shrink 121 → 51 with the refund -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem fx_shrink_ok :
    okB (handleUpdateList fxA0 6 (fxProg (shapeBytes 1)) (fxIx (shapeBytes 1)) 9 fxS) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The shrink run ends with the validation at the rent minimum for 51 bytes
(`(128 + 51) * 6960 = 1,245,840`), the payer up by exactly the excess `754,160`, length 51. -/
theorem fx_shrink_after :
    fxAfter (handleUpdateList fxA0 6 (fxProg (shapeBytes 1)) (fxIx (shapeBytes 1)) 9 fxS) fxS =
      (1245840, 1000000000 + 754160, 51) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- After the shrink the list bytes `[0, 51)` are `shapeBytes 0`, and the old bytes `[51, 121)`
are still the old list's: they sit past the new length, which `ReadBack` uses. -/
theorem fx_shrink_stale :
    (match handleUpdateList fxA0 6 (fxProg (shapeBytes 1)) (fxIx (shapeBytes 1)) 9 fxS with
      | .ok _ t => t.readBytes (fxA0 + 88) 51 == shapeBytes 0 &&
          t.readBytes (fxA0 + 88 + 51) 70 == (shapeBytes 1).drop 51
      | .err _ _ => false) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem fx_shrink_hyps : FxHyps fxS (fxIx (shapeBytes 1)) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold OffStackRange
  decide +kernel

/-- **Witness (shrink) for `fxul_updateList_ok_frame`.** -/
theorem fxul_frame_witness_shrink :
    (∃ t, handleUpdateList fxA0 6 (fxProg (shapeBytes 1)) (fxIx (shapeBytes 1)) 9 fxS =
      .ok () t) ∧ FxHyps fxS (fxIx (shapeBytes 1)) := by
  refine ⟨?_, fx_shrink_hyps⟩
  have h := fx_shrink_ok
  revert h
  cases handleUpdateList fxA0 6 (fxProg (shapeBytes 1)) (fxIx (shapeBytes 1)) 9 fxS with
  | ok u t => intro _; exact ⟨t, rfl⟩
  | err c t => intro h; cases h

/-! ### Control: a refund that is not paid out -/

/-- `handleUpdateList` with the payer's refund replaced by "keep the payer's balance". -/
def fxul_handleBurn (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let validation := a0
  let mint      ← AccountView.nextCursor validation
  let authority ← AccountView.nextCursor mint
  let sysProg   ← AccountView.nextCursor authority
  let config    ← AccountView.nextCursor sysProg
  let payerRaw  ← AccountView.nextCursor config
  AccountView.requireNonDup validation
  AccountView.requireNonDup mint
  AccountView.requireNonDup authority Err.missingRequiredSignature
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup config
  let payer ← AccountView.resolveDup payerRaw 2 authority
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable validation) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable config) Err.invalidAccountData
  checkConfigAuthority config authority progId
  let mintKey := AccountView.keyPtr mint
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + 16) mintKey) HookErr.incorrectAccount
  let _ ← checkMetaListCount validation progId
  let lit ← stackAlloc 24
  writeValidationSeed lit
  SolanaM.require (← pdaMatches3 (AccountView.keyPtr validation) lit VALIDATION_SEED_LEN mintKey
    (AccountView.dataPtr config + 6) progId) HookErr.incorrectAccount
  let shape ← loadU8 ixPtr 8
  SolanaM.require (shape <= 1) Err.invalidArgument
  if shape == 0 then
    SolanaM.require (!needsEntries (← loadPolicyConfig config)) errListShape
  let newLen := listSize shape
  let oldLen ← AccountView.dataLen validation
  let rent ← getRentExemptMinimum newLen
  let cur ← AccountView.lamports validation
  if cur < rent then
    systemTransfer sysProg payer validation (rent - cur)
  resizeAccount validation newLen
  if newLen < oldLen then
    let pl ← AccountView.lamports payer
    AccountView.setLamports validation rent
    AccountView.setLamports payer pl
  writeValidationList (AccountView.dataPtr validation) shape
  AccountView.writeDataU8 config 7 shape

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **Control for `fxul_updateList_ok_frame`**: the burning variant succeeds on the shrink input,
but validation + payer go from `2,000,000 + 1,000,000,000` to `1,245,840 + 1,000,000,000`. -/
theorem fxul_control_burn :
    fxAfter (fxul_handleBurn fxA0 6 (fxProg (shapeBytes 1)) (fxIx (shapeBytes 1)) 9 fxS) fxS =
      (1245840, 1000000000, 51) := by
  decide +kernel

/-! ### Control for `updateListEffect_holds` -/

/-- A list for mint `0xAA…` (shape 0 bytes), at its derived address under `rbC`. -/
theorem fx_find_list :
    findProgramAddressBytes rbC [ascii "extra-account-metas", List.replicate 32 0xAA] wP.bytes =
      some (wK.bytes, 255) := by decide +kernel

theorem fx_list_isList : IsList (shapeBytes 0) := fxul_isList_shape (Or.inl rfl)

/-- **Control for `updateListEffect_holds`**: a list account that keeps the invariant, rewritten
in place (same owner) into config bytes for another mint, is no `HookAcctStep` and breaks the
invariant. So the theorem's "the list is again a list" (`listKeep`) carries the invariant. -/
theorem fxul_control_listToConfig :
    OwnedOk rbC wP wK (rbAcct (shapeBytes 0)) ∧ ¬ OwnedOk rbC wP wK (rbAcct rbCfg16) ∧
      ¬ HookAcctStep rbC wP wK (rbAcct (shapeBytes 0)) (rbAcct rbCfg16) := by
  have hok : OwnedOk rbC wP wK (rbAcct (shapeBytes 0)) := fun _ =>
    ⟨fun hc => absurd hc (list_not_config fx_list_isList),
      fun he => absurd he (list_not_entry fx_list_isList),
      fun _ => ⟨List.replicate 32 0xAA, 255, by decide, fx_find_list⟩⟩
  have hbad : ¬ OwnedOk rbC wP wK (rbAcct rbCfg16) := fun h => by
    obtain ⟨b, hb⟩ := (h rfl).1 rb_cfg16_isConfig
    rw [show (rbAcct rbCfg16).data = rbCfg16 from rfl, rb_find_cfg16] at hb
    exact rb_ne78 (Prod.mk.inj (Option.some.inj hb)).1
  exact ⟨hok, hbad, fun hs => hbad (hookAcctStep_ownedOk hs hok)⟩

end HookVerif
