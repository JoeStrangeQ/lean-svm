/-
  HookVerif.ControlsPda
  Negative controls for the address theorems of `InitializeExtraAccountMetaList`, `SetWallet`
  and `UpdateExtraAccountMetaList`: verbatim copies of the handlers with only the address check
  removed accept an account at a wrong address, so the theorems' statements are false for them.
  Private layout offsets are written as literals in the copies.
-/
import HookCore.WitnessInit
import HookCore.WitnessPda
import HookVerif.ChecksPda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (findProgramAddressBytes)

def handleInitializeNoPda (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 50) Err.invalidInstructionData
  let validation := a0
  let mint     ← AccountView.nextCursor validation
  let mintAuth ← AccountView.nextCursor mint
  let sysProg  ← AccountView.nextCursor mintAuth
  let config   ← AccountView.nextCursor sysProg
  let payerRaw ← AccountView.nextCursor config
  AccountView.requireNonDup validation
  AccountView.requireNonDup mint
  AccountView.requireNonDup mintAuth
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup config
  let payer ← AccountView.resolveDup payerRaw 2 mintAuth
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable validation) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable config) Err.invalidAccountData
  requireHookedMint mint progId
  requireMintAuthority mint mintAuth
  requireEmptySystemAccount validation
  requireEmptySystemAccount config
  let shape ← loadU8 ixPtr 8
  let paused ← loadU8 ixPtr 9
  SolanaM.require (shape <= 1 && paused <= 1) Err.invalidArgument
  let maxAmount ← loadU64 ixPtr 10
  let mintKey := AccountView.keyPtr mint
  -- validation seeds [24B literal][3 × 16B descs], config seeds [8B literal][3 × 16B descs],
  -- 2 × (32B key + 8B bump), 2 × 16B signers = 320 bytes
  let buf ← stackAlloc 320
  let litV := buf
  let arrV := buf + 24
  let litC := buf + 72
  let arrC := buf + 80
  let outV := buf + 128
  let outC := buf + 168
  let sigV := buf + 208
  let sigC := buf + 224
  writeValidationSeed litV
  seedDesc arrV 0 litV VALIDATION_SEED_LEN
  seedDesc arrV 1 mintKey 32
  seedDesc arrV 2 (outV + 32) 1
  storeU64 litC 0 CONFIG_SEED_W
  seedDesc arrC 0 litC 6
  seedDesc arrC 1 mintKey 32
  seedDesc arrC 2 (outC + 32) 1
  -- canonical bumps, and the passed accounts must be exactly those PDAs
  findPda arrV 2 progId outV (outV + 32)
  findPda arrC 2 progId outC (outC + 32)
  -- `SolanaM.require (← pubkeyEq outV …)` removed
  -- `SolanaM.require (← pubkeyEq outC …)` removed
  let listLen := listSize shape
  let rentV ← getRentExemptMinimum listLen
  createPdaAccount sysProg payer validation listLen rentV progId (← signerFor sigV arrV 3)
  writeValidationList (AccountView.dataPtr validation) shape
  let rentC ← getRentExemptMinimum CONFIG_SIZE
  createPdaAccount sysProg payer config CONFIG_SIZE rentC progId (← signerFor sigC arrC 3)
  writeConfig (AccountView.dataPtr config) (← loadU8 outC 32) (← loadU8 outV 32) shape paused
    maxAmount mintKey (ixPtr + 18)

def handleUpdateListNoPda (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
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
  -- `SolanaM.require (← pdaMatches3 …)` removed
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
    -- refund the now-excess rent to the payer (both accounts writable; we own `validation`)
    let cur2 ← AccountView.lamports validation
    let excess := cur2 - rent
    let pl ← AccountView.lamports payer
    AccountView.setLamports validation rent
    AccountView.setLamports payer (← checkedAdd64 pl excess)
  writeValidationList (AccountView.dataPtr validation) shape
  AccountView.writeDataU8 config 7 shape

def handleSetWalletNoPda (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 41) Err.invalidInstructionData
  let config := a0
  let entry     ← AccountView.nextCursor config
  let authority ← AccountView.nextCursor entry
  let sysProg   ← AccountView.nextCursor authority
  let payerRaw  ← AccountView.nextCursor sysProg
  AccountView.requireNonDup config
  AccountView.requireNonDup entry
  AccountView.requireNonDup authority Err.missingRequiredSignature
  AccountView.requireNonDup sysProg
  let payer ← AccountView.resolveDup payerRaw 2 authority
  checkSystemProg sysProg
  checkConfigAuthority config authority progId
  SolanaM.require (← AccountView.isWritable entry) Err.invalidAccountData
  let flags ← loadU8 ixPtr 40
  SolanaM.require (flags <= 3) Err.invalidArgument
  let mintKey := AccountView.dataPtr config + 16
  let walletKey := ixPtr + 8
  if (← pubkeyEq (AccountView.ownerPtr entry) progId) then
    let st ← readEntry entry mintKey walletKey progId false
    SolanaM.require (st != 0) HookErr.incorrectAccount
    AccountView.writeDataU8 entry 5 flags
  else
    SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
    requireEmptySystemAccount entry
    -- 4 × 16B seeds + 8B literal + 32B key + 8B bump + 16B signer
    let buf ← stackAlloc 128
    let key := buf + 72
    walletSeeds buf (buf + 64) mintKey walletKey (key + 32)
    findPda buf 3 progId key (key + 32)
    -- `SolanaM.require (← pubkeyEq key (AccountView.keyPtr entry)) …` removed
    let rent ← getRentExemptMinimum ENTRY_SIZE
    createPdaAccount sysProg payer entry ENTRY_SIZE rent progId (← signerFor (buf + 112) buf 4)
    let d := AccountView.dataPtr entry
    zeroWords d 0 (ENTRY_SIZE >>> 3)
    storeU32 d 0 ENTRY_MAGIC
    storeU8  d 4 (← loadU8 key 32)
    storeU8  d 5 flags
    pubkeyCopy (d + 8) mintKey
    pubkeyCopy (d + 40) walletKey

/-! ### Seed strings and the curve test in kernel-friendly form

`ascii` and the irreducible `SvmState.isOnCurve` are slow or opaque for `decide +kernel`; the
elaborator's `decide` turns the seed strings into bytes once. -/

theorem ascii_validation : ascii "extra-account-metas" = seedValidationB := by decide
theorem ascii_wallet : ascii "wallet" = seedWalletB := by decide

theorem primsOf_eq (s : SvmState) :
    primsOf s = ⟨Sha256.hash, fun h => !Ed25519.isOffCurveBytes h⟩ := by
  unfold primsOf; congr 1; funext h; exact SvmState.isOnCurve_eq s h

/-! ### Initialize

The bad states give the wrong-address account its own signature (record signer byte set):
otherwise upstream `sol_invoke_signed_c` already rejects the creation CPI, because the
program's signer seeds do not derive the wrong address. The program is the CPI caller. -/

def iSegsBad : List (Nat × List UInt8) :=
  (WBASE + i0, wRec true true (wkey 41) zeros32 0 []) :: iSegs.filter (·.1 != WBASE + i0)

def iStateBad : SvmState :=
  { mem := segMem iSegsBad, cpiHandler := okCpi, callerProgramId := wProg }

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem initBad_rejected : okB (handleInitialize iA0 6 iProg iIx 50 iStateBad) = false := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem control_initNoPda_ok : okB (handleInitializeNoPda iA0 6 iProg iIx 50 iStateBad) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem initBad_facts :
    findProgramAddressBytes (primsOf iStateBad)
      [ascii "extra-account-metas", iStateBad.readBytes (nxt iStateBad iA0 + 8) 32]
      (iStateBad.readBytes iProg 32) = some (iValKey, 251) ∧
    iStateBad.readBytes (iA0 + 8) 32 = wkey 41 ∧ wkey 41 ≠ iValKey := by
  rw [ascii_validation, primsOf_eq]
  decide +kernel

/-- **Negative control** for `initialize_ok_pda`. -/
theorem control_initNoPda_breaks :
    ¬ (∀ s s', handleInitializeNoPda iA0 6 iProg iIx 50 s = .ok () s' →
        s.stackSp = 0x200001000 → OffStackRange (iA0 + 8) 32 → OffStackRange (nxt s iA0 + 8) 32 →
        OffStackRange (nxt s (nxt s (nxt s (nxt s iA0))) + 8) 32 → OffStackRange iProg 32 →
        ∃ bv, findProgramAddressBytes (primsOf s)
          [ascii "extra-account-metas", s.readBytes (nxt s iA0 + 8) 32] (s.readBytes iProg 32) =
          some (s.readBytes (iA0 + 8) 32, bv)) := by
  intro H
  have h := control_initNoPda_ok
  revert h
  cases hr : handleInitializeNoPda iA0 6 iProg iIx 50 iStateBad with
  | ok u t =>
    intro _
    obtain ⟨bv, e⟩ := H iStateBad t hr rfl (by unfold OffStackRange; decide +kernel)
      (by unfold OffStackRange; decide +kernel) (by unfold OffStackRange; decide +kernel)
      (by unfold OffStackRange; decide +kernel)
    obtain ⟨f1, f2, f3⟩ := initBad_facts
    rw [f1, f2] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    exact f3 e.1.symm
  | err c t => intro h; cases h

/-! ### SetWallet -/

def swSegsBad : List (Nat × List UInt8) :=
  (WBASE + j1, wRec true true (wkey 42) zeros32 0 []) :: swSegs.filter (·.1 != WBASE + j1)

def swStateBad : SvmState :=
  { mem := segMem swSegsBad, cpiHandler := okCpi, callerProgramId := wProg }

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem swBad_rejected : okB (handleSetWallet swA0 5 swProg swIx 41 swStateBad) = false := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem control_swNoPda_ok : okB (handleSetWalletNoPda swA0 5 swProg swIx 41 swStateBad) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem swBad_facts :
    findProgramAddressBytes (primsOf swStateBad)
      [ascii "wallet", swStateBad.readBytes (swA0 + 88 + 16) 32, swStateBad.readBytes (swIx + 8) 32]
      (swStateBad.readBytes swProg 32) = some (swEntryKey, 252) ∧
    swStateBad.readBytes (nxt swStateBad swA0 + 8) 32 = wkey 42 ∧ wkey 42 ≠ swEntryKey := by
  rw [ascii_wallet, primsOf_eq]
  decide +kernel

/-- **Negative control** for `setWallet_ok_pda`. -/
theorem control_swNoPda_breaks :
    ¬ (∀ s s', handleSetWalletNoPda swA0 5 swProg swIx 41 s = .ok () s' →
        s.stackSp = 0x200001000 → keyEq s (nxt s swA0 + 40) swProg = false →
        OffStackRange (swA0 + 88 + 16) 32 → OffStackRange (swIx + 8) 32 →
        OffStackRange swProg 32 → OffStackRange (nxt s swA0 + 8) 32 →
        ∃ bn, findProgramAddressBytes (primsOf s)
          [ascii "wallet", s.readBytes (swA0 + 88 + 16) 32, s.readBytes (swIx + 8) 32]
          (s.readBytes swProg 32) = some (s.readBytes (nxt s swA0 + 8) 32, bn)) := by
  intro H
  have h := control_swNoPda_ok
  revert h
  cases hr : handleSetWalletNoPda swA0 5 swProg swIx 41 swStateBad with
  | ok u t =>
    intro _
    obtain ⟨bn, e⟩ := H swStateBad t hr rfl (by decide +kernel)
      (by unfold OffStackRange; decide +kernel) (by unfold OffStackRange; decide +kernel)
      (by unfold OffStackRange; decide +kernel) (by unfold OffStackRange; decide +kernel)
    obtain ⟨f1, f2, f3⟩ := swBad_facts
    rw [f1, f2] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    exact f3 e.1.symm
  | err c t => intro h; cases h

/-! ### UpdateExtraAccountMetaList -/

def ulSegsBad : List (Nat × List UInt8) :=
  (WBASE + u0, wRec false true (wkey 43) wProg 1246800 (shapeBytes 0)) ::
    ulSegs.filter (·.1 != WBASE + u0)

def ulStateBad : SvmState :=
  { mem := segMem ulSegsBad, cpiHandler := okCpi, callerProgramId := wProg }

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ulBad_rejected : okB (handleUpdateList ulA0 6 ulProg ulIx 9 ulStateBad) = false := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem control_ulNoPda_ok : okB (handleUpdateListNoPda ulA0 6 ulProg ulIx 9 ulStateBad) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ulBad_not_derived :
    ulStateBad.readBytes (ulA0 + 8) 32 ≠ Sha256.hash (valPreimage ulStateBad (nxt ulStateBad ulA0)
      (nxt ulStateBad (nxt ulStateBad (nxt ulStateBad (nxt ulStateBad ulA0)))) ulProg) := by
  decide +kernel

/-- **Negative control** for `updateList_ok_validation`. -/
theorem control_ulNoPda_breaks :
    ¬ (∀ s s', handleUpdateListNoPda ulA0 6 ulProg ulIx 9 s = .ok () s' →
        s.stackSp.toNat = STACK_HI → OffStackRange (ulA0 + 8) 32 →
        OffStackRange (nxt s ulA0 + 8) 32 →
        OffStackRange (nxt s (nxt s (nxt s (nxt s ulA0)))) 96 → OffStackRange ulProg 32 →
        s.readBytes (ulA0 + 8) 32 = Sha256.hash (valPreimage s (nxt s ulA0)
          (nxt s (nxt s (nxt s (nxt s ulA0)))) ulProg)) := by
  intro H
  have h := control_ulNoPda_ok
  revert h
  cases hr : handleUpdateListNoPda ulA0 6 ulProg ulIx 9 ulStateBad with
  | ok u t =>
    intro _
    exact ulBad_not_derived (H ulStateBad t hr rfl (by unfold OffStackRange; decide +kernel)
      (by unfold OffStackRange; decide +kernel) (by unfold OffStackRange; decide +kernel)
      (by unfold OffStackRange; decide +kernel))
  | err c t => intro h; cases h

end HookVerif
