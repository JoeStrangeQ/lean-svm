/-
  HookVerif.CpiSymWitness
  Witnesses and negative controls for the symbolic CPI theorems (`CpiSymSystem`,
  `CpiSymToken`, `CpiSymHandlers`). A witness is a concrete state meeting every hypothesis,
  run in the kernel with the oracle callee of `HookVerif.Cpi` that succeeds only on the expected
  request. A control is a mutated builder (or a mutated expectation) for which the same run
  fails, so the statement is not vacuous.
-/
import HookVerif.CpiSymHandlers
import HookVerif.CpiSymToken
import HookVerif.WitnessInit

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Pubkey CpiInstruction)
open Solanalib.Specs.Core.Token (token2022ProgramId)
open Solanalib.Specs.Core (Instruction.systemTransfer Instruction.systemAllocate
  Instruction.systemAssign Instruction.systemProgramId)

/-! ### System requests -/

/-- Accounts: System program (key all zero), payer, new account, owner key. The payer and the new
account are signer and writable (record bytes 1 and 2): upstream `sol_invoke_signed_c` rejects a
request that raises an account's privileges. -/
abbrev csSys : UInt64 := 0x400000000
abbrev csPay : UInt64 := 0x400001000
abbrev csPda : UInt64 := 0x400002000
abbrev csOwn : UInt64 := 0x400003000

def csMem : UInt64 → UInt8 :=
  segMem [(0x400000008, List.replicate 32 0), (0x400001001, [1, 1]), (0x400001008, wkey 1),
    (0x400002001, [1, 1]), (0x400002008, wkey 2), (0x400003000, wkey 3)]

/-- An expectation used only where the callee is not called. -/
def csDummy : CpiInstruction := Instruction.systemAllocate (.ofBytes []) 0

def csState (expected : CpiInstruction) : SvmState :=
  { mem := csMem, cpiHandler := oracle expected }

/-- Witness: the default stack pointer and these addresses meet the hypotheses. -/
theorem system_witness_hypotheses :
    STACK_LO + 200 ≤ (csState csDummy).stackSp.toNat ∧ (csState csDummy).stackSp.toNat ≤ STACK_HI ∧
    OffStackRange (csSys + 8) 32 ∧ OffStackRange (csPay + 8) 32 ∧ OffStackRange (csPda + 8) 32 ∧
    OffStackRange csOwn 32 := by
  simp only [OffStackRange, STACK_LO, STACK_HI, csState]
  decide

set_option maxRecDepth 100000 in
/-- Witness run: `systemTransfer` with the callee expecting Solanalib's `systemTransfer payer pda
777` succeeds. -/
theorem transfer_witness :
    okB (systemTransfer csSys csPay csPda 777
      (csState (Instruction.systemTransfer (.ofBytes (wkey 1)) (.ofBytes (wkey 2)) 777))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem allocate_witness :
    okB (systemAllocateWithSeeds csSys csPda 88 0x200000800
      (csState (Instruction.systemAllocate (.ofBytes (wkey 2)) 88))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem assign_witness :
    okB (systemAssignWithSeeds csSys csPda csOwn 0x200000800
      (csState (Instruction.systemAssign (.ofBytes (wkey 2)) (.ofBytes (wkey 3))))) = true := by
  decide +kernel

/-- The keys read are the ones the witnesses use, and the System program id is all zeros. -/
theorem system_witness_keys :
    keyOf (csState csDummy) (csSys + 8) = Instruction.systemProgramId ∧
    keyOf (csState csDummy) (csPay + 8) = .ofBytes (wkey 1) ∧
    keyOf (csState csDummy) (csPda + 8) = .ofBytes (wkey 2) := by
  decide +kernel

/-- Control builder: `systemTransfer` with the destination wrongly marked signer. -/
def systemTransferBad (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) :
    SolanaM Unit := do
  let buf ← stackAlloc 200
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 2
  storeU64 data 4 lamports
  writeMeta metas        fromAcc 1 1
  writeMeta (metas + 16) toAcc   1 1
  writeAccountInfo infos        fromAcc
  writeAccountInfo (infos + 56) toAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 12
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc

set_option maxRecDepth 100000 in
/-- Control: the mutated builder's request is not Solanalib's `systemTransfer`. -/
theorem control_transfer_flag :
    okB (systemTransferBad csSys csPay csPda 777
      (csState (Instruction.systemTransfer (.ofBytes (wkey 1)) (.ofBytes (wkey 2)) 777))) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Control: the real builder against a wrong amount fails (the oracle compares the data). -/
theorem control_transfer_amount :
    okB (systemTransfer csSys csPay csPda 777
      (csState (Instruction.systemTransfer (.ofBytes (wkey 1)) (.ofBytes (wkey 2)) 778))) = false := by
  decide +kernel

/-! ### Rent and the top-up amount -/

/-- Control for the sizes: one byte off changes the rent minimum (mainnet profile). -/
theorem control_size_off_by_one :
    Solanalib.Runtime.mainnetRent.minBalance 50 ≠ Solanalib.Runtime.mainnetRent.minBalance 51 ∧
    Solanalib.Runtime.mainnetRent.minBalance 95 ≠ Solanalib.Runtime.mainnetRent.minBalance 96 := by
  decide

/-- Control for the top-up: paying the full minimum instead of the shortfall is a different
amount whenever the account already holds lamports. -/
theorem control_topup_full_rent : ∀ rent cur : UInt64, 0 < cur → cur < rent → rent - cur ≠ rent := by
  intro rent cur h0 h1 h
  have e := congrArg UInt64.toNat h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h1)] at e
  have a := UInt64.lt_iff_toNat_lt.mp h0
  have b := UInt64.lt_iff_toNat_lt.mp h1
  simp only [UInt64.toNat_zero] at a
  omega

/-! ### `TransferChecked` with forwarded extras -/

abbrev tcTok : UInt64 := 0x400010000
abbrev tcAccs : UInt64 := 0x300000000
def tcAcc (i : Nat) : Nat := 0x400020000 + i * 0x1000

/-- Source(W), mint, destination(W), authority(S), then two extras: a writable one and a
signer one, so both forwarded flag bytes are exercised. -/
def tcSegs : List (Nat × List UInt8) :=
  [(0x400010008, wT22),
   (tcAcc 0, wRec false true (wkey 20) [] 1 []), (tcAcc 1, wRec false false (wkey 21) [] 1 []),
   (tcAcc 2, wRec false true (wkey 22) [] 1 []), (tcAcc 3, wRec true false (wkey 23) [] 1 []),
   (tcAcc 4, wRec false true (wkey 24) [] 1 []), (tcAcc 5, wRec true false (wkey 25) [] 1 []),
   (0x300000000, (List.range 6).flatMap fun i => u64b (tcAcc i))]

def tcBase : SvmState := { mem := segMem tcSegs }
def tcState (expected : CpiInstruction) : SvmState :=
  { mem := segMem tcSegs, cpiHandler := oracle expected }

/-- Witness: the hypotheses of `tokenTransferCheckedWithExtras_req` hold here (2 extras). -/
theorem tc_witness_hypotheses :
    (2 : UInt64) ≤ 8 ∧ STACK_LO + 920 ≤ tcBase.stackSp.toNat ∧ tcBase.stackSp.toNat ≤ STACK_HI ∧
    (tcBase.stackSp.toNat ≤ tcAccs.toNat ∧ tcAccs.toNat + 96 ≤ 2 ^ 64) ∧
    OffStackRange (tcTok + 8) 32 ∧ AccsOk tcBase tcAccs 2 := by
  refine ⟨by decide, by decide, by decide, by decide,
    by simp only [OffStackRange, STACK_HI]; decide, ?_⟩
  intro j hj
  simp only [UInt64.reduceToNat] at hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ExtraOk, OffStackRange, STACK_HI]; decide +kernel)

/-- The program id read is Token-2022's. -/
theorem tc_witness_program : keyOf tcBase (tcTok + 8) = token2022ProgramId := by
  rw [← t22_id_agrees]; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Witness run: with the callee expecting `expectedTC` (Solanalib's `TransferChecked` value plus
one meta per extra with that account's own flags), the helper succeeds. -/
theorem tc_witness :
    okB (tokenTransferCheckedWithExtras tcTok tcAccs 2 1234 6 0
      (tcState (expectedTC tcBase tcTok tcAccs 2 1234 6))) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Control: an expectation that forwards one extra fewer is rejected. -/
theorem tc_control_extras :
    okB (tokenTransferCheckedWithExtras tcTok tcAccs 2 1234 6 0
      (tcState (expectedTC tcBase tcTok tcAccs 1 1234 6))) = false := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Control: a different amount in the expectation is rejected. -/
theorem tc_control_amount :
    okB (tokenTransferCheckedWithExtras tcTok tcAccs 2 1234 6 0
      (tcState (expectedTC tcBase tcTok tcAccs 2 1235 6))) = false := by
  decide +kernel

/-! ### The `UpdateExtraAccountMetaList` top-up -/

/-- Witness: the concrete `UpdateExtraAccountMetaList` run of `WitnessInit` meets every hypothesis
of `updateList_topup`. -/
theorem updateList_topup_witness :
    (∃ t, handleUpdateList ulA0 6 ulProg ulIx 9 ulState = .ok () t) ∧
      ulState.stackSp.toNat = STACK_HI ∧ OffStackRange (ulIx + 8) 1 ∧
      OffStackRange (ulA0 + 72) 8 := by
  refine ⟨(updateList_witness_hypotheses).1, rfl, ?_, ?_⟩ <;>
    (unfold OffStackRange; decide +kernel)

end HookVerif
