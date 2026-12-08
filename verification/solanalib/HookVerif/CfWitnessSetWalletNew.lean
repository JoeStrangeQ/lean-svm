/-
  HookVerif.CfWitnessSetWalletNew
  Witness and negative control for `cf_setWallet_new_ok_frame`, with lean-svm's built-in CPI
  callee (`defaultCpiHandler`) actually running the Transfer, Allocate and Assign.
-/
import HookVerif.CfSetWalletNew
import HookVerif.CfWitnessSetWalletOwned

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- The SetWallet creation input of `WitnessInit`, with the built-in callee and the program as
CPI caller (upstream checks PDA signer seeds against it). -/
def cfnState : SvmState := { mem := segMem swSegs, callerProgramId := wProg }

def cfnOk (s : SvmState) (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ t => t.mem (nxt s swA0 + 88) == 0x54 && t.mem (nxt s swA0 + 40) == s.mem swProg &&
      t.readU64 (nxt s swA0 + 80) == 88
  | .err _ _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cfn_eval : cfnOk cfnState (handleSetWallet swA0 5 swProg swIx 41 cfnState) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **Witness**: with the built-in callee the real handler succeeds and creates the entry (tag
written, owner = program id, length 88), and the input meets every hypothesis of
`cf_setWallet_new_ok_frame`. -/
theorem cf_setWallet_new_witness :
    (∃ t, handleSetWallet swA0 5 swProg swIx 41 cfnState = .ok () t ∧
      t.mem (nxt cfnState swA0 + 88) = 0x54 ∧ t.readU64 (nxt cfnState swA0 + 80) = 88) ∧
    cfnState.stackSp = 0x200001000 ∧ cfnState.cpiHandler = defaultCpiHandler ∧
    keyEq cfnState (nxt cfnState swA0 + 40) swProg = false ∧
    let s := cfnState; let E := nxt s swA0; let P := cfSwPayer s swA0
    OffStackRange E 177 ∧ OffStackRange P 96 ∧ OffStackRange (cfSwSys s swA0 + 8) 32 ∧
    OffStackRange swProg 32 ∧ OffStackRange (swA0 + 88 + 16) 32 ∧ OffStackRange (swIx + 8) 32 ∧
    CfDisj (P + 72) 8 E 176 ∧ CfDisj (cfSwSys s swA0 + 8) 32 E 176 ∧
    CfDisj (cfSwSys s swA0 + 8) 32 (P + 72) 8 ∧ CfDisj swProg 32 E 176 ∧
    CfDisj swProg 32 (P + 72) 8 ∧ CfDisj (swA0 + 88 + 16) 32 E 176 ∧
    CfDisj (swA0 + 88 + 16) 32 (P + 72) 8 ∧ CfDisj (swIx + 8) 32 E 176 ∧
    CfDisj (swIx + 8) 32 (P + 72) 8 := by
  refine ⟨?_, rfl, rfl, by decide +kernel, ?_⟩
  · have h := cfn_eval
    revert h
    cases handleSetWallet swA0 5 swProg swIx 41 cfnState with
    | ok u t => intro h; simp only [cfnOk, Bool.and_eq_true, beq_iff_eq] at h
                exact ⟨t, rfl, h.1.1, h.2⟩
    | err c t => intro h; cases h
  · simp only [OffStackRange, CfDisj]
    decide +kernel

/-- Control: the same handler, preceded by a write of one byte of the config's lamports. -/
def cfSetWalletCfgWrite (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  storeU8 a0 72 0x77
  handleSetWallet a0 n progId ixPtr ixLen

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cf_control_new_eval :
    okChangedAt cfnState (swA0 + 72) (cfSetWalletCfgWrite swA0 5 swProg swIx 41 cfnState) = true := by
  decide +kernel

/-- **Negative control**: for the variant, the frame part of `cf_setWallet_new_ok_frame` is
FALSE (a byte outside the payer's lamports and the new entry changes). -/
theorem cf_control_newWrite_breaks :
    ¬ ∀ s t, cfSetWalletCfgWrite swA0 5 swProg swIx 41 s = .ok () t →
      ∀ x : UInt64, OffStack x →
        (x.toNat < (cfSwPayer s swA0).toNat + 72 ∨ (cfSwPayer s swA0).toNat + 80 ≤ x.toNat) →
        (x.toNat < (nxt s swA0).toNat + 40 ∨ (nxt s swA0).toNat + 176 ≤ x.toNat) →
        t.mem x = s.mem x := by
  intro H
  have h := cf_control_new_eval
  revert h
  cases e : cfSetWalletCfgWrite swA0 5 swProg swIx 41 cfnState with
  | err c t => intro h; cases h
  | ok u t =>
    intro h
    have := H _ t e (swA0 + 72) (by unfold OffStack; decide +kernel) (by decide +kernel)
      (by decide +kernel)
    simp [okChangedAt, this] at h

end HookVerif
