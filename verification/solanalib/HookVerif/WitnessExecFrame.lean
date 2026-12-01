/-
  HookVerif.WitnessExecFrame
  Witnesses and negative controls for the `Execute` memory frame (`execute_err_keeps`,
  `execute_ok_frame`).
-/
import HookVerif.ExecFrameSol
import HookVerif.Witness

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- An error whose state has a changed stack byte (the validation seed at `sp - 24`). -/
def errAfterStackWrite (s : SvmState) (r : SvmStep Unit) : Bool :=
  match r with
  | .err _ t => t.mem (0x200001000 - 24) != s.mem (0x200001000 - 24)
  | .ok _ _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem exec_err_witness_eval :
    errAfterStackWrite (wState 1) (handleExecute wA0 wN wProgPtr wIx (wState 1)) = true := by
  decide +kernel

/-- **Witness (failure side)**: the paused config makes `Execute` fail AFTER it wrote the
stack, with the entry stack pointer at the top. So `execute_err_keeps` is not vacuous, and the
plain "state unchanged" (`ErrKeeps`) is false for `Execute`: only off-stack memory is kept. -/
theorem exec_err_witness :
    (wState 1).stackSp.toNat = STACK_HI ∧
    ∃ c t, handleExecute wA0 wN wProgPtr wIx (wState 1) = .err c t ∧
      t.mem (0x200001000 - 24) ≠ (wState 1).mem (0x200001000 - 24) ∧ Agree (wState 1) t := by
  refine ⟨rfl, ?_⟩
  have h := exec_err_witness_eval
  revert h
  cases e : handleExecute wA0 wN wProgPtr wIx (wState 1) with
  | ok u t => intro h; cases h
  | err c t =>
    intro h
    refine ⟨c, t, rfl, by simpa [errAfterStackWrite] using h, ?_⟩
    exact execute_err_keeps _ _ _ _ _ _ _ e rfl

/-- The running total of the list-shape-1 witness: entry data bytes 72..80. -/
def okTotalChanged (s : SvmState) (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ t =>
    let E := (execAccts s wA0').srcEntry + (88 + 72)
    t.readU64 E != s.readU64 E && t.readU64 E == s.readU64 E + s.readU64 (wIx'.ptr + 8)
  | .err _ _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem exec_ok_witness_eval :
    okTotalChanged (wState1 500) (handleExecute wA0' 8 wProgPtr' wIx' (wState1 500)) = true := by
  decide +kernel

/-- **Witness (success side)**: every hypothesis of `execute_ok_frame` holds, the list has 3
metas and the limit is on, and the running total really changes (old 100 + amount). -/
theorem exec_ok_witness :
    (wState1 500).stackSp.toNat = STACK_HI ∧ ExecRegions (wState1 500) wA0' 8 wProgPtr' ∧
    ∃ t, handleExecute wA0' 8 wProgPtr' wIx' (wState1 500) = .ok () t ∧
      okTotalChanged (wState1 500) (.ok () t) = true := by
  refine ⟨rfl, witness1_regions, ?_⟩
  have h := exec_ok_witness_eval
  revert h
  cases handleExecute wA0' 8 wProgPtr' wIx' (wState1 500) with
  | ok u t => intro h; exact ⟨t, rfl, h⟩
  | err c t => intro h; cases h

/-! ### Negative controls: a variant that writes the source's lamports byte first -/

/-- `handleExecute` preceded by a write of one byte of the source account's lamports. -/
def executeEarlyWrite (a0 : AccountView) (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  storeU8 a0 72 0x77
  handleExecute a0 n progId ix

def earlyErrChanged (s : SvmState) (a : UInt64) (r : SvmStep Unit) : Bool :=
  match r with
  | .err _ t => t.mem a != s.mem a
  | .ok _ _ => false

def earlyOkChanged (s : SvmState) (a : UInt64) (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ t => t.mem a != s.mem a
  | .err _ _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem control_early_err_eval :
    earlyErrChanged (wState 1) (wA0 + 72) (executeEarlyWrite wA0 wN wProgPtr wIx (wState 1)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem control_early_ok_eval :
    earlyOkChanged (wState1 500) (wA0' + 72)
      (executeEarlyWrite wA0' 8 wProgPtr' wIx' (wState1 500)) = true := by
  decide +kernel

/-- **Negative control (failure side)**: for the early-write variant the statement of
`execute_err_keeps` is FALSE. -/
theorem control_execEarlyWrite_err_breaks :
    ¬ ∀ s c t, executeEarlyWrite wA0 wN wProgPtr wIx s = .err c t →
      s.stackSp.toNat = STACK_HI → Agree s t := by
  intro H
  have h := control_early_err_eval
  revert h
  cases e : executeEarlyWrite wA0 wN wProgPtr wIx (wState 1) with
  | ok u t => intro h; cases h
  | err c t =>
    intro h
    have := H _ c t e rfl (wA0 + 72) (Or.inr (by decide))
    simp [earlyErrChanged, this] at h

/-- **Negative control (success side)**: for the early-write variant the first part of
`execute_ok_frame` is FALSE (a byte outside the running total changed). -/
theorem control_execEarlyWrite_ok_breaks :
    ¬ ∀ s t, executeEarlyWrite wA0' 8 wProgPtr' wIx' s = .ok () t →
      s.stackSp.toNat = STACK_HI → ExecRegions s wA0' 8 wProgPtr' →
      ∀ x, OffStack x →
        (x.toNat < ((execAccts s wA0').srcEntry + (88 + 72)).toNat ∨
          ((execAccts s wA0').srcEntry + (88 + 72)).toNat + 8 ≤ x.toNat) →
        t.mem x = s.mem x := by
  intro H
  have h := control_early_ok_eval
  revert h
  cases e : executeEarlyWrite wA0' 8 wProgPtr' wIx' (wState1 500) with
  | err c t => intro h; cases h
  | ok u t =>
    intro h
    have := H _ t e rfl witness1_regions (wA0' + 72) (Or.inr (by decide))
      (Or.inl (by decide +kernel))
    simp [earlyOkChanged, this] at h

end HookVerif
