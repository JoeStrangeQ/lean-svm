/-
  HookVerif.WitnessSetConfigFrame
  Witness and negative control for `setConfig_ok_frame`.
-/
import HookVerif.SetConfigFrame
import HookVerif.WitnessChecks

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- **Witness**: the signed SetConfig request succeeds and the layout hypotheses hold. -/
theorem setConfig_frame_witness :
    (∃ t, handleSetConfig cA0 2 cProg cIx 60 (cState true) = .ok () t) ∧
    (cA0 + 88).toNat + 96 ≤ 2 ^ 64 ∧ cIx.toNat + 60 ≤ 2 ^ 64 ∧
    (cIx.toNat + 60 ≤ (cA0 + 88).toNat ∨ (cA0 + 88).toNat + 96 ≤ cIx.toNat) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h := setConfig_witness_ok
  revert h
  cases handleSetConfig cA0 2 cProg cIx 60 (cState true) with
  | ok u t => intro _; exact ⟨t, rfl⟩
  | err c t => intro h; cases h

/-- Control: SetConfig preceded by a write of one byte of the config's lamports. -/
def setConfigLamportsWrite (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  storeU8 a0 72 0x77
  handleSetConfig a0 n progId ixPtr ixLen

def okChangedAt (s : SvmState) (a : UInt64) (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ t => t.mem a != s.mem a
  | .err _ _ => false

set_option maxRecDepth 100000 in
theorem control_setConfigWrite_eval :
    okChangedAt (cState true) (cA0 + 72)
      (setConfigLamportsWrite cA0 2 cProg cIx 60 (cState true)) = true := by
  decide +kernel

/-- **Negative control**: for the variant, the frame part of `setConfig_ok_frame` is FALSE. -/
theorem control_setConfigWrite_breaks :
    ¬ ∀ s t, setConfigLamportsWrite cA0 2 cProg cIx 60 s = .ok () t →
      ∀ x : UInt64, x.toNat < (cA0 + 88).toNat → t.mem x = s.mem x := by
  intro H
  have h := control_setConfigWrite_eval
  revert h
  cases e : setConfigLamportsWrite cA0 2 cProg cIx 60 (cState true) with
  | err c t => intro h; cases h
  | ok u t =>
    intro h
    have := H _ t e (cA0 + 72) (by decide)
    simp [okChangedAt, this] at h

end HookVerif
