/-
  HookVerif.CfWitnessSetWalletOwned
  Witness and negative control for `cf_setWallet_owned_ok_frame`.
-/
import HookVerif.CfSetWalletOwned
import HookVerif.WitnessInit
import HookVerif.WitnessSetConfigFrame

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- An 88-byte entry for (`wMint`, `swWallet`), flags 0. -/
def cfEntryData : List UInt8 :=
  [0x54, 0x48, 0x57, 0x45, 255, 0, 0, 0] ++ wMint ++ swWallet ++ u64b 0 ++ u64b 0

def cfo1 : Nat := j0 + recLen 96
def cfo2 : Nat := cfo1 + recLen 88
def cfo3 : Nat := cfo2 + recLen 0
def cfo4 : Nat := cfo3 + recLen 0
def cfo5 : Nat := cfo4 + recLen 0

def cfoSegs : List (Nat × List UInt8) :=
  [(WBASE, u64b 5),
   (WBASE + j0, wRec false false wCfgKey wProg 1559040 (wCfgData 0)),
   (WBASE + cfo1, wRec false true swEntryKey wProg 1503360 cfEntryData),
   (WBASE + cfo2, wRec true false wAuth zeros32 1000000000 []),
   (WBASE + cfo3, wRec false false zeros32 zeros32 1 []),
   (WBASE + cfo4, wRec true true (wkey 30) zeros32 1000000000 []),
   (WBASE + cfo5, u64b 41 ++ u64b 0xc6d5debe540a487f ++ swWallet ++ [1] ++ wProg)]

/-- The CPI callee is lean-svm's built-in one (no CPI runs on this path). -/
def cfoState : SvmState := { mem := segMem cfoSegs }
def cfoIx : UInt64 := UInt64.ofNat (WBASE + cfo5 + 8)
def cfoProg : UInt64 := cfoIx + 41

def cfFlagChanged (s : SvmState) (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ t => t.mem (nxt s swA0 + (88 + 5)) != s.mem (nxt s swA0 + (88 + 5))
  | .err _ _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cfo_eval : cfFlagChanged cfoState (handleSetWallet swA0 5 cfoProg cfoIx 41 cfoState) = true := by
  decide +kernel

/-- **Witness**: the real handler succeeds on a hook-owned entry, every hypothesis holds, and the
flag byte really changes (0 → 1). -/
theorem cf_setWallet_owned_witness :
    (∃ t, handleSetWallet swA0 5 cfoProg cfoIx 41 cfoState = .ok () t ∧
      t.mem (nxt cfoState swA0 + (88 + 5)) ≠ cfoState.mem (nxt cfoState swA0 + (88 + 5))) ∧
    cfoState.stackSp = 0x200001000 ∧ keyEq cfoState (nxt cfoState swA0 + 40) cfoProg = true := by
  refine ⟨?_, rfl, by decide +kernel⟩
  have h := cfo_eval
  revert h
  cases handleSetWallet swA0 5 cfoProg cfoIx 41 cfoState with
  | ok u t => intro h; exact ⟨t, rfl, by simpa [cfFlagChanged] using h⟩
  | err c t => intro h; cases h

/-- Control: the same handler, preceded by a write of one byte of the entry's lamports. -/
def cfSetWalletLamportsWrite (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  storeU8 (nxt cfoState a0) 72 0x77
  handleSetWallet a0 n progId ixPtr ixLen

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cf_control_owned_eval :
    okChangedAt cfoState (nxt cfoState swA0 + 72)
      (cfSetWalletLamportsWrite swA0 5 cfoProg cfoIx 41 cfoState) = true := by
  decide +kernel

/-- **Negative control**: for the variant, the frame part of `cf_setWallet_owned_ok_frame` is
FALSE (the entry's lamports byte changes). -/
theorem cf_control_ownedWrite_breaks :
    ¬ ∀ s t, cfSetWalletLamportsWrite swA0 5 cfoProg cfoIx 41 s = .ok () t →
      ∀ x : UInt64, OffStack x → x ≠ nxt s swA0 + (88 + 5) → t.mem x = s.mem x := by
  intro H
  have h := cf_control_owned_eval
  revert h
  cases e : cfSetWalletLamportsWrite swA0 5 cfoProg cfoIx 41 cfoState with
  | err c t => intro h; cases h
  | ok u t =>
    intro h
    have := H _ t e (nxt cfoState swA0 + 72) (by unfold OffStack; decide +kernel)
      (by decide +kernel)
    simp [okChangedAt, this] at h

end HookVerif
