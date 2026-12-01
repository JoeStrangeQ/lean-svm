/-
  HookVerif.SysModelHook
  The hook's account creation (`createPdaAccount`: optional top-up `Transfer` to the PDA,
  then `Allocate`, then `Assign`), in Solanalib terms: each step keeps the next step's
  simulation precondition for the PDA.
-/
import HookVerif.SysModelWitness

namespace HookVerif.SysModel
open Solanalib.Runtime

/-- The top-up `Transfer` into the PDA (callee account 1) changes only its lamports: the
PDA's owner and data, which `AllocatePre` / `AssignPre` read, are kept. -/
theorem topup_keeps_pda (ts ts' : TxState) (k : Nat) (a0 a1 : InstrAcct) (d : Bytes)
    (rel : Release) (n : Nat) (hne : a0.txIdx ≠ a1.txIdx)
    (h : sysTransfer (sctx ts k [a0, a1] d rel) ts 0 1 n = .ok ts') :
    (ts'.acct a1.txIdx).owner = (ts.acct a1.txIdx).owner ∧
    (ts'.acct a1.txIdx).data = (ts.acct a1.txIdx).data := by
  obtain ⟨_, e1, _⟩ := sol_transfer_effect ts ts' k a0 a1 d rel n hne h
  rw [e1]; exact ⟨rfl, rfl⟩

/-- After a successful `Allocate` of a System-owned PDA, `Assign` of it to any owner other
than the System program meets `AssignPre` (signer, System owner, zeroed data). So inside
`createPdaAccount` the `Assign` step needs nothing beyond what `Allocate` needed. -/
theorem allocate_gives_assignPre (ts ts' : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes)
    (rel : Release) (s : Nat) (w : Pubkey) (hk : ts.key k = Ids.systemProgram)
    (hi : a0.txIdx < ts.accts.length) (hw : w ≠ Ids.systemProgram)
    (h : sysAllocate (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none) s = .ok ts') :
    AssignPre ts' a0 w := by
  obtain ⟨s0, _, o0, _, _, _⟩ := (sol_allocate_ok_iff ts k a0 d rel s hk hi).mp ⟨ts', h⟩
  obtain ⟨e0, _⟩ := sol_allocate_effect ts ts' k a0 d rel s hk hi h
  refine ⟨s0, by rw [e0]; exact o0, ?_, hw⟩
  rw [e0]
  show isZeroed (List.replicate s 0) = true
  unfold isZeroed
  induction s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ]

/-- Negative control: without the `Allocate` (data never zeroed), `AssignPre` can fail for an
account that is otherwise System-owned and signed. -/
theorem control_assignPre_needs_zero :
    ¬ AssignPre (mkTs (acct 100 [1] Ids.systemProgram) (acct 0 [] Ids.systemProgram)) ia0 kO := by
  intro ⟨_, _, z, _⟩
  exact absurd z (by decide)

end HookVerif.SysModel
