/-
  HookVerif.ExecFrame
  Memory-level frame of `Execute`, failure side: every error of `handleExecute` leaves every byte
  outside the stack window `[0x200000000, 0x200001000)` as at entry. `Execute` makes no CPI;
  before its only off-stack write (the sender's running total, after the policy check) it writes
  only stack buffers.
-/
import HookVerif.StackFrame
import HookVerif.BridgeExec

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-! ### Step lemmas, both outcomes -/

theorem so_pdaMatches3 (e lit len key bump prog : Ptr) :
    StackOnly 136 (pdaMatches3 e lit len key bump prog) := by
  unfold pdaMatches3
  refine StackOnly.alloc (k := 0) 136 136 (by decide) (fun p h1 h2 => ?_)
  stackonly <;> addr_bounds

theorem so_isCanonicalPda (e arr n prog : Ptr) : StackOnly 40 (isCanonicalPda e arr n prog) := by
  unfold isCanonicalPda
  refine StackOnly.alloc (k := 0) 40 40 (by decide) (fun p h1 h2 => ?_)
  apply StackOnly.bind0
  · unfold LeanSVM.PdaCPI.findPda
    stackonly <;> addr_bounds
  · intro _; exact StackOnly.of_noWrite (nw_pubkeyEq _ _)

theorem so_walletSeeds (arr lit mintKey walletKey bumpPtr : Ptr)
    (h : STACK_LO ≤ arr.toNat ∧ arr.toNat + 80 ≤ STACK_HI) (hl : lit = arr + 64) :
    StackOnly 0 (walletSeeds arr lit mintKey walletKey bumpPtr) := by
  subst hl
  unfold walletSeeds seedDesc
  stackonly <;> addr_bounds

theorem so_readEntry (entry mintKey walletKey progId : Ptr) (np : Bool) :
    StackOnly 120 (readEntry entry mintKey walletKey progId np) := by
  unfold readEntry
  apply StackOnly.bind0 (StackOnly.of_noWrite (nw_pubkeyEq _ _))
  intro b
  split
  · exact StackOnly.of_noWrite (by nowrite)
  · dsimp only
    split
    · refine StackOnly.alloc (k := 40) 80 80 (by decide) (fun p h1 h2 => ?_)
      refine StackOnly.bind0 (so_walletSeeds _ _ _ _ _ ⟨by omega, by omega⟩ rfl) (fun _ => ?_)
      exact StackOnly.bindK (k2 := 0) (so_isCanonicalPda _ _ _ _)
        (fun _ => StackOnly.bind0 (StackOnly.of_noWrite (NoWrite.require _ _))
          (fun _ => StackOnly.of_noWrite (NoWrite.pure _))) (by omega)
    · exact StackOnly.of_noWrite (NoWrite.pure _)

theorem so_writeValidationSeed (p : Ptr) (h : STACK_LO ≤ p.toNat ∧ p.toNat + 24 ≤ STACK_HI) :
    StackOnly 0 (writeValidationSeed p) := by
  unfold writeValidationSeed
  stackonly <;> addr_bounds

theorem es_applyPolicy (cfg : PolicyConfig) (t : Transfer) (e : AccountView) (k : Nat) :
    ErrStack k (applyPolicy cfg t e) := by
  unfold applyPolicy
  refine ErrStack.bindNW (NoWrite.require _ _) (fun _ => .of_errKeeps (.of_noFail ?_))
  split
  · exact NoFail.rawStoreU64 _ _
  · exact NoFail.pure _

theorem nw_loadPolicyConfig (c : AccountView) : NoWrite (loadPolicyConfig c) := by
  unfold loadPolicyConfig; nowrite

theorem nw_loadKey (p : Ptr) : NoWrite (loadKey p) := by
  unfold loadKey; nowrite

theorem nw_srcSent (b : Bool) (st : UInt64) (e : AccountView) (o : UInt64) :
    NoWrite (if b = true then do
        SolanaM.require (st != 0) errTransferDenied
        SolanaM.require (← AccountView.isWritable e) HookErr.incorrectAccount
        AccountView.readDataU64 e o
      else (pure 0 : SolanaM UInt64)) := by
  nowrite

theorem nw_isWritable (e : AccountView) : NoWrite (AccountView.isWritable e) := by
  unfold AccountView.isWritable; nowrite

theorem nw_readDataU64 (e : AccountView) (o : UInt64) : NoWrite (AccountView.readDataU64 e o) := by
  unfold AccountView.readDataU64; nowrite

/-- Close a `NoWrite` side goal of the `Execute` walk. -/
macro "nwstep" : tactic =>
  `(tactic| with_reducible first
    | exact nw_nextCursor _ | exact nw_requireNonDup _ _ | exact nw_resolveDup _ _ _ _
    | exact nw_requireTokenAccountOfMint _ _ | exact nw_requireTransferring _
    | exact nw_checkConfig _ _ | exact nw_checkMetaListCount _ _
    | exact nw_parseExecuteAmount _ | exact nw_pubkeyEq _ _
    | exact NoWrite.require _ _ | exact nw_loadPolicyConfig _ | exact nw_loadKey _
    | exact nw_srcSent _ _ _ _ | exact nw_isWritable _ | exact nw_readDataU64 _ _)

/-- Walk the read-only prefix of a block with `ErrStack.bindNW`. -/
macro "errwalk" : tactic =>
  `(tactic| repeat' (first
    | intro _
    | with_reducible apply ErrStack.ite
    | with_reducible refine ErrStack.bindNW (by nwstep) ?_
    | dsimp only))

/-! ### Headline: `Execute` fails only with the off-stack memory of entry -/

/-- **Every failure of `Execute` keeps all memory outside the stack window.** For any entry
state whose stack pointer is the top of the frame and any arguments: if `handleExecute`
returns an error, every byte outside `[0x200000000, 0x200001000)` (in particular every byte of
the input region: every account's lamports, data, owner and flags) is as at entry. No
hypothesis on where the accounts lie is needed. -/
theorem execute_err_keeps (a0 : AccountView) (n : UInt64) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) (s t : SvmState) (c : UInt64)
    (h : handleExecute a0 n progId ix s = .err c t) (hsp : s.stackSp.toNat = STACK_HI) :
    Agree s t := by
  have H : ErrStack 400 (handleExecute a0 n progId ix) := by
    unfold handleExecute
    errwalk
    refine ErrStack.alloc (k := 376) 24 24 (by decide) (by omega) (fun p h1 h2 => ?_)
    refine ErrStack.bindK (k2 := 376) (so_writeValidationSeed p ⟨by omega, by omega⟩)
      (fun _ => ?_) (by omega)
    refine ErrStack.bindK (k2 := 240) (so_pdaMatches3 _ _ _ _ _ _) (fun _ => ?_) (by omega)
    errwalk
    all_goals first
      | exact es_applyPolicy _ _ _ _
      | (refine ErrStack.bindK (k2 := 120) (so_readEntry _ _ _ _ _) (fun _ => ?_) (by omega)
         refine ErrStack.bindK (k2 := 0) (so_readEntry _ _ _ _ _) (fun _ => ?_) (by omega)
         errwalk
         all_goals exact es_applyPolicy _ _ _ _)
  exact H.err s c t ⟨by rw [hsp]; decide, by omega⟩ h

end HookVerif
