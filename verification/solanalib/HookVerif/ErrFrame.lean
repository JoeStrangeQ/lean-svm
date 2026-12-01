/-
  HookVerif.ErrFrame
  "Failure writes nothing", at the memory level, for the instructions where every failure point
  comes before the first write: `SetConfig` fails only with the ENTRY state, unchanged.
  (`Execute`, `Initialize`, `SetWallet`, `UpdateExtraAccountMetaList` either write the stack
  before failing, or can fail in a CPI after an earlier write; for those, the transaction-level
  fact `HookVerif.procTx_frame` applies: Agave commits none of a failed instruction's writes.)
-/
import HookVerif.Checks

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- On failure the state is exactly the entry state. -/
structure ErrKeeps {α : Type} (m : SolanaM α) : Prop where
  prop : ∀ s c t, m s = .err c t → t = s

/-- Never fails. -/
structure NoFail {α : Type} (m : SolanaM α) : Prop where
  prop : ∀ s, ∃ a t, m s = .ok a t

theorem ErrKeeps.of_noFail {α : Type} {m : SolanaM α} (h : NoFail m) : ErrKeeps m :=
  ⟨fun s c t e => by obtain ⟨a, t', h'⟩ := h.prop s; rw [h'] at e; cases e⟩

theorem ErrKeeps.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : NoWrite m)
    (hf : ∀ a, ErrKeeps (f a)) : ErrKeeps (m >>= f) := by
  constructor
  intro s c t h
  rcases hm.prop s with ⟨a, ha⟩ | ⟨c', hc⟩
  · rw [bind_eq_of_ok ha] at h; exact (hf a).prop s c t h
  · rw [bind_eq_of_err hc] at h; cases h; rfl

theorem NoFail.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : NoFail m)
    (hf : ∀ a, NoFail (f a)) : NoFail (m >>= f) := by
  constructor
  intro s
  obtain ⟨a, s1, h1⟩ := hm.prop s
  rw [bind_eq_of_ok h1]; exact (hf a).prop s1

theorem NoFail.pure {α : Type} (a : α) : NoFail (Pure.pure a : SolanaM α) := ⟨fun s => ⟨a, s, rfl⟩⟩
theorem NoFail.rawLoadU64 (p : Ptr) : NoFail (rawLoadU64 p) := ⟨fun s => ⟨_, s, rfl⟩⟩
theorem NoFail.rawStoreU8 (p : Ptr) (v : UInt8) : NoFail (rawStoreU8 p v) := ⟨fun _ => ⟨(), _, rfl⟩⟩
theorem NoFail.rawStoreU64 (p : Ptr) (v : UInt64) : NoFail (rawStoreU64 p v) :=
  ⟨fun _ => ⟨(), _, rfl⟩⟩
theorem NoFail.storeU8 (p o : Ptr) (v : UInt8) : NoFail (storeU8 p o v) := ⟨fun _ => ⟨(), _, rfl⟩⟩
theorem NoFail.storeU64 (p o : Ptr) (v : UInt64) : NoFail (storeU64 p o v) :=
  ⟨fun _ => ⟨(), _, rfl⟩⟩
theorem NoFail.loadU64 (p o : Ptr) : NoFail (loadU64 p o) := ⟨fun s => ⟨_, s, rfl⟩⟩
theorem NoFail.pubkeyCopy (d q : Ptr) : NoFail (pubkeyCopy d q) := by
  unfold LeanSVM.pubkeyCopy
  repeat' (first | intro _ | apply NoFail.bind | apply NoFail.rawLoadU64 | apply NoFail.rawStoreU64)

/-- Prove `NoFail` of a block of loads and stores. -/
macro "nofail" : tactic =>
  `(tactic| repeat' (first
    | intro _
    | with_reducible apply NoFail.bind
    | with_reducible apply NoFail.pure
    | with_reducible apply NoFail.storeU8
    | with_reducible apply NoFail.storeU64
    | with_reducible apply NoFail.loadU64
    | apply NoFail.pubkeyCopy))

/-- **SetConfig fails only without writing anything**: on every error the state is the entry
state (all checks come before the first store; the stores cannot fail). -/
theorem setConfig_err_keeps (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    ErrKeeps (handleSetConfig a0 n progId ixPtr ixLen) := by
  unfold handleSetConfig
  repeat' (first
    | intro _
    | (with_reducible apply ErrKeeps.of_noFail; nofail; done)
    | (apply ErrKeeps.bind (nw_checkConfigAuthority _ _ _))
    | (apply ErrKeeps.bind (nw_nextCursor _))
    | (apply ErrKeeps.bind (nw_requireNonDup _ _))
    | (apply ErrKeeps.bind; nowrite))

/-- Witness of non-vacuity for the error case: an input on which `SetConfig` fails. -/
theorem setConfig_err_exists :
    handleSetConfig 0 1 0 0 0 SvmState.empty = .err Err.notEnoughAccountKeys SvmState.empty := by
  simp [handleSetConfig, SolanaM.require, SolanaM.fail, Bind.bind, SolanaM.bind]

/-- Control: a variant that writes one config byte BEFORE the checks. -/
def setConfigEarlyWrite (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  storeU8 (AccountView.dataPtr a0) 5 1
  handleSetConfig a0 n progId ixPtr ixLen

/-- **Negative control**: for that variant the frame statement is FALSE (it fails on too few
accounts after having written the byte). So `setConfig_err_keeps` depends on the order of the
real handler. -/
theorem control_earlyWrite_breaks :
    ¬ ErrKeeps (setConfigEarlyWrite 0x400000000 1 0 0 0) := by
  intro h
  have e := h.prop SvmState.empty Err.notEnoughAccountKeys
    (SvmState.empty.writeU8 (0x400000000 + 88 + 5) 1) (by
      simp [setConfigEarlyWrite, handleSetConfig, storeU8, rawStoreU8, SolanaM.require,
        SolanaM.fail, Bind.bind, SolanaM.bind, AccountView.dataPtr, ABI.accDataOffset])
  have := congrArg (fun t : SvmState => t.mem (0x400000000 + 88 + 5)) e
  simp [SvmState.writeU8, SvmState.empty] at this

end HookVerif
