/-
  HookVerif.InvariantLink
  The hook-side assumption of the reachable-state invariant, split in two named parts.

  * `RunLink W P` (assumed, cannot be proven here): every successful Solanalib run of program
    `P` is a lean-svm run of `entrypoint` on Solanalib's input bytes, with lean-svm's built-in
    CPI callee (`defaultCpiHandler`, whose System program does Transfer / Allocate / Assign), and
    the accounts after the run are read back from the input region (`ReadBack`). It is the
    output-direction twin of `Loaded`. Solanalib has no correspondence between its `Run` traces
    and lean-svm executions, so this is a hypothesis.
  * `EntryEffect C P` (NOT proven): every such lean-svm run, read back, changes accounts only by
    `HookAcctStep`s. This is the per-handler write footprint at account level. The memory-level
    footprints proven so far are `setConfig_ok_frame` and `execute_ok_frame`; the account-level
    read-back of those two and the footprints of `Initialize`, `SetWallet` and
    `UpdateExtraAccountMetaList` are not done.

  `hookRunsPreserve_of_link` derives `HookRunsPreserve` from the two; `reachable_inv_linked`
  restates the headline with them.
-/
import HookVerif.InvariantMain
import HookVerif.InvariantWitness
import HookVerif.BridgeExec
import HookVerif.ReadBack

namespace HookVerif
open Solanalib.Runtime
open LeanSVM (SvmState defaultCpiHandler)
open Examples.TransferHook (entrypoint)

/-- The accounts after a run, read back from the input region of the final lean-svm state
`s'`: same keys; accounts the instruction does not name are unchanged; for each non-duplicate
record `j`, owner = the 32 bytes at record + 40, lamports = the u64 at record + 72, data = the
bytes at record + 88 for the length stored at record + 80 (Agave's ABI v1 layout). -/
structure ReadBack (p : Profile) (ts : TxState) (f : Frame) (s' : SvmState) (ts' : TxState) :
    Prop where
  keys : ts'.keys = ts.keys
  untouched : ∀ i, (∀ ia ∈ f.accounts, ia.txIdx ≠ i) → ts'.acct i = ts.acct i
  record : ∀ j (hj : j < f.accounts.length), slotOf f j f.accounts[j] = .acct f.accounts[j] →
    (ts'.acct f.accounts[j].txIdx).owner.bytes =
        s'.readBytes (inAt (recordOffset .v1 p ts f j) + 40) 32 ∧
      (ts'.acct f.accounts[j].txIdx).lamports =
        (s'.readU64 (inAt (recordOffset .v1 p ts f j) + 72)).toNat ∧
      (ts'.acct f.accounts[j].txIdx).data =
        s'.readBytes (inAt (recordOffset .v1 p ts f j) + 88)
          (s'.readU64 (inAt (recordOffset .v1 p ts f j) + 80)).toNat

/-- A lean-svm run of the hook's `entrypoint` on Solanalib's input for `(ts, f)`, with the stack
pointer at the top of the frame, at most 255 accounts, lean-svm's built-in CPI callee, ending
in `ok` with the accounts read back as `ts'`. -/
def EntryRun (p : Profile) (ts : TxState) (f : Frame) (ts' : TxState) : Prop :=
  ∃ s s', Loaded s (serialize .v1 p ts f) ∧ s.stackSp.toNat = STACK_HI ∧
    f.accounts.length ≤ 255 ∧ s.cpiHandler = defaultCpiHandler ∧
    entrypoint (inAt 0) s = .ok () s' ∧ ReadBack p ts f s' ts'

/-- **The lean-svm ↔ Solanalib run link (assumed).** Every successful Solanalib run of `P` is an
`EntryRun`. -/
def RunLink (W : World) (P : Pubkey) : Prop :=
  ∀ ts f ts', ts.key f.programIdx = P → Exec W (.runProgram ts f (.ok ts')) →
    EntryRun W.prof ts f ts'

/-- **The account-level write footprint of the five handlers (open obligation).** -/
def EntryEffect (C : CryptoPrimitives) (P : Pubkey) : Prop :=
  ∀ (p : Profile) ts f ts', ts.key f.programIdx = P → EntryRun p ts f ts' → HookEffect C P ts ts'

/-- `RunLink` and `EntryEffect` give `HookRunsPreserve`. -/
theorem hookRunsPreserve_of_link {W : World} {C : CryptoPrimitives} {P : Pubkey}
    (hl : RunLink W P) (he : EntryEffect C P) : HookRunsPreserve W C P :=
  hookRunsPreserve_of_effect fun ts f ts' hk hx => he W.prof ts f ts' hk (hl ts f ts' hk hx)

/-- **Headline, with the hook-side assumption split**: the invariant holds in every reachable
state, given the run link in every transaction's world and the handlers' footprint. -/
theorem reachable_inv_linked {B : Solanalib.Runtime.BankEnv} {C : CryptoPrimitives} {P : Pubkey}
    {init accts : Solanalib.Runtime.Accounts}
    (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (hl : ∀ tx, RunLink (B.world tx) P) (he : EntryEffect C P) (h0 : Inv C P init)
    (hr : Reachable B init accts) : Inv C P accts :=
  reachable_inv hP hP2 (fun tx => hookRunsPreserve_of_link (hl tx) he) h0 hr

/-- **Headline (3), same assumptions**: one accepted entry per (mint, wallet). -/
theorem reachable_entry_unique_linked {B : Solanalib.Runtime.BankEnv} {C : CryptoPrimitives}
    {P : Pubkey} {init accts : Solanalib.Runtime.Accounts}
    (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (hl : ∀ tx, RunLink (B.world tx) P) (he : EntryEffect C P) (h0 : Inv C P init)
    (hr : Reachable B init accts) {k k' : Pubkey} {a a' : Account} {m w : Bytes}
    (ha : accts k = some a) (ho : a.owner = P) (hen : IsEntry a.data) (hm : entMint a.data = m)
    (hw : entWallet a.data = w)
    (ha' : accts k' = some a') (ho' : a'.owner = P) (he' : IsEntry a'.data)
    (hm' : entMint a'.data = m) (hw' : entWallet a'.data = w) : k = k' :=
  entry_unique (reachable_inv_linked hP hP2 hl he h0 hr) ha ho hen hm hw ha' ho' he' hm' hw'

/-! ### Witness and control -/

theorem dispatch_unsupported {W : World} {ts : TxState} {f : Frame}
    (hb : W.builtins (ts.key f.programIdx) = none)
    (hp : W.programs (ts.key f.programIdx) = .notDeployed) : dispatch W ts f = .unsupported := by
  unfold dispatch
  simp only [hb, hp]
  repeat' split
  all_goals first | rfl | contradiction | skip
  all_goals simp_all

/-- **Witness (vacuous)**: `RunLink` holds in every world where `P` is neither a builtin nor a
deployed program, because then `P` has no successful run. It shows the hypothesis is
consistent, not that it holds for the deployed hook. -/
theorem runLink_undeployed {W : World} {P : Pubkey} (hb : W.builtins P = none)
    (hp : W.programs P = .notDeployed) : RunLink W P := by
  intro ts f ts' hk hx
  have hd : dispatch W ts f = .unsupported := dispatch_unsupported (hk ▸ hb) (hk ▸ hp)
  cases hx with
  | system h _ => rw [hd] at h; cases h
  | systemNonce h _ _ => rw [hd] at h; cases h
  | computeBudget h => rw [hd] at h; cases h
  | unmodelled h _ _ => rw [hd] at h; cases h
  | loaderV3 h _ _ _ => rw [hd] at h; cases h
  | sbf h _ _ _ => rw [hd] at h; cases h

/-- A 96-byte config: tag, then zeros. -/
def wCfgBytes : Bytes := cfgTag ++ List.replicate 92 0
/-- An account the hook does not own (owner `wK`). -/
def wPlain : Account := ⟨1, [], wK, false, 0⟩
/-- The same account made a hook-owned config. -/
def wCfgAcct : Account := ⟨1, wCfgBytes, wP, false, 0⟩

/-- **Negative control for `EntryEffect`**: turning an account the hook does not own into a
hook-owned config at an address that is not derived from its mint (no address is derivable
with `wCurve`) is not a `HookAcctStep`, and it breaks the invariant of that account. So the
footprint obligation has content: a handler that wrote such a config would falsify it. -/
theorem control_configAnywhere_not_step :
    OwnedOk wCurve wP wK wPlain ∧ ¬ OwnedOk wCurve wP wK wCfgAcct ∧
      ¬ HookAcctStep wCurve wP wK wPlain wCfgAcct := by
  let b := wCfgAcct
  have hc : IsConfig b.data := ⟨by decide, by decide⟩
  have hbad : ¬ OwnedOk wCurve wP wK b := fun h => by
    obtain ⟨bn, hf⟩ := (h rfl).1 hc
    rw [wCurve_none] at hf; cases hf
  have hne : wK ≠ wP := by decide
  refine ⟨ownedOk_of_owner_ne hne, hbad, fun hs => hbad (hookAcctStep_ownedOk hs
    (ownedOk_of_owner_ne hne))⟩

end HookVerif
