/-
  HookVerif.InvariantClosed
  The reachable-state invariant with the handler footprint proven. The only hook-side
  assumption left is `RunLinkC`.

  * `RunLinkC W C P` (assumed, defined in `FxiwChain`): every successful Solanalib run of `P` in world `W` is a
    lean-svm run of `entrypoint` (as in `RunLink`) whose crypto primitives (`primsOf s`: SHA-256
    and the curve check) are the bank's `C`. `RunLink` never tied the two; without it the
    creating paths of `Initialize` and `SetWallet` have no account-level footprint
    (`fxiw_control_unlinked`, `fxiw_init_control_unlinked`).
  * `entryEffectC_holds`: proven from the five per-instruction parts, no open hypothesis.
  * `reachable_inv_closed`, `reachable_entry_unique_closed`: the headlines under `RunLinkC`.
-/
import HookVerif.FxulEffect
import HookVerif.FxiwWitnessInit
import HookVerif.FxiwWitnessSetWallet
import HookVerif.FxiwChain
import HookVerif.FxiwOrigFalse

namespace HookVerif
open Solanalib.Runtime
open LeanSVM (SvmState)

/-- **The footprint, proven**: every successful run of the hook whose crypto is `C`, read
back, changes accounts only by `HookAcctStep`s. From `executeEffect_holds`,
`setConfigEffect_holds`, `updateListEffect_holds`, `fxiw_initializeEffect`,
`fxiw_setWalletEffect`. -/
theorem entryEffectC_holds (C : CryptoPrimitives) (P : Pubkey) : EntryEffectC C P :=
  entryEffectC_of_updateList (fxiw_partEffectC_of (updateListEffect_holds C P))

/-- `RunLinkC` gives `HookRunsPreserve`. -/
theorem hookRunsPreserve_closed {W : World} {C : CryptoPrimitives} {P : Pubkey}
    (hl : RunLinkC W C P) : HookRunsPreserve W C P :=
  hookRunsPreserve_of_effect fun ts f ts' hk hx =>
    entryEffectC_holds C P W.prof ts f ts' hk (hl ts f ts' hk hx)

/-- **Headline (closed)**: the invariant holds in every reachable state. Hook-side assumption:
`RunLinkC` only. -/
theorem reachable_inv_closed {B : Solanalib.Runtime.BankEnv} {C : CryptoPrimitives} {P : Pubkey}
    {init accts : Solanalib.Runtime.Accounts}
    (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (hl : ∀ tx, RunLinkC (B.world tx) C P) (h0 : Inv C P init)
    (hr : Reachable B init accts) : Inv C P accts :=
  reachable_inv hP hP2 (fun tx => hookRunsPreserve_closed (hl tx)) h0 hr

/-- **Headline (3), closed**: one accepted entry per (mint, wallet). -/
theorem reachable_entry_unique_closed {B : Solanalib.Runtime.BankEnv} {C : CryptoPrimitives}
    {P : Pubkey} {init accts : Solanalib.Runtime.Accounts}
    (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (hl : ∀ tx, RunLinkC (B.world tx) C P) (h0 : Inv C P init)
    (hr : Reachable B init accts) {k k' : Pubkey} {a a' : Account} {m w : Bytes}
    (ha : accts k = some a) (ho : a.owner = P) (hen : IsEntry a.data) (hm : entMint a.data = m)
    (hw : entWallet a.data = w)
    (ha' : accts k' = some a') (ho' : a'.owner = P) (he' : IsEntry a'.data)
    (hm' : entMint a'.data = m) (hw' : entWallet a'.data = w) : k = k' :=
  entry_unique (reachable_inv_closed hP hP2 hl h0 hr) ha ho hen hm hw ha' ho' he' hm' hw'

/-! ### Witness and control -/

/-- **Witness (vacuous)**: `RunLinkC` holds where `P` is neither a builtin nor deployed, since
then `P` has no successful run. It shows the hypothesis is consistent, not that it holds for
the deployed hook. -/
theorem runLinkC_undeployed {W : World} {C : CryptoPrimitives} {P : Pubkey}
    (hb : W.builtins P = none) (hp : W.programs P = .notDeployed) : RunLinkC W C P := by
  intro ts f ts' hk hx
  have hd : dispatch W ts f = .unsupported := dispatch_unsupported (hk ▸ hb) (hk ▸ hp)
  cases hx with
  | system h _ => rw [hd] at h; cases h
  | systemNonce h _ _ => rw [hd] at h; cases h
  | computeBudget h => rw [hd] at h; cases h
  | unmodelled h _ _ => rw [hd] at h; cases h
  | loaderV3 h _ _ _ => rw [hd] at h; cases h
  | sbf h _ _ _ => rw [hd] at h; cases h

/-- **The crypto match excludes no lean-svm run**: each `EntryRun` is a `fxiw_EntryRunC` for
its own state's crypto. What `RunLinkC` adds is that this crypto is the bank's `C`. -/
theorem entryRunC_exists {p : Profile} {ts : TxState} {f : Frame} {ts' : TxState}
    (h : EntryRun p ts f ts') : ∃ C, fxiw_EntryRunC C p ts f ts' :=
  fxiw_entryRunC_of_run h

/-- **Control**: the crypto match carries weight. Under crypto whose curve check accepts every
point, the entry and config that `SetWallet` / `Initialize` create are no `HookAcctStep`, so
a footprint over runs whose crypto differs from the bank's would be false. -/
theorem control_closed_needs_crypto :
    ¬ HookAcctStep fxiwCurveAll wP wK wPlain (rbAcct rbEnt) ∧
      ¬ HookAcctStep fxiwCurveAll wP wK wPlain (rbAcct rbCfg) :=
  ⟨fxiw_control_unlinked, fxiw_init_control_unlinked⟩

end HookVerif
