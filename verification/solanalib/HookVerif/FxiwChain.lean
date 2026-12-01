/-
  HookVerif.FxiwChain
  The invariant chain with the crypto link. `RunLinkC W C P`: every successful run of `P` is a
  lean-svm entrypoint run whose crypto (`primsOf s`: lean-svm's SHA-256 and the state's curve
  oracle) is the bank's `C`. Under it, `EntryEffectC` follows from the five parts (SetConfig,
  Execute, SetWallet, Initialize proven; UpdateExtraAccountMetaList taken as
  `fxiw_PartEffectC C P UPDATE_EXTRA_METAS_DISC`, which `fxiw_partEffectC_of` gives from the
  original `UpdateListEffect C P`), and the headlines hold.
-/
import HookVerif.FxiwInitialize
import HookVerif.FxiwSetWallet

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime

/-- The run link, with the crypto match. -/
def RunLinkC (W : World) (C : CryptoPrimitives) (P : Pubkey) : Prop :=
  ∀ ts f ts', ts.key f.programIdx = P → Exec W (.runProgram ts f (.ok ts')) →
    fxiw_EntryRunC C W.prof ts f ts'

theorem RunLinkC.runLink {W : World} {C : CryptoPrimitives} {P : Pubkey} (h : RunLinkC W C P) :
    RunLink W P := fun ts f ts' hk hx => (h ts f ts' hk hx).run

/-- The handlers' footprint over crypto-linked runs. -/
def EntryEffectC (C : CryptoPrimitives) (P : Pubkey) : Prop :=
  ∀ (p : Profile) ts f ts', ts.key f.programIdx = P → fxiw_EntryRunC C p ts f ts' →
    HookEffect C P ts ts'

/-- **`EntryEffectC` from the UpdateExtraAccountMetaList part.** -/
theorem entryEffectC_of_updateList {C : CryptoPrimitives} {P : Pubkey}
    (hu : fxiw_PartEffectC C P UPDATE_EXTRA_METAS_DISC) : EntryEffectC C P := by
  intro p ts f ts' hk hr
  obtain ⟨h8, hd⟩ := rb_entryRun_disc hr.run
  rcases hd with e | e | e | e | e
  · exact executeEffect_holds C P p ts f ts' hk ⟨hr.run, h8, e⟩
  · exact fxiw_setWalletEffect C P p ts f ts' hk hr h8 e
  · exact setConfigEffect_holds C P p ts f ts' hk ⟨hr.run, h8, e⟩
  · exact fxiw_initializeEffect C P p ts f ts' hk hr h8 e
  · exact hu p ts f ts' hk hr h8 e

/-- The original `EntryEffect` gives `EntryEffectC`. -/
theorem entryEffectC_of_entryEffect {C : CryptoPrimitives} {P : Pubkey} (h : EntryEffect C P) :
    EntryEffectC C P := fun p ts f ts' hk hr => h p ts f ts' hk hr.run

theorem hookRunsPreserve_of_linkC {W : World} {C : CryptoPrimitives} {P : Pubkey}
    (hl : RunLinkC W C P) (he : EntryEffectC C P) : HookRunsPreserve W C P :=
  hookRunsPreserve_of_effect fun ts f ts' hk hx => he W.prof ts f ts' hk (hl ts f ts' hk hx)

/-- **Headline, crypto-linked**: the invariant holds in every reachable state. -/
theorem reachable_inv_linkedC {B : Solanalib.Runtime.BankEnv} {C : CryptoPrimitives}
    {P : Pubkey} {init accts : Solanalib.Runtime.Accounts}
    (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (hl : ∀ tx, RunLinkC (B.world tx) C P)
    (hu : fxiw_PartEffectC C P UPDATE_EXTRA_METAS_DISC) (h0 : Inv C P init)
    (hr : Reachable B init accts) : Inv C P accts :=
  reachable_inv hP hP2 (fun tx => hookRunsPreserve_of_linkC (hl tx) (entryEffectC_of_updateList hu))
    h0 hr

/-- **Headline (3), crypto-linked**: one accepted entry per (mint, wallet). -/
theorem reachable_entry_unique_linkedC {B : Solanalib.Runtime.BankEnv} {C : CryptoPrimitives}
    {P : Pubkey} {init accts : Solanalib.Runtime.Accounts}
    (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (hl : ∀ tx, RunLinkC (B.world tx) C P)
    (hu : fxiw_PartEffectC C P UPDATE_EXTRA_METAS_DISC) (h0 : Inv C P init)
    (hr : Reachable B init accts) {k k' : Pubkey} {a a' : Account} {m w : Bytes}
    (ha : accts k = some a) (ho : a.owner = P) (hen : IsEntry a.data) (hm : entMint a.data = m)
    (hw : entWallet a.data = w)
    (ha' : accts k' = some a') (ho' : a'.owner = P) (he' : IsEntry a'.data)
    (hm' : entMint a'.data = m) (hw' : entWallet a'.data = w) : k = k' :=
  entry_unique (reachable_inv_linkedC hP hP2 hl hu h0 hr) ha ho hen hm hw ha' ho' he' hm' hw'

end HookVerif
