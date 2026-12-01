/-
  HookVerif.InvariantMain
  The headline: the derived-address invariant holds in every reachable bank state.
-/
import HookVerif.InvariantExec
import HookVerif.InvariantTx
import HookVerif.InvariantHook

namespace HookVerif
open Solanalib.Runtime

/-- Execution of a loaded transaction keeps the invariant (from `ProcMessage.inv`). -/
theorem execPreserves {B : BankEnv} {C : CryptoPrimitives} {P : Pubkey} {tx : Tx}
    (hsys : P ≠ Ids.sysvarOwner) (H : HookRunsPreserve (B.world tx) C P) :
    ExecPreserves B C P tx := by
  intro loaded post hex hinv
  cases hex with
  | ok run _ _ => exact ProcMessage.inv hsys H run hinv

/-- The hook's runs keep the invariant when each of them changes accounts only by
`HookAcctStep`s (the account-level effect of its five instructions). -/
theorem hookRunsPreserve_of_effect {W : World} {C : CryptoPrimitives} {P : Pubkey}
    (h : ∀ ts f ts', ts.key f.programIdx = P → Exec W (.runProgram ts f (.ok ts')) →
      HookEffect C P ts ts') : HookRunsPreserve W C P :=
  fun ts f ts' hk he hinv => invTs_of_hookEffect (h ts f ts' hk he) hinv

/-- **One transaction, any outcome, keeps the invariant.** -/
theorem procTx_keeps_inv {B : BankEnv} {C : CryptoPrimitives} {P : Pubkey} {accts post : Accounts}
    {tx : Tx} {o : TxOutcome} (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (H : HookRunsPreserve (B.world tx) C P) (hp : ProcTx B accts tx post o)
    (hi : Inv C P accts) : Inv C P post :=
  procTx_inv hP hP2 (execPreserves hP2 H) hp hi

/-- Bank states reachable from `init` by processing transactions in bank `B`. -/
inductive Reachable (B : BankEnv) (init : Accounts) : Accounts → Prop
  | init : Reachable B init init
  | step {accts post : Accounts} {tx : Tx} {o : TxOutcome} :
      Reachable B init accts → ProcTx B accts tx post o → Reachable B init post

/-- **The invariant holds in every reachable state**, given that it holds initially (for
example: no account owned by the hook, before deployment) and the hook's runs keep it. -/
theorem reachable_inv {B : BankEnv} {C : CryptoPrimitives} {P : Pubkey} {init accts : Accounts}
    (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (H : ∀ tx, HookRunsPreserve (B.world tx) C P) (h0 : Inv C P init)
    (hr : Reachable B init accts) : Inv C P accts := by
  induction hr with
  | init => exact h0
  | step _ hp ih => exact procTx_keeps_inv hP hP2 (H _) hp ih

/-- Before deployment no account is the hook's: the invariant holds. -/
theorem inv_of_no_hook_accounts {C : CryptoPrimitives} {P : Pubkey} {accts : Accounts}
    (h : ∀ k a, accts k = some a → a.owner ≠ P) : Inv C P accts :=
  fun k a ha => ownedOk_of_owner_ne (h k a ha)

/-- **Headline, (3)**: in every reachable state, an entry the hook accepts for `(m, w)` is the
unique account at `findProgramAddressBytes ["wallet", m, w]`. -/
theorem reachable_entry_unique {B : BankEnv} {C : CryptoPrimitives} {P : Pubkey}
    {init accts : Accounts} (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (H : ∀ tx, HookRunsPreserve (B.world tx) C P) (h0 : Inv C P init)
    (hr : Reachable B init accts) {k k' : Pubkey} {a a' : Account} {m w : Bytes}
    (ha : accts k = some a) (ho : a.owner = P) (he : IsEntry a.data) (hm : entMint a.data = m)
    (hw : entWallet a.data = w)
    (ha' : accts k' = some a') (ho' : a'.owner = P) (he' : IsEntry a'.data)
    (hm' : entMint a'.data = m) (hw' : entWallet a'.data = w) : k = k' :=
  entry_unique (reachable_inv hP hP2 H h0 hr) ha ho he hm hw ha' ho' he' hm' hw'

end HookVerif
