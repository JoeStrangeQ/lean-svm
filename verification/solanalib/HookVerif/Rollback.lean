/-
  HookVerif.Rollback
  "A failed instruction writes nothing", at the transaction level. In Solanalib's model of
  Agave (`ProcTx`), a transaction that does not succeed commits either nothing or
  `commitRollback`: only the fee payer (fee charged) and the durable-nonce account (advanced)
  can change. Every other account, in particular every account of the hook, is unchanged.

  At the memory level the hook does write before some failure points (a System CPI of
  `Initialize`, `SetWallet` or `UpdateExtraAccountMetaList` can fail after an earlier CPI ran).
  Those writes never reach the bank; this is the reason.
-/
import Solanalib.Runtime

namespace HookVerif
open Solanalib.Runtime

theorem commitRollback_frame {B : BankEnv} {accts : Accounts} {tx : Tx} {payer : Account}
    {k : Pubkey} (hk : k ≠ tx.payerKey)
    (hn : ∀ a adv, validateNonce B accts tx = .ok (some (a, adv)) → k ≠ a)
    {nonce : Option (Pubkey × Account)} (hv : validateNonce B accts tx = .ok nonce) :
    commitRollback tx accts payer nonce k = accts k := by
  unfold commitRollback
  cases nonce with
  | none => simp [storeAccount, hk]
  | some x =>
    obtain ⟨a, adv⟩ := x
    have ha := hn a adv hv
    simp only
    split <;> simp [storeAccount, hk, ha]

/-- **Any transaction outcome other than success leaves every account unchanged, except the
fee payer and the nonce account.** -/
theorem procTx_frame {B : BankEnv} {accts post : Accounts} {tx : Tx} {o : TxOutcome}
    (hp : ProcTx B accts tx post o) (k : Pubkey) (hk : k ≠ tx.payerKey)
    (hn : ∀ a adv, validateNonce B accts tx = .ok (some (a, adv)) → k ≠ a) :
    post k = accts k ∨ o = .executed (.ok ()) := by
  cases hp
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact Or.inl (commitRollback_frame hk hn (by assumption))

/-- A transaction whose execution failed changes no account except fee payer and nonce. -/
theorem failed_tx_keeps_accounts {B : BankEnv} {accts post : Accounts} {tx : Tx} {e : TxError}
    (hp : ProcTx B accts tx post (.executed (.error e))) (k : Pubkey) (hk : k ≠ tx.payerKey)
    (hn : ∀ a adv, validateNonce B accts tx = .ok (some (a, adv)) → k ≠ a) :
    post k = accts k := by
  rcases procTx_frame hp k hk hn with h | h
  · exact h
  · cases h

/-- A load failure (fees only) likewise. -/
theorem feesOnly_keeps_accounts {B : BankEnv} {accts post : Accounts} {tx : Tx} {e : TxError}
    (hp : ProcTx B accts tx post (.feesOnly e)) (k : Pubkey) (hk : k ≠ tx.payerKey)
    (hn : ∀ a adv, validateNonce B accts tx = .ok (some (a, adv)) → k ≠ a) :
    post k = accts k := by
  rcases procTx_frame hp k hk hn with h | h
  · exact h
  · cases h

/-- A transaction the bank rejects before loading (any bank, any accounts). -/
def rejMsg : Message where
  numRequiredSignatures := 0
  numReadonlySigned := 0
  numReadonlyUnsigned := 0
  staticKeys := []
  loadedWritable := []
  loadedReadonly := []
  recentBlockhash := []
  instructions := []

def rejTx : Tx where
  message := rejMsg
  fee := 0
  loadedDataLimit := 0
  heapSize := 0
  nonce := none
  bankCheck := some .AccountInUse

/-- Non-vacuity of `procTx_frame`: a processing derivation exists for every bank and every
account state. -/
theorem procTx_frame_witness (B : BankEnv) (accts : Accounts) :
    ProcTx B accts rejTx accts (.notLoaded .AccountInUse) := .rejected rfl

end HookVerif
