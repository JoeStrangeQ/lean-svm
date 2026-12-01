/-
  HookVerif.InvariantTx
  The invariant at the bank level, across Solanalib's transaction processing `ProcTx`:
  loading, every outcome other than success (rollback: fee payer and nonce account), and
  the commit of a successful execution. The execution itself is a parameter here
  (`ExecPreserves`); `HookVerif.InvariantExec` proves it from Solanalib's `Exec`.
-/
import HookVerif.InvariantDefs

namespace HookVerif
open Solanalib.Runtime

/-- Storing an account that satisfies `OwnedOk` keeps `Inv` (a zero balance removes it). -/
theorem inv_storeAccount {C : CryptoPrimitives} {P : Pubkey} {accts : Accounts} {k : Pubkey}
    {a : Account} (hi : Inv C P accts) (ha : OwnedOk C P k a) : Inv C P (storeAccount accts k a) := by
  intro k' a' h
  unfold storeAccount at h
  by_cases e : k' = k
  · subst e
    simp only [ite_true] at h
    split at h
    · cases h
    · cases h; exact ha
  · simp only [e, ite_false] at h
    exact hi k' a' h

theorem maskExemptRentEpoch_owner (r : RentParams) (a : Account) :
    (maskExemptRentEpoch r a).owner = a.owner ∧ (maskExemptRentEpoch r a).data = a.data := by
  unfold maskExemptRentEpoch; split <;> exact ⟨rfl, rfl⟩

/-- The validated fee payer is the stored account with fewer lamports and a masked rent epoch. -/
theorem validateFeePayer_fields {B : BankEnv} {accts : Accounts} {tx : Tx} {payer : Account}
    (h : validateFeePayer B accts tx = .ok payer) :
    ∃ a0, accts tx.payerKey = some a0 ∧ payer.owner = a0.owner ∧ payer.data = a0.data := by
  unfold validateFeePayer at h
  split at h
  · cases h
  · rename_i a0 h0
    refine ⟨a0, h0, ?_⟩
    have hm : (maskExemptRentEpoch B.prof.rent a0).owner = a0.owner ∧ (maskExemptRentEpoch B.prof.rent a0).data = a0.data := by
      unfold maskExemptRentEpoch; split <;> exact ⟨rfl, rfl⟩
    generalize maskExemptRentEpoch B.prof.rent a0 = a at h hm
    have key : ∀ x : Except TxError Account, x = .ok payer →
        (∀ acc, x = .ok acc → acc.owner = a.owner ∧ acc.data = a.data) → payer.owner = a.owner ∧ payer.data = a.data :=
      fun x hx hh => hh payer hx
    rw [← hm.1, ← hm.2]
    refine key _ h ?_
    intro acc hacc
    by_cases c1 : a.lamports = 0
    · simp [c1] at hacc
    · simp only [c1] at hacc
      by_cases c2 : (!((a.owner == Ids.systemProgram && a.data.isEmpty) || B.isNonceAccount a)) = true
      · simp [c2] at hacc
      · by_cases c3 : a.lamports < (if B.isNonceAccount a = true then B.prof.rent.minBalance a.data.length else 0) + tx.fee
        · simp [c2, c3] at hacc
        · simp only [c2, c3, Bool.false_eq_true, ite_false] at hacc
          split at hacc
          · cases hacc
          · cases hacc; exact ⟨rfl, rfl⟩

/-- The advanced nonce account is owned by the System program. -/
theorem validateNonce_owner {B : BankEnv} {accts : Accounts} {tx : Tx} {k : Pubkey}
    {adv : Account} (h : validateNonce B accts tx = .ok (some (k, adv))) :
    adv.owner = Ids.systemProgram ∧
      ∃ account, accts k = some account ∧ account.owner = Ids.systemProgram := by
  obtain ⟨account, data, hst, hdec, rfl⟩ := validateNonce_advanced h
  have ho : account.owner = Ids.systemProgram := by
    unfold decodeCurrentNonce at hdec
    by_cases e : account.owner = Ids.systemProgram
    · exact e
    · simp [e] at hdec
  exact ⟨ho, account, hst, ho⟩

/-- **Rollback keeps the invariant**: the fee payer keeps owner and data, the nonce account is
owned by the System program. -/
theorem inv_commitRollback {C : CryptoPrimitives} {P : Pubkey} {B : BankEnv} {accts : Accounts}
    {tx : Tx} {payer : Account} {nonce : Option (Pubkey × Account)} (hP : P ≠ Ids.systemProgram)
    (hi : Inv C P accts) (hpay : validateFeePayer B accts tx = .ok payer)
    (hn : validateNonce B accts tx = .ok nonce) :
    Inv C P (commitRollback tx accts payer nonce) := by
  obtain ⟨a0, h0, ho, hd⟩ := validateFeePayer_fields hpay
  have hp : ∀ re, OwnedOk C P tx.payerKey { payer with rentEpoch := re } :=
    fun re => ownedOk_of_same ho hd (hi _ _ h0)
  unfold commitRollback
  cases nonce with
  | none => exact inv_storeAccount hi (hp _)
  | some x =>
    obtain ⟨k, adv⟩ := x
    obtain ⟨hao, acc, hacc, haccO⟩ := validateNonce_owner hn
    have hadv : adv.owner ≠ P := by rw [hao]; exact Ne.symm hP
    simp only
    split
    · rename_i hkp
      subst hkp
      rw [h0] at hacc
      cases hacc
      exact inv_storeAccount hi (ownedOk_of_owner_ne (by
        show payer.owner ≠ P
        rw [ho, haccO]; exact Ne.symm hP))
    · exact inv_storeAccount (inv_storeAccount hi (ownedOk_of_same ho hd (hi _ _ h0)))
        (ownedOk_of_owner_ne hadv)

/-- The loaded transaction state satisfies the invariant. -/
theorem invTs_loaded {C : CryptoPrimitives} {P : Pubkey} {B : BankEnv} {accts : Accounts}
    {tx : Tx} {payer : Account} (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (hi : Inv C P accts) (hpay : validateFeePayer B accts tx = .ok payer) :
    InvTs C P (initTxState tx.message.keys (loadedAccounts B accts tx payer)) := by
  intro i
  simp only [TxState.key, TxState.acct, initTxState, loadedAccounts]
  by_cases hl : i < tx.message.keys.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hl]
    simp only [Option.map_some, Option.getD_some]
    unfold loadedAccount
    split
    · rename_i h0
      subst h0
      obtain ⟨a0, h0, ho, hd⟩ := validateFeePayer_fields hpay
      have hk : tx.message.keys[0] = tx.payerKey := by
        simp [Tx.payerKey, List.headD_eq_head?_getD, List.head?_eq_getElem?, hl]
      rw [hk]
      exact ownedOk_of_same ho hd (hi _ _ h0)
    · split
      · exact ownedOk_of_owner_ne (by simp [ixSysvarAccount]; exact Ne.symm hP2)
      · split
        · rename_i a ha
          split
          · obtain ⟨ho, hd⟩ := maskExemptRentEpoch_owner B.prof.rent a
            exact ownedOk_of_same ho hd (hi _ _ ha)
          · exact hi _ _ ha
        · exact ownedOk_of_owner_ne (by simp [Account.missing]; exact Ne.symm hP)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
      List.getElem?_eq_none (Nat.le_of_not_lt hl)]
    simp only [Option.map_none, Option.getD_none]
    exact ownedOk_of_owner_ne (by
      show Account.missing.owner ≠ P
      simp [Account.missing]; exact Ne.symm hP)

/-- Committing a successful execution keeps the invariant. -/
theorem inv_commitSuccess {C : CryptoPrimitives} {P : Pubkey} {B : BankEnv} {accts : Accounts}
    {tx : Tx} {post : TxState} (hi : Inv C P accts) (hpost : InvTs C P post)
    (hk : post.keys = tx.message.keys) : Inv C P (commitSuccess B tx accts post) := by
  unfold commitSuccess
  generalize List.range tx.message.keys.length = l
  induction l generalizing accts with
  | nil => exact hi
  | cons i rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · have := hpost i
      simp only [TxState.key, hk] at this
      exact inv_storeAccount hi this
    · exact hi

/-- What the execution of a loaded transaction must keep (proven in `InvariantExec`). -/
def ExecPreserves (B : BankEnv) (C : CryptoPrimitives) (P : Pubkey) (tx : Tx) : Prop :=
  ∀ loaded post, Execute B tx loaded (.ok post) →
    InvTs C P (initTxState tx.message.keys loaded) → InvTs C P post

/-- **Every transaction keeps the invariant**, whatever its outcome, given that successful
execution keeps it. -/
theorem procTx_inv {C : CryptoPrimitives} {P : Pubkey} {B : BankEnv} {accts post : Accounts}
    {tx : Tx} {o : TxOutcome} (hP : P ≠ Ids.systemProgram) (hP2 : P ≠ Ids.sysvarOwner)
    (hx : ExecPreserves B C P tx) (hp : ProcTx B accts tx post o) (hi : Inv C P accts) :
    Inv C P post := by
  cases hp with
  | rejected _ => exact hi
  | nonceRejected _ _ => exact hi
  | payerRejected _ _ _ => exact hi
  | loadFailed _ hn hpay _ => exact inv_commitRollback hP hi hpay hn
  | executedErr _ hn hpay _ _ => exact inv_commitRollback hP hi hpay hn
  | executedOk _ _ hpay _ hex =>
    exact inv_commitSuccess hi (hx _ _ hex (invTs_loaded hP hP2 hi hpay))
      ((Execute.touches hex).keys.trans rfl)

end HookVerif
