/-
  HookVerif.InvariantHook
  (a) The hook's own steps, at the account level, and (3) what the invariant buys.

  `HookAcctStep` lists every way one of the hook's instructions changes an account:
  unchanged, not the hook's, zeroed (fresh from the System program), a config update that
  keeps tag and mint bytes (`SetConfig`, `UpdateExtraAccountMetaList` byte 7), an entry update
  that keeps tag, mint and wallet bytes (`SetWallet` on an existing entry: byte 5; `Execute`:
  bytes 72..80), a list rewrite in place (`UpdateExtraAccountMetaList`), or a creation at the
  derived address of the stored seed fields (`Initialize`, `SetWallet` new entry; addresses
  proven by `initialize_ok_pda`, `setWallet_ok_pda`). Each case keeps `OwnedOk`.
-/
import HookVerif.InvariantDefs

namespace HookVerif
open Solanalib.Runtime
open LeanSVM.TransferHook (ascii)

/-- `post` equals `pre` (same length) at every byte index outside `W`. -/
def SameExcept (pre post : Bytes) (W : Nat → Prop) : Prop :=
  post.length = pre.length ∧ ∀ j, ¬ W j → post[j]? = pre[j]?

theorem window_eq {pre post : Bytes} {W : Nat → Prop} (h : SameExcept pre post W) (o n : Nat)
    (hw : ∀ j, o ≤ j → j < o + n → ¬ W j) : (post.drop o).take n = (pre.drop o).take n := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h.2 _ (hw _ (by omega) (by omega))
  · rfl

theorem take4_eq {pre post : Bytes} {W : Nat → Prop} (h : SameExcept pre post W)
    (hw : ∀ j, j < 4 → ¬ W j) : post.take 4 = pre.take 4 := by
  have := window_eq h 0 4 (fun j _ hj => hw j (by omega))
  simpa using this

theorem take4_of_list {d : Bytes} (h : IsList d) : d.take 4 = [0x69, 0x25, 0x65, 0xc5] := by
  have : (d.take 8).take 4 = d.take 4 := by simp [List.take_take]
  rw [← this, h.2]; rfl

theorem cfg_not_entry {d : Bytes} (h : d.take 4 = cfgTag) : ¬ IsEntry d := fun he => by
  rw [he.2] at h; exact absurd h (by decide)
theorem cfg_not_list {d : Bytes} (h : d.take 4 = cfgTag) : ¬ IsList d := fun hl => by
  rw [take4_of_list hl] at h; exact absurd h (by decide)
theorem ent_not_config {d : Bytes} (h : d.take 4 = entTag) : ¬ IsConfig d := fun hc => by
  rw [hc.2] at h; exact absurd h (by decide)
theorem ent_not_list {d : Bytes} (h : d.take 4 = entTag) : ¬ IsList d := fun hl => by
  rw [take4_of_list hl] at h; exact absurd h (by decide)
theorem list_not_config {d : Bytes} (h : IsList d) : ¬ IsConfig d := fun hc => by
  have := take4_of_list h; rw [hc.2] at this; exact absurd this (by decide)
theorem list_not_entry {d : Bytes} (h : IsList d) : ¬ IsEntry d := fun he => by
  have := take4_of_list h; rw [he.2] at this; exact absurd this (by decide)

/-- One account change made by one of the hook's instructions. -/
inductive HookAcctStep (C : CryptoPrimitives) (P k : Pubkey) (a b : Account) : Prop
  /-- Owner and data unchanged (lamports, rent epoch may change). -/
  | same : b.owner = a.owner → b.data = a.data → HookAcctStep C P k a b
  /-- Not the hook's afterwards. -/
  | notOwned : b.owner ≠ P → HookAcctStep C P k a b
  /-- Zeroed data (an account just allocated and assigned by the System program). -/
  | zeroed : isZeroed b.data = true → HookAcctStep C P k a b
  /-- Config update: tag and mint bytes kept. -/
  | cfgUpdate (W : Nat → Prop) : IsConfig a.data → b.owner = a.owner → SameExcept a.data b.data W →
      (∀ j, (j < 4 ∨ (16 ≤ j ∧ j < 48)) → ¬ W j) → HookAcctStep C P k a b
  /-- Entry update: tag, mint and wallet bytes kept. -/
  | entUpdate (W : Nat → Prop) : IsEntry a.data → b.owner = a.owner → SameExcept a.data b.data W →
      (∀ j, (j < 4 ∨ (8 ≤ j ∧ j < 72)) → ¬ W j) → HookAcctStep C P k a b
  /-- A list rewritten in place (same address, same owner, again a list). -/
  | listKeep : IsList a.data → b.owner = a.owner → IsList b.data → HookAcctStep C P k a b
  /-- A config created at the derived address of its stored mint. -/
  | cfgNew (bn : Nat) : IsConfig b.data →
      findProgramAddressBytes C [ascii "config", cfgMint b.data] P.bytes = some (k.bytes, bn) →
      HookAcctStep C P k a b
  /-- An entry created at the derived address of its stored mint and wallet. -/
  | entNew (bn : Nat) : IsEntry b.data →
      findProgramAddressBytes C [ascii "wallet", entMint b.data, entWallet b.data] P.bytes =
        some (k.bytes, bn) → HookAcctStep C P k a b
  /-- A list created at the derived address of some mint. -/
  | listNew (m : Bytes) (bn : Nat) : IsList b.data → m.length = 32 →
      findProgramAddressBytes C [ascii "extra-account-metas", m] P.bytes = some (k.bytes, bn) →
      HookAcctStep C P k a b

/-- **Every hook account step keeps the invariant of that account.** -/
theorem hookAcctStep_ownedOk {C : CryptoPrimitives} {P k : Pubkey} {a b : Account}
    (hs : HookAcctStep C P k a b) (h : OwnedOk C P k a) : OwnedOk C P k b := by
  cases hs with
  | same ho hd => exact ownedOk_of_same ho hd h
  | notOwned hn => exact ownedOk_of_owner_ne hn
  | zeroed hz => exact ownedOk_of_zeroed hz
  | cfgUpdate W hc ho hse hw =>
    intro hb
    have hA := h (ho ▸ hb)
    have t4 : b.data.take 4 = cfgTag := (take4_eq hse fun j hj => hw j (Or.inl hj)).trans hc.2
    have hm : cfgMint b.data = cfgMint a.data :=
      window_eq hse 16 32 fun j h1 h2 => hw j (Or.inr ⟨h1, h2⟩)
    refine ⟨fun _ => ?_, fun he => absurd he (cfg_not_entry t4),
      fun hl => absurd hl (cfg_not_list t4)⟩
    rw [hm]; exact hA.1 hc
  | entUpdate W he ho hse hw =>
    intro hb
    have hA := h (ho ▸ hb)
    have t4 : b.data.take 4 = entTag := (take4_eq hse fun j hj => hw j (Or.inl hj)).trans he.2
    have hm : entMint b.data = entMint a.data :=
      window_eq hse 8 32 fun j h1 h2 => hw j (Or.inr ⟨h1, by omega⟩)
    have hw' : entWallet b.data = entWallet a.data :=
      window_eq hse 40 32 fun j h1 h2 => hw j (Or.inr ⟨by omega, h2⟩)
    refine ⟨fun hc => absurd hc (ent_not_config t4), fun _ => ?_,
      fun hl => absurd hl (ent_not_list t4)⟩
    rw [hm, hw']; exact hA.2.1 he
  | listKeep hl ho hl' =>
    intro hb
    have hA := h (ho ▸ hb)
    exact ⟨fun hc => absurd hc (list_not_config hl'), fun he => absurd he (list_not_entry hl'),
      fun _ => hA.2.2 hl⟩
  | cfgNew bn hc hf =>
    exact fun _ => ⟨fun _ => ⟨bn, hf⟩, fun he => absurd he (cfg_not_entry hc.2),
      fun hl => absurd hl (cfg_not_list hc.2)⟩
  | entNew bn he hf =>
    exact fun _ => ⟨fun hc => absurd hc (ent_not_config he.2), fun _ => ⟨bn, hf⟩,
      fun hl => absurd hl (ent_not_list he.2)⟩
  | listNew m bn hl hm hf =>
    exact fun _ => ⟨fun hc => absurd hc (list_not_config hl),
      fun he => absurd he (list_not_entry hl), fun _ => ⟨m, bn, hm, hf⟩⟩

/-- An account-level effect of a hook instruction: same keys, every account changes by a
`HookAcctStep`. -/
def HookEffect (C : CryptoPrimitives) (P : Pubkey) (ts ts' : TxState) : Prop :=
  ts'.keys = ts.keys ∧ ∀ i, HookAcctStep C P (ts.key i) (ts.acct i) (ts'.acct i)

/-- **A hook effect keeps the invariant.** -/
theorem invTs_of_hookEffect {C : CryptoPrimitives} {P : Pubkey} {ts ts' : TxState}
    (he : HookEffect C P ts ts') (h : InvTs C P ts) : InvTs C P ts' := by
  intro i
  have hk : ts'.key i = ts.key i := by simp [TxState.key, he.1]
  rw [hk]
  exact hookAcctStep_ownedOk (he.2 i) (h i)

/-! ## (3) What the invariant gives the hook -/

/-- **An entry the hook accepts is the entry of its (mint, wallet).** Under the invariant, a
hook-owned account whose data passes `readEntry`'s checks for `(m, w)` (size 88, tag, mint
field `m`, wallet field `w`) is at `findProgramAddressBytes ["wallet", m, w]`. This is what
`SetWallet` (existing entry) and `Execute` (entry read) rely on. -/
theorem entry_at_derived {C : CryptoPrimitives} {P : Pubkey} {accts : Accounts} {k : Pubkey}
    {a : Account} {m w : Bytes} (hi : Inv C P accts) (ha : accts k = some a) (ho : a.owner = P)
    (he : IsEntry a.data) (hm : entMint a.data = m) (hw : entWallet a.data = w) :
    ∃ b, findProgramAddressBytes C [ascii "wallet", m, w] P.bytes = some (k.bytes, b) := by
  obtain ⟨b, hb⟩ := (hi k a ha ho).2.1 he
  exact ⟨b, hm ▸ hw ▸ hb⟩

theorem pubkey_eq_of_bytes {k k' : Pubkey} (h : k.bytes = k'.bytes) : k = k' := by
  cases k; cases k'; cases h; rfl

/-- **One entry per (mint, wallet).** Two accounts the hook would accept as the entry of
`(m, w)` are the same account: `SetWallet` on an existing entry only ever updates the entry
of the pair it was asked about, and `Execute` reads that pair's entry. -/
theorem entry_unique {C : CryptoPrimitives} {P : Pubkey} {accts : Accounts} {k k' : Pubkey}
    {a a' : Account} {m w : Bytes} (hi : Inv C P accts)
    (ha : accts k = some a) (ho : a.owner = P) (he : IsEntry a.data) (hm : entMint a.data = m)
    (hw : entWallet a.data = w)
    (ha' : accts k' = some a') (ho' : a'.owner = P) (he' : IsEntry a'.data)
    (hm' : entMint a'.data = m) (hw' : entWallet a'.data = w) : k = k' := by
  obtain ⟨b, hb⟩ := entry_at_derived hi ha ho he hm hw
  obtain ⟨b', hb'⟩ := entry_at_derived hi ha' ho' he' hm' hw'
  rw [hb] at hb'
  exact pubkey_eq_of_bytes (Prod.mk.inj (Option.some.inj hb')).1

/-- The same at the transaction-state level (the accounts an instruction sees). -/
theorem entry_at_derived_ts {C : CryptoPrimitives} {P : Pubkey} {ts : TxState} {i : Nat}
    {m w : Bytes} (hi : InvTs C P ts) (ho : (ts.acct i).owner = P) (he : IsEntry (ts.acct i).data)
    (hm : entMint (ts.acct i).data = m) (hw : entWallet (ts.acct i).data = w) :
    ∃ b, findProgramAddressBytes C [ascii "wallet", m, w] P.bytes = some ((ts.key i).bytes, b) := by
  obtain ⟨b, hb⟩ := (hi i ho).2.1 he
  exact ⟨b, hm ▸ hw ▸ hb⟩

/-- **No account at a non-derived address is ever treated as a config, entry or list.**
Contrapositive form: under the invariant, an account the hook accepts as one of the three
(hook-owned and tagged) is at the address derived from its own seed fields. -/
theorem accepted_at_derived {C : CryptoPrimitives} {P : Pubkey} {ts : TxState} (i : Nat)
    (hi : InvTs C P ts) (ho : (ts.acct i).owner = P) :
    AtDerived C P (ts.key i) (ts.acct i).data := hi i ho

/-- Config: its address is fixed by its mint, so one config per mint. -/
theorem config_unique {C : CryptoPrimitives} {P : Pubkey} {accts : Accounts} {k k' : Pubkey}
    {a a' : Account} (hi : Inv C P accts) (ha : accts k = some a) (ho : a.owner = P)
    (hc : IsConfig a.data) (ha' : accts k' = some a') (ho' : a'.owner = P)
    (hc' : IsConfig a'.data) (hm : cfgMint a.data = cfgMint a'.data) : k = k' := by
  obtain ⟨b, hb⟩ := (hi k a ha ho).1 hc
  obtain ⟨b', hb'⟩ := (hi k' a' ha' ho').1 hc'
  rw [hm, hb'] at hb
  exact pubkey_eq_of_bytes (Prod.mk.inj (Option.some.inj hb)).1.symm

end HookVerif
