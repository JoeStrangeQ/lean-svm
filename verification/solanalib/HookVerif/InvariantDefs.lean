/-
  HookVerif.InvariantDefs
  The reachable-state invariant: every account owned by the hook program `P` whose data is a
  config ("THCF", 96 bytes), a wallet entry ("THWE", 88 bytes) or a validation list (Execute
  discriminator, at least the 16-byte header) sits at the address the hook derives from its
  seeds, and the seed fields are the ones stored in its data.

  Account-level lemmas used by every preservation proof.
-/
import Solanalib.Runtime
import LeanSVM.TransferHook

namespace HookVerif
open Solanalib.Runtime
open LeanSVM.TransferHook (ascii)

/-- `"THCF"`, the config tag (`CONFIG_MAGIC` little endian). -/
def cfgTag : Bytes := [0x54, 0x48, 0x43, 0x46]
/-- `"THWE"`, the wallet-entry tag (`ENTRY_MAGIC` little endian). -/
def entTag : Bytes := [0x54, 0x48, 0x57, 0x45]
/-- `EXECUTE_DISC` little endian, the first 8 bytes of a validation list. -/
def listTag : Bytes := [0x69, 0x25, 0x65, 0xc5, 0x4b, 0xfb, 0x66, 0x1a]

/-- Data the hook treats as a config: `checkConfig` (size 96, tag). -/
def IsConfig (d : Bytes) : Prop := d.length = 96 ∧ d.take 4 = cfgTag
/-- Data the hook treats as a wallet entry: `readEntry` (size 88, tag). -/
def IsEntry (d : Bytes) : Prop := d.length = 88 ∧ d.take 4 = entTag
/-- Data the hook can treat as a validation list: every list `checkMetaListCount` admits has
at least the 16-byte header and starts with the Execute discriminator. -/
def IsList (d : Bytes) : Prop := 16 ≤ d.length ∧ d.take 8 = listTag

/-- The config's mint field, bytes `[16, 48)`. -/
def cfgMint (d : Bytes) : Bytes := (d.drop 16).take 32
/-- The entry's mint field, bytes `[8, 40)`. -/
def entMint (d : Bytes) : Bytes := (d.drop 8).take 32
/-- The entry's wallet field, bytes `[40, 72)`. -/
def entWallet (d : Bytes) : Bytes := (d.drop 40).take 32

/-- Data `d` at address `k` is where the hook (program `P`, crypto `C`) derives it. The seeds
are exactly the ones the hook hashes: `["config", mint]`, `["wallet", mint, wallet]`,
`["extra-account-metas", mint]`, with the canonical bump (`findProgramAddressBytes`). -/
def AtDerived (C : CryptoPrimitives) (P k : Pubkey) (d : Bytes) : Prop :=
  (IsConfig d → ∃ b, findProgramAddressBytes C [ascii "config", cfgMint d] P.bytes =
      some (k.bytes, b)) ∧
  (IsEntry d → ∃ b, findProgramAddressBytes C [ascii "wallet", entMint d, entWallet d] P.bytes =
      some (k.bytes, b)) ∧
  (IsList d → ∃ m b, m.length = 32 ∧
      findProgramAddressBytes C [ascii "extra-account-metas", m] P.bytes = some (k.bytes, b))

/-- One account satisfies the invariant. -/
def OwnedOk (C : CryptoPrimitives) (P k : Pubkey) (a : Account) : Prop :=
  a.owner = P → AtDerived C P k a.data

/-- **The invariant over a bank's accounts.** -/
def Inv (C : CryptoPrimitives) (P : Pubkey) (accts : Accounts) : Prop :=
  ∀ k a, accts k = some a → OwnedOk C P k a

/-- **The invariant over a transaction state** (keys and accounts by index). -/
def InvTs (C : CryptoPrimitives) (P : Pubkey) (ts : TxState) : Prop :=
  ∀ i, OwnedOk C P (ts.key i) (ts.acct i)

/-! ## Account-level lemmas -/

/-- Zeroed data is never a config, entry or list. -/
theorem not_tracked_of_zeroed {d : Bytes} (hz : isZeroed d = true) :
    ¬ IsConfig d ∧ ¬ IsEntry d ∧ ¬ IsList d := by
  have hall : ∀ x ∈ d, x = 0 := by
    intro x hx
    have := List.all_eq_true.mp hz x hx
    simpa using this
  have htake : ∀ n, ∀ x ∈ d.take n, x = 0 := fun n x hx => hall x (List.mem_of_mem_take hx)
  refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩
  · have := htake 4 0x54 (by rw [h]; simp [cfgTag]); exact absurd this (by decide)
  · have := htake 4 0x54 (by rw [h]; simp [entTag]); exact absurd this (by decide)
  · have := htake 8 0x69 (by rw [h]; simp [listTag]); exact absurd this (by decide)

theorem atDerived_of_zeroed (C : CryptoPrimitives) (P k : Pubkey) {d : Bytes}
    (hz : isZeroed d = true) : AtDerived C P k d := by
  obtain ⟨h1, h2, h3⟩ := not_tracked_of_zeroed hz
  exact ⟨fun h => absurd h h1, fun h => absurd h h2, fun h => absurd h h3⟩

theorem ownedOk_of_owner_ne {C : CryptoPrimitives} {P k : Pubkey} {a : Account}
    (h : a.owner ≠ P) : OwnedOk C P k a := fun h' => absurd h' h

theorem ownedOk_of_zeroed {C : CryptoPrimitives} {P k : Pubkey} {a : Account}
    (h : isZeroed a.data = true) : OwnedOk C P k a := fun _ => atDerived_of_zeroed C P k h

theorem ownedOk_of_same {C : CryptoPrimitives} {P k : Pubkey} {a b : Account}
    (ho : b.owner = a.owner) (hd : b.data = a.data) (h : OwnedOk C P k a) : OwnedOk C P k b := by
  intro hb; rw [hd]; exact h (ho ▸ hb)

/-- Writing the account at index `j` keeps `InvTs` when the new value satisfies `OwnedOk`. -/
theorem invTs_setAcct {C : CryptoPrimitives} {P : Pubkey} {ts : TxState} (j : Nat) (a : Account)
    (hinv : InvTs C P ts) (ha : OwnedOk C P (ts.key j) a) : InvTs C P (ts.setAcct j a) := by
  intro i
  show OwnedOk C P (ts.key i) _
  by_cases e : i = j
  · subst e
    by_cases hb : i < ts.accts.length
    · rw [TxState.acct_setAcct_self _ _ _ hb]; exact ha
    · simp only [TxState.setAcct, List.set_eq_of_length_le (Nat.le_of_not_lt hb)]
      exact hinv i
  · rw [TxState.acct_setAcct_ne _ _ _ _ (Ne.symm e)]; exact hinv i

/-- Same keys and same account list: `InvTs` carries over. -/
theorem invTs_of_eq {C : CryptoPrimitives} {P : Pubkey} {ts ts' : TxState}
    (hk : ts'.keys = ts.keys) (ha : ts'.accts = ts.accts) (h : InvTs C P ts) : InvTs C P ts' := by
  intro i
  have e1 : ts'.key i = ts.key i := by simp [TxState.key, hk]
  have e2 : ts'.acct i = ts.acct i := by simp [TxState.acct, ha]
  rw [e1, e2]; exact h i

end HookVerif
