/-
  HookVerif.Checks
  Item 2: "no success without X" for the hook's account checks, per instruction, over arbitrary
  entry memory. Every check below happens before the handler's first write, so each fact is
  about the ENTRY bytes (`s`). `HookVerif.ChecksSol` restates the signer / writable facts
  against Solanalib's instruction accounts.
-/
import HookVerif.Execute

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-! ### Helper facts -/

theorem nw_checkConfigAuthority (c a : AccountView) (p : Ptr) :
    NoWrite (checkConfigAuthority c a p) := by
  unfold checkConfigAuthority
  apply NoWrite.bind (nw_checkConfig _ _); intro _
  nowrite

theorem nw_checkSystemProg (a : AccountView) : NoWrite (checkSystemProg a) := by
  unfold checkSystemProg; nowrite

theorem nw_requireHookedMint (m : AccountView) (p : Ptr) : NoWrite (requireHookedMint m p) := by
  unfold requireHookedMint
  apply NoWrite.bind (nw_isToken2022 _); intro _
  apply NoWrite.bind (NoWrite.require _ _); intro _
  apply NoWrite.bind (nw_findExtension _ _ _ _); intro _
  nowrite

theorem nw_requireMintAuthority (m a : AccountView) : NoWrite (requireMintAuthority m a) := by
  unfold requireMintAuthority; nowrite

theorem nw_requireEmptySystemAccount (a : AccountView) : NoWrite (requireEmptySystemAccount a) := by
  unfold requireEmptySystemAccount; nowrite

/-- `requireEmptySystemAccount`: owner all zero (System program) and no data. -/
theorem requireEmptySystemAccount_ok {a : AccountView} {s t : SvmState} {u : Unit}
    (h : requireEmptySystemAccount a s = .ok u t) :
    t = s ∧ (s.readU64 (a + 40 + 0) ||| s.readU64 (a + 40 + 8) ||| s.readU64 (a + 40 + 16) |||
      s.readU64 (a + 40 + 24)) = 0 ∧ s.readU64 (a + 80) = 0 := by
  have ht := (nw_requireEmptySystemAccount a).ok h
  subst ht
  unfold requireEmptySystemAccount at h
  rw [ownerPtr_eq] at h
  loads at h
  obtain ⟨h1, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨h2, _⟩ := require_ok h
  exact ⟨rfl, by simpa using h1, by simpa using h2⟩

/-- The config account is the hook's: owner = `progId`, exactly 96 bytes, `"THCF"` magic. -/
def ConfigOk (s : SvmState) (c progId : Ptr) : Prop :=
  keyEq s (c + 40) progId = true ∧ s.readU64 (c + 80) = CONFIG_SIZE ∧
    s.readU32 (c + (88 + 0)) = CONFIG_MAGIC

theorem checkConfig_ok {c p : Ptr} {s t : SvmState} {u : Unit}
    (h : checkConfig c p s = .ok u t) : t = s ∧ ConfigOk s c p := by
  have ht := (nw_checkConfig c p).ok h
  subst ht
  refine ⟨rfl, ?_⟩
  unfold checkConfig at h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
  obtain ⟨h1, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨h2, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨h3, _⟩ := require_ok h
  exact ⟨h1, by simpa using h2, by simpa using h3⟩

/-- `checkConfigAuthority`: config checks, the authority SIGNED, and it is the config's
authority (data bytes 48..80). -/
theorem checkConfigAuthority_ok {c a p : Ptr} {s t : SvmState} {u : Unit}
    (h : checkConfigAuthority c a p s = .ok u t) :
    t = s ∧ ConfigOk s c p ∧ s.readU8 (a + 1) ≠ 0 ∧ keyEq s (c + 88 + 48) (a + 8) = true := by
  have ht := (nw_checkConfigAuthority c a p).ok h
  subst ht
  refine ⟨rfl, ?_⟩
  unfold checkConfigAuthority at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs1, hc⟩ := checkConfig_ok h1
  subst hs1
  loads at h
  obtain ⟨h2, h⟩ := require_bind_ok h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
  obtain ⟨h3, _⟩ := require_ok h
  exact ⟨hc, by simpa using h2, h3⟩

theorem requireNonDup_bind_ok' {β : Type} {a : AccountView} {e : UInt64} {f : Unit → SolanaM β}
    {s s' : SvmState} {b : β} (h : (AccountView.requireNonDup a e >>= f) s = .ok b s') :
    s.mem a = ABI.nonDupMarker ∧ f () s = .ok b s' := requireNonDup_bind_ok h

/-! ### SetConfig -/

/-- **SetConfig succeeds only if**: config (account 0) and authority (account 1) are full
records; the config is writable, owned by the hook, 96 bytes with the `"THCF"` magic; the
authority SIGNED and is the authority stored in the config. -/
theorem setConfig_ok_requires (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleSetConfig a0 n progId ixPtr ixLen s = .ok () s') :
    let auth := nxt s a0
    2 ≤ n ∧ s.mem a0 = ABI.nonDupMarker ∧ s.mem auth = ABI.nonDupMarker ∧
      s.readU8 (a0 + 2) ≠ 0 ∧ ConfigOk s a0 progId ∧ s.readU8 (auth + 1) ≠ 0 ∧
      keyEq s (a0 + 88 + 48) (auth + 8) = true := by
  intro auth
  unfold handleSetConfig at h
  obtain ⟨hn, h⟩ := require_bind_ok h
  obtain ⟨_, h⟩ := require_bind_ok h
  rw [nextCursor_bind] at h
  obtain ⟨hd0, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd1, h⟩ := requireNonDup_bind_ok h
  loads at h
  obtain ⟨hw, h⟩ := require_bind_ok h
  obtain ⟨_, s1, h1, _⟩ := bind_ok h
  obtain ⟨_, hc, hsig, hauth⟩ := checkConfigAuthority_ok h1
  exact ⟨by simpa using hn, hd0, hd1, by simpa using hw, hc, hsig, hauth⟩

/-! ### SetWallet -/

/-- **SetWallet succeeds only if**: config, entry, authority, System program are full records;
the System program account is the System program (all-zero key); the payer (account 4) is a
full record or the documented alias of the authority (index 2); the config is the hook's and the
authority SIGNED and is the config's authority; the entry is writable; and when the entry is
NOT yet the hook's, the payer SIGNED, is writable, and the entry is an empty System account. -/
theorem setWallet_ok_requires (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleSetWallet a0 n progId ixPtr ixLen s = .ok () s') :
    let entry := nxt s a0
    let auth := nxt s entry
    let sys := nxt s auth
    let payerRaw := nxt s sys
    let payer := if s.mem payerRaw = ABI.nonDupMarker then payerRaw else auth
    5 ≤ n ∧ s.mem a0 = ABI.nonDupMarker ∧ s.mem entry = ABI.nonDupMarker ∧
      s.mem auth = ABI.nonDupMarker ∧ s.mem sys = ABI.nonDupMarker ∧
      (s.mem payerRaw = ABI.nonDupMarker ∨ s.mem payerRaw = 2) ∧
      s.readU64 (sys + 8 + 0) = 0 ∧ s.readU64 (sys + 8 + 8) = 0 ∧ s.readU64 (sys + 8 + 16) = 0 ∧
      s.readU64 (sys + 8 + 24) = 0 ∧
      ConfigOk s a0 progId ∧ s.readU8 (auth + 1) ≠ 0 ∧ keyEq s (a0 + 88 + 48) (auth + 8) = true ∧
      s.readU8 (entry + 2) ≠ 0 ∧
      (keyEq s (entry + 40) progId = false →
        s.readU8 (payer + 1) ≠ 0 ∧ s.readU8 (payer + 2) ≠ 0 ∧ s.readU64 (entry + 80) = 0) := by
  intro entry auth sys payerRaw payer
  unfold handleSetWallet at h
  obtain ⟨hn, h⟩ := require_bind_ok h
  obtain ⟨_, h⟩ := require_bind_ok h
  simp only [nextCursor_bind] at h
  obtain ⟨hd0, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd1, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd2, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd3, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd4, h⟩ := resolveDup_bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have hs1 := (nw_checkSystemProg _).ok h1
  subst hs1
  obtain ⟨_, k0, k1, k2, k3⟩ := checkSystemProg_sound _ _ _ h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨hs2, hc, hsig, hauth⟩ := checkConfigAuthority_ok h2
  subst hs2
  loads at h
  obtain ⟨hw, h⟩ := require_bind_ok h
  refine ⟨by simpa using hn, hd0, hd1, hd2, hd3, hd4, k0, k1, k2, k3, hc, hsig, hauth,
    by simpa using hw, fun hown => ?_⟩
  -- the creation branch
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), ownerPtr_eq, hown] at h
  simp only [Bool.false_eq_true, ite_false] at h
  loads at h
  obtain ⟨hps, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hpw, h⟩ := require_bind_ok h
  obtain ⟨_, s3, h3, _⟩ := bind_ok h
  obtain ⟨_, _, he⟩ := requireEmptySystemAccount_ok h3
  exact ⟨by simpa using hps, by simpa using hpw, he⟩

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

theorem requireHookedMint_ok {m p : Ptr} {s t : SvmState} {u : Unit}
    (h : requireHookedMint m p s = .ok u t) :
    t = s ∧ (∃ off, findExtension m Token2022.extTransferHook Token2022.accountTypeMint 64 s =
        .ok off s ∧ off ≠ 0 ∧ keyEq s (m + 88 + off + 32) p = true) ∧
      s.readU8 (m + (88 + 45)) = 1 := by
  have ht := (nw_requireHookedMint m p).ok h
  subst ht
  unfold requireHookedMint at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  cases (nw_isToken2022 _).ok h1
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨off, s2, h2, h⟩ := bind_ok h
  cases (nw_findExtension _ _ _ _).ok h2
  obtain ⟨hoff, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hi, h⟩ := require_bind_ok h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), dataPtr_eq] at h
  obtain ⟨hk, _⟩ := require_ok h
  exact ⟨rfl, ⟨off, h2, by simpa using hoff, hk⟩, by simp only [beq_iff_eq] at hi; exact hi⟩

theorem requireMintAuthority_ok {m a : Ptr} {s t : SvmState} {u : Unit}
    (h : requireMintAuthority m a s = .ok u t) :
    t = s ∧ s.readU8 (a + 1) ≠ 0 ∧ s.readU32 (m + (88 + 0)) = 1 ∧
      keyEq s (m + 88 + 4) (a + 8) = true := by
  have ht := (nw_requireMintAuthority m a).ok h
  subst ht
  unfold requireMintAuthority at h
  loads at h
  obtain ⟨h1, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨h2, h⟩ := require_bind_ok h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), dataPtr_eq] at h
  obtain ⟨h3, _⟩ := require_ok h
  exact ⟨rfl, by simpa using h1, by simpa using h2, h3⟩

/-! ### InitializeExtraAccountMetaList -/

/-- **Initialize succeeds only if**: the five fixed accounts are full records and the payer is a
full record or the documented alias of the mint authority (index 2); the System program
account is the System program; the payer SIGNED and is writable; validation and config are
writable and still EMPTY System-owned accounts (no re-initialisation); the mint is an
initialised Token-2022 mint whose `TransferHook` extension names this program; and the mint
authority SIGNED and is the mint's `mint_authority` (`COption` tag 1). -/
theorem initialize_ok_requires (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleInitialize a0 n progId ixPtr ixLen s = .ok () s') :
    let mint := nxt s a0
    let mintAuth := nxt s mint
    let sys := nxt s mintAuth
    let config := nxt s sys
    let payerRaw := nxt s config
    let payer := if s.mem payerRaw = ABI.nonDupMarker then payerRaw else mintAuth
    6 ≤ n ∧ 50 ≤ ixLen ∧
      s.mem a0 = ABI.nonDupMarker ∧ s.mem mint = ABI.nonDupMarker ∧
      s.mem mintAuth = ABI.nonDupMarker ∧ s.mem sys = ABI.nonDupMarker ∧
      s.mem config = ABI.nonDupMarker ∧
      (s.mem payerRaw = ABI.nonDupMarker ∨ s.mem payerRaw = 2) ∧
      s.readU64 (sys + 8 + 0) = 0 ∧ s.readU64 (sys + 8 + 8) = 0 ∧ s.readU64 (sys + 8 + 16) = 0 ∧
      s.readU64 (sys + 8 + 24) = 0 ∧
      s.readU8 (payer + 1) ≠ 0 ∧ s.readU8 (payer + 2) ≠ 0 ∧
      s.readU8 (a0 + 2) ≠ 0 ∧ s.readU8 (config + 2) ≠ 0 ∧
      (∃ off, findExtension mint Token2022.extTransferHook Token2022.accountTypeMint 64 s =
        .ok off s ∧ off ≠ 0 ∧ keyEq s (mint + 88 + off + 32) progId = true) ∧
      s.readU8 (mint + (88 + 45)) = 1 ∧
      s.readU8 (mintAuth + 1) ≠ 0 ∧ s.readU32 (mint + (88 + 0)) = 1 ∧
      keyEq s (mint + 88 + 4) (mintAuth + 8) = true ∧
      s.readU64 (a0 + 80) = 0 ∧ s.readU64 (config + 80) = 0 := by
  intro mint mintAuth sys config payerRaw payer
  unfold handleInitialize at h
  obtain ⟨hn, h⟩ := require_bind_ok h
  obtain ⟨hl, h⟩ := require_bind_ok h
  simp only [nextCursor_bind] at h
  obtain ⟨hd0, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd1, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd2, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd3, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd4, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd5, h⟩ := resolveDup_bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  cases (nw_checkSystemProg _).ok h1
  obtain ⟨_, k0, k1, k2, k3⟩ := checkSystemProg_sound _ _ _ h1
  loads at h
  obtain ⟨hps, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hpw, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hvw, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hcw, h⟩ := require_bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨hs2, hm, hinit⟩ := requireHookedMint_ok h2
  subst hs2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨hs3, hsig, htag, hkey⟩ := requireMintAuthority_ok h3
  subst hs3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨hs4, _, he0⟩ := requireEmptySystemAccount_ok h4
  subst hs4
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, _, he1⟩ := requireEmptySystemAccount_ok h5
  exact ⟨by simpa using hn, by simpa using hl, hd0, hd1, hd2, hd3, hd4, hd5, k0, k1, k2, k3,
    by simpa using hps, by simpa using hpw, by simpa using hvw, by simpa using hcw, hm, hinit,
    hsig, htag, hkey, he0, he1⟩

/-! ### UpdateExtraAccountMetaList -/

/-- **UpdateExtraAccountMetaList succeeds only if**: the five fixed accounts are full records
(the authority's duplicate is rejected with `MissingRequiredSignature`) and the payer is a full
record or the alias of the authority (index 2); the System program is the System program; the
payer SIGNED and is writable; validation and config are writable; the config is the hook's,
the authority SIGNED and is the config's authority; the config is bound to this mint (data
bytes 16..48 = mint key); and the validation account is the hook's well-formed list. -/
theorem updateList_ok_requires (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleUpdateList a0 n progId ixPtr ixLen s = .ok () s') :
    let mint := nxt s a0
    let auth := nxt s mint
    let sys := nxt s auth
    let config := nxt s sys
    let payerRaw := nxt s config
    let payer := if s.mem payerRaw = ABI.nonDupMarker then payerRaw else auth
    6 ≤ n ∧ 9 ≤ ixLen ∧
      s.mem a0 = ABI.nonDupMarker ∧ s.mem mint = ABI.nonDupMarker ∧
      s.mem auth = ABI.nonDupMarker ∧ s.mem sys = ABI.nonDupMarker ∧
      s.mem config = ABI.nonDupMarker ∧
      (s.mem payerRaw = ABI.nonDupMarker ∨ s.mem payerRaw = 2) ∧
      s.readU64 (sys + 8 + 0) = 0 ∧ s.readU64 (sys + 8 + 8) = 0 ∧ s.readU64 (sys + 8 + 16) = 0 ∧
      s.readU64 (sys + 8 + 24) = 0 ∧
      s.readU8 (payer + 1) ≠ 0 ∧ s.readU8 (payer + 2) ≠ 0 ∧
      s.readU8 (a0 + 2) ≠ 0 ∧ s.readU8 (config + 2) ≠ 0 ∧
      ConfigOk s config progId ∧ s.readU8 (auth + 1) ≠ 0 ∧
      keyEq s (config + 88 + 48) (auth + 8) = true ∧
      keyEq s (config + 88 + 16) (mint + 8) = true ∧
      keyEq s (a0 + 40) progId = true := by
  intro mint auth sys config payerRaw payer
  unfold handleUpdateList at h
  obtain ⟨hn, h⟩ := require_bind_ok h
  obtain ⟨hl, h⟩ := require_bind_ok h
  simp only [nextCursor_bind] at h
  obtain ⟨hd0, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd1, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd2, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd3, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd4, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd5, h⟩ := resolveDup_bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  cases (nw_checkSystemProg _).ok h1
  obtain ⟨_, k0, k1, k2, k3⟩ := checkSystemProg_sound _ _ _ h1
  loads at h
  obtain ⟨hps, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hpw, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hvw, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hcw, h⟩ := require_bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨hs2, hc, hsig, hauth⟩ := checkConfigAuthority_ok h2
  subst hs2
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), dataPtr_eq, keyPtr_eq] at h
  obtain ⟨hmint, h⟩ := require_bind_ok h
  obtain ⟨_, s3, h3, _⟩ := bind_ok h
  have hs3 := (nw_checkMetaListCount _ _).ok h3
  subst hs3
  unfold checkMetaListCount at h3
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), ownerPtr_eq] at h3
  obtain ⟨hown, _⟩ := require_bind_ok h3
  exact ⟨by simpa using hn, by simpa using hl, hd0, hd1, hd2, hd3, hd4, hd5, k0, k1, k2, k3,
    by simpa using hps, by simpa using hpw, by simpa using hvw, by simpa using hcw, hc, hsig, hauth,
    hmint, hown⟩

end HookVerif
