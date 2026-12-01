/-
  HookVerif.ChecksOwner
  The owner half of `requireEmptySystemAccount`, exported: on success the accounts `Initialize`
  and `SetWallet` (new entry) create were owned by the System program at entry (all four owner
  words zero). `initialize_ok_requires` and `setWallet_ok_requires` export only data length 0.
-/
import HookVerif.Checks

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- Owner field of account `a` at entry is all zero (the System program's key). -/
def OwnerZero (s : SvmState) (a : AccountView) : Prop :=
  (s.readU64 (a + 40 + 0) ||| s.readU64 (a + 40 + 8) ||| s.readU64 (a + 40 + 16) |||
    s.readU64 (a + 40 + 24)) = 0

/-- **Initialize succeeds only if** the validation account (`a0`) and the config account were
owned by the System program at entry. -/
theorem initialize_ok_owner_system (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : handleInitialize a0 n progId ixPtr ixLen s = .ok () s') :
    OwnerZero s a0 ∧ OwnerZero s (nxt s (nxt s (nxt s (nxt s a0)))) := by
  unfold handleInitialize at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, h⟩ := require_bind_ok h
  simp only [nextCursor_bind] at h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := resolveDup_bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  cases (nw_checkSystemProg _).ok h1
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨hs2, _, _⟩ := requireHookedMint_ok h2
  subst hs2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨hs3, _, _, _⟩ := requireMintAuthority_ok h3
  subst hs3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨hs4, ho0, _⟩ := requireEmptySystemAccount_ok h4
  subst hs4
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, ho1, _⟩ := requireEmptySystemAccount_ok h5
  exact ⟨ho0, ho1⟩

/-- **SetWallet on an entry the hook does not own succeeds only if** the entry was owned by the
System program at entry. -/
theorem setWallet_new_ok_owner_system (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : handleSetWallet a0 n progId ixPtr ixLen s = .ok () s')
    (hown : keyEq s (nxt s a0 + 40) progId = false) : OwnerZero s (nxt s a0) := by
  unfold handleSetWallet at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, h⟩ := require_bind_ok h
  simp only [nextCursor_bind] at h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := resolveDup_bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have hs1 := (nw_checkSystemProg _).ok h1
  subst hs1
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨hs2, _, _, _⟩ := checkConfigAuthority_ok h2
  subst hs2
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), ownerPtr_eq, hown] at h
  simp only [Bool.false_eq_true, ite_false] at h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, s3, h3, _⟩ := bind_ok h
  obtain ⟨_, ho, _⟩ := requireEmptySystemAccount_ok h3
  exact ho

end HookVerif
