/-
  HookVerif.FxiwSetWalletOwned
  `SetWallet` on an entry the hook already owns: on success the entry was an 88-byte `"THWE"`
  entry at entry (the checks of `readEntry`).
-/
import HookVerif.CfSetWalletOwned

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

set_option maxHeartbeats 1000000 in
/-- **SetWallet, owned entry, success ⇒ the entry was a tagged 88-byte entry.** -/
theorem fxiw_setWallet_owned_entry (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s t : SvmState) (h : handleSetWallet a0 n progId ixPtr ixLen s = .ok () t)
    (hsp : s.stackSp = 0x200001000) (hown : keyEq s (nxt s a0 + 40) progId = true) :
    s.readU64 (nxt s a0 + 80) = ENTRY_SIZE ∧ s.readU32 (nxt s a0 + (88 + 0)) = ENTRY_MAGIC := by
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
  cases (nw_checkSystemProg _).ok h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  cases (nw_checkConfigAuthority _ _ _).ok h2
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), ownerPtr_eq, hown] at h
  simp only [ite_true] at h
  obtain ⟨st, s3, h3, h⟩ := bind_ok h
  obtain ⟨_, _, _, _, hE⟩ := readEntry_ok h3 (by rw [hsp]; decide) (by rw [hsp]; decide)
  obtain ⟨e1, e2, _, _⟩ := hE hown
  exact ⟨e1, e2⟩

end HookVerif
