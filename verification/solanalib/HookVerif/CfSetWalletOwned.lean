/-
  HookVerif.CfSetWalletOwned
  `SetWallet` on an entry the hook already owns, success side, memory level: off the stack the
  only byte that changes is the entry's flag byte (entry data byte 5), and it becomes the
  instruction's flag byte (instruction data byte 40). No CPI runs on this path.
-/
import HookVerif.ChecksPdaWallet

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

theorem cf_mem_writeU8_ne (s : SvmState) (p a : UInt64) (v : UInt8) (h : a ≠ p) :
    (s.writeU8 p v).mem a = s.mem a := by
  simp [SvmState.writeU8, h]

set_option maxHeartbeats 1000000 in
/-- **SetWallet, entry already owned by the hook, success.** Let `entry` be account 1. If the
entry's owner is `progId` at entry and `handleSetWallet` returns ok, then every byte off the stack
other than `entry + 93` (entry data byte 5, the flags) is as at entry, and that byte is the
instruction's byte 40. -/
theorem cf_setWallet_owned_ok_frame (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s t : SvmState) (h : handleSetWallet a0 n progId ixPtr ixLen s = .ok () t)
    (hsp : s.stackSp = 0x200001000) (hown : keyEq s (nxt s a0 + 40) progId = true) :
    (∀ x : UInt64, OffStack x → x ≠ nxt s a0 + (88 + 5) → t.mem x = s.mem x) ∧
      t.mem (nxt s a0 + (88 + 5)) = s.mem (ixPtr + 40) := by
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
  obtain ⟨ag, _, _, _, _⟩ := readEntry_ok h3 (by rw [hsp]; decide) (by rw [hsp]; decide)
  obtain ⟨_, h⟩ := require_bind_ok h
  have ht : t = s3.writeU8 (nxt s a0 + (88 + 5)) (s.readU8 (ixPtr + 40)) := by
    cases h; rfl
  subst ht
  refine ⟨fun x hx hne => ?_, ?_⟩
  · rw [cf_mem_writeU8_ne _ _ _ _ hne]; exact ag x hx
  · simp [SvmState.writeU8, SvmState.readU8]

end HookVerif
