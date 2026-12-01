/-
  HookVerif.ChecksPdaWallet
  Item 2, address part, for `SetWallet`: when it creates an entry, the entry is at Solanalib's
  `findProgramAddressBytes` of `["wallet", mint, wallet]` (mint = config data bytes 16..48,
  wallet = instruction data bytes 8..40), all read at entry.
-/
import HookVerif.ChecksPda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (findProgramAddressBytes)

theorem agree_sp' (s : SvmState) (v : UInt64) : Agree s { s with stackSp := v } := fun _ _ => rfl

theorem aligned128 : ((128 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 128 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **SetWallet creates entries only at the derived address.** If `handleSetWallet` returns ok
and the entry account was not yet owned by the program, the entry's key is Solanalib's
`findProgramAddressBytes` of `["wallet", mint, wallet]` for this program. -/
theorem setWallet_ok_pda (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleSetWallet a0 n progId ixPtr ixLen s = .ok () s')
    (hsp : s.stackSp = 0x200001000) (hown : keyEq s (nxt s a0 + 40) progId = false)
    (Rmk : OffStackRange (a0 + 88 + 16) 32) (Rwk : OffStackRange (ixPtr + 8) 32)
    (Rprog : OffStackRange progId 32) (Re : OffStackRange (nxt s a0 + 8) 32) :
    ∃ bn, findProgramAddressBytes (primsOf s)
      [ascii "wallet", s.readBytes (a0 + 88 + 16) 32, s.readBytes (ixPtr + 8) 32]
      (s.readBytes progId 32) = some (s.readBytes (nxt s a0 + 8) 32, bn) := by
  unfold handleSetWallet at h
  obtain ⟨_, g1⟩ := require_bind_ok h
  clear h
  obtain ⟨_, g2⟩ := require_bind_ok g1
  clear g1
  simp only [nextCursor_bind] at g2
  obtain ⟨_, g3⟩ := requireNonDup_bind_ok g2
  clear g2
  obtain ⟨_, g4⟩ := requireNonDup_bind_ok g3
  clear g3
  obtain ⟨_, g5⟩ := requireNonDup_bind_ok g4
  clear g4
  obtain ⟨_, g6⟩ := requireNonDup_bind_ok g5
  clear g5
  obtain ⟨_, g7⟩ := resolveDup_bind_ok g6
  clear g6
  obtain ⟨_, s1, h1, g8⟩ := bind_ok g7
  clear g7
  cases (nw_checkSystemProg _).ok h1
  obtain ⟨_, s2, h2, g9⟩ := bind_ok g8
  clear g8
  cases (nw_checkConfigAuthority _ _ _).ok h2
  loads at g9
  obtain ⟨_, g10⟩ := require_bind_ok g9
  clear g9
  loads at g10
  obtain ⟨_, g11⟩ := require_bind_ok g10
  clear g10
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), ownerPtr_eq, hown] at g11
  simp only [Bool.false_eq_true, ite_false] at g11
  loads at g11
  obtain ⟨_, g12⟩ := require_bind_ok g11
  clear g11
  loads at g12
  obtain ⟨_, g13⟩ := require_bind_ok g12
  clear g12
  obtain ⟨_, s3, h3, g14⟩ := bind_ok g13
  clear g13
  cases (nw_requireEmptySystemAccount _).ok h3
  rw [stackAlloc_bind_eq] at g14

  rw [hsp] at g14
  simp only [UInt64.reduceAnd, UInt64.reduceSub, UInt64.reduceAdd] at g14
  rw [wallet_stores] at g14
  cases f : (walletBuf { s with stackSp := 0x200000F80 } (AccountView.dataPtr a0 + 16)
      (ixPtr + 8)).findBump 0x200000F80 3 progId 255 with
  | none => rw [findPda_bind_none (by decide) (walletBuf_lens _ _ _) f] at g14
            exact absurd g14 err_ne_ok
  | some x =>
  obtain ⟨hh, bb⟩ := x
  rw [findPda_bind_some (by decide) (walletBuf_lens _ _ _) f] at g14
  by_cases ke : keyEq (((walletBuf { s with stackSp := 0x200000F80 } (AccountView.dataPtr a0 + 16)
      (ixPtr + 8)).writeBytes 0x200000FC8 hh).writeU8 0x200000FE8 bb) 0x200000FC8
      (AccountView.keyPtr (nxt s a0)) = true
  case neg => rw [pubkeyEq_require_false ke] at g14; exact absurd g14 err_ne_ok
  exact wallet_core (s := s) (S0 := { s with stackSp := 0x200000F80 }) (agree_sp' s _) rfl f rfl ke
    Rmk Rwk Rprog Re

end HookVerif
