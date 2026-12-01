/-
  HookVerif.ChecksPdaInit
  Item 2, address part, for `InitializeExtraAccountMetaList`.
-/
import HookVerif.ChecksPda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (findProgramAddressBytes)

theorem agree_sp (s : SvmState) (v : UInt64) : Agree s { s with stackSp := v } := fun _ _ => rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Initialize succeeds only at the derived addresses.** If `InitializeExtraAccountMetaList`
returns ok, the validation account's key is Solanalib's `findProgramAddressBytes` of
`["extra-account-metas", mint]` and the config account's key is that of `["config", mint]`, both
for this program id, with lean-svm's SHA-256 and the state's curve oracle. All bytes are read
from the ENTRY state. Assumptions: the stack pointer is at the top of the frame, and the four
keys read lie off the stack (true for the input region, see `HookVerif.Bridge`). -/
theorem initialize_ok_pda (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleInitialize a0 n progId ixPtr ixLen s = .ok () s')
    (hsp : s.stackSp = 0x200001000)
    (Rv : OffStackRange (a0 + 8) 32) (Rmk : OffStackRange (nxt s a0 + 8) 32)
    (Rc : OffStackRange (nxt s (nxt s (nxt s (nxt s a0))) + 8) 32)
    (Rprog : OffStackRange progId 32) :
    (∃ bv, findProgramAddressBytes (primsOf s)
        [ascii "extra-account-metas", s.readBytes (nxt s a0 + 8) 32] (s.readBytes progId 32) =
      some (s.readBytes (a0 + 8) 32, bv)) ∧
    (∃ bc, findProgramAddressBytes (primsOf s) [ascii "config", s.readBytes (nxt s a0 + 8) 32]
        (s.readBytes progId 32) =
      some (s.readBytes (nxt s (nxt s (nxt s (nxt s a0))) + 8) 32, bc)) := by
  unfold handleInitialize at h
  obtain ⟨hn, g1⟩ := require_bind_ok h
  clear h
  obtain ⟨hl, g2⟩ := require_bind_ok g1
  clear g1
  simp only [nextCursor_bind] at g2
  obtain ⟨hd0, g3⟩ := requireNonDup_bind_ok g2
  clear g2
  obtain ⟨hd1, g4⟩ := requireNonDup_bind_ok g3
  clear g3
  obtain ⟨hd2, g5⟩ := requireNonDup_bind_ok g4
  clear g4
  obtain ⟨hd3, g6⟩ := requireNonDup_bind_ok g5
  clear g5
  obtain ⟨hd4, g7⟩ := requireNonDup_bind_ok g6
  clear g6
  obtain ⟨hd5, g8⟩ := resolveDup_bind_ok g7
  clear g7
  obtain ⟨_, s1, h1, g9⟩ := bind_ok g8
  clear g8
  cases (nw_checkSystemProg _).ok h1
  loads at g9
  obtain ⟨_, g10⟩ := require_bind_ok g9
  clear g9
  loads at g10
  obtain ⟨_, g11⟩ := require_bind_ok g10
  clear g10
  loads at g11
  obtain ⟨_, g12⟩ := require_bind_ok g11
  clear g11
  loads at g12
  obtain ⟨_, g13⟩ := require_bind_ok g12
  clear g12
  obtain ⟨_, s2, h2, g14⟩ := bind_ok g13
  clear g13
  cases (nw_requireHookedMint _ _).ok h2
  obtain ⟨_, s3, h3, g15⟩ := bind_ok g14
  clear g14
  cases (nw_requireMintAuthority _ _).ok h3
  obtain ⟨_, s4, h4, g16⟩ := bind_ok g15
  clear g15
  cases (nw_requireEmptySystemAccount _).ok h4
  obtain ⟨_, s5, h5, g17⟩ := bind_ok g16
  clear g16
  cases (nw_requireEmptySystemAccount _).ok h5
  rw [loadU8_bind] at g17
  rw [loadU8_bind] at g17
  obtain ⟨_, g18⟩ := require_bind_ok g17
  clear g17
  rw [loadU64_bind] at g18
  rw [stackAlloc_bind_eq] at g18
  rw [hsp] at g18
  simp only [UInt64.reduceAnd, UInt64.reduceSub, UInt64.reduceAdd] at g18
  rw [init_stores] at g18
  cases f1 : (initSeeds { s with stackSp := 0x200000EC0 } (AccountView.keyPtr (nxt s a0))).findBump
      0x200000ED8 2 progId 255 with
  | none => rw [findPda_bind_none (by decide) (initSeeds_lensV _ _) f1] at g18; exact absurd g18 err_ne_ok
  | some x1 =>
  obtain ⟨hh1, b1⟩ := x1
  rw [findPda_bind_some (by decide) (initSeeds_lensV _ _) f1] at g18
  have l1 := findBump_len 255 _ _ f1
  cases f2 : (((initSeeds { s with stackSp := 0x200000EC0 } (AccountView.keyPtr (nxt s a0))).writeBytes
      0x200000F40 hh1).writeU8 0x200000F60 b1).findBump 0x200000F10 2 progId 255 with
  | none => rw [findPda_bind_none (by decide) (initSeeds_lensC _ _ _ _ l1) f2] at g18; exact absurd g18 err_ne_ok
  | some x2 =>
  obtain ⟨hh2, b2⟩ := x2
  rw [findPda_bind_some (by decide) (initSeeds_lensC _ _ _ _ l1) f2] at g18
  by_cases kv : keyEq (((((initSeeds { s with stackSp := 0x200000EC0 }
      (AccountView.keyPtr (nxt s a0))).writeBytes 0x200000F40 hh1).writeU8 0x200000F60 b1).writeBytes
      0x200000F68 hh2).writeU8 0x200000F88 b2) 0x200000F40 (AccountView.keyPtr a0) = true
  case neg => rw [pubkeyEq_require_false kv] at g18; exact absurd g18 err_ne_ok
  rw [pubkeyEq_require_true kv] at g18
  by_cases kc : keyEq (((((initSeeds { s with stackSp := 0x200000EC0 }
      (AccountView.keyPtr (nxt s a0))).writeBytes 0x200000F40 hh1).writeU8 0x200000F60 b1).writeBytes
      0x200000F68 hh2).writeU8 0x200000F88 b2) 0x200000F68
      (AccountView.keyPtr (nxt s (nxt s (nxt s (nxt s a0))))) = true
  case neg => rw [pubkeyEq_require_false kc] at g18; exact absurd g18 err_ne_ok
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := initSeeds_words { s with stackSp := 0x200000EC0 }
    (AccountView.keyPtr (nxt s a0))
  obtain ⟨lv, lc⟩ := initSeeds_lits { s with stackSp := 0x200000EC0 } (AccountView.keyPtr (nxt s a0))
  exact init_core (s := s) (S1 := initSeeds { s with stackSp := 0x200000EC0 }
    (AccountView.keyPtr (nxt s a0))) (mk := AccountView.keyPtr (nxt s a0)) (prog := progId)
    (v := AccountView.keyPtr a0) (c := AccountView.keyPtr (nxt s (nxt s (nxt s (nxt s a0)))))
    ((agree_sp s 0x200000EC0).trans (initSeeds_agree _ _)) (initSeeds_curve _ _) w0 w1 w2 w3 w4 w5
    w6 w7 lv lc (initSeeds_lensV _ _) f1 rfl (initSeeds_lensC _ _ _ _ l1) f2 rfl kv kc Rmk Rprog
    Rv Rc

end HookVerif
