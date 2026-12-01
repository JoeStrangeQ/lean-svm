/-
  HookVerif.ExecEntryChecks
  `Execute`, success, list of 3 metas: when the sender wallet entry is owned by the program, it
  passed `readEntry`'s checks (88 data bytes, `"THWE"` tag), read from the entry state. Same
  walk as `execute_ok_shape`, keeping the checks of the first `readEntry`.
-/
import HookVerif.ExecOkFrame

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

set_option maxHeartbeats 4000000 in
/-- **Execute ok, 3 metas, program-owned sender entry ⇒ size 88 and entry tag.** -/
theorem rb_execute_srcEntry_checks (a0 : AccountView) (n : UInt64) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) (s s' : SvmState) (h : handleExecute a0 n progId ix s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (hR : ExecRegions s a0 n progId)
    (hcnt : listCount s (execAccts s a0) = 3)
    (hown : keyEq s ((execAccts s a0).srcEntry + 40) progId = true) :
    s.readU64 ((execAccts s a0).srcEntry + 80) = ENTRY_SIZE ∧
      s.readU32 ((execAccts s a0).srcEntry + (88 + 0)) = ENTRY_MAGIC := by
  have Rsrc := hR.source
  have Rdst := hR.dest
  have Rmint := hR.mint
  have Rcfg := hR.config
  have Rprog := hR.prog
  simp only [execAccts] at Rdst Rmint Rcfg
  unfold handleExecute at h
  obtain ⟨hn, h⟩ := require_bind_ok h
  obtain ⟨amount, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs1, hamt, hix, hdisc⟩ := parseExecuteAmount_ok h1
  rw [hs1] at h
  try dsimp only at h
  simp only [nextCursor_bind] at h
  obtain ⟨hd0, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd1, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd4, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd5, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd2, h⟩ := resolveDup_bind_ok h
  try dsimp only at h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTokenAccountOfMint _ _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTokenAccountOfMint _ _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTransferring _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTransferring _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_checkConfig _ _) h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨count, s2, h2, h⟩ := bind_ok h
  obtain ⟨hs2, hcount, _⟩ := checkMetaListCount_ok h2
  rw [hs2] at h
  try dsimp only at h
  -- first stack write: `lit ← stackAlloc 24; writeValidationSeed lit`
  have h3 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned24] at h3
  try dsimp only at h3
  have hb24 : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 := sp_sub s.stackSp 24 (by somega)
  obtain ⟨_, s4, h4, h⟩ := bind_ok h3
  rw [writeValidationSeed_eq] at h4
  cases h4
  have ag4 : Agree s ((({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64
      (s.stackSp - 24 + 0) VALIDATION_SEED_W0).writeU64 (s.stackSp - 24 + 8) VALIDATION_SEED_W1
      |>.writeU64 (s.stackSp - 24 + 16) VALIDATION_SEED_W2) := by
    refine Agree.trans (t := { s with stackSp := s.stackSp - 24 }) (fun _ _ => rfl) ?_
    refine Agree.trans (agree_writeU64 _ _ _ ?h1)
      (Agree.trans (agree_writeU64 _ _ _ ?h2) (agree_writeU64 _ _ _ ?h3))
    all_goals addr_bounds
  -- `pdaMatches3` (136-byte stack buffer)
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨ag5, sp5⟩ := pdaMatches3_ok h5 (by
      show STACK_LO + 136 ≤ (s.stackSp - 24).toNat; rw [hb24]; somega) (by
      show (s.stackSp - 24).toNat ≤ STACK_HI; rw [hb24]; somega)
  have hsp5 : s5.stackSp.toNat = STACK_HI - 160 := by
    rw [sp5]; show (s.stackSp - 24).toNat - 136 = _; rw [hb24, hsp]; decide
  have ag := ag4.trans ag5
  obtain ⟨_, h⟩ := require_bind_ok h
  rw [bind_eq_of_ok (loadPolicyConfig_eq _ _), cfgOf_agree ag Rcfg] at h
  rw [bind_eq_of_ok (loadKey_eq _ _)] at h
  rw [bind_eq_of_ok (loadKey_eq _ _)] at h
  simp only [dataPtr_eq, ownerField_eq] at h
  rw [keyAt_agree ag (Rsrc.sub 120 32 (by decide)),
      keyAt_agree ag (Rdst.sub 120 32 (by decide))] at h
  try dsimp only at h
  have hc : count = listCount s (execAccts s a0) := hcount
  split at h
  · -- list shape 0: one meta
    next hc1 =>
    have hl : listCount s (execAccts s a0) = 1 := by rw [← hc]; simpa using hc1
    rw [hl] at hcnt; exact absurd hcnt (by decide)
  · -- list shape 1: three metas
    next hc1 =>
    obtain ⟨h3c, h⟩ := require_bind_ok h
    have h8 : 8 ≤ n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h3c; exact h3c.2
    have Rse := hR.srcEntry h8
    have Rde := hR.dstEntry h8
    have Rdr := hR.dstRaw h8
    simp only [execAccts] at Rse Rde Rdr
    rw [nextCursor_bind, nxt_agree ag (Rcfg.mono (by decide))] at h
    rw [nextCursor_bind, nxt_agree ag (Rse.mono (by decide))] at h
    obtain ⟨hse, h⟩ := requireNonDup_bind_ok h
    obtain ⟨hd7, h⟩ := resolveDup_bind_ok h
    rw [ag _ (Rdr.byte0 (by decide))] at h
    -- the two `readEntry` calls (stack-only writes, values read from entry memory)
    obtain ⟨r1, s6, h6, h⟩ := bind_ok h
    obtain ⟨_, _, _, _, hchk⟩ := readEntry_ok h6 (by rw [hsp5]; somega) (by rw [hsp5]; somega)
    have hk5 : keyEq s5 (nxt s (nxt s (nxt s (nxt s (nxt s (nxt s a0))))) + 40) progId = true := by
      rw [keyEq_agree ag (Rse.sub 40 32 (by decide)) Rprog]; exact hown
    obtain ⟨c1, c2, _⟩ := hchk hk5
    rw [readU64_agree ag (Rse.sub 80 8 (by decide))] at c1
    rw [readU32_agree ag (Rse.sub (88 + 0) 4 (by decide))] at c2
    exact ⟨c1, c2⟩

end HookVerif
