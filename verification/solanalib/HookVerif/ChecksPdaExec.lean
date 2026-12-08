/-
  HookVerif.ChecksPdaExec
  Item 2/5, address part, for `Execute` and `UpdateExtraAccountMetaList`: the validation account
  they accept has the key `SHA-256("extra-account-metas" ‖ mint ‖ listBump ‖ program id ‖
  "ProgramDerivedAddress")`, all read from the ENTRY bytes (`listBump` is config data byte 6).
  With an off-curve result this is Solanalib's `create_program_address` (`binding_is_pda`).
-/
import HookVerif.PdaRead
import HookVerif.Checks

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- The 24-byte literal buffer at `0x200000FE8` after `writeValidationSeed`. -/
theorem validationSeed_bytes (S : SvmState) :
    (((S.writeU64 (0x200000FE8 + 0) VALIDATION_SEED_W0).writeU64 (0x200000FE8 + 8)
      VALIDATION_SEED_W1).writeU64 (0x200000FE8 + 16) VALIDATION_SEED_W2).readBytes 0x200000FE8
      (UInt64.toNat 19) = ascii "extra-account-metas" := by
  simp only [UInt64.reduceAdd, UInt64.reduceToNat, readBytes_succ, readBytes_zero,
    SvmState.readU8]
  memsimp
  decide

theorem misses_of_off {p : UInt64} {n : Nat} (h : OffStackRange p n) : Misses PM_LO PM_HI p n :=
  ⟨h.2, Or.inr (by unfold OffStackRange at h; simp only [PM_HI, STACK_HI] at h ⊢; omega)⟩

/-- The preimage of the validation address, read from memory. -/
def valPreimage (s : SvmState) (mint config progId : UInt64) : List UInt8 :=
  ascii "extra-account-metas" ++ s.readBytes (mint + 8) 32 ++ s.readBytes (config + 88 + 6) 1 ++
    s.readBytes progId 32 ++ pdaMarkerBytes

set_option maxHeartbeats 4000000 in
/-- **Execute accepts only the derived validation account.** If `handleExecute` returns ok,
the validation account's key (bytes read at entry) is the SHA-256 of
`"extra-account-metas" ‖ mint ‖ listBump ‖ program id ‖ "ProgramDerivedAddress"`, with `mint`,
`listBump` (config data byte 6) and the program id also read at entry. -/
theorem execute_ok_validation (a0 : AccountView) (n : UInt64) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) (s s' : SvmState) (h : handleExecute a0 n progId ix s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (hR : ExecRegions s a0 n progId)
    (Rval : OffStackRange ((execAccts s a0).validation + 8) 32)
    (Rmk : OffStackRange ((execAccts s a0).mint + 8) 32) :
    s.readBytes ((execAccts s a0).validation + 8) 32 =
      Sha256.hash (valPreimage s (execAccts s a0).mint (execAccts s a0).config progId) := by
  have Rcfg := hR.config
  have Rprog := hR.prog
  simp only [execAccts] at Rcfg Rval Rmk ⊢
  unfold handleExecute at h
  obtain ⟨hn, h⟩ := require_bind_ok h
  obtain ⟨amount, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs1, _, _, _⟩ := parseExecuteAmount_ok h1
  rw [hs1] at h
  try dsimp only at h
  simp only [nextCursor_bind] at h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := resolveDup_bind_ok h
  try dsimp only at h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTokenAccountOfMint _ _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTokenAccountOfMint _ _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTransferring _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTransferring _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_checkConfig _ _) h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨count, s2, h2, h⟩ := bind_ok h
  obtain ⟨hs2, _, _⟩ := checkMetaListCount_ok h2
  rw [hs2] at h
  try dsimp only at h
  have h3 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned24] at h3
  try dsimp only at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h3
  rw [writeValidationSeed_eq] at h4
  cases h4
  obtain ⟨b, s5, h5, h⟩ := bind_ok h
  obtain ⟨hb, _⟩ := require_bind_ok h
  subst hb
  have hsp0 : s.stackSp = 0x200001000 := UInt64.toNat_inj.mp (by rw [hsp]; rfl)
  rw [hsp0] at h5
  simp only [UInt64.reduceSub] at h5
  have Rb : OffStackRange ((nxt s (nxt s (nxt s (nxt s (nxt s a0))))) + 88 + 6) 1 :=
    (Rcfg.sub 88 96 (by decide)).sub 6 1 (by decide)
  have spec := pdaMatches3_spec h5 rfl ⟨by decide, Or.inr (by decide)⟩ (misses_of_off Rmk)
    (misses_of_off Rb) (misses_of_off Rprog) (misses_of_off Rval)
  have ag : Agree s ((({ s with stackSp := 0x200000FE8 } : SvmState).writeU64 (0x200000FE8 + 0)
      VALIDATION_SEED_W0).writeU64 (0x200000FE8 + 8) VALIDATION_SEED_W1 |>.writeU64
      (0x200000FE8 + 16) VALIDATION_SEED_W2) := by
    intro x hx
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    simp only [UInt64.reduceAdd]
    memsimp
  rw [validationSeed_bytes] at spec
  simp only [keyPtr_eq, dataPtr_eq] at spec
  rw [readBytes_agree ag Rval, readBytes_agree ag Rmk, readBytes_agree ag Rprog,
    readBytes_agree ag Rb] at spec
  rw [spec]
  simp only [valPreimage, UInt64.add_assoc, UInt64.reduceAdd]

set_option maxHeartbeats 4000000 in
/-- **UpdateExtraAccountMetaList accepts only the derived validation account**: on ok, the
validation account's key is the SHA-256 of `"extra-account-metas" ‖ mint ‖ listBump ‖ program id
‖ "ProgramDerivedAddress"`, with `listBump` read from the config (data byte 6), all at entry. -/
theorem updateList_ok_validation (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : handleUpdateList a0 n progId ixPtr ixLen s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (Rval : OffStackRange (a0 + 8) 32)
    (Rmk : OffStackRange (nxt s a0 + 8) 32)
    (Rcfg : OffStackRange (nxt s (nxt s (nxt s (nxt s a0)))) 96)
    (Rprog : OffStackRange progId 32) :
    s.readBytes (a0 + 8) 32 =
      Sha256.hash (valPreimage s (nxt s a0) (nxt s (nxt s (nxt s (nxt s a0)))) progId) := by
  unfold handleUpdateList at h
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
  cases (nw_checkConfigAuthority _ _ _).ok h2
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  cases (nw_checkMetaListCount _ _).ok h3
  have h3 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned24] at h3
  try dsimp only at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h3
  rw [writeValidationSeed_eq] at h4
  cases h4
  obtain ⟨b, s5, h5, h⟩ := bind_ok h
  obtain ⟨hb, _⟩ := require_bind_ok h
  subst hb
  have hsp0 : s.stackSp = 0x200001000 := UInt64.toNat_inj.mp (by rw [hsp]; rfl)
  rw [hsp0] at h5
  simp only [UInt64.reduceSub] at h5
  have Rb : OffStackRange ((nxt s (nxt s (nxt s (nxt s a0)))) + 88 + 6) 1 :=
    (Rcfg.sub 88 8 (by decide)).sub 6 1 (by decide)
  have spec := pdaMatches3_spec h5 rfl ⟨by decide, Or.inr (by decide)⟩ (misses_of_off Rmk)
    (misses_of_off Rb) (misses_of_off Rprog) (misses_of_off Rval)
  have ag : Agree s ((({ s with stackSp := 0x200000FE8 } : SvmState).writeU64 (0x200000FE8 + 0)
      VALIDATION_SEED_W0).writeU64 (0x200000FE8 + 8) VALIDATION_SEED_W1 |>.writeU64
      (0x200000FE8 + 16) VALIDATION_SEED_W2) := by
    intro x hx
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    simp only [UInt64.reduceAdd]
    memsimp
  rw [validationSeed_bytes] at spec
  simp only [keyPtr_eq, dataPtr_eq] at spec
  rw [readBytes_agree ag Rval, readBytes_agree ag Rmk, readBytes_agree ag Rprog,
    readBytes_agree ag Rb] at spec
  rw [spec]
  simp only [valPreimage, UInt64.add_assoc, UInt64.reduceAdd]

end HookVerif
