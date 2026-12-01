/-
  HookVerif.BrInitOwner
  `Initialize` success: the created list and config accounts are owned by the program id.
-/
import HookVerif.FxiwInitFrame

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **Initialize, success, owner bytes.** Same as `fxiw_initialize_ok_frame`, plus: the owner
fields of `V` and `Cg` are the program id at entry.

Original statement notes: Let `V = a0` be the validation
account, `M` the mint (account 1), `Cg` the config (account 4) and `P` the payer, and
`sh` the instruction's shape byte. If `handleInitialize` returns ok then, with the layout
hypotheses below:
* `sh` is 0 or 1;
* every byte off the stack outside `P`'s lamports, `[V + 40, V + 88 + listSize sh)` and
  `[Cg + 40, Cg + 184)` is as at entry;
* `V`'s data length is `listSize sh` and its data is `shapeBytes sh`;
* `Cg`'s data length is 96, its data starts with `"THCF"` and holds at 16..48 the mint key as
  read at entry. -/
theorem br_initialize_ok_owner (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s t : SvmState) (h : handleInitialize a0 n progId ixPtr ixLen s = .ok () t)
    (Cg P : UInt64) (hCg : nxt s (nxt s (nxt s (nxt s a0))) = Cg)
    (hP : (if s.mem (nxt s (nxt s (nxt s (nxt s (nxt s a0))))) = ABI.nonDupMarker then
      nxt s (nxt s (nxt s (nxt s (nxt s a0)))) else nxt s (nxt s a0)) = P)
    (hsp : s.stackSp = 0x200001000) (hcpi : s.cpiHandler = defaultCpiHandler)
    (RV : OffStackRange a0 210) (RC : OffStackRange Cg 185) (RP : OffStackRange P 96)
    (Rs : OffStackRange (nxt s (nxt s (nxt s a0)) + 8) 32) (Rprog : OffStackRange progId 32)
    (Rmk : OffStackRange (nxt s a0 + 8) 32)
    (DVC : CfDisj a0 209 Cg 184) (DVP : CfDisj (P + 72) 8 a0 209) (DCP : CfDisj (P + 72) 8 Cg 184)
    (Ds : CfDisj (nxt s (nxt s (nxt s a0)) + 8) 32 a0 209)
    (Dsc : CfDisj (nxt s (nxt s (nxt s a0)) + 8) 32 Cg 184)
    (Dsp : CfDisj (nxt s (nxt s (nxt s a0)) + 8) 32 (P + 72) 8)
    (Do : CfDisj progId 32 a0 209) (Doc : CfDisj progId 32 Cg 184)
    (Dop : CfDisj progId 32 (P + 72) 8)
    (Dm : CfDisj (nxt s a0 + 8) 32 a0 209) (Dmc : CfDisj (nxt s a0 + 8) 32 Cg 184)
    (Dmp : CfDisj (nxt s a0 + 8) 32 (P + 72) 8) :
    let sh := s.readU8 (ixPtr + 8)
    (sh = 0 ∨ sh = 1) ∧
      (∀ x : UInt64, OffStack x → (x.toNat < P.toNat + 72 ∨ P.toNat + 80 ≤ x.toNat) →
        (x.toNat < a0.toNat + 40 ∨ a0.toNat + 88 + (listSize sh).toNat ≤ x.toNat) →
        (x.toNat < Cg.toNat + 40 ∨ Cg.toNat + 184 ≤ x.toNat) → t.mem x = s.mem x) ∧
      t.readU64 (a0 + 80) = listSize sh ∧
      t.readBytes (a0 + 88) (listSize sh).toNat = shapeBytes sh ∧
      t.readU64 (Cg + 80) = CONFIG_SIZE ∧
      t.mem (Cg + 88) = 0x54 ∧ t.mem (Cg + 88 + 1) = 0x48 ∧ t.mem (Cg + 88 + 2) = 0x43 ∧
      t.mem (Cg + 88 + 3) = 0x46 ∧
      t.readU64 (Cg + 88 + 16) = s.readU64 (nxt s a0 + 8) ∧
      t.readU64 (Cg + 88 + 16 + 8) = s.readU64 (nxt s a0 + 8 + 8) ∧
      t.readU64 (Cg + 88 + 16 + 16) = s.readU64 (nxt s a0 + 8 + 16) ∧
      t.readU64 (Cg + 88 + 16 + 24) = s.readU64 (nxt s a0 + 8 + 24) ∧
      t.readU64 (a0 + 40) = s.readU64 progId ∧ t.readU64 (a0 + 40 + 8) = s.readU64 (progId + 8) ∧
      t.readU64 (a0 + 40 + 16) = s.readU64 (progId + 16) ∧
      t.readU64 (a0 + 40 + 24) = s.readU64 (progId + 24) ∧
      t.readU64 (Cg + 40) = s.readU64 progId ∧ t.readU64 (Cg + 40 + 8) = s.readU64 (progId + 8) ∧
      t.readU64 (Cg + 40 + 16) = s.readU64 (progId + 16) ∧
      t.readU64 (Cg + 40 + 24) = s.readU64 (progId + 24) := by
  intro sh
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
  obtain ⟨_, k0, k1, k2, k3⟩ := checkSystemProg_sound _ _ _ h1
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
  obtain ⟨hshape, g18⟩ := require_bind_ok g17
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
  have l2 := findBump_len 255 _ _ f2
  generalize hS2 : (((((initSeeds { s with stackSp := 0x200000EC0 }
      (AccountView.keyPtr (nxt s a0))).writeBytes 0x200000F40 hh1).writeU8 0x200000F60 b1).writeBytes
      0x200000F68 hh2).writeU8 0x200000F88 b2) = S2 at g18
  by_cases kv : keyEq S2 0x200000F40 (AccountView.keyPtr a0) = true
  case neg => rw [pubkeyEq_require_false kv] at g18; exact absurd g18 err_ne_ok
  rw [pubkeyEq_require_true kv] at g18
  by_cases kc : keyEq S2 0x200000F68
      (AccountView.keyPtr (nxt s (nxt s (nxt s (nxt s a0))))) = true
  case neg => rw [pubkeyEq_require_false kc] at g18; exact absurd g18 err_ne_ok
  rw [pubkeyEq_require_true kc] at g18
  clear kv kc f1 f2
  -- the shape
  have hsh : sh = 0 ∨ sh = 1 := by
    have h1 : sh ≤ 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape; exact hshape.1
    have h2 := UInt8.le_iff_toNat_le.mp h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with e | e
    · left; exact UInt8.toNat_inj.mp e
    · right; exact UInt8.toNat_inj.mp e
  have hL : (listSize sh).toNat ≤ 121 := by rcases hsh with e | e <;> rw [e] <;> decide
  have hL0 : 51 ≤ (listSize sh).toNat := by rcases hsh with e | e <;> rw [e] <;> decide
  -- entry stack state
  have ag2 : Agree s S2 := by
    rw [← hS2]
    exact (((agree_sp' s _).trans (initSeeds_agree _ _)).trans
      (agree_after_find _ 0x200000F40 hh1 b1 l1 (by decide))).trans
      (agree_after_find _ 0x200000F68 hh2 b2 l2 (by decide))
  have env2 : SameEnv s S2 := by
    rw [← hS2]
    exact ((((show SameEnv s (initSeeds { s with stackSp := 0x200000EC0 }
      (AccountView.keyPtr (nxt s a0))) from ⟨rfl, rfl, rfl⟩).trans (writeBytes_env _ _ _)).trans
      (fxiw_env_u8 _ _ _)).trans (writeBytes_env _ _ _)).trans (fxiw_env_u8 _ _ _)
  have sp2 : S2.stackSp = 0x200000EC0 := by
    rw [← hS2]
    simp only [SvmState.writeU8]
    rw [writeBytes_stackSp]
    simp only [SvmState.writeU8]
    rw [writeBytes_stackSp]; rfl
  clear hS2
  rw [hP, hCg] at g18
  -- layout in `Nat` form
  simp only [CfDisj, OffStackRange, STACK_HI] at RV RC RP Rs Rprog Rmk DVC DVP DCP Ds Dsc Dsp Do Doc Dop Dm Dmc Dmp
  have ad : ∀ (q : UInt64) (j : Nat), j ≤ 200 → q.toNat + j < 2 ^ 64 →
      (q + UInt64.ofNat j).toNat = q.toNat + j := by
    intro q j hj hq; simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (a := j) (by omega)]; omega
  have eP72 := ad P 72 (by decide) (by omega)
  simp only [UInt64.reduceOfNat] at eP72
  rw [eP72] at DVP DCP Dsp Dop Dmp
  generalize hK : nxt s (nxt s (nxt s a0)) + 8 = K at Rs Ds Dsc Dsp k0 k1 k2 k3
  generalize hM : nxt s a0 + 8 = MK at Rmk Dm Dmc Dmp
  simp only [keyPtr_eq] at k0 k1 k2 k3
  -- getRent (list)
  obtain ⟨rentV, S3, hr1, ga⟩ := bind_ok g18
  clear g18
  obtain ⟨-, -, -, -, -, -, ag3⟩ := getRentExemptMinimum_ok hr1
    (by rw [sp2]; decide) (by rw [sp2]; decide)
  have env3 : SameEnv S2 S3 := (env_getRentExemptMinimum _).prop _ _ _ hr1
  have sp3 : S3.stackSp = 0x200000EA8 := by
    apply UInt64.toNat_inj.mp; rw [getRentExemptMinimum_sp hr1, sp2]; rfl
  rw [cf_signerFor_bind] at ga
  generalize hS4 : (S3.writeU64 (8589938576 + 0) 8589938392).writeU64 (8589938576 + 8) 3 = S4 at ga
  have ag4 : Agree S3 S4 := by
    rw [← hS4]; intro x hx
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    simp only [UInt64.reduceAdd]
    memsimp
  have sp4 : S4.stackSp = 0x200000EA8 := by rw [← hS4]; exact sp3
  have env4 : SameEnv s S4 := by
    have := env2.trans env3; rw [← hS4]; exact this
  have agS : Agree s S4 := (ag2.trans ag3).trans ag4
  clear hS4 hr1
  have hsys : CfSysKey S4.mem K := by
    have o : ∀ j : UInt64, j.toNat ≤ 24 → OffStackRange (K + j) 8 := by
      intro j hj; simp only [OffStackRange, STACK_HI, UInt64.toNat_add]; omega
    have o0 := o 0 (by decide); simp only [UInt64.add_zero] at o0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [memReadU64_eq]
    · rw [readU64_agree agS o0, ← hK]; simpa using k0
    · rw [readU64_agree agS (o 8 (by decide)), ← hK]; exact k1
    · rw [readU64_agree agS (o 16 (by decide)), ← hK]; exact k2
    · rw [readU64_agree agS (o 24 (by decide)), ← hK]; exact k3
  have e40 := ad a0 40 (by decide) (by omega)
  have c40 := ad Cg 40 (by decide) (by omega)
  simp only [UInt64.reduceOfNat] at e40 c40
  -- create the validation account
  obtain ⟨_, S5, h5, gb⟩ := bind_ok ga
  clear ga
  obtain ⟨sp5a, sp5b, env5, -, -, -, -, fr5, -, -, len5, -, oa0, oa1, oa2, oa3⟩ :=
    cf_createPda_ok _ P a0 (listSize sh) rentV progId 8589938576 S4 S5 (env4.1.trans hcpi)
      (by rw [sp4]; decide) (by rw [sp4]; decide)
      (by simp only [OffStackRange, STACK_HI]; omega) (by simp only [OffStackRange, STACK_HI]; omega)
      (by omega) (by rw [hK]; simp only [OffStackRange, STACK_HI]; omega) (by rw [hK]; exact hsys)
      (by simp only [OffStackRange, STACK_HI]; omega)
      (by rw [hK]; simp only [CfDisj]; rw [e40]; omega)
      (by simp only [CfDisj]; rw [e40]; omega)
      (by simp only [CfDisj]; rw [eP72]; omega)
      (by rw [hK]; simp only [CfDisj]; rw [eP72]; omega)
      (by simp only [CfDisj]; rw [eP72]; omega) h5
  clear h5
  rw [sp4] at sp5a sp5b
  simp only [UInt64.reduceToNat] at sp5a sp5b
  -- write the list
  obtain ⟨_, S6, h6, gc⟩ := bind_ok gb
  clear gb
  have e88 := ad a0 88 (by decide) (by omega)
  simp only [UInt64.reduceOfNat] at e88
  obtain ⟨T6, hT6, rb6, fr6⟩ := writeValidationList_any_frame (a0 + 88) sh hsh S5 (by rw [e88]; omega)
  have h6' := hT6.symm.trans h6
  injection h6' with _ e6
  subst e6
  clear h6
  obtain ⟨sp6, env6⟩ := fxiw_writer_fields _ _ _ _ hT6
  clear hT6
  -- getRent (config)
  obtain ⟨rentC, S7, hr2, gd⟩ := bind_ok gc
  clear gc
  have b6 : STACK_LO + 480 + 24 ≤ T6.stackSp.toNat := by
    rw [sp6]; simp only [STACK_LO]; omega
  have b6' : T6.stackSp.toNat ≤ STACK_HI := by
    rw [sp6]; simp only [STACK_HI]; omega
  obtain ⟨-, -, -, -, -, -, ag7⟩ := getRentExemptMinimum_ok hr2 (by omega) b6'
  have env7 : SameEnv T6 S7 := (env_getRentExemptMinimum _).prop _ _ _ hr2
  have sp7 : S7.stackSp.toNat = T6.stackSp.toNat - 24 := by
    rw [getRentExemptMinimum_sp hr2]; exact sp_sub _ 24 (by simp only [UInt64.reduceToNat]; omega)
  clear hr2
  rw [cf_signerFor_bind] at gd
  generalize hS8 : (S7.writeU64 (8589938592 + 0) 8589938448).writeU64 (8589938592 + 8) 3 = S8 at gd
  have ag8 : Agree S7 S8 := by
    rw [← hS8]; intro x hx
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    simp only [UInt64.reduceAdd]
    memsimp
  have sp8 : S8.stackSp = S7.stackSp := by rw [← hS8]; rfl
  have env8 : SameEnv S7 S8 := by rw [← hS8]; exact ⟨rfl, rfl, rfl⟩
  clear hS8
  -- frame from `S4` to `S8`
  have F48 : ∀ x : UInt64, OffStack x → (x.toNat < P.toNat + 72 ∨ P.toNat + 80 ≤ x.toNat) →
      (x.toNat < a0.toNat + 40 ∨ a0.toNat + 88 + (listSize sh).toNat ≤ x.toNat) →
      S8.mem x = S4.mem x := by
    intro x hx q1 q2
    rw [ag8 x hx, ag7 x hx, fr6 x (by rw [e88]; omega)]
    exact fr5 x hx q1 q2
  have hsys8 : CfSysKey S8.mem K := cf_sysKey_frame hsys (by omega)
    (fun x h1 h2 => F48 x (Or.inr (by simp only [STACK_HI]; omega)) (by omega) (by omega))
  -- create the config account
  obtain ⟨_, S9, h9, ge⟩ := bind_ok gd
  clear gd
  have env48 : SameEnv S4 S8 := ((env5.trans env6).trans env7).trans env8
  obtain ⟨-, -, -, -, -, -, -, fr9, -, -, len9, -, oc0, oc1, oc2, oc3⟩ :=
    cf_createPda_ok _ P Cg CONFIG_SIZE rentC progId 8589938592 S8 S9
      ((env4.trans env48).1.trans hcpi)
      (by rw [sp8, sp7, sp6]; simp only [STACK_LO]; omega)
      (by rw [sp8, sp7, sp6]; simp only [STACK_HI]; omega)
      (by simp only [OffStackRange, STACK_HI]; omega) (by simp only [OffStackRange, STACK_HI]; omega)
      (by simp only [CONFIG_SIZE, UInt64.reduceToNat]; omega)
      (by rw [hK]; simp only [OffStackRange, STACK_HI]; omega) (by rw [hK]; exact hsys8)
      (by simp only [OffStackRange, STACK_HI]; omega)
      (by rw [hK]; simp only [CfDisj, CONFIG_SIZE, UInt64.reduceToNat]; rw [c40]; omega)
      (by simp only [CfDisj, CONFIG_SIZE, UInt64.reduceToNat]; rw [c40]; omega)
      (by simp only [CfDisj, CONFIG_SIZE, UInt64.reduceToNat]; rw [eP72]; omega)
      (by rw [hK]; simp only [CfDisj]; rw [eP72]; omega)
      (by simp only [CfDisj]; rw [eP72]; omega) h9
  clear h9
  -- write the config
  rw [loadU8_bind, loadU8_bind, dataPtr_eq] at ge
  have c88 := ad Cg 88 (by decide) (by omega)
  simp only [UInt64.reduceOfNat] at c88
  obtain ⟨frT, t0, t1, t2, t3, m0, m1, m2, m3⟩ :=
    fxiw_writeConfig (Cg + 88) (nxt s a0 + 8) _ _ _ _ _ _ S9 t (by rw [c88]; omega)
      (by rw [hM]; omega) (by rw [hM, c88]; omega) ge
  clear ge
  -- frame from `S4` to `t`
  have F4t : ∀ x : UInt64, OffStack x → (x.toNat < P.toNat + 72 ∨ P.toNat + 80 ≤ x.toNat) →
      (x.toNat < a0.toNat + 40 ∨ a0.toNat + 88 + (listSize sh).toNat ≤ x.toNat) →
      (x.toNat < Cg.toNat + 40 ∨ Cg.toNat + 184 ≤ x.toNat) → t.mem x = S4.mem x := by
    intro x hx q1 q2 q3
    rw [frT x (by rw [c88]; omega), fr9 x hx q1 (by simp only [CONFIG_SIZE, UInt64.reduceToNat]; omega)]
    exact F48 x hx q1 q2
  have Rm4 : ∀ j : UInt64, j.toNat ≤ 24 → (MK + j).toNat = MK.toNat + j.toNat := by
    intro j hj; simp only [UInt64.toNat_add]; omega
  have mk : ∀ j : UInt64, j.toNat ≤ 24 → S9.readU64 (MK + j) = s.readU64 (MK + j) := by
    intro j hj
    have e := Rm4 j hj
    rw [← readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩]
    exact readU64_congr (by omega) (fun x h1 h2 => by
      have hx : OffStack x := Or.inr (by simp only [STACK_HI]; omega)
      rw [fr9 x hx (by omega) (by simp only [CONFIG_SIZE, UInt64.reduceToNat]; omega)]
      exact F48 x hx (by omega) (by omega))
  have mk0 := mk 0 (by decide)
  simp only [UInt64.add_zero] at mk0
  -- program id: unchanged from `s` to `S8`
  have pid : ∀ j : UInt64, j.toNat ≤ 24 → S8.readU64 (progId + j) = s.readU64 (progId + j) := by
    intro j hj
    have e : (progId + j).toNat = progId.toNat + j.toNat := by simp only [UInt64.toNat_add]; omega
    rw [← readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩]
    exact readU64_congr (by omega) (fun x h1 h2 => by
      have hx : OffStack x := Or.inr (by simp only [STACK_HI]; omega)
      exact F48 x hx (by omega) (by omega))
  have pid4 : ∀ j : UInt64, j.toNat ≤ 24 → S4.readU64 (progId + j) = s.readU64 (progId + j) := by
    intro j hj
    have e : (progId + j).toNat = progId.toNat + j.toNat := by simp only [UInt64.toNat_add]; omega
    exact readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩
  have p0 := pid 0 (by decide); have p40 := pid4 0 (by decide)
  simp only [UInt64.add_zero] at p0 p40
  -- `V`'s owner: from `S5` to `t`
  have vo : ∀ j : UInt64, j.toNat ≤ 24 → t.readU64 (a0 + 40 + j) = S5.readU64 (a0 + 40 + j) := by
    intro j hj
    have e : (a0 + 40 + j).toNat = a0.toNat + 40 + j.toNat := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    exact readU64_congr (by omega) (fun x h1 h2 => by
      have hx : OffStack x := Or.inr (by simp only [STACK_HI]; omega)
      rw [frT x (by rw [c88]; omega),
        fr9 x hx (by omega) (by simp only [CONFIG_SIZE, UInt64.reduceToNat]; omega), ag8 x hx,
        ag7 x hx, fr6 x (by rw [e88]; omega)])
  have co : ∀ j : UInt64, j.toNat ≤ 24 → t.readU64 (Cg + 40 + j) = S9.readU64 (Cg + 40 + j) := by
    intro j hj
    have e : (Cg + 40 + j).toNat = Cg.toNat + 40 + j.toNat := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    exact readU64_congr (by omega) (fun x h1 h2 => frT x (by rw [c88]; omega))
  have vo0 := vo 0 (by decide); have co0 := co 0 (by decide)
  simp only [UInt64.add_zero] at vo0 co0
  refine ⟨hsh, fun x hx q1 q2 q3 => (F4t x hx q1 q2 q3).trans (agS x hx), ?_, ?_, ?_, t0, t1, t2, t3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e80 := ad a0 80 (by decide) (by omega)
    simp only [UInt64.reduceOfNat] at e80
    rw [← len5]
    exact readU64_congr (by omega) (fun x h1 h2 => by
      have hx : OffStack x := Or.inr (by simp only [STACK_HI]; omega)
      rw [frT x (by rw [c88]; omega),
        fr9 x hx (by omega) (by simp only [CONFIG_SIZE, UInt64.reduceToNat]; omega), ag8 x hx,
        ag7 x hx, fr6 x (by rw [e88]; omega)])
  · rw [← rb6]
    exact readBytes_congr (by omega) (fun x h1 h2 => by
      have hx : OffStack x := Or.inr (by simp only [STACK_HI]; omega)
      rw [frT x (by rw [c88]; omega),
        fr9 x hx (by omega) (by simp only [CONFIG_SIZE, UInt64.reduceToNat]; omega), ag8 x hx,
        ag7 x hx])
  · have e80 := ad Cg 80 (by decide) (by omega)
    simp only [UInt64.reduceOfNat] at e80
    rw [← len9]
    exact readU64_congr (by omega) (fun x h1 h2 => frT x (by rw [c88]; omega))
  · rw [m0, hM, mk0]
  · rw [m1, hM]; exact mk 8 (by decide)
  · rw [m2, hM]; exact mk 16 (by decide)
  · rw [m3, hM]; exact mk 24 (by decide)
  · rw [vo0, oa0, p40]
  · rw [vo 8 (by decide), oa1]; exact pid4 8 (by decide)
  · rw [vo 16 (by decide), oa2]; exact pid4 16 (by decide)
  · rw [vo 24 (by decide), oa3]; exact pid4 24 (by decide)
  · rw [co0, oc0, p0]
  · rw [co 8 (by decide), oc1]; exact pid 8 (by decide)
  · rw [co 16 (by decide), oc2]; exact pid 16 (by decide)
  · rw [co 24 (by decide), oc3]; exact pid 24 (by decide)

end HookVerif
