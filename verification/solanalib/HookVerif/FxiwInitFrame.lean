/-
  HookVerif.FxiwInitFrame
  `Initialize` success, memory level, with lean-svm's built-in CPI callee.
-/
import HookVerif.CfSetWalletNew
import HookVerif.ChecksPdaInit
import HookVerif.FxiwWriteConfig
import HookVerif.WriterFrame

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The validation-list writer changes only memory. -/
theorem fxiw_writer_fields (d : UInt64) (shape : UInt8) (S T : SvmState)
    (h : writeValidationList d shape S = .ok () T) :
    T.stackSp = S.stackSp ∧ SameEnv S T := by
  unfold writeValidationList writeMetaListHeader writeMetaSeeded seedLiteralHeader seedAccountKey
    seedAccountData metaEntry storeU8 storeU16 storeU32 storeU64 at h
  by_obtain ⟨-, ok_hs, hh1, b1, hs, g18⟩ := findPda_bind_ok g18 (by decide)
  have l1 := findBump_len 255 _ _ f1
  obtain ⟨-, ok_f2, hh2, b2, f2, g18⟩ := findPda_bind_ok g18 (by decide)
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
  obtain ⟨sp5a, sp5b, env5, -, -, -, -, fr5, -, -, len5, -, -, -, -, -⟩ :=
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
  obtain ⟨-, -, -, -, -, -, -, fr9, -, -, len9, -, -, -, -, -⟩ :=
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
  refine ⟨hsh, fun x hx q1 q2 q3 => (F4t x hx q1 q2 q3).trans (agS x hx), ?_, ?_, ?_, t0, t1, t2, t3,
    ?_, ?_, ?_, ?_⟩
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

end HookVerif
