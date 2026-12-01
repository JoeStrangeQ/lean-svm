/-
  HookVerif.CfSetWalletNew
  `SetWallet` creating a new entry, success side, memory level, with lean-svm's built-in CPI
  callee: off the stack only the payer's lamports and the entry's owner, lamports, data length
  and 88 data bytes change, to exactly the values below.
-/
import HookVerif.CfEntryWrite
import HookVerif.ChecksPdaWallet

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- The payer `SetWallet` uses: account 4, or the authority (account 2) when account 4 is its
duplicate. -/
def cfSwPayer (s : SvmState) (a0 : UInt64) : UInt64 :=
  if s.mem (nxt s (nxt s (nxt s (nxt s a0)))) = ABI.nonDupMarker then
    nxt s (nxt s (nxt s (nxt s a0))) else nxt s (nxt s a0)

/-- The System program account `SetWallet` uses (account 3). -/
def cfSwSys (s : SvmState) (a0 : UInt64) : UInt64 := nxt s (nxt s (nxt s a0))

/-- The rent minimum `getRentExemptMinimum` computes from the state's Rent sysvar. -/
def cfRent (s : SvmState) (space : UInt64) : UInt64 :=
  rentExemptMinimumOf s.rentLamportsPerByte ((s.rentExemptionThreshold >>> 52) - 1023) space

theorem cf_signerFor_bind {β : Type} (sig arr n : UInt64) (f : Ptr → SolanaM β) (S : SvmState) :
    (signerFor sig arr n >>= f) S = f sig ((S.writeU64 (sig + 0) arr).writeU64 (sig + 8) n) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **SetWallet, new entry, success (built-in CPI callee).** Let `E` be account 1, `P` the payer,
`cur` the entry's lamports at entry and `rent` the live rent minimum for 88 bytes. If the entry is
not the hook's at entry and `handleSetWallet` returns ok then, with the layout hypotheses:
* every byte off the stack outside `P`'s lamports and `[E + 40, E + 176)` is as at entry;
* the entry's owner is the program id; its lamports are `rent` if `cur < rent`, else `cur`; the
  payer paid exactly `rent - cur` when `cur < rent` (and held that much), else nothing; its data
  length is 88;
* its data is `"THWE"`, (bump), the instruction's flag byte, two zero bytes, the config's mint
  (config data 16..48) and the instruction's wallet (instruction data 8..40) as read at entry,
  and 16 zero bytes. -/
theorem cf_setWallet_new_ok_frame (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s t : SvmState) (h : handleSetWallet a0 n progId ixPtr ixLen s = .ok () t)
    (E P : UInt64) (hE : nxt s a0 = E) (hP : cfSwPayer s a0 = P)
    (hsp : s.stackSp = 0x200001000) (hcpi : s.cpiHandler = defaultCpiHandler)
    (hown : keyEq s (E + 40) progId = false)
    (RE : OffStackRange E 177) (RP : OffStackRange P 96)
    (Rs : OffStackRange (cfSwSys s a0 + 8) 32) (Rprog : OffStackRange progId 32)
    (Rmk : OffStackRange (a0 + 88 + 16) 32) (Rwk : OffStackRange (ixPtr + 8) 32)
    (Dp : CfDisj (P + 72) 8 E 176) (Ds : CfDisj (cfSwSys s a0 + 8) 32 E 176)
    (Dsp : CfDisj (cfSwSys s a0 + 8) 32 (P + 72) 8)
    (Do : CfDisj progId 32 E 176) (Dop : CfDisj progId 32 (P + 72) 8)
    (Dm : CfDisj (a0 + 88 + 16) 32 E 176) (Dmp : CfDisj (a0 + 88 + 16) 32 (P + 72) 8)
    (Dw : CfDisj (ixPtr + 8) 32 E 176) (Dwp : CfDisj (ixPtr + 8) 32 (P + 72) 8) :
    let cur := s.readU64 (E + 72)
    let rent := cfRent s ENTRY_SIZE
    (∀ x : UInt64, OffStack x → (x.toNat < P.toNat + 72 ∨ P.toNat + 80 ≤ x.toNat) →
        (x.toNat < E.toNat + 40 ∨ E.toNat + 176 ≤ x.toNat) → t.mem x = s.mem x) ∧
      t.readU64 (E + 40) = s.readU64 progId ∧ t.readU64 (E + 40 + 8) = s.readU64 (progId + 8) ∧
      t.readU64 (E + 40 + 16) = s.readU64 (progId + 16) ∧
      t.readU64 (E + 40 + 24) = s.readU64 (progId + 24) ∧
      t.readU64 (E + 72) = (if cur < rent then rent else cur) ∧
      t.readU64 (P + 72) = (if cur < rent then s.readU64 (P + 72) - (rent - cur)
        else s.readU64 (P + 72)) ∧
      (cur < rent → rent - cur ≤ s.readU64 (P + 72)) ∧
      t.readU64 (E + 80) = ENTRY_SIZE ∧
      t.mem (E + 88) = 0x54 ∧ t.mem (E + 88 + 1) = 0x48 ∧ t.mem (E + 88 + 2) = 0x57 ∧
      t.mem (E + 88 + 3) = 0x45 ∧ t.mem (E + 88 + 5) = s.mem (ixPtr + 40) ∧
      t.mem (E + 88 + 6) = 0 ∧ t.mem (E + 88 + 7) = 0 ∧
      t.readU64 (E + 88 + 8) = s.readU64 (a0 + 88 + 16) ∧
      t.readU64 (E + 88 + 8 + 8) = s.readU64 (a0 + 88 + 16 + 8) ∧
      t.readU64 (E + 88 + 8 + 16) = s.readU64 (a0 + 88 + 16 + 16) ∧
      t.readU64 (E + 88 + 8 + 24) = s.readU64 (a0 + 88 + 16 + 24) ∧
      t.readU64 (E + 88 + 40) = s.readU64 (ixPtr + 8) ∧
      t.readU64 (E + 88 + 40 + 8) = s.readU64 (ixPtr + 8 + 8) ∧
      t.readU64 (E + 88 + 40 + 16) = s.readU64 (ixPtr + 8 + 16) ∧
      t.readU64 (E + 88 + 40 + 24) = s.readU64 (ixPtr + 8 + 24) ∧
      t.readU64 (E + 88 + 72) = 0 ∧ t.readU64 (E + 88 + 80) = 0 := by
  intro cur rent
  rw [← hE] at hown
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
  obtain ⟨_, k0, k1, k2, k3⟩ := checkSystemProg_sound _ _ _ h1
  cases (nw_checkSystemProg _).ok h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  cases (nw_checkConfigAuthority _ _ _).ok h2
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
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  cases (nw_requireEmptySystemAccount _).ok h3
  rw [stackAlloc_bind_eq, hsp] at h
  simp only [UInt64.reduceAnd, UInt64.reduceSub, UInt64.reduceAdd] at h
  rw [wallet_stores] at h
  cases f : (walletBuf { s with stackSp := 0x200000F80 } (AccountView.dataPtr a0 + 16)
      (ixPtr + 8)).findBump 0x200000F80 3 progId 255 with
  | none => rw [findPda_bind_none (by decide) (walletBuf_lens _ _ _) f] at h
            exact absurd h err_ne_ok
  | some x =>
  obtain ⟨hh, bb⟩ := x
  rw [findPda_bind_some (by decide) (walletBuf_lens _ _ _) f] at h
  have hl : hh.length = 32 := findBump_len _ _ _ f
  generalize hS2 : ((walletBuf { s with stackSp := 0x200000F80 } (AccountView.dataPtr a0 + 16)
      (ixPtr + 8)).writeBytes 0x200000FC8 hh).writeU8 0x200000FE8 bb = S2 at h
  have ag2 : Agree s S2 := by
    rw [← hS2]
    exact ((agree_sp' s _).trans (walletBuf_agree _ _ _)).trans
      (agree_after_find _ _ hh bb hl (by decide))
  have env2 : SameEnv s S2 := by
    rw [← hS2]
    exact (show SameEnv s (walletBuf { s with stackSp := 0x200000F80 } (AccountView.dataPtr a0 + 16)
      (ixPtr + 8)) from ⟨rfl, rfl, rfl⟩).trans ((writeBytes_env _ _ _).trans ⟨rfl, rfl, rfl⟩)
  have sp2 : S2.stackSp = 0x200000F80 := by
    rw [← hS2]; exact (writeBytes_stackSp _ _ _).trans rfl
  rw [show AccountView.keyPtr (nxt s a0) = nxt s a0 + 8 from rfl] at h
  rw [pubkeyEq_require_run] at h
  split at h
  rotate_left
  · exact absurd h err_ne_ok
  obtain ⟨rent', S3, hr, h⟩ := bind_ok h
  obtain ⟨hv, -, -, -, -, -, ag3⟩ := getRentExemptMinimum_ok hr
    (by rw [sp2]; decide) (by rw [sp2]; decide)
  have env3 : SameEnv S2 S3 := (env_getRentExemptMinimum _).prop _ _ _ hr
  have sp3 : S3.stackSp = 0x200000F68 := by
    apply UInt64.toNat_inj.mp; rw [getRentExemptMinimum_sp hr, sp2]; rfl
  rw [cf_signerFor_bind] at h
  generalize hS4 : (S3.writeU64 (0x200000F80 + 112 + 0) 0x200000F80).writeU64
      (0x200000F80 + 112 + 8) 4 = S4 at h
  have ag4 : Agree S3 S4 := by
    rw [← hS4]; intro x hx
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    simp only [UInt64.reduceAdd]
    memsimp
  have sp4 : S4.stackSp = 0x200000F68 := by rw [← hS4]; exact sp3
  have env4 : SameEnv s S4 := by
    have := env2.trans env3; rw [← hS4]; exact this
  have agS : Agree s S4 := (ag2.trans ag3).trans ag4
  have hv' : rent' = rent := by rw [hv, env2.2.1, env2.2.2]; rfl
  subst hv'
  obtain ⟨_, S5, h5, h6⟩ := bind_ok h
  -- the layout facts in usable form
  simp only [cfSwSys, CfDisj, OffStackRange, STACK_HI] at RE RP Rs Rprog Rmk Rwk Dp Ds Dsp Do Dop Dm Dmp Dw Dwp
  simp only [keyPtr_eq] at k0 k1 k2 k3
  generalize hK : nxt s (nxt s (nxt s a0)) + 8 = K at Rs Ds Dsp k0 k1 k2 k3
  have hsys : CfSysKey S4.mem K := by
    have o : ∀ j : UInt64, j.toNat ≤ 24 → OffStackRange (K + j) 8 := by
      intro j hj; simp only [OffStackRange, STACK_HI, UInt64.toNat_add]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [memReadU64_eq]
    · rw [readU64_agree agS (by simpa using o 0 (by decide))]; simpa using k0
    · rw [readU64_agree agS (o 8 (by decide))]; exact k1
    · rw [readU64_agree agS (o 16 (by decide))]; exact k2
    · rw [readU64_agree agS (o 24 (by decide))]; exact k3
  rw [show (S3.writeU64 (8589938672 + 0) 8589938560).writeU64 (8589938672 + 8) 4 = S4 from hS4]
    at h5
  simp only [cfSwPayer] at hP
  rw [hP, hE] at h5
  rw [hE] at h6
  have hKs : nxt s (nxt s E) + 8 = K := by rw [← hE]; exact hK
  have ad : ∀ (q : UInt64) (j : Nat), j ≤ 88 → q.toNat + j < 2 ^ 64 →
      (q + UInt64.ofNat j).toNat = q.toNat + j := by
    intro q j hj hq; simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (a := j) (by omega)]; omega
  have e40 := ad E 40 (by decide) (by omega)
  have ep := ad P 72 (by decide) (by omega)
  simp only [UInt64.reduceOfNat] at e40 ep
  rw [ep] at Dp Dsp Dop Dmp Dwp
  obtain ⟨-, -, -, -, -, -, hpay, fr5, l72, lpay, len, -, o0, o1, o2, o3⟩ :=
    cf_createPda_ok _ P E ENTRY_SIZE rent progId 8589938672 S4 S5 (env4.1.trans hcpi)
      (by rw [sp4]; decide) (by rw [sp4]; decide)
      (by simp only [OffStackRange, STACK_HI]; omega) (by simp only [OffStackRange, STACK_HI]; omega)
      (by simp only [ENTRY_SIZE, UInt64.reduceToNat]; omega)
      (by rw [hKs]; simp only [OffStackRange, STACK_HI]; omega) (by rw [hKs]; exact hsys)
      (by simp only [OffStackRange, STACK_HI]; omega)
      (by rw [hKs]; simp only [CfDisj, ENTRY_SIZE, UInt64.reduceToNat]; rw [e40]; omega)
      (by simp only [CfDisj, ENTRY_SIZE, UInt64.reduceToNat]; rw [e40]; omega)
      (by simp only [CfDisj, ENTRY_SIZE, UInt64.reduceToNat]; rw [ep]; omega)
      (by rw [hKs]; simp only [CfDisj]; rw [ep]; omega)
      (by simp only [CfDisj]; rw [ep]; omega) h5
  obtain ⟨frT, b0, b1, b2, b3, b5, b6, b7, m0, m1, m2, m3, w0, w1, w2, w3, z72, z80⟩ :=
    cf_entryWrite E (a0 + 88 + 16) (ixPtr + 8) 8589938632 (s.readU8 (ixPtr + 40)) S5 t
      (by omega) (by omega) (by omega) (by omega) (by omega) h6
  have ec : S4.readU64 (E + 72) = s.readU64 (E + 72) := by
    have := ad E 72 (by decide) (by omega); simp only [UInt64.reduceOfNat] at this
    exact readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩
  have ecp : S4.readU64 (P + 72) = s.readU64 (P + 72) :=
    readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩
  have g8 := ad progId 8 (by decide) (by omega)
  have g16 := ad progId 16 (by decide) (by omega)
  have g24 := ad progId 24 (by decide) (by omega)
  simp only [UInt64.reduceOfNat] at g8 g16 g24
  -- a `u64` read off the changed ranges is the entry value
  have back : ∀ (q : UInt64) (j : Nat), j ≤ 24 → STACK_HI ≤ q.toNat → q.toNat + 32 ≤ 2 ^ 64 →
      (q.toNat + 32 ≤ P.toNat + 72 ∨ P.toNat + 80 ≤ q.toNat) →
      (q.toNat + 32 ≤ E.toNat + 40 ∨ E.toNat + 176 ≤ q.toNat) →
      S5.readU64 (q + UInt64.ofNat j) = s.readU64 (q + UInt64.ofNat j) := by
    intro q j hj q1 q2 q3 q4
    have e := ad q j (by omega) (by omega)
    rw [cf_readU64_frame (s := S4) (by omega) (fun x h1 h2 => fr5 x (Or.inr (by
      simp only [STACK_HI] at q1 ⊢; omega)) (by omega)
      (by simp only [ENTRY_SIZE, UInt64.reduceToNat]; omega))]
    exact readU64_agree agS ⟨by simp only [STACK_HI] at q1 ⊢; omega, by omega⟩
  have fwd : ∀ (j : Nat), j ≤ 136 → t.readU64 (E + UInt64.ofNat j) = S5.readU64 (E + UInt64.ofNat j)
      ∨ 80 < j := by
    intro j hj
    by_cases hj' : j ≤ 80
    · left
      have e := ad E j (by omega) (by omega)
      exact cf_readU64_frame (by omega) (fun x h1 h2 => frT x (by omega))
    · right; omega
  have tE : ∀ (j : Nat), j ≤ 80 → t.readU64 (E + UInt64.ofNat j) = S5.readU64 (E + UInt64.ofNat j) :=
    fun j hj => (fwd j (by omega)).resolve_right (by omega)
  have pP : t.readU64 (P + 72) = S5.readU64 (P + 72) :=
    cf_readU64_frame (by omega) (fun x h1 h2 => frT x (by omega))
  have rs : ∀ q : UInt64, s.readU64 (q + UInt64.ofNat 0) = s.readU64 q := fun q => by simp
  have r5 : ∀ q : UInt64, S5.readU64 (q + UInt64.ofNat 0) = S5.readU64 q := fun q => by simp
  have Rg : STACK_HI ≤ progId.toNat := by simp only [STACK_HI]; omega
  have Rm : STACK_HI ≤ (a0 + 88 + 16).toNat := by simp only [STACK_HI]; omega
  have Rw : STACK_HI ≤ (ixPtr + 8).toNat := by simp only [STACK_HI]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, b0, b1, b2, b3, b5, b6, b7, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, z72, z80⟩
  · intro x hx q1 q2
    have hx' := hx
    simp only [OffStack, STACK_LO, STACK_HI] at hx'
    rw [frT x (by omega), fr5 x hx q1 (by simp only [ENTRY_SIZE, UInt64.reduceToNat]; omega)]
    exact agS x hx
  · rw [show E + 40 = E + UInt64.ofNat 40 from rfl, tE 40 (by decide),
      show E + UInt64.ofNat 40 = E + 40 from rfl, o0]
    exact readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩
  · rw [show E + 40 + 8 = E + UInt64.ofNat 48 by rw [UInt64.add_assoc]; rfl, tE 48 (by decide),
      show E + UInt64.ofNat 48 = E + 40 + 8 by rw [UInt64.add_assoc]; rfl, o1]
    exact readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩
  · rw [show E + 40 + 16 = E + UInt64.ofNat 56 by rw [UInt64.add_assoc]; rfl, tE 56 (by decide),
      show E + UInt64.ofNat 56 = E + 40 + 16 by rw [UInt64.add_assoc]; rfl, o2]
    exact readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩
  · rw [show E + 40 + 24 = E + UInt64.ofNat 64 by rw [UInt64.add_assoc]; rfl, tE 64 (by decide),
      show E + UInt64.ofNat 64 = E + 40 + 24 by rw [UInt64.add_assoc]; rfl, o3]
    exact readU64_agree agS ⟨by simp only [STACK_HI]; omega, by omega⟩
  · rw [show E + 72 = E + UInt64.ofNat 72 from rfl, tE 72 (by decide),
      show E + UInt64.ofNat 72 = E + 72 from rfl, l72, ec]
  · rw [pP, lpay, ec, ecp]
  · intro hlt; have := hpay (by rw [ec]; exact hlt); rw [ec, ecp] at this; exact this
  · rw [show E + 80 = E + UInt64.ofNat 80 from rfl, tE 80 (by decide)]; exact len
  · rw [m0, ← r5, ← rs, back _ _ (by decide) Rm (by omega) (by omega) (by omega)]
  · rw [m1, show a0 + 88 + 16 + 8 = a0 + 88 + 16 + UInt64.ofNat 8 from rfl,
      back _ _ (by decide) Rm (by omega) (by omega) (by omega)]
  · rw [m2, show a0 + 88 + 16 + 16 = a0 + 88 + 16 + UInt64.ofNat 16 from rfl,
      back _ _ (by decide) Rm (by omega) (by omega) (by omega)]
  · rw [m3, show a0 + 88 + 16 + 24 = a0 + 88 + 16 + UInt64.ofNat 24 from rfl,
      back _ _ (by decide) Rm (by omega) (by omega) (by omega)]
  · rw [w0, ← r5, ← rs, back _ _ (by decide) Rw (by omega) (by omega) (by omega)]
  · rw [w1, show ixPtr + 8 + 8 = ixPtr + 8 + UInt64.ofNat 8 from rfl,
      back _ _ (by decide) Rw (by omega) (by omega) (by omega)]
  · rw [w2, show ixPtr + 8 + 16 = ixPtr + 8 + UInt64.ofNat 16 from rfl,
      back _ _ (by decide) Rw (by omega) (by omega) (by omega)]
  · rw [w3, show ixPtr + 8 + 24 = ixPtr + 8 + UInt64.ofNat 24 from rfl,
      back _ _ (by decide) Rw (by omega) (by omega) (by omega)]

end HookVerif
