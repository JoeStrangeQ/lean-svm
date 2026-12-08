/-
  HookVerif.FxiwSetWallet
  **`SetWallet` part of `EntryEffect`, proven** (for runs whose crypto is `C`, see `FxiwBase`).
  * Entry already the hook's: only entry data byte 5 changes (`entUpdate`, the entry was an
    88-byte tagged entry).
  * New entry: the entry becomes an 88-byte `"THWE"` entry whose mint/wallet fields are the
    config's mint and the instruction's wallet, at the derived address of that pair (`entNew`);
    the payer changes only its lamports; every other account keeps owner and data.
-/
import HookVerif.FxiwBase
import HookVerif.FxiwSetWalletOwned
import HookVerif.CfSetWalletNew
import HookVerif.ChecksPdaWallet

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes leNat records recordOffset instrDataOffset serialize slotOf Frame
  TxState Profile Account Pubkey MM_INPUT_START CryptoPrimitives
  findProgramAddressBytes)

section
variable {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}

/-- Two distinct full records are separated by a whole record (data + realloc padding). -/
theorem fxiw_sep {j k : Nat} (hj : j < f.accounts.length) (hk : k < f.accounts.length)
    (sj : slotOf f j (f.accounts[j]) = .acct (f.accounts[j]))
    (sk : slotOf f k (f.accounts[k]) = .acct (f.accounts[k])) (hne : j ≠ k) :
    recordOffset .v1 p ts f j + 96 + (ts.acct (f.accounts[j]).txIdx).data.length + 10240 ≤
        recordOffset .v1 p ts f k ∨
      recordOffset .v1 p ts f k + 96 + (ts.acct (f.accounts[k]).txIdx).data.length + 10240 ≤
        recordOffset .v1 p ts f j := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have a := rb_next_after (p := p) (ts := ts) hj sj
    have b := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := j + 1) (k := k)
      (by omega) (by omega)
    unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at a; omega
  · have a := rb_next_after (p := p) (ts := ts) hk sk
    have b := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := k + 1) (k := j)
      (by omega) (by omega)
    unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at a; omega

/-- A full record ends before the instruction data. -/
theorem fxiw_before_ix {j : Nat} (hj : j < f.accounts.length)
    (sj : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    recordOffset .v1 p ts f j + 96 + (ts.acct (f.accounts[j]).txIdx).data.length + 10240 + 8 ≤
      instrDataOffset .v1 p ts f := by
  have a := rb_next_after (p := p) (ts := ts) hj sj
  have b := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := j + 1)
    (k := f.accounts.length) (by omega) (Nat.le_refl _)
  have c := recordOffset_all p ts f
  unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at a; omega

end

theorem fxiw_dispatch_setWallet (p : Profile) (ts : TxState) (f : Frame) :
    rb_dispatch p ts f SET_WALLET_DISC =
      handleSetWallet (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) (inAt (instrDataOffset .v1 p ts f))
        (UInt64.ofNat f.data.length) := by
  simp only [rb_dispatch, show (SET_WALLET_DISC == EXECUTE_DISC) = false by decide,
    show (SET_WALLET_DISC == SET_WALLET_DISC) = true by decide, Bool.false_eq_true, ite_false,
    ite_true]

theorem fxiw_inAt_ne {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) (h : a ≠ b) :
    inAt a ≠ inAt b := by
  intro e
  have := congrArg UInt64.toNat e
  rw [inAt_toNat (by omega), inAt_toNat (by omega)] at this
  omega

set_option hygiene false in
/-- Layout side conditions: unfold to `Nat` and `omega`. -/
macro "fx_lay" : tactic =>
  `(tactic| (simp only [CfDisj, OffStackRange, UInt64.toNat_add, UInt64.reduceToNat] <;> unfold MM_INPUT_START at * <;> somega))

set_option maxHeartbeats 4000000 in
/-- **`SetWallet` part of `EntryEffect`, proven (crypto linked).** -/
theorem fxiw_setWalletEffect (C : CryptoPrimitives) (P : Pubkey) :
    fxiw_PartEffectC C P SET_WALLET_DISC := by
  intro p ts f ts' hk ⟨s, t, hL, hsp, hn, hcpi, hC, hr, hR⟩ h8 hd
  rw [rb_entrypoint_dispatch hL hn h8, hd, fxiw_dispatch_setWallet] at hr
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  have hz := recordOffset_zero p ts f
  have hsp' : s.stackSp = 0x200001000 := UInt64.toNat_inj.mp (by rw [hsp]; rfl)
  obtain ⟨h5, m0, m1, m2, m3, m4, _, _, _, _, _, _, _, _, hnew⟩ :=
    setWallet_ok_requires _ _ _ _ _ s t hr
  have h5' : 5 ≤ f.accounts.length := rb_ofNat_le (k := 5) hn (by decide) (by simpa using h5)
  have W : ∀ j, j < f.accounts.length →
      nxt s (inAt (recordOffset .v1 p ts f j)) = inAt (recordOffset .v1 p ts f (j + 1)) :=
    fun j hj => nxt_record hL hn hj
  have W0 := W 0 (by omega); have W1 := W 1 (by omega); have W2 := W 2 (by omega)
  have W3 := W 3 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at W0 W1 W2 W3
  simp only [W0, W1, W2, W3] at m1 m2 m3 m4 hnew
  have s0 := slot_of_marker hL hn (j := 0) (by omega) m0
  have s1 := slot_of_marker hL hn (j := 1) (by omega) m1
  have s2 := slot_of_marker hL hn (j := 2) (by omega) m2
  have s3 := slot_of_marker hL hn (j := 3) (by omega) m3
  have hl : ∀ j, j < f.accounts.length → recordOffset .v1 p ts f j < 2 ^ 62 :=
    fun j _ => record_room hL j
  have h1 : 1 < f.accounts.length := by omega
  by_cases hown : keyEq s (inAt (recordOffset .v1 p ts f 1) + 40)
      (inAt (instrDataOffset .v1 p ts f + f.data.length)) = true
  · ---------------- entry already the hook's
    have hown' : keyEq s (nxt s (inAt (recordOffset .v1 p ts f 0)) + 40)
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) = true := by rw [W0]; exact hown
    have F := (cf_setWallet_owned_ok_frame _ _ _ _ _ s t hr hsp' hown').1
    obtain ⟨c1, c2⟩ := fxiw_setWallet_owned_entry _ _ _ _ _ s t hr hsp' hown'
    rw [W0] at F c1 c2
    have e93 : inAt (recordOffset .v1 p ts f 1) + (88 + 5) =
        inAt (recordOffset .v1 p ts f 1 + 93) := inAt_add _ (by simp; have := hl 1 h1; omega)
    rw [e93] at F
    have hF : rb_InFrame p ts f s t (fun i => i = recordOffset .v1 p ts f 1 + 93) := by
      intro i hi hw
      have he1 := rb_rec_end (p := p) (ts := ts) h1 s1
      exact F _ (inAt_off hL hi) (fxiw_inAt_ne (by omega) (by omega) hw)
    apply rb_hookEffect hL hR hF
    intro j hj hacct
    by_cases j1 : j = 1
    · subst j1
      refine ⟨fun k hk => by omega, fun k hk => by omega, fun ho hse => ?_⟩
      have hl88 := rb_len_of_read hL hj hacct c1
      have htag := rb_tag_of_read hL hj hacct (tag := entTag) rfl
        (by rw [hl88]; decide) (by rw [c2]; rfl)
      exact .entUpdate _ ⟨by rw [hl88]; rfl, htag⟩ ho hse (fun k hk => by omega)
    · have sp := fxiw_sep (p := p) (ts := ts) hj h1 hacct s1 j1
      refine ⟨fun k hk => by omega, fun k hk => by omega,
        fun ho hse => .same ho (rb_sameExcept_none hse (fun k hk => by omega))⟩
  · ---------------- new entry
    have hownF : keyEq s (inAt (recordOffset .v1 p ts f 1) + 40)
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) = false := by simpa using hown
    obtain ⟨hps, hpw, hlen0⟩ := hnew hownF
    -- the payer record
    obtain ⟨q, hq, hql, sq, hP⟩ : ∃ q, (q = 2 ∨ q = 4) ∧ ∃ hql : q < f.accounts.length,
        slotOf f q (f.accounts[q]) = .acct (f.accounts[q]) ∧
        cfSwPayer s (inAt (recordOffset .v1 p ts f 0)) = inAt (recordOffset .v1 p ts f q) := by
      by_cases mk : s.mem (inAt (recordOffset .v1 p ts f 4)) = ABI.nonDupMarker
      · refine ⟨4, Or.inr rfl, by omega, slot_of_marker hL hn (j := 4) (by omega) mk, ?_⟩
        simp only [cfSwPayer, W0, W1, W2, W3, mk, ite_true]
      · refine ⟨2, Or.inl rfl, by omega, s2, ?_⟩
        simp only [cfSwPayer, W0, W1, W2, W3, mk, ite_false]
    have hSys : cfSwSys s (inAt (recordOffset .v1 p ts f 0)) =
        inAt (recordOffset .v1 p ts f 3) := by simp only [cfSwSys, W0, W1, W2]
    -- layout facts
    have sp01 := fxiw_sep (p := p) (ts := ts) (by omega : 0 < f.accounts.length) h1 s0 s1 (by decide)
    have sp13 := fxiw_sep (p := p) (ts := ts) h1 (by omega : 3 < f.accounts.length) s1 s3
      (by decide)
    have sp1q := fxiw_sep (p := p) (ts := ts) h1 hql s1 sq (by omega)
    have sp3q := fxiw_sep (p := p) (ts := ts) (by omega : 3 < f.accounts.length) hql s3 sq
      (by omega)
    have sp0q := fxiw_sep (p := p) (ts := ts) (by omega : 0 < f.accounts.length) hql s0 sq
      (by omega)
    have bq := fxiw_before_ix (p := p) (ts := ts) hql sq
    have b3 := fxiw_before_ix (p := p) (ts := ts) (by omega : 3 < f.accounts.length) s3
    have b1 := fxiw_before_ix (p := p) (ts := ts) h1 s1
    have e0 := inAt_toNat (o := recordOffset .v1 p ts f 0) (by omega)
    have e1 := inAt_toNat (o := recordOffset .v1 p ts f 1) (by omega)
    have e3 := inAt_toNat (o := recordOffset .v1 p ts f 3) (by omega)
    have eq := inAt_toNat (o := recordOffset .v1 p ts f q) (by omega)
    have eI := inAt_toNat (o := instrDataOffset .v1 p ts f) (by omega)
    have eG := inAt_toNat (o := instrDataOffset .v1 p ts f + f.data.length) (by omega)
    obtain ⟨Ffr, _, _, _, _, _, _, _, lenE, g0, g1, g2, g3, _, _, _, mk0, mk1, mk2, mk3,
        wk0, wk1, wk2, wk3, _, _⟩ :=
      cf_setWallet_new_ok_frame _ _ _ _ _ s t hr (inAt (recordOffset .v1 p ts f 1))
        (inAt (recordOffset .v1 p ts f q)) W0 hP hsp' hcpi hownF
        (by fx_lay) (by fx_lay) (by rw [hSys]; fx_lay) (by fx_lay) (by fx_lay) (by fx_lay)
        (by fx_lay) (by rw [hSys]; fx_lay) (by rw [hSys]; fx_lay) (by fx_lay) (by fx_lay)
        (by fx_lay) (by fx_lay) (by fx_lay)
        (by rw [inAt_add 8 (by simp; omega), inAt_add 72 (by simp; omega)]
            simp only [CfDisj, UInt64.reduceToNat]
            rw [inAt_toNat (by omega), inAt_toNat (by omega)]; omega)
    let o1 := recordOffset .v1 p ts f 1
    let oq := recordOffset .v1 p ts f q
    have hF : rb_InFrame p ts f s t
        (fun i => (oq + 72 ≤ i ∧ i < oq + 80) ∨ (o1 + 40 ≤ i ∧ i < o1 + 176)) := by
      intro i hi hw
      have ei := inAt_toNat (o := i) (by omega)
      apply Ffr _ (inAt_off hL hi)
      · rw [ei, eq]; omega
      · rw [ei, e1]; omega
    apply fxiw_hookEffect hR
    intro j hj hacct
    by_cases j1 : j = 1
    · subst j1
      -- the created entry
      obtain ⟨_, _, hdat⟩ := hR.record 1 hj hacct
      rw [lenE] at hdat
      have hsz : (ENTRY_SIZE).toNat = 88 := rfl
      rw [hsz] at hdat
      have hlen : (ts'.acct (f.accounts[1]).txIdx).data.length = 88 := by
        rw [hdat, readBytes_length']
      have htag : (ts'.acct (f.accounts[1]).txIdx).data.take 4 = entTag := by
        rw [hdat]
        have := fxiw_readBytes_window t (inAt o1 + 88) 0 4 88 (by decide)
        simp only [List.drop_zero, UInt64.reduceOfNat, UInt64.add_zero] at this
        rw [this]
        simp only [SvmState.readBytes, SvmState.readU8, UInt64.add_assoc, UInt64.reduceAdd] at g0 g1 g2 g3 ⊢
        rw [g0, g1, g2, g3]; rfl
      have hmint : entMint (ts'.acct (f.accounts[1]).txIdx).data =
          s.readBytes (inAt (recordOffset .v1 p ts f 0) + 88 + 16) 32 := by
        unfold entMint; rw [hdat, fxiw_readBytes_window t _ 8 32 88 (by decide)]
        exact fxiw_readBytes32 mk0 mk1 mk2 mk3
      have hwal : entWallet (ts'.acct (f.accounts[1]).txIdx).data =
          s.readBytes (inAt (instrDataOffset .v1 p ts f) + 8) 32 := by
        unfold entWallet; rw [hdat, fxiw_readBytes_window t _ 40 32 88 (by decide)]
        exact fxiw_readBytes32 wk0 wk1 wk2 wk3
      have hown0 : keyEq s (nxt s (inAt (recordOffset .v1 p ts f 0)) + 40)
          (inAt (instrDataOffset .v1 p ts f + f.data.length)) = false := by rw [W0]; exact hownF
      obtain ⟨bn, hfind⟩ := setWallet_ok_pda _ _ _ _ _ s t hr hsp' hown0
        (by fx_lay) (by fx_lay) (by fx_lay) (by rw [W0]; fx_lay)
      rw [W0, hC, fxiw_prog_bytes hL, hk, fxiw_key_bytes hL hj hacct] at hfind
      exact .entNew bn ⟨hlen, htag⟩ (by rw [hmint, hwal]; exact hfind)
    · have sp := fxiw_sep (p := p) (ts := ts) hj h1 hacct s1 j1
      have spq : j = q ∨ (recordOffset .v1 p ts f j + 96 +
            (ts.acct (f.accounts[j]).txIdx).data.length + 10240 ≤ oq ∨
          oq + 96 + (ts.acct (f.accounts[q]).txIdx).data.length + 10240 ≤
            recordOffset .v1 p ts f j) := by
        by_cases jq : j = q
        · exact Or.inl jq
        · exact Or.inr (fxiw_sep (p := p) (ts := ts) hj hql hacct sq jq)
      have hm : ∀ k, recordOffset .v1 p ts f j + 40 ≤ k →
          k < recordOffset .v1 p ts f j + 88 + (ts.acct (f.accounts[j]).txIdx).data.length →
          ¬ (recordOffset .v1 p ts f j + 72 ≤ k ∧ k < recordOffset .v1 p ts f j + 80) →
          ¬ ((oq + 72 ≤ k ∧ k < oq + 80) ∨ (o1 + 40 ≤ k ∧ k < o1 + 176)) := by
        intro k a b c
        rcases spq with rfl | spq
        · omega
        · omega
      obtain ⟨ho, hse⟩ := rb_record hL hR hF hj hacct
        (fun k hk => hm _ (by omega) (by omega) (by omega))
        (fun k hk => hm _ (by omega) (by omega) (by omega))
      exact .same ho (rb_sameExcept_none hse (fun k hk => hm _ (by omega) (by omega) (by omega)))

end HookVerif
