/-
  HookVerif.FxiwInitialize
  **`Initialize` part of `EntryEffect`, proven** (for runs whose crypto is `C`, see `FxiwBase`).
  * The validation account (record 0) becomes a list (`shapeBytes` 0 or 1) at the derived
    address of the mint key (`listNew`).
  * The config account (record 4) becomes a 96-byte `"THCF"` config whose stored mint is the
    mint key, at the derived address of that mint (`cfgNew`).
  * The payer changes only its lamports; every other account keeps owner and data.
-/
import HookVerif.FxiwSetWallet
import HookVerif.FxiwInitFrame
import HookVerif.ChecksPdaInit
import HookVerif.ChecksSol

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes leNat records recordOffset instrDataOffset serialize slotOf Frame
  TxState Profile Account Pubkey MM_INPUT_START MAX_PERMITTED_DATA_INCREASE CryptoPrimitives
  findProgramAddressBytes)

theorem fxiw_dispatch_init (p : Profile) (ts : TxState) (f : Frame) :
    rb_dispatch p ts f INIT_EXTRA_METAS_DISC =
      handleInitialize (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) (inAt (instrDataOffset .v1 p ts f))
        (UInt64.ofNat f.data.length) := by
  simp only [rb_dispatch, show (INIT_EXTRA_METAS_DISC == EXECUTE_DISC) = false by decide,
    show (INIT_EXTRA_METAS_DISC == SET_WALLET_DISC) = false by decide,
    show (INIT_EXTRA_METAS_DISC == SET_CONFIG_DISC) = false by decide,
    show (INIT_EXTRA_METAS_DISC == INIT_EXTRA_METAS_DISC) = true by decide, Bool.false_eq_true,
    ite_false, ite_true]

/-- Both list shapes are lists. -/
theorem fxiw_shape_isList {sh : UInt8} (h : sh = 0 ∨ sh = 1) : IsList (shapeBytes sh) := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide⟩

set_option maxHeartbeats 4000000 in
/-- **`Initialize` part of `EntryEffect`, proven (crypto linked).** -/
theorem fxiw_initializeEffect (C : CryptoPrimitives) (P : Pubkey) :
    fxiw_PartEffectC C P INIT_EXTRA_METAS_DISC := by
  intro p ts f ts' hk ⟨s, t, hL, hsp, hn, hcpi, hC, hr, hR⟩ h8 hd
  rw [rb_entrypoint_dispatch hL hn h8, hd, fxiw_dispatch_init] at hr
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  have hz := recordOffset_zero p ts f
  have hsp' : s.stackSp = 0x200001000 := UInt64.toNat_inj.mp (by rw [hsp]; rfl)
  obtain ⟨h6, _, m0, m1, m2, m3, m4, m5, _⟩ := initialize_ok_requires _ _ _ _ _ s t hr
  have h6' : 6 ≤ f.accounts.length := rb_ofNat_le (k := 6) hn (by decide) (by simpa using h6)
  have W : ∀ j, j < f.accounts.length →
      nxt s (inAt (recordOffset .v1 p ts f j)) = inAt (recordOffset .v1 p ts f (j + 1)) :=
    fun j hj => nxt_record hL hn hj
  have W0 := W 0 (by omega); have W1 := W 1 (by omega); have W2 := W 2 (by omega)
  have W3 := W 3 (by omega); have W4 := W 4 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at W0 W1 W2 W3 W4
  simp only [W0, W1, W2, W3, W4] at m1 m2 m3 m4 m5
  have s0 := slot_of_marker hL hn (j := 0) (by omega) m0
  have s1 := slot_of_marker hL hn (j := 1) (by omega) m1
  have s2 := slot_of_marker hL hn (j := 2) (by omega) m2
  have s3 := slot_of_marker hL hn (j := 3) (by omega) m3
  have s4 := slot_of_marker hL hn (j := 4) (by omega) m4
  have hl : ∀ j, j < f.accounts.length → recordOffset .v1 p ts f j < 2 ^ 62 :=
    fun j _ => record_room hL j
  -- the payer record
  obtain ⟨q, hq, hql, sq, hP⟩ : ∃ q, (q = 2 ∨ q = 5) ∧ ∃ hql : q < f.accounts.length,
      slotOf f q (f.accounts[q]) = .acct (f.accounts[q]) ∧
      (if s.mem (nxt s (nxt s (nxt s (nxt s (nxt s (inAt (recordOffset .v1 p ts f 0))))))) =
          ABI.nonDupMarker then
        nxt s (nxt s (nxt s (nxt s (nxt s (inAt (recordOffset .v1 p ts f 0))))))
      else nxt s (nxt s (inAt (recordOffset .v1 p ts f 0)))) = inAt (recordOffset .v1 p ts f q) := by
    by_cases mk : s.mem (inAt (recordOffset .v1 p ts f 5)) = ABI.nonDupMarker
    · refine ⟨5, Or.inr rfl, by omega, slot_of_marker hL hn (j := 5) (by omega) mk, ?_⟩
      simp only [W0, W1, W2, W3, W4, mk, ite_true]
    · refine ⟨2, Or.inl rfl, by omega, s2, ?_⟩
      simp only [W0, W1, W2, W3, W4, mk, ite_false]
  -- layout facts
  have h0 : 0 < f.accounts.length := by omega
  have h1 : 1 < f.accounts.length := by omega
  have h3 : 3 < f.accounts.length := by omega
  have h4 : 4 < f.accounts.length := by omega
  have sp04 := fxiw_sep (p := p) (ts := ts) h0 h4 s0 s4 (by decide)
  have sp01 := fxiw_sep (p := p) (ts := ts) h0 h1 s0 s1 (by decide)
  have sp14 := fxiw_sep (p := p) (ts := ts) h1 h4 s1 s4 (by decide)
  have sp03 := fxiw_sep (p := p) (ts := ts) h0 h3 s0 s3 (by decide)
  have sp34 := fxiw_sep (p := p) (ts := ts) h3 h4 s3 s4 (by decide)
  have sp0q := fxiw_sep (p := p) (ts := ts) h0 hql s0 sq (by omega)
  have sp4q := fxiw_sep (p := p) (ts := ts) h4 hql s4 sq (by omega)
  have sp3q := fxiw_sep (p := p) (ts := ts) h3 hql s3 sq (by omega)
  have sp1q := fxiw_sep (p := p) (ts := ts) h1 hql s1 sq (by omega)
  have bq := fxiw_before_ix (p := p) (ts := ts) hql sq
  have b0 := fxiw_before_ix (p := p) (ts := ts) h0 s0
  have b1 := fxiw_before_ix (p := p) (ts := ts) h1 s1
  have b3 := fxiw_before_ix (p := p) (ts := ts) h3 s3
  have b4 := fxiw_before_ix (p := p) (ts := ts) h4 s4
  have e0 := inAt_toNat (o := recordOffset .v1 p ts f 0) (by omega)
  have e1 := inAt_toNat (o := recordOffset .v1 p ts f 1) (by omega)
  have e3 := inAt_toNat (o := recordOffset .v1 p ts f 3) (by omega)
  have e4 := inAt_toNat (o := recordOffset .v1 p ts f 4) (by omega)
  have eq := inAt_toNat (o := recordOffset .v1 p ts f q) (by omega)
  have eI := inAt_toNat (o := instrDataOffset .v1 p ts f) (by omega)
  have eG := inAt_toNat (o := instrDataOffset .v1 p ts f + f.data.length) (by omega)
  obtain ⟨hsh, Ffr, lenV, datV, lenC, g0, g1, g2, g3, mk0, mk1, mk2, mk3⟩ :=
    fxiw_initialize_ok_frame _ _ _ _ _ s t hr (inAt (recordOffset .v1 p ts f 4))
      (inAt (recordOffset .v1 p ts f q)) (by simp only [W0, W1, W2, W3]) hP hsp' hcpi
      (by fx_lay) (by fx_lay) (by fx_lay) (by simp only [W0, W1, W2]; fx_lay) (by fx_lay)
      (by simp only [W0]; fx_lay) (by fx_lay) (by fx_lay) (by fx_lay)
      (by simp only [W0, W1, W2]; fx_lay) (by simp only [W0, W1, W2]; fx_lay)
      (by simp only [W0, W1, W2]; fx_lay) (by fx_lay) (by fx_lay) (by fx_lay)
      (by simp only [W0]; fx_lay) (by simp only [W0]; fx_lay) (by simp only [W0]; fx_lay)
  obtain ⟨⟨bv, hv⟩, ⟨bc, hc⟩⟩ := initialize_ok_pda _ _ _ _ _ s t hr hsp' (by fx_lay)
    (by simp only [W0]; fx_lay) (by simp only [W0, W1, W2, W3]; fx_lay) (by fx_lay)
  simp only [W0, W1, W2, W3] at hv hc
  rw [hC, fxiw_prog_bytes hL, hk, fxiw_key_bytes hL h1 s1, fxiw_key_bytes hL h0 s0] at hv
  rw [hC, fxiw_prog_bytes hL, hk, fxiw_key_bytes hL h1 s1, fxiw_key_bytes hL h4 s4] at hc
  let o0 := recordOffset .v1 p ts f 0
  let o4 := recordOffset .v1 p ts f 4
  let oq := recordOffset .v1 p ts f q
  let L := (listSize (s.readU8 (inAt (instrDataOffset .v1 p ts f) + 8))).toNat
  have hL121 : L ≤ 121 := by rcases hsh with e | e <;> simp only [L, e] <;> decide
  have hF : rb_InFrame p ts f s t
      (fun i => (oq + 72 ≤ i ∧ i < oq + 80) ∨ (o0 + 40 ≤ i ∧ i < o0 + 88 + L) ∨
        (o4 + 40 ≤ i ∧ i < o4 + 184)) := by
    intro i hi hw
    have ei := inAt_toNat (o := i) (by omega)
    apply Ffr _ (inAt_off hL hi)
    · rw [ei, eq]; omega
    · rw [ei, e0]; omega
    · rw [ei, e4]; omega
  apply fxiw_hookEffect hR
  intro j hj hacct
  by_cases j0 : j = 0
  · subst j0
    obtain ⟨_, _, hdat⟩ := hR.record 0 hj hacct
    rw [lenV, datV] at hdat
    exact .listNew _ bv (by rw [hdat]; exact fxiw_shape_isList hsh)
      (by rw [← fxiw_key_bytes hL h1 s1, readBytes_length']) hv
  by_cases j4 : j = 4
  · subst j4
    obtain ⟨_, _, hdat⟩ := hR.record 4 hj hacct
    rw [lenC] at hdat
    have hsz : (CONFIG_SIZE).toNat = 96 := rfl
    rw [hsz] at hdat
    have hlen : (ts'.acct (f.accounts[4]).txIdx).data.length = 96 := by
      rw [hdat, readBytes_length']
    have htag : (ts'.acct (f.accounts[4]).txIdx).data.take 4 = cfgTag := by
      rw [hdat]
      have := fxiw_readBytes_window t (inAt o4 + 88) 0 4 96 (by decide)
      simp only [List.drop_zero, UInt64.reduceOfNat, UInt64.add_zero] at this
      rw [this]
      simp only [SvmState.readBytes, SvmState.readU8, UInt64.add_assoc, UInt64.reduceAdd] at g0 g1 g2 g3 ⊢
      rw [g0, g1, g2, g3]; rfl
    have hmint : cfgMint (ts'.acct (f.accounts[4]).txIdx).data =
        (ts.key (f.accounts[1]).txIdx).bytes := by
      unfold cfgMint; rw [hdat, fxiw_readBytes_window t _ 16 32 96 (by decide)]
      rw [← fxiw_key_bytes hL h1 s1]
      have := fxiw_readBytes32 mk0 mk1 mk2 mk3
      rw [W0] at this
      exact this
    exact .cfgNew bc ⟨hlen, htag⟩ (by rw [hmint]; exact hc)
  have sp0 := fxiw_sep (p := p) (ts := ts) hj h0 hacct s0 j0
  have sp4 := fxiw_sep (p := p) (ts := ts) hj h4 hacct s4 j4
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
      ¬ ((oq + 72 ≤ k ∧ k < oq + 80) ∨ (o0 + 40 ≤ k ∧ k < o0 + 88 + L) ∨
        (o4 + 40 ≤ k ∧ k < o4 + 184)) := by
    intro k a b c
    rcases spq with rfl | spq
    · omega
    · omega
  obtain ⟨ho, hse⟩ := rb_record hL hR hF hj hacct
    (fun k hk => hm _ (by omega) (by omega) (by omega))
    (fun k hk => hm _ (by omega) (by omega) (by omega))
  exact .same ho (rb_sameExcept_none hse (fun k hk => hm _ (by omega) (by omega) (by omega)))

end HookVerif
