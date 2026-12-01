/-
  HookVerif.FxiwOrigFalse
  The ORIGINAL `SetWalletEffect C P` (no crypto link) is false for crypto whose curve oracle
  puts every point on the curve, as soon as one successful `SetWallet` run creates an entry.
  * `fxiw_find_none_curveAll`: with such crypto no address is derivable.
  * `fxiw_setWallet_new_post`: a successful `SetWallet` run either finds the entry already the
    hook's, or the entry was an empty account not owned by `P` and afterwards is owned by `P`
    with an 88-byte tagged entry.
  * `fxiw_not_step_curveAll`: such a change is no `HookAcctStep` under that crypto.
  * `fxiw_setWalletEffect_false`: hence `¬ SetWalletEffect C P` given one such run.
-/
import HookVerif.FxiwSetWallet
import HookVerif.FxiwWitnessSetWallet

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes leNat records recordOffset instrDataOffset serialize slotOf Frame
  TxState Profile Account Pubkey MM_INPUT_START MAX_PERMITTED_DATA_INCREASE CryptoPrimitives
  findProgramAddressBytes createProgramAddressBytes isZeroed)

/-- With every point on the curve, no program address exists. -/
theorem fxiw_find_none_curveAll {C : CryptoPrimitives} (hC : ∀ b, C.onCurve b = true)
    (seeds : List Bytes) (prog : Bytes) : findProgramAddressBytes C seeds prog = none := by
  have : ∀ n, findProgramAddressBytes.go C seeds prog n = none := by
    intro n
    induction n with
    | zero => rfl
    | succ b ih =>
      unfold findProgramAddressBytes.go
      cases h : createProgramAddressBytes C (seeds ++ [[UInt8.ofNat (b + 1)]]) prog with
      | ok k =>
        exfalso
        unfold createProgramAddressBytes at h
        split at h
        · cases h
        split at h
        · cases h
        simp [hC] at h
      | error _ => simpa [h] using ih
  exact this 255

/-- **An entry created out of an empty foreign account is no hook step under all-on-curve
crypto.** -/
theorem fxiw_not_step_curveAll {C : CryptoPrimitives} {P k : Pubkey} {a b : Account}
    (hC : ∀ x, C.onCurve x = true) (hao : a.owner ≠ P) (hal : a.data.length = 0)
    (hbo : b.owner = P) (hb : IsEntry b.data) : ¬ HookAcctStep C P k a b := by
  intro hs
  cases hs with
  | same ho _ => exact hao (ho ▸ hbo)
  | notOwned hn => exact hn hbo
  | zeroed hz =>
    have hm : (0x54 : UInt8) ∈ b.data := List.mem_of_mem_take (l := b.data) (i := 4)
      (by rw [hb.2]; decide)
    have := List.all_eq_true.mp hz _ hm
    exact absurd this (by decide)
  | cfgUpdate _ hc _ _ _ => rw [hc.1] at hal; cases hal
  | entUpdate _ he _ _ _ => rw [he.1] at hal; cases hal
  | listKeep hl _ _ => have := hl.1; omega
  | cfgNew _ hc _ => exact ent_not_config hb.2 hc
  | entNew _ _ hf => rw [fxiw_find_none_curveAll hC] at hf; cases hf
  | listNew _ _ hl _ _ => exact ent_not_list hb.2 hl

set_option maxHeartbeats 4000000 in
/-- **SetWallet run outcome for the entry (account 1).** -/
theorem fxiw_setWallet_new_post (P : Pubkey) {p : Profile} {ts : TxState} {f : Frame}
    {ts' : TxState} (hk : ts.key f.programIdx = P)
    (hrw : EntryRunWith p ts f ts' SET_WALLET_DISC) :
    ∃ h1 : 1 < f.accounts.length,
      (ts.acct (f.accounts[1]).txIdx).owner = P ∨
      ((ts.acct (f.accounts[1]).txIdx).owner ≠ P ∧
        (ts.acct (f.accounts[1]).txIdx).data.length = 0 ∧
        (ts'.acct (f.accounts[1]).txIdx).owner = P ∧
        IsEntry (ts'.acct (f.accounts[1]).txIdx).data) := by
  obtain ⟨⟨s, t, hL, hsp, hn, hcpi, hr, hR⟩, h8, hd⟩ := hrw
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
  · refine ⟨h1, Or.inl ?_⟩
    have := (hL.owner_eq_prog h1 s1).mp hown
    rw [accOf_eq h1] at this
    exact this.trans hk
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
    obtain ⟨Ffr, ow0, ow1, ow2, ow3, _, _, _, lenE, g0, g1, g2, g3, _, _, _, mk0, mk1, mk2, mk3,
        wk0, wk1, wk2, wk3, _, _⟩ :=
      cf_setWallet_new_ok_frame _ _ _ _ _ s t hr (inAt (recordOffset .v1 p ts f 1))
        (inAt (recordOffset .v1 p ts f q)) W0 hP hsp' hcpi hownF
        (by fx_lay) (by fx_lay) (by rw [hSys]; fx_lay) (by fx_lay) (by fx_lay) (by fx_lay)
        (by fx_lay) (by rw [hSys]; fx_lay) (by rw [hSys]; fx_lay) (by fx_lay) (by fx_lay)
        (by fx_lay) (by fx_lay) (by fx_lay)
        (by rw [inAt_add 8 (by simp; omega), inAt_add 72 (by simp; omega)]
            simp only [CfDisj, UInt64.reduceToNat]
            rw [inAt_toNat (by omega), inAt_toNat (by omega)]; omega)
    refine ⟨h1, Or.inr ⟨fun ho => ?_, ?_, ?_, ?_⟩⟩
    · have := (hL.owner_eq_prog h1 s1).mpr (by rw [accOf_eq h1, ho, hk])
      rw [hownF] at this; cases this
    · rw [rb_len_of_read hL h1 s1 hlen0]; rfl
    · obtain ⟨hob, _, _⟩ := hR.record 1 h1 s1
      apply pubkey_eq_of_bytes
      rw [hob, fxiw_readBytes32 ow0 ow1 ow2 ow3, fxiw_prog_bytes hL, hk]
    · obtain ⟨_, _, hdat⟩ := hR.record 1 h1 s1
      rw [lenE] at hdat
      have hsz : (ENTRY_SIZE).toNat = 88 := rfl
      rw [hsz] at hdat
      let o1 := recordOffset .v1 p ts f 1
      refine ⟨by rw [hdat, readBytes_length'], ?_⟩
      rw [hdat]
      have := fxiw_readBytes_window t (inAt o1 + 88) 0 4 88 (by decide)
      simp only [List.drop_zero, UInt64.reduceOfNat, UInt64.add_zero] at this
      rw [this]
      simp only [SvmState.readBytes, SvmState.readU8, UInt64.add_assoc, UInt64.reduceAdd] at g0 g1 g2 g3 ⊢
      rw [g0, g1, g2, g3]; rfl

/-- **The original `SetWalletEffect` is false under all-on-curve crypto** once one successful
`SetWallet` run creates its entry (account 1 not the program's at entry). -/
theorem fxiw_setWalletEffect_false {C : CryptoPrimitives} {P : Pubkey}
    (hC : ∀ x, C.onCurve x = true) {p : Profile} {ts : TxState} {f : Frame} {ts' : TxState}
    (hk : ts.key f.programIdx = P) (hrw : EntryRunWith p ts f ts' SET_WALLET_DISC)
    (hnew : ∀ h1 : 1 < f.accounts.length, (ts.acct (f.accounts[1]).txIdx).owner ≠ P) :
    ¬ SetWalletEffect C P := by
  intro H
  obtain ⟨h1, hc⟩ := fxiw_setWallet_new_post P hk hrw
  rcases hc with ho | ⟨hao, hal, hbo, hb⟩
  · exact hnew h1 ho
  · exact fxiw_not_step_curveAll hC hao hal hbo hb ((H p ts f ts' hk hrw).2 _)

/-- The hypothesis of `fxiw_setWalletEffect_false` on the crypto is satisfiable. -/
theorem fxiw_curveAll_onCurve : ∀ x, fxiwCurveAll.onCurve x = true := fun _ => rfl

end HookVerif
