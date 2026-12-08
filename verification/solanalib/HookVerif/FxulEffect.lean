/-
  HookVerif.FxulEffect
  `UpdateListEffect`, proven: every read-back run of `UpdateExtraAccountMetaList` changes each
  account in one of the `HookAcctStep` ways (validation: list rewritten in place; config: byte 7;
  payer: lamports only; everything else unchanged).
-/
import HookVerif.FxulFrame
import HookVerif.EntryEffectNoCpi

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice records recordOffset instrDataOffset serialize slotOf
  Frame TxState Profile Account Pubkey MM_INPUT_START CryptoPrimitives
  leNat rentEpochField)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- On success the validation account passed `checkMetaListCount`: data length at least 16 and
first data word the `Execute` discriminator (at entry). -/
theorem fxul_updateList_list (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : handleUpdateList a0 n progId ixPtr ixLen s = .ok () s') :
    META_LIST_HEADER_LEN ≤ s.readU64 (a0 + 80) ∧ s.readU64 (a0 + (88 + 0)) = EXECUTE_DISC := by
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
  obtain ⟨_, s3, h3, _⟩ := bind_ok h
  have hs3 := (nw_checkMetaListCount _ _).ok h3
  subst hs3
  unfold checkMetaListCount at h3
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h3
  obtain ⟨_, h3⟩ := require_bind_ok h3
  loads at h3
  obtain ⟨hlen, h3⟩ := require_bind_ok h3
  loads at h3
  obtain ⟨hdisc, _⟩ := require_bind_ok h3
  exact ⟨by simpa using hlen, by simpa using hdisc⟩

theorem fxul_leNat_listTag : leNat listTag = 0x1a66fb4bc5652569 := by decide
theorem fxul_disc_toNat : EXECUTE_DISC.toNat = 0x1a66fb4bc5652569 := by decide

set_option maxHeartbeats 1000000 in
/-- Eight bytes whose little-endian word is the `Execute` discriminator are `listTag`. -/
theorem fxul_take8 {d : Bytes} (hd : 8 ≤ d.length) (h : du64 d 0 = EXECUTE_DISC) :
    d.take 8 = listTag := by
  have hq := congrArg UInt64.toNat h
  rw [fxul_disc_toNat] at hq
  simp only [du64, UInt64.toNat_ofNat', leNat, Nat.zero_add] at hq
  have := (d.getD 0 0).toNat_lt; have := (d.getD 1 0).toNat_lt; have := (d.getD 2 0).toNat_lt
  have := (d.getD 3 0).toNat_lt; have := (d.getD 4 0).toNat_lt; have := (d.getD 5 0).toNat_lt
  have := (d.getD 6 0).toNat_lt; have := (d.getD 7 0).toNat_lt
  rw [Nat.mod_eq_of_lt (by omega)] at hq
  have hb : ∀ i (hi : i < d.length), d[i] = d.getD i 0 := by
    intro i hi; simp [List.getD_eq_getElem?_getD, hi]
  have hlen : (d.take 8).length = listTag.length := by
    simp only [List.length_take, listTag, List.length_cons, List.length_nil]; omega
  apply List.ext_getElem hlen
  intro i h1 h2
  have h8 : i < 8 := by simpa [listTag] using h2
  rw [List.getElem_take, hb i (by omega)]
  apply UInt8.toNat_inj.mp
  match i, h8 with
  | 0, _ => simp only [listTag, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.reduceToNat]; omega
  | 1, _ => simp only [listTag, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.reduceToNat]; omega
  | 2, _ => simp only [listTag, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.reduceToNat]; omega
  | 3, _ => simp only [listTag, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.reduceToNat]; omega
  | 4, _ => simp only [listTag, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.reduceToNat]; omega
  | 5, _ => simp only [listTag, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.reduceToNat]; omega
  | 6, _ => simp only [listTag, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.reduceToNat]; omega
  | 7, _ => simp only [listTag, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.reduceToNat]; omega

theorem fxul_isList_shape {shape : UInt8} (hs : shape = 0 ∨ shape = 1) :
    IsList (shapeBytes shape) := by
  rcases hs with rfl | rfl <;> exact ⟨by decide, by decide⟩

section
variable {s t : SvmState} {p : Profile} {ts ts' : TxState} {f : Frame}

/-- A full record whose owner bytes the frame misses keeps its owner. -/
theorem fxul_owner_kept (hL : Loaded s (serialize .v1 p ts f)) (hR : ReadBack p ts f t ts')
    {W : Nat → Prop} (hF : rb_InFrame p ts f s t W) {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j]))
    (hown : ∀ k, k < 32 → ¬ W (recordOffset .v1 p ts f j + 40 + k)) :
    (ts'.acct (f.accounts[j]).txIdx).owner = (ts.acct (f.accounts[j]).txIdx).owner := by
  have hroom := hL.room
  have hend := rb_rec_end (p := p) (ts := ts) hj hacct
  unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at hend
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := acct_record (p := p) (ts := ts) hj hacct
  have hfields := Solanalib.Runtime.recordV1_fields (f.accounts[j]).signer
    (f.accounts[j]).writable (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
    (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
  have hrl := rb_rec_len (p := p) (ts := ts) hj hacct
  generalize hA : ts.acct (f.accounts[j]).txIdx = A at *
  generalize hO : recordOffset .v1 p ts f j = o at *
  obtain ⟨ho, _, _⟩ := hR.record j hj hacct
  rw [hO] at ho
  rw [inAt_add 40 (by simp; omega)] at ho
  simp only [UInt64.reduceToNat] at ho
  have sOwn : s.readBytes (inAt (o + 40)) 32 = A.owner.bytes := by
    apply rb_loaded_readBytes hL _ (by omega)
    rw [← hO, Solanalib.Runtime.slice_serialize_record hj' (by rw [hrl]; omega), hrec,
      hfields.2.2.1]
  have tOwn : t.readBytes (inAt (o + 40)) 32 = s.readBytes (inAt (o + 40)) 32 :=
    rb_readBytes_frame (by omega) (fun k hk => hF _ (by omega) (hown k hk))
  exact pubkey_eq_of_bytes (by rw [ho, tOwn, sOwn])

/-- `rb_hookEffect` with account 0 handled by the caller (its length field may change). -/
theorem fxul_hookEffect {C : CryptoPrimitives} {P : Pubkey}
    (hL : Loaded s (serialize .v1 p ts f)) (hR : ReadBack p ts f t ts')
    {W : Nat → Prop} (hF : rb_InFrame p ts f s t W) (h0 : 0 < f.accounts.length)
    (hstep0 : HookAcctStep C P (ts.key (f.accounts[0]).txIdx) (ts.acct (f.accounts[0]).txIdx)
      (ts'.acct (f.accounts[0]).txIdx))
    (hstep : ∀ j (hj : j < f.accounts.length), j ≠ 0 →
      slotOf f j (f.accounts[j]) = .acct (f.accounts[j]) →
      (∀ k, k < 32 → ¬ W (recordOffset .v1 p ts f j + 40 + k)) ∧
      (∀ k, k < 8 → ¬ W (recordOffset .v1 p ts f j + 80 + k)) ∧
      ((ts'.acct (f.accounts[j]).txIdx).owner = (ts.acct (f.accounts[j]).txIdx).owner →
        SameExcept (ts.acct (f.accounts[j]).txIdx).data (ts'.acct (f.accounts[j]).txIdx).data
          (fun k => W (recordOffset .v1 p ts f j + 88 + k)) →
        HookAcctStep C P (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
          (ts'.acct (f.accounts[j]).txIdx))) :
    HookEffect C P ts ts' := by
  refine ⟨hR.keys, fun i => ?_⟩
  by_cases hin : ∃ ia ∈ f.accounts, ia.txIdx = i
  · obtain ⟨j, hj, htx, hacct⟩ := rb_first_slot hin
    by_cases j0 : j = 0
    · subst j0; rw [← htx]; exact hstep0
    · obtain ⟨h1, h2, h3⟩ := hstep j hj j0 hacct
      obtain ⟨ho, hd⟩ := rb_record hL hR hF hj hacct h1 h2
      rw [← htx]; exact h3 ho hd
  · have := hR.untouched i (fun ia hm he => hin ⟨ia, hm, he⟩)
    rw [this]; exact .same rfl rfl

end

theorem fxul_dispatch_updateList (p : Profile) (ts : TxState) (f : Frame) :
    rb_dispatch p ts f UPDATE_EXTRA_METAS_DISC =
      handleUpdateList (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) (inAt (instrDataOffset .v1 p ts f))
        (UInt64.ofNat f.data.length) := by
  simp only [rb_dispatch, show (UPDATE_EXTRA_METAS_DISC == EXECUTE_DISC) = false by decide,
    show (UPDATE_EXTRA_METAS_DISC == SET_WALLET_DISC) = false by decide,
    show (UPDATE_EXTRA_METAS_DISC == SET_CONFIG_DISC) = false by decide,
    show (UPDATE_EXTRA_METAS_DISC == INIT_EXTRA_METAS_DISC) = false by decide,
    show (UPDATE_EXTRA_METAS_DISC == UPDATE_EXTRA_METAS_DISC) = true by decide,
    Bool.false_eq_true, ite_false, ite_true]

set_option maxHeartbeats 8000000 in
/-- **`UpdateListEffect`, proven.** Every read-back run of `UpdateExtraAccountMetaList` (callee
lean-svm's built-in `defaultCpiHandler`) changes each account by a `HookAcctStep`: the
validation account is a list before (it passed `checkMetaListCount`) and after (its data is
`shapeBytes shape`, length 51 or 121), with the same owner (`listKeep`); the config changes only
data byte 7 (`cfgUpdate`); the payer and every other account keep owner and data (`same`). -/
theorem updateListEffect_holds (C : CryptoPrimitives) (P : Pubkey) : UpdateListEffect C P := by
  intro p ts f ts' _ ⟨⟨s, t, hL, hsp, hn, hcpi, hr, hR⟩, h8, hd⟩
  rw [rb_entrypoint_dispatch hL hn h8, hd, fxul_dispatch_updateList] at hr
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  have hall := recordOffset_all p ts f
  have R : ∀ j, recordOffset .v1 p ts f j < 2 ^ 62 := record_room hL
  have req := updateList_ok_requires _ _ _ _ _ s t hr
  simp only at req
  obtain ⟨hn6, _, _, m1, m2, m3, m4, _, _, _, _, _, _, _, _, _, hcfg, _⟩ := req
  have h6 : 6 ≤ f.accounts.length := rb_ofNat_le (k := 6) hn (by decide) (by simpa using hn6)
  have W : ∀ j, j < f.accounts.length →
      nxt s (inAt (recordOffset .v1 p ts f j)) = inAt (recordOffset .v1 p ts f (j + 1)) :=
    fun j hj => nxt_record hL hn hj
  have e1 := W 0 (by omega); have e2 := W 1 (by omega); have e3 := W 2 (by omega)
  have e4 := W 3 (by omega); have e5 := W 4 (by omega)
  simp only [Nat.reduceAdd, Nat.zero_add] at e1 e2 e3 e4 e5
  simp only [e1, e2, e3, e4, e5] at m1 m2 m3 m4 hcfg
  obtain ⟨_, hl96, hmag⟩ := hcfg
  have s0 := rb_slot0 (f := f) (by omega)
  have s1 := slot_of_marker hL hn (j := 1) (by omega) m1
  have s2 := slot_of_marker hL hn (j := 2) (by omega) m2
  have s3 := slot_of_marker hL hn (j := 3) (by omega) m3
  have s4 := slot_of_marker hL hn (j := 4) (by omega) m4
  have n0 := rb_next_after (p := p) (ts := ts) (by omega) s0
  have n1 := rb_next_after (p := p) (ts := ts) (by omega) s1
  have n2 := rb_next_after (p := p) (ts := ts) (by omega) s2
  have n3 := rb_next_after (p := p) (ts := ts) (by omega) s3
  have n4 := rb_next_after (p := p) (ts := ts) (by omega) s4
  simp only [Nat.reduceAdd, Nat.zero_add] at n0 n1 n2 n3 n4
  unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at n0 n1 n2 n3 n4
  have m56 := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := 5) (k := 6) (by omega)
    (by omega)
  obtain ⟨oy, hy, hoy⟩ : ∃ oy, (if s.mem (inAt (recordOffset .v1 p ts f 5)) = ABI.nonDupMarker
      then inAt (recordOffset .v1 p ts f 5) else inAt (recordOffset .v1 p ts f 2)) = inAt oy ∧
      ((oy = recordOffset .v1 p ts f 5 ∧
        recordOffset .v1 p ts f 5 + 96 ≤ recordOffset .v1 p ts f 6) ∨
        oy = recordOffset .v1 p ts f 2) := by
    split
    · next hm =>
      have s5 := slot_of_marker hL hn (j := 5) (by omega) hm
      have n5 := rb_next_after (p := p) (ts := ts) (by omega) s5
      simp only [Nat.reduceAdd] at n5
      unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at n5
      exact ⟨_, rfl, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨_, rfl, Or.inr rfl⟩
  have hoyR : oy < 2 ^ 62 := by rcases hoy with ⟨rfl, _⟩ | rfl; exact R 5; exact R 2
  have T : ∀ x, x < 2 ^ 62 → (inAt x).toNat = MM_INPUT_START + x :=
    fun x hx => inAt_toNat (by omega)
  have hID : instrDataOffset .v1 p ts f + f.data.length < 2 ^ 62 := by omega
  have r0 := R 0; have r3 := R 3; have r4 := R 4
  obtain ⟨hle, F, L, B, _, _, _⟩ := fxul_updateList_ok_frame _ _ _ _ _ s t hr hsp hcpi
    (inAt (recordOffset .v1 p ts f 3)) (inAt oy) (inAt (recordOffset .v1 p ts f 4))
    (by simp only [e1, e2, e3]) (by simp only [e1, e2, e3, e4])
    (by simp only [e1, e2, e5]; exact hy.symm)
    (by rw [inAt_add 8 (by simp; omega)]; exact inAt_offStack (by simp; omega))
    (inAt_offStack (by omega)) (inAt_offStack (by omega)) (inAt_offStack (by omega))
    (by rw [inAt_add 8 (by simp; omega)]; exact inAt_offStack (by simp; omega))
    (by rw [T _ r0, T _ hoyR]; rcases hoy with ⟨rfl, _⟩ | rfl <;> omega)
    (by rw [T _ r0, T _ r4]; omega)
    (by rw [T _ r4, T _ hoyR]; rcases hoy with ⟨rfl, _⟩ | rfl <;> omega)
  have hn121 := (fxul_listSize_le hle).2.1
  have hF : rb_InFrame p ts f s t (fun i =>
      (recordOffset .v1 p ts f 0 + 72 ≤ i ∧ i < recordOffset .v1 p ts f 0 + 209) ∨
      (oy + 72 ≤ i ∧ i < oy + 80) ∨ i = recordOffset .v1 p ts f 4 + 95) := by
    intro i hi hw
    have hi2 : i < 2 ^ 62 := by omega
    dsimp only at hw
    refine F (inAt i) (inAt_off hL hi) ?_ ?_ ?_ <;> rw [T _ hi2] <;>
      simp only [T _ r0, T _ hoyR, T _ r4] <;> omega
  apply fxul_hookEffect hL hR hF (by omega)
  · -- the validation account: a list rewritten in place
    obtain ⟨hl16, hdisc⟩ := fxul_updateList_list _ _ _ _ _ s t hr
    have hlen := rb_len_of_read hL (j := 0) (by omega) s0 rfl
    have e := hL.read_du64 (j := 0) (by omega) s0 (i := 0) (by decide)
    rw [accOf_eq (by omega)] at e
    rw [inAt_add (88 + 0) (by simp; omega)] at hdisc
    simp only [UInt64.reduceAdd, UInt64.reduceToNat, Nat.add_zero] at hdisc e
    rw [e] at hdisc
    have h16 : 16 ≤ (s.readU64 (inAt (recordOffset .v1 p ts f 0) + 80)).toNat :=
      UInt64.le_iff_toNat_le.mp hl16
    obtain ⟨_, _, hdat⟩ := hR.record 0 (by omega) s0
    rw [L, B] at hdat
    refine .listKeep ⟨by omega, fxul_take8 (by omega) hdisc⟩
      (fxul_owner_kept hL hR hF (j := 0) (by omega) s0 (fun k _ hw => by (try dsimp only at hw); omega))
      ?_
    rw [hdat]; exact fxul_isList_shape (fxul_listSize_le hle).1
  · intro j hj j0 hacct
    have nj := rb_next_after (p := p) (ts := ts) hj hacct
    unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at nj
    obtain rfl | rfl | rfl | rfl | rfl | h6j :
        j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j := by omega
    · refine ⟨fun k _ hw => by (try dsimp only at hw); omega, fun k _ hw => by (try dsimp only at hw); omega,
        fun ho hse => .same ho (rb_sameExcept_none hse (fun k _ hw => by
          (try dsimp only at hw); omega))⟩
    · refine ⟨fun k _ hw => by (try dsimp only at hw); omega, fun k _ hw => by (try dsimp only at hw); omega,
        fun ho hse => .same ho (rb_sameExcept_none hse (fun k _ hw => by
          (try dsimp only at hw); omega))⟩
    · refine ⟨fun k _ hw => by (try dsimp only at hw); omega, fun k _ hw => by (try dsimp only at hw); omega,
        fun ho hse => .same ho (rb_sameExcept_none hse (fun k _ hw => by
          (try dsimp only at hw); omega))⟩
    · have hl := rb_len_of_read hL hj hacct hl96
      have htag := rb_tag_of_read hL hj hacct (tag := cfgTag) rfl (by rw [hl]; decide)
        (by rw [hmag]; rfl)
      refine ⟨fun k _ hw => by (try dsimp only at hw); omega,
        fun k _ hw => by (try dsimp only at hw); omega,
        fun ho hse => .cfgUpdate _ ⟨by rw [hl]; rfl, htag⟩ ho hse (fun k hk hw => by
          (try dsimp only at hw); omega)⟩
    · refine ⟨fun k _ hw => by (try dsimp only at hw); omega,
        fun k _ hw => by (try dsimp only at hw); omega,
        fun ho hse => .same ho (rb_sameExcept_none hse (fun k _ hw => by
          (try dsimp only at hw); omega))⟩
    · have m6j := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := 6) (k := j) h6j
        (by omega)
      refine ⟨fun k _ hw => by (try dsimp only at hw); omega,
        fun k _ hw => by (try dsimp only at hw); omega,
        fun ho hse => .same ho (rb_sameExcept_none hse (fun k _ hw => by
          (try dsimp only at hw); omega))⟩

/-- **`EntryEffect` reduces to the two remaining parts** (`Initialize`, `SetWallet`). -/
theorem entryEffect_of_init_wallet {C : CryptoPrimitives} {P : Pubkey}
    (hi : InitializeEffect C P) (hw : SetWalletEffect C P) : EntryEffect C P :=
  entryEffect_of_three hi hw (updateListEffect_holds C P)

end HookVerif
