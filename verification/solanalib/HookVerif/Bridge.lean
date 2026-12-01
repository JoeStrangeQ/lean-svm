/-
  HookVerif.Bridge
  The bridge between lean-svm's byte memory (`SvmState`) and Solanalib's runtime view of the
  same instruction.

  `Loaded s bs` says the bytes `bs` sit at `MM_INPUT_START = 0x400000000` in `s.mem`. With
  `bs = Solanalib.Runtime.serialize .v1 p ts f` (Agave 4.3.2 ABI v1 input layout), we PROVE:
  * the hook's account cursor walk (`AccountView.nextCursor`, here `nxt`) visits exactly the
    record offsets `Solanalib.Runtime.recordOffset .v1 p ts f j` (non-duplicate AND duplicate
    records);
  * each field the hook reads (dup marker, signer/writable flags, key, owner, lamports, data
    length, data bytes, and the zero realloc padding after the data) is the corresponding
    Solanalib value.
  Assumed, not proved: that Agave really places these bytes there (Solanalib's
  `serialize` is its model of `serialize_parameters_for_abiv1`, justified by its source review,
  see Solanalib `TRUST.md`), and that the program's stack lies in `[0x200000000, 0x200001000)`.
-/
import HookVerif.Execute
import HookVerif.ByteArith
import Solanalib.Runtime

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8)

/-! ### Addresses in the input region -/

/-- VM address of input-buffer byte `o`. -/
def inAt (o : Nat) : UInt64 := UInt64.ofNat (MM_INPUT_START + o)


theorem inAt_toNat {o : Nat} (h : o < 2 ^ 63) : (inAt o).toNat = MM_INPUT_START + o := by
  unfold inAt; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold MM_INPUT_START at *; omega)]

theorem inAt_add {o : Nat} (k : UInt64) (h : o + k.toNat < 2 ^ 63) :
    inAt o + k = inAt (o + k.toNat) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, inAt_toNat (by omega), inAt_toNat h,
    Nat.mod_eq_of_lt (by unfold MM_INPUT_START at *; omega)]
  omega

theorem inAt_offStack {o n : Nat} (h : o + n < 2 ^ 63) : OffStackRange (inAt o) n := by
  unfold OffStackRange
  rw [inAt_toNat (by omega)]
  unfold MM_INPUT_START at *
  simp only [STACK_HI]
  omega

/-! ### The loaded buffer -/

/-- The bytes `bs` are at `MM_INPUT_START` in `s`. `room` (`< 2^62`, true of every real input,
which is `< 2^32`) only rules out address wrap-around. -/
structure Loaded (s : SvmState) (bs : Bytes) : Prop where
  room : bs.length < 2 ^ 62
  byte : ∀ i (h : i < bs.length), s.mem (inAt i) = bs[i]

theorem Loaded.slice_byte {s : SvmState} {bs xs : Bytes} (hL : Loaded s bs) {o n : Nat}
    (hs : slice bs o n = xs) (hn : o + n ≤ bs.length) {k : Nat} (hk : k < n) :
    s.mem (inAt (o + k)) = xs.getD k 0 := by
  rw [hL.byte (o + k) (by omega), ← hs]
  simp [slice, hk, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

/-- Little-endian `u64` load as `leNat` of the eight bytes. -/
theorem readU64_leNat (s : SvmState) (p : UInt64) :
    (s.readU64 p).toNat = leNat [s.mem p, s.mem (p + 1), s.mem (p + 2), s.mem (p + 2 + 1),
      s.mem (p + 4), s.mem (p + 4 + 1), s.mem (p + 4 + 2), s.mem (p + 4 + 3)] := by
  rw [readU64_toNat, readU32_toNat, readU32_toNat]
  simp only [leNat]
  have e3 : p + 3 = p + 2 + 1 := by rw [UInt64.add_assoc]; rfl
  rw [e3]
  omega

theorem leNat_u64le {v : Nat} (h : v < 2 ^ 64) : leNat (u64le v) = v :=
  Solanalib.Runtime.leNat_leBytes_of_lt (by simpa using h)

theorem u64le_length (v : Nat) : (u64le v).length = 8 := by simp [u64le]

/-- A `u64` field of the buffer reads back as its Solanalib value. -/
theorem Loaded.readU64 {s : SvmState} {bs : Bytes} (hL : Loaded s bs) {o v : Nat}
    (hs : slice bs o 8 = u64le v) (hn : o + 8 ≤ bs.length) (hv : v < 2 ^ 64) :
    s.readU64 (inAt o) = UInt64.ofNat v := by
  apply UInt64.toNat_inj.mp
  rw [readU64_leNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv]
  have hr := hL.room
  have b : ∀ k (hk : k < 8), s.mem (inAt o + UInt64.ofNat k) = (u64le v).getD k 0 := by
    intro k hk
    rw [inAt_add _ (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hL.slice_byte hs hn hk
  have e0 := b 0 (by decide); have e1 := b 1 (by decide); have e2 := b 2 (by decide)
  have e3 := b 3 (by decide); have e4 := b 4 (by decide); have e5 := b 5 (by decide)
  have e6 := b 6 (by decide); have e7 := b 7 (by decide)
  rw [show inAt o + UInt64.ofNat 0 = inAt o from UInt64.add_zero _] at e0
  have q1 : inAt o + 1 = inAt o + UInt64.ofNat 1 := rfl
  have q2 : inAt o + 2 = inAt o + UInt64.ofNat 2 := rfl
  have q3 : inAt o + 2 + 1 = inAt o + UInt64.ofNat 3 := by rw [UInt64.add_assoc]; rfl
  have q4 : inAt o + 4 = inAt o + UInt64.ofNat 4 := rfl
  have q5 : inAt o + 4 + 1 = inAt o + UInt64.ofNat 5 := by rw [UInt64.add_assoc]; rfl
  have q6 : inAt o + 4 + 2 = inAt o + UInt64.ofNat 6 := by rw [UInt64.add_assoc]; rfl
  have q7 : inAt o + 4 + 3 = inAt o + UInt64.ofNat 7 := by rw [UInt64.add_assoc]; rfl
  rw [q7, q6, q5, q3, q4, q2, q1, e0, e1, e2, e3, e4, e5, e6, e7]
  have hl := u64le_length v
  conv => rhs; rw [← leNat_u64le hv]
  match h8 : u64le v, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => rfl

end HookVerif

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField)

/-! ### Records of the serialized buffer -/

theorem prefixLen_succ {recs : List Bytes} {j : Nat} (hj : j < recs.length) :
    prefixLen recs (j + 1) = prefixLen recs j + recs[j].length := by
  unfold prefixLen
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hj]
  simp

theorem recordOffset_succ (p : Profile) (ts : TxState) (f : Frame) {j : Nat}
    (hj : j < (records .v1 p ts f).length) :
    recordOffset .v1 p ts f (j + 1) =
      recordOffset .v1 p ts f j + (records .v1 p ts f)[j].length := by
  unfold recordOffset; rw [prefixLen_succ hj]; omega

theorem serializeBody_length_ge (p : Profile) (ts : TxState) (f : Frame) :
    8 + (records .v1 p ts f).flatten.length ≤ (serializeBody .v1 p ts f).length := by
  unfold serializeBody; simp [u64le]

theorem serialize_length_ge (p : Profile) (ts : TxState) (f : Frame) :
    (serializeBody .v1 p ts f).length ≤ (serialize .v1 p ts f).length := by
  unfold serialize; split
  · split <;> simp
  · exact Nat.le_refl _

theorem record_end_le (p : Profile) (ts : TxState) (f : Frame) {j : Nat}
    (hj : j < (records .v1 p ts f).length) :
    recordOffset .v1 p ts f j + (records .v1 p ts f)[j].length ≤ (serialize .v1 p ts f).length := by
  have h1 := Solanalib.Runtime.prefixLen_le_length hj
  have h2 := serializeBody_length_ge p ts f
  have h3 := serialize_length_ge p ts f
  unfold recordOffset; omega

/-- A byte of record `j` read from memory. -/
theorem Loaded.record_byte {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j < (records .v1 p ts f).length)
    {k : Nat} (hk : k < (records .v1 p ts f)[j].length) :
    s.mem (inAt (recordOffset .v1 p ts f j + k)) = (records .v1 p ts f)[j].getD k 0 := by
  have hend := record_end_le p ts f hj
  have hs := Solanalib.Runtime.slice_serialize_record (abi := .v1) (p := p) (ts := ts) (f := f)
    (j := j) (k := k) (n := 1) hj (by omega)
  have := hL.slice_byte (o := recordOffset .v1 p ts f j + k) (n := 1) (xs := slice _ k 1) hs
    (by omega) (k := 0) (by decide)
  rw [Nat.add_zero] at this
  rw [this]
  simp [slice, List.getD_eq_getElem?_getD]

/-- A `u64` field of record `j` read from memory. -/
theorem Loaded.record_u64 {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j < (records .v1 p ts f).length)
    {k v : Nat} (hf : slice (records .v1 p ts f)[j] k 8 = u64le v)
    (hk : k + 8 ≤ (records .v1 p ts f)[j].length) (hv : v < 2 ^ 64) :
    s.readU64 (inAt (recordOffset .v1 p ts f j + k)) = UInt64.ofNat v := by
  have hend := record_end_le p ts f hj
  apply hL.readU64 _ (by omega) hv
  rw [Solanalib.Runtime.slice_serialize_record hj hk, hf]

theorem records_getElem (p : Profile) (ts : TxState) (f : Frame) {j : Nat}
    (hj : j < (records .v1 p ts f).length) :
    (records .v1 p ts f)[j] =
      slotRecord .v1 p ts (slotOf f j (f.accounts[j]'(by
        simpa [Solanalib.Runtime.records_length] using hj))) := by
  simp [records, slots]

/-- The slot of instruction account `j`: either a duplicate of an EARLIER account, or the
account itself. -/
theorem slotOf_cases (f : Frame) (j : Nat) (ia : InstrAcct) :
    (∃ k, k < j ∧ slotOf f j ia = .dup k) ∨ slotOf f j ia = .acct ia := by
  unfold slotOf
  split
  · next k _ =>
    split
    · next hk => exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr rfl
  · exact Or.inr rfl

end HookVerif

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField)

/-! ### Bytes of one aligned record -/

theorem recordV1_byte0 (sg wr : Bool) (k : Pubkey) (a : Account) (re : Nat) :
    (recordV1 sg wr k a re).getD 0 0 = 0xFF := rfl
theorem recordV1_byte1 (sg wr : Bool) (k : Pubkey) (a : Account) (re : Nat) :
    (recordV1 sg wr k a re).getD 1 0 = boolByte sg := rfl
theorem recordV1_byte2 (sg wr : Bool) (k : Pubkey) (a : Account) (re : Nat) :
    (recordV1 sg wr k a re).getD 2 0 = boolByte wr := rfl

/-- Data byte `i` (and the zero realloc padding after the data). -/
theorem recordV1_data (sg wr : Bool) (k : Pubkey) (a : Account) (re : Nat) {i : Nat}
    (hi : i < a.data.length + MAX_PERMITTED_DATA_INCREASE) :
    (recordV1 sg wr k a re).getD (88 + i) 0 = a.data.getD i 0 := by
  have hk := k.length_eq
  have ho := a.owner.length_eq
  have e : recordV1 sg wr k a re =
      (headerV1 sg wr a.executable ++ k.bytes ++ a.owner.bytes ++ u64le a.lamports ++
        u64le a.data.length) ++
      (a.data ++ (List.replicate (MAX_PERMITTED_DATA_INCREASE + pad8 a.data.length) 0 ++
        u64le re)) := by
    simp [recordV1, List.append_assoc]
  have hl : (headerV1 sg wr a.executable ++ k.bytes ++ a.owner.bytes ++ u64le a.lamports ++
      u64le a.data.length).length = 88 := by
    simp [hk, ho, u64le, headerV1]
  rw [e]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
  by_cases hd : i < a.data.length
  · rw [List.getElem?_append_left hd]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left
      (by simp only [List.length_replicate]; omega)]
    rw [List.getElem?_eq_none (by omega : a.data.length ≤ i)]
    simp only [List.getElem?_replicate]
    split <;> rfl

theorem dupRecord_byte0 (k : Nat) : (dupRecord .v1 k).getD 0 0 = UInt8.ofNat k := rfl
theorem dupRecord_length (k : Nat) : (dupRecord .v1 k).length = 8 := rfl

end HookVerif

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField)

/-! ### The cursor walk visits exactly Solanalib's record offsets -/

/-- `(len + 10343) &&& ~7` is the aligned record length `96 + len + 10240 + pad8 len`. -/
theorem stride_eq (len : Nat) (h : len < 2 ^ 63) :
    ((UInt64.ofNat len + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat =
      96 + len + MAX_PERMITTED_DATA_INCREASE + pad8 len := by
  show ((UInt64.ofNat len + 10343) &&& 0xFFFFFFFFFFFFFFF8).toNat = _
  rw [and_mask8, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := len) (by omega)]
  simp only [UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  unfold pad8 MAX_PERMITTED_DATA_INCREASE
  omega

theorem records_length' (p : Profile) (ts : TxState) (f : Frame) :
    (records .v1 p ts f).length = f.accounts.length :=
  Solanalib.Runtime.records_length .v1 p ts f

/-- **Bridge: the cursor walk.** From the record of instruction account `j`, lean-svm's
`nextCursor` (`nxt`) lands exactly on Solanalib's record offset of account `j + 1`, for
non-duplicate AND duplicate records. -/
theorem nxt_record {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) (hn : f.accounts.length ≤ 255) {j : Nat}
    (hj : j < f.accounts.length) :
    nxt s (inAt (recordOffset .v1 p ts f j)) = inAt (recordOffset .v1 p ts f (j + 1)) := by
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hend := record_end_le p ts f hj'
  have hroom := hL.room
  rw [recordOffset_succ p ts f hj']
  have hrec := records_getElem p ts f hj'
  rcases slotOf_cases f j (f.accounts[j]) with ⟨k, hkj, hdup⟩ | hacct
  · -- duplicate: an 8-byte record whose first byte is the earlier index `k < 255`
    rw [hdup] at hrec
    have hlen : (records .v1 p ts f)[j].length = 8 := by rw [hrec]; rfl
    have hb := hL.record_byte hj' (k := 0) (by rw [hlen]; decide)
    rw [Nat.add_zero, hrec] at hb
    unfold nxt
    rw [if_neg (by
      rw [hb]; intro e
      have := congrArg UInt8.toNat e
      simp only [slotRecord, dupRecord_byte0, UInt8.toNat_ofNat] at this
      simp at this; omega)]
    rw [hlen]
    exact inAt_add 8 (by simp; omega)
  · -- full record: marker `0xFF`, `u64` data length at 80, stride = record length
    rw [hacct] at hrec
    simp only [slotRecord] at hrec
    have hlen := Solanalib.Runtime.length_recordV1 (f.accounts[j]).signer (f.accounts[j]).writable
      (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
      (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
    rw [← hrec] at hlen
    have hb := hL.record_byte hj' (k := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hrec, recordV1_byte0] at hb
    have hfields := Solanalib.Runtime.recordV1_fields (f.accounts[j]).signer
      (f.accounts[j]).writable (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
      (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
    have hdl := hL.record_u64 hj' (k := 80) (v := (ts.acct (f.accounts[j]).txIdx).data.length)
      (by rw [hrec]; exact hfields.2.2.2.2.1) (by rw [hlen]; omega)
      (by omega)
    unfold nxt
    rw [if_pos hb]
    rw [show inAt (recordOffset .v1 p ts f j) + ABI.accDataLenOffset =
        inAt (recordOffset .v1 p ts f j + 80) from inAt_add 80 (by simp; omega), hdl]
    rw [inAt_add _ (by
      rw [stride_eq _ (by omega)]; omega),
      stride_eq _ (by omega), hlen]

end HookVerif

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField)

/-! ### Which slot a marker byte denotes, and the account behind a duplicate -/

/-- A duplicate slot refers to an earlier instruction account with the SAME transaction index,
so it denotes the same Solanalib account. -/
theorem slotOf_dup_txIdx {f : Frame} {j : Nat} {ia : InstrAcct} {k : Nat}
    (h : slotOf f j ia = .dup
        k) : ∃ hk : k < f.accounts.length, (f.accounts[k]).txIdx = ia.txIdx := by
  unfold slotOf at h
  split at h
  · next k' hf =>
    split at h
    · cases h
      unfold Solanalib.Runtime.Frame.firstIdx at hf
      obtain ⟨hk, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      exact ⟨hk, by simpa using hp⟩
    · cases h
  · cases h

/-- The marker byte of record `j` is `0xFF` exactly for a full (non-duplicate) record. -/
theorem slot_of_marker {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) (hn : f.accounts.length ≤ 255) {j : Nat}
    (hj : j < f.accounts.length)
    (hm : s.mem (inAt (recordOffset .v1 p ts f j)) = ABI.nonDupMarker) :
    slotOf f j (f.accounts[j]) = .acct (f.accounts[j]) := by
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := records_getElem p ts f hj'
  rcases slotOf_cases f j (f.accounts[j]) with ⟨k, hkj, hdup⟩ | hacct
  · exfalso
    rw [hdup] at hrec
    have hb := hL.record_byte hj' (k := 0) (by rw [hrec]; exact Nat.zero_lt_succ _)
    rw [Nat.add_zero, hrec, hm] at hb
    have := congrArg UInt8.toNat hb
    simp only [slotRecord, dupRecord_byte0, UInt8.toNat_ofNat] at this
    simp at this; omega
  · exact hacct

/-- The duplicate marker of record `j` names the earlier account index `k`. -/
theorem dup_of_marker {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) (hn : f.accounts.length ≤ 255) {j : Nat}
    (hj : j < f.accounts.length) {k : UInt8}
    (hm : s.mem (inAt (recordOffset .v1 p ts f j)) = k) (hk : k ≠ ABI.nonDupMarker) :
    slotOf f j (f.accounts[j]) = .dup k.toNat := by
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := records_getElem p ts f hj'
  rcases slotOf_cases f j (f.accounts[j]) with ⟨k', hkj, hdup⟩ | hacct
  · rw [hdup] at hrec ⊢
    have hb := hL.record_byte hj' (k := 0) (by rw [hrec]; exact Nat.zero_lt_succ _)
    rw [Nat.add_zero, hrec, hm] at hb
    simp only [slotRecord, dupRecord_byte0] at hb
    rw [hb]
    congr 1
    simp only [UInt8.toNat_ofNat']
    omega
  · exfalso
    rw [hacct] at hrec
    simp only [slotRecord] at hrec
    have hlen := Solanalib.Runtime.length_recordV1 (f.accounts[j]).signer (f.accounts[j]).writable
      (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
      (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
    rw [← hrec] at hlen
    have hb := hL.record_byte hj' (k := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hrec, recordV1_byte0, hm] at hb
    exact hk hb

/-! ### Fields of a full record -/

/-- For a full record, byte `k` of the record is byte `k` of `recordV1` of the Solanalib account. -/
theorem acct_record {p : Profile} {ts : TxState} {f : Frame}
    {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    (records .v1 p ts f)[j]'(by rw [records_length']; exact hj) =
      recordV1 (f.accounts[j]).signer (f.accounts[j]).writable (ts.key (f.accounts[j]).txIdx)
        (ts.acct (f.accounts[j]).txIdx) (rentEpochField p (ts.acct (f.accounts[j]).txIdx)) := by
  rw [records_getElem p ts f, hacct]; rfl

/-- Data byte `i` of a full record (zero padding beyond the data, up to the realloc region). -/
theorem Loaded.data_byte {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) {i : Nat}
    (hi : i < (ts.acct (f.accounts[j]).txIdx).data.length + MAX_PERMITTED_DATA_INCREASE) :
    s.mem (inAt (recordOffset .v1 p ts f j + (88 + i))) =
      (ts.acct (f.accounts[j]).txIdx).data.getD i 0 := by
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := acct_record (p := p) (ts := ts) hj hacct
  have hlen := Solanalib.Runtime.length_recordV1 (f.accounts[j]).signer (f.accounts[j]).writable
    (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
    (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
  rw [← hrec] at hlen
  rw [hL.record_byte hj' (by rw [hlen]; unfold pad8; omega), hrec, recordV1_data _ _ _ _ _ hi]

/-- Header byte `k < 88` of a full record. -/
theorem Loaded.header_byte {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) {k : Nat} (hk : k < 88) :
    s.mem (inAt (recordOffset .v1 p ts f j + k)) =
      (recordV1 (f.accounts[j]).signer (f.accounts[j]).writable (ts.key (f.accounts[j]).txIdx)
        (ts.acct (f.accounts[j]).txIdx) (rentEpochField p (ts.acct
            (f.accounts[j]).txIdx))).getD k 0 := by
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := acct_record (p := p) (ts := ts) hj hacct
  have hlen := Solanalib.Runtime.length_recordV1 (f.accounts[j]).signer (f.accounts[j]).writable
    (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
    (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
  rw [← hrec] at hlen
  rw [hL.record_byte hj' (by rw [hlen]; omega), hrec]

end HookVerif
