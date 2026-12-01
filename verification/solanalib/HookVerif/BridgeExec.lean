/-
  HookVerif.BridgeExec
  `Execute` stated against Solanalib's runtime view: for the input buffer Agave builds
  (`Solanalib.Runtime.serialize .v1 p ts f`), a successful `handleExecute` implies that the
  policy allows the transfer decoded from the Solanalib ACCOUNTS (`ts.acct …`) and the
  instruction DATA (`f.data`), with list shape 0 and list shape 1 stated separately.
-/
import HookVerif.Bridge

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField instrDataOffset)

/-! ### Decoders over Solanalib bytes (missing bytes read as zero, as the padding does) -/

/-- Little-endian `u64` at byte `i` of `d`. -/
def du64 (d : Bytes) (i : Nat) : UInt64 :=
  UInt64.ofNat (leNat [d.getD i 0, d.getD (i + 1) 0, d.getD (i + 2) 0, d.getD (i + 3) 0,
    d.getD (i + 4) 0, d.getD (i + 5) 0, d.getD (i + 6) 0, d.getD (i + 7) 0])

/-- Little-endian `u32` at byte `i` of `d`. -/
def du32 (d : Bytes) (i : Nat) : UInt32 :=
  UInt32.ofNat (leNat [d.getD i 0, d.getD (i + 1) 0, d.getD (i + 2) 0, d.getD (i + 3) 0])

/-- The policy config, decoded from the config account's data (96-byte layout). -/
def cfgOfData (d : Bytes) : PolicyConfig :=
  { paused := d.getD 5 0 != 0, maxAmount := du64 d 80, senderMode := d.getD 8 0,
    receiverMode := d.getD 9 0, limitOn := d.getD 10 0 != 0, walletCap := du64 d 88 }

/-- A 32-byte key at byte `o` of `d`, as the policy's four words. -/
def keyOfData (d : Bytes) (o : Nat) : Key :=
  { w0 := du64 d o, w1 := du64 d (o + 8), w2 := du64 d (o + 16), w3 := du64 d (o + 24) }

/-- A wallet entry's status as the hook reports it: listed flags when owned by the hook. -/
def entryStatusSol (a : Account) (prog : Pubkey) : UInt64 :=
  if a.owner = prog then 0x100 ||| (a.data.getD 5 0).toUInt64 else 0

/-- The Solanalib account of instruction account `j`. -/
def accOf (ts : TxState) (f : Frame) (j : Nat) : Account :=
  ts.acct (f.accounts.getD j default).txIdx

/-! ### Reading words of the buffer -/

theorem readU64_inAt {s : SvmState} {o : Nat} (ho : o + 8 < 2 ^ 63) (g : Nat → UInt8)
    (hb : ∀ k, k < 8 → s.mem (inAt (o + k)) = g k) :
    s.readU64 (inAt o) = UInt64.ofNat (leNat [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7]) := by
  apply UInt64.toNat_inj.mp
  have hlt : leNat [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7] < 2 ^ 64 := by
    have h := Solanalib.Runtime.leNat_lt [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7]
    simpa using h
  rw [readU64_leNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have q : ∀ k : Nat, k < 8 → s.mem (inAt o + UInt64.ofNat k) = g k := by
    intro k hk
    rw [inAt_add _ (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hb k hk
  have q0 := hb 0 (by decide)
  rw [Nat.add_zero] at q0
  rw [q0, show inAt o + 1 = inAt o + UInt64.ofNat 1 from rfl, q 1 (by decide),
    show inAt o + 2 + 1 = inAt o + UInt64.ofNat 3 by rw [UInt64.add_assoc]; rfl, q 3 (by decide),
    show inAt o + 2 = inAt o + UInt64.ofNat 2 from rfl, q 2 (by decide),
    show inAt o + 4 + 1 = inAt o + UInt64.ofNat 5 by rw [UInt64.add_assoc]; rfl, q 5 (by decide),
    show inAt o + 4 + 2 = inAt o + UInt64.ofNat 6 by rw [UInt64.add_assoc]; rfl, q 6 (by decide),
    show inAt o + 4 + 3 = inAt o + UInt64.ofNat 7 by rw [UInt64.add_assoc]; rfl, q 7 (by decide),
    show inAt o + 4 = inAt o + UInt64.ofNat 4 from rfl, q 4 (by decide)]

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField instrDataOffset)

theorem readU32_inAt {s : SvmState} {o : Nat} (ho : o + 4 < 2 ^ 63) (g : Nat → UInt8)
    (hb : ∀ k, k < 4 → s.mem (inAt (o + k)) = g k) :
    s.readU32 (inAt o) = UInt32.ofNat (leNat [g 0, g 1, g 2, g 3]) := by
  apply UInt32.toNat_inj.mp
  have hlt : leNat [g 0, g 1, g 2, g 3] < 2 ^ 32 := by
    have h := Solanalib.Runtime.leNat_lt [g 0, g 1, g 2, g 3]
    simpa using h
  rw [readU32_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have q : ∀ k : Nat, k < 4 → s.mem (inAt o + UInt64.ofNat k) = g k := by
    intro k hk
    rw [inAt_add _ (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hb k hk
  have q0 := hb 0 (by decide)
  rw [Nat.add_zero] at q0
  rw [q0, show inAt o + 1 = inAt o + UInt64.ofNat 1 from rfl, q 1 (by decide),
    show inAt o + 2 = inAt o + UInt64.ofNat 2 from rfl, q 2 (by decide),
    show inAt o + 3 = inAt o + UInt64.ofNat 3 from rfl, q 3 (by decide)]
  simp only [leNat]; omega

/-! ### Where things are in the buffer -/

theorem prefixLen_le_flatten (recs : List Bytes) (j :
    Nat) : prefixLen recs j ≤ recs.flatten.length := by
  unfold prefixLen
  induction recs generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => simp
    | succ j => simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
        List.length_append]; have := ih j; omega

theorem recordOffset_le (p : Profile) (ts : TxState) (f : Frame) (j : Nat) :
    recordOffset .v1 p ts f j + 8 ≤ (serialize .v1 p ts f).length := by
  have h1 := prefixLen_le_flatten (records .v1 p ts f) j
  have h2 := serializeBody_length_ge p ts f
  have h3 := serialize_length_ge p ts f
  have h4 : 8 + (records .v1 p ts f).flatten.length + 8 ≤ (serializeBody .v1 p ts f).length := by
    unfold serializeBody; simp [u64le]; omega
  unfold recordOffset; omega

theorem recordOffset_zero (p : Profile) (ts : TxState) (f : Frame) :
    recordOffset .v1 p ts f 0 = 8 := by simp [recordOffset, prefixLen]

/-- The instruction data and the program id follow the account records. -/
theorem serialize_tail (p : Profile) (ts : TxState) (f : Frame) :
    slice (serialize .v1 p ts f) (instrDataOffset .v1 p ts f)
      (f.data.length + 32) = f.data ++ (ts.key f.programIdx).bytes := by
  have hk := (ts.key f.programIdx).length_eq
  have hbody : slice (serializeBody .v1 p ts f) (instrDataOffset .v1 p ts f) (f.data.length + 32) =
      f.data ++ (ts.key f.programIdx).bytes := by
    unfold serializeBody instrDataOffset
    rw [Solanalib.Runtime.slice_append_right (by simp [u64le]),
      Solanalib.Runtime.slice_append_right (by simp [u64le]),
      Solanalib.Runtime.slice_append_right (by simp [u64le])]
    simp only [Solanalib.Runtime.u64le, Solanalib.Runtime.length_leBytes]
    rw [show 8 + (records Abi.v1 p ts f).flatten.length + 8 - 8 -
        (records Abi.v1 p ts f).flatten.length - 8 = 0 by omega]
    unfold slice
    rw [List.drop_zero, List.take_of_length_le (by simp [hk])]
  have hlen : instrDataOffset .v1 p ts f + (f.data.length + 32) ≤ (serializeBody .v1 p ts
      f).length := by
    unfold serializeBody instrDataOffset; simp [u64le, hk]; omega
  unfold serialize
  split
  · split
    · rw [Solanalib.Runtime.slice_append_left hlen]; exact hbody
    · exact hbody
  · exact hbody

theorem serialize_tail_length (p : Profile) (ts : TxState) (f : Frame) :
    instrDataOffset .v1 p ts f + (f.data.length + 32) ≤ (serialize .v1 p ts f).length := by
  have hk := (ts.key f.programIdx).length_eq
  have h3 := serialize_length_ge p ts f
  have : instrDataOffset .v1 p ts f + (f.data.length + 32) ≤ (serializeBody .v1 p ts f).length := by
    unfold serializeBody instrDataOffset; simp [u64le, hk]; omega
  omega

theorem Loaded.ix_byte {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) {i : Nat} (hi : i < f.data.length) :
    s.mem (inAt (instrDataOffset .v1 p ts f + i)) = f.data.getD i 0 := by
  rw [hL.slice_byte (serialize_tail p ts f) (serialize_tail_length p ts f) (by omega : i <
      f.data.length + 32)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem Loaded.prog_byte {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) {k : Nat} (hk : k < 32) :
    s.mem (inAt (instrDataOffset .v1 p ts f + f.data.length + k)) =
      (ts.key f.programIdx).bytes.getD k 0 := by
  rw [Nat.add_assoc, hL.slice_byte (serialize_tail p ts f) (serialize_tail_length p ts f)
    (by omega : f.data.length + k < f.data.length + 32)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField instrDataOffset)

/-! ### Comparing keys word-by-word is comparing `Pubkey`s -/

theorem leNat_inj : ∀ {a b : Bytes}, a.length = b.length → leNat a = leNat b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, he => by
    simp only [leNat] at he
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hx := x.toNat_lt; have hy := y.toNat_lt
    have h1 : x.toNat = y.toNat := by omega
    have h2 : leNat xs = leNat ys := by omega
    rw [UInt8.toNat_inj.mp h1, leNat_inj hl h2]

def chunk (k : Pubkey) (i : Nat) : List UInt8 :=
  [k.bytes.getD i 0, k.bytes.getD (i + 1) 0, k.bytes.getD (i + 2) 0, k.bytes.getD (i + 3) 0,
    k.bytes.getD (i + 4) 0, k.bytes.getD (i + 5) 0, k.bytes.getD (i + 6) 0, k.bytes.getD (i + 7) 0]

theorem ofNat_leNat_chunk_inj {a b : Pubkey} {i : Nat}
    (h : UInt64.ofNat (leNat (chunk a i)) = UInt64.ofNat (leNat (chunk b i))) :
    chunk a i = chunk b i := by
  have ha : leNat (chunk a i) < 2 ^ 64 := by
    have := Solanalib.Runtime.leNat_lt (chunk a i); simpa [chunk] using this
  have hb : leNat (chunk b i) < 2 ^ 64 := by
    have := Solanalib.Runtime.leNat_lt (chunk b i); simpa [chunk] using this
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact leNat_inj (by simp [chunk]) this

theorem pubkey_eq_of_chunks {a b : Pubkey} (h0 : chunk a 0 = chunk b 0) (h8 : chunk a 8 = chunk b 8)
    (h16 : chunk a 16 = chunk b 16) (h24 : chunk a 24 = chunk b 24) : a = b := by
  have ha := a.length_eq; have hb := b.length_eq
  have hbytes : a.bytes = b.bytes := by
    apply List.ext_getElem (by rw [ha, hb])
    intro k hk1 hk2
    have e : a.bytes.getD k 0 = b.bytes.getD k 0 := by
      simp only [chunk, List.cons.injEq] at h0 h8 h16 h24
      rw [ha] at hk1
      have : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) := by omega
      rcases this with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · match k, h with
        | 0, _ => exact h0.1
        | 1, _ => exact h0.2.1
        | 2, _ => exact h0.2.2.1
        | 3, _ => exact h0.2.2.2.1
        | 4, _ => exact h0.2.2.2.2.1
        | 5, _ => exact h0.2.2.2.2.2.1
        | 6, _ => exact h0.2.2.2.2.2.2.1
        | 7, _ => exact h0.2.2.2.2.2.2.2.1
      · obtain ⟨d, rfl⟩ : ∃ d, k = 8 + d := ⟨k - 8, by omega⟩
        match d, (by omega : d < 8) with
        | 0, _ => exact h8.1
        | 1, _ => exact h8.2.1
        | 2, _ => exact h8.2.2.1
        | 3, _ => exact h8.2.2.2.1
        | 4, _ => exact h8.2.2.2.2.1
        | 5, _ => exact h8.2.2.2.2.2.1
        | 6, _ => exact h8.2.2.2.2.2.2.1
        | 7, _ => exact h8.2.2.2.2.2.2.2.1
      · obtain ⟨d, rfl⟩ : ∃ d, k = 16 + d := ⟨k - 16, by omega⟩
        match d, (by omega : d < 8) with
        | 0, _ => exact h16.1
        | 1, _ => exact h16.2.1
        | 2, _ => exact h16.2.2.1
        | 3, _ => exact h16.2.2.2.1
        | 4, _ => exact h16.2.2.2.2.1
        | 5, _ => exact h16.2.2.2.2.2.1
        | 6, _ => exact h16.2.2.2.2.2.2.1
        | 7, _ => exact h16.2.2.2.2.2.2.2.1
      · obtain ⟨d, rfl⟩ : ∃ d, k = 24 + d := ⟨k - 24, by omega⟩
        match d, (by omega : d < 8) with
        | 0, _ => exact h24.1
        | 1, _ => exact h24.2.1
        | 2, _ => exact h24.2.2.1
        | 3, _ => exact h24.2.2.2.1
        | 4, _ => exact h24.2.2.2.2.1
        | 5, _ => exact h24.2.2.2.2.2.1
        | 6, _ => exact h24.2.2.2.2.2.2.1
        | 7, _ => exact h24.2.2.2.2.2.2.2.1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2] using e
  cases a; cases b; simp only at hbytes; subst hbytes; rfl

/-- `keyEq` over two 32-byte keys laid out in the buffer is `Pubkey` equality. -/
theorem keyEq_inAt {s : SvmState} {a b : Nat} (ha : a + 32 < 2 ^ 63) (hb : b + 32 < 2 ^ 63)
    (ka kb : Pubkey) (hka : ∀ k, k < 32 → s.mem (inAt (a + k)) = ka.bytes.getD k 0)
    (hkb : ∀ k, k < 32 → s.mem (inAt (b + k)) = kb.bytes.getD k 0) :
    keyEq s (inAt a) (inAt b) = decide (ka = kb) := by
  have w : ∀ (c : Nat) (kc : Pubkey) (i : Nat), c + 32 < 2 ^ 63 → i + 8 ≤ 32 →
      (∀ k, k < 32 → s.mem (inAt (c + k)) = kc.bytes.getD k 0) →
      s.readU64 (inAt (c + i)) = UInt64.ofNat (leNat (chunk kc i)) := by
    intro c kc i hc hi hk
    rw [readU64_inAt (by omega) (fun k => kc.bytes.getD (i + k) 0)
      (fun k hk' => by rw [Nat.add_assoc]; exact hk (i + k) (by omega))]
    rfl
  unfold keyEq
  rw [show inAt a = inAt (a + 0) from rfl, show inAt b = inAt (b + 0) from rfl,
    inAt_add 8 (by simp; omega), inAt_add 8 (by simp; omega),
    inAt_add 16 (by simp; omega), inAt_add 16 (by simp; omega),
    inAt_add 24 (by simp; omega), inAt_add 24 (by simp; omega)]
  simp only [UInt64.reduceToNat, Nat.zero_add]
  rw [w a ka 0 ha (by decide) hka, w b kb 0 hb (by decide) hkb, w a ka 8 ha (by decide) hka,
    w b kb 8 hb (by decide) hkb, w a ka 16 ha (by decide) hka, w b kb 16 hb (by decide) hkb,
    w a ka 24 ha (by decide) hka, w b kb 24 hb (by decide) hkb]
  by_cases he : ka = kb
  · subst he; simp
  · simp only [he, decide_false]
    apply Bool.eq_false_iff.mpr
    intro hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact he (pubkey_eq_of_chunks (ofNat_leNat_chunk_inj hc.1.1.1) (ofNat_leNat_chunk_inj hc.1.1.2)
      (ofNat_leNat_chunk_inj hc.1.2) (ofNat_leNat_chunk_inj hc.2))

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField instrDataOffset)

/-! ### Reading a full record's data through `inAt` -/

section
variable {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}

theorem accOf_eq {j : Nat} (hj : j < f.accounts.length) :
    accOf ts f j = ts.acct (f.accounts[j]).txIdx := by
  simp [accOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem Loaded.dbyte (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) {i : Nat} (hi : i < 10240) :
    s.mem (inAt (recordOffset .v1 p ts f j + (88 + i))) = (accOf ts f j).data.getD i 0 := by
  rw [accOf_eq hj]
  exact hL.data_byte hj hacct (by unfold MAX_PERMITTED_DATA_INCREASE; omega)

theorem record_room (hL : Loaded s (serialize .v1 p ts f)) (j : Nat) :
    recordOffset .v1 p ts f j < 2 ^ 62 := by
  have := recordOffset_le p ts f j; have := hL.room; omega

theorem Loaded.read_du64 (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j <
    f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) {i : Nat} (hi : i + 8 ≤ 10240) :
    s.readU64 (inAt (recordOffset .v1 p ts f j + (88 + i))) = du64 (accOf ts f j).data i := by
  have hr := record_room hL j
  rw [readU64_inAt (by omega) (fun k => (accOf ts f j).data.getD (i + k) 0)
    (fun k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact hL.dbyte hj hacct (by omega))]
  rfl

theorem Loaded.read_du32 (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j <
    f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) {i : Nat} (hi : i + 4 ≤ 10240) :
    s.readU32 (inAt (recordOffset .v1 p ts f j + (88 + i))) = du32 (accOf ts f j).data i := by
  have hr := record_room hL j
  rw [readU32_inAt (by omega) (fun k => (accOf ts f j).data.getD (i + k) 0)
    (fun k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact hL.dbyte hj hacct (by omega))]
  rfl

/-- The policy view of a full config record is `cfgOfData` of the Solanalib account data. -/
theorem Loaded.cfgOf_eq (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j <
    f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    cfgOf s (inAt (recordOffset .v1 p ts f j)) = cfgOfData (accOf ts f j).data := by
  have hr := record_room hL j
  unfold cfgOf cfgOfData
  simp only [SvmState.readU8]
  rw [inAt_add (88 + 5) (by simp; omega), inAt_add (88 + 80) (by simp; omega),
    inAt_add (88 + 8) (by simp; omega), inAt_add (88 + 9) (by simp; omega),
    inAt_add (88 + 10) (by simp; omega), inAt_add (88 + 88) (by simp; omega)]
  rw [show (88 + 5 : UInt64).toNat = 88 + 5 from rfl,
      show (88 + 80 : UInt64).toNat = 88 + 80 from rfl,
    show (88 + 8 : UInt64).toNat = 88 + 8 from rfl, show (88 + 9 : UInt64).toNat = 88 + 9 from rfl,
    show (88 + 10 : UInt64).toNat = 88 + 10 from rfl,
    show (88 + 88 : UInt64).toNat = 88 + 88 from rfl]
  rw [hL.dbyte hj hacct (by decide), hL.read_du64 hj hacct (by decide),
      hL.dbyte hj hacct (by decide),
    hL.dbyte hj hacct (by decide), hL.dbyte hj hacct (by decide), hL.read_du64 hj hacct (by decide)]

/-- A token account's owner field (data bytes 32..64) as the policy's `Key`. -/
theorem Loaded.ownerKey (hL : Loaded s (serialize .v1 p ts f)) {j : Nat} (hj : j <
    f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    keyAt s (inAt (recordOffset .v1 p ts f j) + 120) = keyOfData (accOf ts f j).data 32 := by
  have hr := record_room hL j
  unfold keyAt keyOfData
  rw [inAt_add 120 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  rw [show inAt (recordOffset .v1 p ts f j + 120) + 0 = inAt (recordOffset .v1 p ts f j + (88 + 32))
      from UInt64.add_zero _,
    inAt_add 8 (by simp; omega), inAt_add 16 (by simp; omega), inAt_add 24 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  rw [show recordOffset .v1 p ts f j + 120 + 8 = recordOffset .v1 p ts f j + (88 + 40) by omega,
    show recordOffset .v1 p ts f j + 120 + 16 = recordOffset .v1 p ts f j + (88 + 48) by omega,
    show recordOffset .v1 p ts f j + 120 + 24 = recordOffset .v1 p ts f j + (88 + 56) by omega]
  rw [hL.read_du64 hj hacct (by decide), hL.read_du64 hj hacct (by decide),
      hL.read_du64 hj hacct (by decide),
    hL.read_du64 hj hacct (by decide)]

end

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField instrDataOffset)

theorem recordV1_owner (sg wr : Bool) (k : Pubkey) (a : Account) (re : Nat) {i : Nat}
    (hi : i < 32) : (recordV1 sg wr k a re).getD (40 + i) 0 = a.owner.bytes.getD i 0 := by
  have hk := k.length_eq
  have ho := a.owner.length_eq
  have e : recordV1 sg wr k a re =
      (headerV1 sg wr a.executable ++ k.bytes) ++ (a.owner.bytes ++
        (u64le a.lamports ++ (u64le a.data.length ++ (a.data ++
          (List.replicate (MAX_PERMITTED_DATA_INCREASE + pad8 a.data.length) 0 ++ u64le
              re))))) := by
    simp [recordV1, List.append_assoc]
  have hl : (headerV1 sg wr a.executable ++ k.bytes).length = 40 := by simp [hk, headerV1]
  rw [e]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]

section
variable {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}

/-- A wallet entry's status read by the hook is `entryStatusSol` of the Solanalib account and the
program id. -/
theorem Loaded.entryStatus_eq (hL : Loaded s (serialize .v1 p ts f)) {j : Nat}
    (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    entryStatus s (inAt (recordOffset .v1 p ts f j))
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) =
      entryStatusSol (accOf ts f j) (ts.key f.programIdx) := by
  have hr := record_room hL j
  have ht := serialize_tail_length p ts f
  have hroom := hL.room
  unfold entryStatus entryStatusSol
  rw [inAt_add 40 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  have hk := keyEq_inAt (s := s) (a := recordOffset .v1 p ts f j + 40)
    (b := instrDataOffset .v1 p ts f + f.data.length) (by omega) (by omega)
    (accOf ts f j).owner (ts.key f.programIdx)
    (fun k hk => by
      rw [Nat.add_assoc, hL.header_byte hj hacct (by omega), recordV1_owner _ _ _ _ _ hk,
        accOf_eq hj])
    (fun k hk => hL.prog_byte hk)
  simp only [hk, decide_eq_true_eq, SvmState.readU8]
  rw [inAt_add (88 + 5) (by simp; omega),
    show (88 + 5 : UInt64).toNat = 88 + 5 from rfl, hL.dbyte hj hacct (by decide)]

/-- The instruction's `u64` amount (`data[8..16]`). -/
theorem Loaded.amount_eq (hL : Loaded s (serialize .v1 p ts f)) (h16 : 16 ≤ f.data.length) :
    s.readU64 (inAt (instrDataOffset .v1 p ts f) + 8) = du64 f.data 8 := by
  have ht := serialize_tail_length p ts f
  have hroom := hL.room
  rw [inAt_add 8 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  rw [readU64_inAt (by omega) (fun k => f.data.getD (8 + k) 0)
    (fun k hk => by rw [Nat.add_assoc]; exact hL.ix_byte (by omega))]
  rfl

/-- A duplicate slot denotes the same Solanalib account as the slot it repeats. -/
theorem accOf_dup {j k : Nat} (hj : j < f.accounts.length)
    (hdup : slotOf f j (f.accounts[j]) = .dup k) : accOf ts f j = accOf ts f k := by
  obtain ⟨hk, htx⟩ := slotOf_dup_txIdx hdup
  rw [accOf_eq hj, accOf_eq hk, htx]

end

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField instrDataOffset)

/-- The `Execute` call the entrypoint makes on a serialized input (see `entrypoint_parse`). -/
def execCall (p : Profile) (ts : TxState) (f : Frame) : SolanaM Unit :=
  handleExecute (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
    (inAt (instrDataOffset .v1 p ts f + f.data.length))
    ⟨inAt (instrDataOffset .v1 p ts f), UInt64.ofNat f.data.length⟩

/-- The transfer the policy sees, decoded from Solanalib accounts and instruction data. -/
def xferSol (ts : TxState) (f : Frame) (shape1 : Bool) : Transfer :=
  let cfg := cfgOfData (accOf ts f 5).data
  let prog := ts.key f.programIdx
  { amount := du64 f.data 8,
    srcOwner := keyOfData (accOf ts f 0).data 32,
    dstOwner := keyOfData (accOf ts f 2).data 32,
    srcListed := shape1 && (entryStatusSol (accOf ts f 6) prog &&& FLAG_SENDER.toUInt64) != 0,
    dstListed := shape1 && (entryStatusSol (accOf ts f 7) prog &&& FLAG_RECEIVER.toUInt64) != 0,
    srcSent := if shape1 && cfg.limitOn then du64 (accOf ts f 6).data 72 else 0 }

set_option maxHeartbeats 2000000 in
/-- **`Execute` against Solanalib's input layout.** Let `f` be any instruction frame and `ts` any
transaction state, serialized by Solanalib's model of Agave's ABI v1 loader into the memory at
`0x400000000`. If the hook's `Execute` handler, called on that buffer, returns `ok`, then the
policy allows the transfer decoded from the Solanalib ACCOUNTS — config = instruction account 5,
token accounts 0 and 2, wallet entries 6 and 7 — and from the instruction DATA (amount =
`data[8..16]`), with the list shape read from the validation account (instruction account 4):
shape 0 (one meta) or shape 1 (three metas, at least eight accounts). -/
theorem execute_ok_policy_sol (p : Profile) (ts : TxState) (f : Frame)
    (hn : f.accounts.length ≤ 255) (s s' : SvmState) (hL : Loaded s (serialize .v1 p ts f))
    (hsp : s.stackSp.toNat = STACK_HI) (h : execCall p ts f s = .ok () s') :
    let cfg := cfgOfData (accOf ts f 5).data
    let count := (du32 (accOf ts f 4).data 12).toUInt64
    (count = 1 ∧ policy cfg (xferSol ts f false) = true) ∨
      (count = 3 ∧ 8 ≤ f.accounts.length ∧ policy cfg (xferSol ts f true) = true) := by
  intro cfg count
  -- the accounts the handler walks are Solanalib's record offsets
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  have R : ∀ j, recordOffset .v1 p ts f j < 2 ^ 62 := record_room hL
  have W : ∀ j, j < f.accounts.length →
      nxt s (inAt (recordOffset .v1 p ts f j)) = inAt (recordOffset .v1 p ts f (j + 1)) :=
    fun j hj => nxt_record hL hn hj
  have hnU : ∀ k : Nat, k ≤ 255 → (k ≤ (UInt64.ofNat f.accounts.length).toNat ↔ k ≤
      f.accounts.length) := by
    intro k _; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  -- six accounts are required by the handler's first check; we derive it from `h`
  have h6 : 6 ≤ f.accounts.length := by
    unfold execCall handleExecute at h
    obtain ⟨hn6, _⟩ := require_bind_ok h
    have := UInt64.le_iff_toNat_le.mp (by simpa using hn6)
    simp only [UInt64.toNat_ofNat', UInt64.reduceToNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  have e1 := W 0 (by omega); have e2 := W 1 (by omega); have e3 := W 2 (by omega)
  have e4 := W 3 (by omega); have e5 := W 4 (by omega); have e6 := W 5 (by omega)
  -- the region hypotheses of `execute_ok_policy` hold for the real buffer
  have OS : ∀ j n, n ≤ 200 → OffStackRange (inAt (recordOffset .v1 p ts f j)) n :=
    fun j n hn' => inAt_offStack (by have := R j; omega)
  have hR : ExecRegions s (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
      (inAt (instrDataOffset .v1 p ts f + f.data.length)) := by
    refine ⟨OS 0 _ (by decide), ?_, ?_, ?_, inAt_offStack (by omega), ?_, ?_, ?_⟩
    · simp only [execAccts, e1, e2]; split
      · exact OS 2 _ (by decide)
      · exact OS 0 _ (by decide)
    · simp only [execAccts, e1]; exact OS 1 _ (by decide)
    · simp only [execAccts, e1, e2, e3, e4, e5]; exact OS 5 _ (by decide)
    · intro _; simp only [execAccts, e1, e2, e3, e4, e5, e6]; exact OS 6 _ (by decide)
    · intro h8
      have h8' : 8 ≤ f.accounts.length := (hnU 8 (by decide)).mp (UInt64.le_iff_toNat_le.mp h8)
      have e7 := W 6 (by omega)
      simp only [execAccts, e1, e2, e3, e4, e5, e6, e7]; split
      · exact OS 7 _ (by decide)
      · exact OS 6 _ (by decide)
    · intro h8
      have h8' : 8 ≤ f.accounts.length := (hnU 8 (by decide)).mp (UInt64.le_iff_toNat_le.mp h8)
      have e7 := W 6 (by omega)
      simp only [execAccts, e1, e2, e3, e4, e5, e6, e7]; exact OS 7 _ (by decide)
  have ok := execute_ok_policy _ _ _ _ s s' h hsp hR
  -- which slots are full records
  have A : execAccts s (inAt (recordOffset .v1 p ts f 0)) =
      { source := inAt (recordOffset .v1 p ts f 0), mint := inAt (recordOffset .v1 p ts f 1),
        destRaw := inAt (recordOffset .v1 p ts f 2), authority := inAt (recordOffset .v1 p ts f 3),
        validation := inAt (recordOffset .v1 p ts f 4), config := inAt (recordOffset .v1 p ts f 5),
        dest := if s.mem (inAt (recordOffset .v1 p ts f 2)) = ABI.nonDupMarker then
          inAt (recordOffset .v1 p ts f 2) else inAt (recordOffset .v1 p ts f 0),
        srcEntry := inAt (recordOffset .v1 p ts f 6),
        dstRaw := nxt s (inAt (recordOffset .v1 p ts f 6)),
        dstEntry := if s.mem (nxt s (inAt (recordOffset .v1 p ts f 6))) = ABI.nonDupMarker then
          nxt s (inAt (recordOffset .v1 p ts f 6)) else inAt (recordOffset .v1 p ts f 6) } := by
    simp only [execAccts, e1, e2, e3, e4, e5, e6]
  rw [A] at ok
  have s0 := slot_of_marker hL hn (j := 0) (by omega) ok.sourceND
  have s5 := slot_of_marker hL hn (j := 5) (by omega) ok.configND
  have s4 := slot_of_marker hL hn (j := 4) (by omega) ok.validationND
  have hcfg : execCfg s (execAccts s (inAt (recordOffset .v1 p ts f 0))) = cfg := by
    rw [A]; exact hL.cfgOf_eq (j := 5) (by omega) s5
  rw [A] at hcfg
  -- the data length: `ix.len ≥ 16`
  have h16 : 16 ≤ f.data.length := by
    have := UInt64.le_iff_toNat_le.mp ok.ixLen
    simp only [UInt64.reduceToNat] at this
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; exact this
  have hamt := hL.amount_eq h16
  have hsrc := hL.ownerKey (j := 0) (by omega) s0
  -- the destination is account 2, or a duplicate of account 0 (same Solanalib account)
  have hdst : keyAt s ((if s.mem (inAt (recordOffset .v1 p ts f 2)) = ABI.nonDupMarker then
      inAt (recordOffset .v1 p ts f 2) else inAt (recordOffset .v1 p ts f 0)) + 120) =
      keyOfData (accOf ts f 2).data 32 := by
    split
    · next hm => exact hL.ownerKey (j := 2) (by omega) (slot_of_marker hL hn (by omega) hm)
    · next hm =>
      rcases ok.destOk with h0 | h0
      · exact absurd h0 hm
      · have hd := dup_of_marker hL hn (j := 2) (by omega) h0 (by decide)
        rw [accOf_dup (by omega) hd]; exact hsrc
  have hcount : listCount s (execAccts s (inAt (recordOffset .v1 p ts f 0))) = count := by
    rw [A]; unfold listCount
    rw [inAt_add (88 + 12) (by simp; have := R 4; omega)]
    rw [show (88 + 12 : UInt64).toNat = 88 + 12 from rfl,
        hL.read_du32 (j := 4) (by omega) s4 (by decide)]
  rw [A] at hcount
  have hallow := ok.allowed
  unfold execXfer at hallow
  rw [hcfg, hcount] at hallow
  rcases ok.shape with h1 | ⟨h3, h8, hse, hd7⟩
  · -- shape 0
    rw [hcount] at h1
    left
    refine ⟨h1, ?_⟩
    simp only [h1, ite_true] at hallow
    rw [hamt, hsrc, hdst] at hallow
    exact hallow
  · -- shape 1
    rw [hcount] at h3
    have h8' : 8 ≤ f.accounts.length := (hnU 8 (by decide)).mp (UInt64.le_iff_toNat_le.mp h8)
    right
    refine ⟨h3, h8', ?_⟩
    have hne : count ≠ 1 := by rw [h3]; decide
    simp only [hne, ite_false] at hallow
    have e7 := W 6 (by omega)
    rw [e7] at hallow hd7
    have s6 := slot_of_marker hL hn (j := 6) (by omega) hse
    have hS := hL.entryStatus_eq (j := 6) (by omega) s6
    have hD : entryStatus s (if s.mem (inAt (recordOffset .v1 p ts f 7)) = ABI.nonDupMarker then
        inAt (recordOffset .v1 p ts f 7) else inAt (recordOffset .v1 p ts f 6))
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) =
        entryStatusSol (accOf ts f 7) (ts.key f.programIdx) := by
      split
      · next hm => exact hL.entryStatus_eq (j := 7) (by omega) (slot_of_marker hL hn (by omega) hm)
      · next hm =>
        rcases hd7 with h0 | h0
        · exact absurd h0 hm
        · have hd := dup_of_marker hL hn (j := 7) (by omega) h0 (by decide)
          rw [accOf_dup (by omega) hd]; exact hS
    have hsent0 := hL.read_du64 (j := 6) (by omega) s6 (i := 72) (by decide)
    have hsent : s.readU64 (inAt (recordOffset .v1 p ts f 6) + (88 + 72)) =
        du64 (accOf ts f 6).data 72 := by
      rw [inAt_add (88 + 72) (by have := R 6; simp; omega)]; exact hsent0
    rw [hamt, hsrc, hdst, hS, hD, hsent] at hallow
    simpa [xferSol] using hallow

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField instrDataOffset)

/-! ### The entrypoint's parse of the serialized input -/

section
variable {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}

theorem skipAccounts_walk (hL : Loaded s (serialize .v1 p ts f)) (hn : f.accounts.length ≤ 255) :
    ∀ k, k ≤ f.accounts.length →
      Input.skipAccounts (inAt (recordOffset .v1 p ts f (f.accounts.length - k))) (UInt64.ofNat
          k) s =
        .ok (inAt (recordOffset .v1 p ts f f.accounts.length)) s := by
  intro k
  induction k with
  | zero => intro _; rw [Input.skipAccounts]; simp; rfl
  | succ k ih =>
    intro hk
    rw [Input.skipAccounts]
    have hne : ¬ (UInt64.ofNat (k + 1) = 0) := by
      intro e; have := congrArg UInt64.toNat e
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; simp at this
    simp only [hne, ↓reduceDIte, Bind.bind]
    rw [show SolanaM.bind (AccountView.nextCursor _) _ s = _ from
      bind_eq_of_ok (AccountView.nextCursor_exact _ s)]
    have hw := nxt_record hL hn (j := f.accounts.length - (k + 1)) (by omega)
    unfold nxt at hw
    rw [hw, show f.accounts.length - (k + 1) + 1 = f.accounts.length - k by omega,
      show UInt64.ofNat (k + 1) - 1 = UInt64.ofNat k by
        apply UInt64.toNat_inj.mp
        rw [toNat_sub_of_le' _ _ (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simp),
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        simp]
    exact ih (by omega)

theorem recordOffset_all (p : Profile) (ts : TxState) (f : Frame) :
    recordOffset .v1 p ts f f.accounts.length + 8 = instrDataOffset .v1 p ts f := by
  unfold recordOffset instrDataOffset prefixLen
  rw [← records_length' p ts f, List.take_length]
  simp [List.length_flatten]

/-- The number of accounts and the instruction-data length fields read back. -/
theorem Loaded.numAccounts (hL : Loaded s (serialize .v1 p ts f)) (hn : f.accounts.length ≤ 255) :
    s.readU64 (inAt 0) = UInt64.ofNat f.accounts.length := by
  have hb := serializeBody_length_ge p ts f
  have hs := serialize_length_ge p ts f
  apply hL.readU64 _ (by omega) (by omega)
  have : slice (serializeBody .v1 p ts f) 0 8 = u64le f.accounts.length := by
    unfold serializeBody; rw [Solanalib.Runtime.slice_append_left (by simp [u64le])]
    exact Solanalib.Runtime.slice_zero_of_length (u64le_length _)
  unfold serialize; split
  · split
    · rw [Solanalib.Runtime.slice_append_left (by omega)]; exact this
    · exact this
  · exact this

theorem Loaded.ixLen (hL : Loaded s (serialize .v1 p ts f)) :
    s.readU64 (inAt (recordOffset .v1 p ts f f.accounts.length)) = UInt64.ofNat f.data.length := by
  have ht := serialize_tail_length p ts f
  have hall := recordOffset_all p ts f
  apply hL.readU64 _ (by omega) (by have := hL.room; omega)
  have hbody : slice (serializeBody .v1 p ts f) (recordOffset .v1 p ts f f.accounts.length) 8 =
      u64le f.data.length := by
    have e : recordOffset .v1 p ts f f.accounts.length = 8 + (records .v1 p ts
        f).flatten.length := by
      unfold instrDataOffset at hall; omega
    unfold serializeBody; rw [e]
    rw [Solanalib.Runtime.slice_append_right (by simp [u64le]),
      Solanalib.Runtime.slice_append_right (by simp [u64le])]
    simp only [u64le_length]
    rw [show 8 + (records .v1 p ts f).flatten.length - 8 - (records .v1 p ts f).flatten.length = 0
      by omega, Solanalib.Runtime.slice_append_left (by simp [u64le])]
    exact Solanalib.Runtime.slice_zero_of_length (u64le_length _)
  have hlen : recordOffset .v1 p ts f f.accounts.length + 8 ≤ (serializeBody .v1 p ts
      f).length := by
    have := serializeBody_length_ge p ts f
    unfold serializeBody instrDataOffset at *; simp [u64le] at *; omega
  unfold serialize; split
  · split
    · rw [Solanalib.Runtime.slice_append_left hlen]; exact hbody
    · exact hbody
  · exact hbody

/-- `parseIxOnly` on the serialized input returns Solanalib's positions. -/
theorem parseIxOnly_eq (hL : Loaded s (serialize .v1 p ts f)) (hn : f.accounts.length ≤ 255) :
    Input.parseIxOnly (inAt 0) s =
      .ok (UInt64.ofNat f.accounts.length, inAt (recordOffset .v1 p ts f 0),
        ⟨inAt (instrDataOffset .v1 p ts f), UInt64.ofNat f.data.length⟩,
        inAt (instrDataOffset .v1 p ts f + f.data.length)) s := by
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  have hall := recordOffset_all p ts f
  unfold Input.parseIxOnly Input.numAccounts Input.firstAccount
  rw [rawLoadU64_bind, hL.numAccounts hn]
  have hw := skipAccounts_walk hL hn f.accounts.length (Nat.le_refl _)
  rw [Nat.sub_self] at hw
  rw [recordOffset_zero] at hw ⊢
  rw [show inAt 0 + 8 = inAt 8 from inAt_add 8 (by simp)]
  dsimp only
  rw [bind_eq_of_ok hw, rawLoadU64_bind, hL.ixLen]
  have hix : inAt (recordOffset .v1 p ts f f.accounts.length) + 8 = inAt (instrDataOffset .v1 p ts
      f) := by
    rw [inAt_add 8 (by simp; omega)]; simp only [UInt64.reduceToNat, hall]
  have hdl : (UInt64.ofNat f.data.length).toNat = f.data.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpg : inAt (instrDataOffset .v1 p ts f) + UInt64.ofNat f.data.length =
      inAt (instrDataOffset .v1 p ts f + f.data.length) := by
    rw [inAt_add _ (by rw [hdl]; omega), hdl]
  show SvmStep.ok _ s = _
  rw [hix, hpg]

/-- **The entrypoint on a serialized `Execute` instruction is exactly `execCall`.** -/
theorem entrypoint_is_execCall (hL : Loaded s (serialize .v1 p ts f)) (hn : f.accounts.length ≤ 255)
    (h8 : 8 ≤ f.data.length) (hdisc : du64 f.data 0 = EXECUTE_DISC) :
    entrypoint (inAt 0) s = execCall p ts f s := by
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  unfold entrypoint
  rw [bind_eq_of_ok (parseIxOnly_eq hL hn)]
  dsimp only
  have hdl : (UInt64.ofNat f.data.length).toNat = f.data.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hge : decide (UInt64.ofNat f.data.length ≥ 8) = true := by
    simp only [decide_eq_true_eq, ge_iff_le]
    exact UInt64.le_iff_toNat_le.mpr (by rw [hdl]; simpa using h8)
  rw [hge]
  show (SolanaM.require true _ >>= _) s = _
  rw [bind_eq_of_ok (require_true _ s), loadU64_bind]
  have hd : s.readU64 (inAt (instrDataOffset .v1 p ts f) + 0) = EXECUTE_DISC := by
    rw [UInt64.add_zero, ← hdisc]
    rw [readU64_inAt (by omega) (fun k => f.data.getD (0 + k) 0)
      (fun k hk => by rw [hL.ix_byte (by omega), Nat.zero_add])]
    rfl
  rw [hd]
  simp only [beq_self_eq_true, ite_true]
  rfl

end

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Frame TxState Profile serialize)

/-- **Headline (item 1).** The hook's program entrypoint, run on Solanalib's serialization of any
`Execute` instruction (`f.data` starts with the interface discriminator), returns success only
if the policy allows the transfer decoded from the Solanalib accounts and instruction data. -/
theorem entrypoint_execute_ok_policy (p : Profile) (ts : TxState) (f : Frame)
    (hn : f.accounts.length ≤ 255) (s s' : SvmState) (hL : Loaded s (serialize .v1 p ts f))
    (hsp : s.stackSp.toNat = STACK_HI) (h8 : 8 ≤ f.data.length)
    (hdisc : du64 f.data 0 = EXECUTE_DISC) (h : entrypoint (inAt 0) s = .ok () s') :
    let cfg := cfgOfData (accOf ts f 5).data
    let count := (du32 (accOf ts f 4).data 12).toUInt64
    (count = 1 ∧ policy cfg (xferSol ts f false) = true) ∨
      (count = 3 ∧ 8 ≤ f.accounts.length ∧ policy cfg (xferSol ts f true) = true) := by
  rw [entrypoint_is_execCall hL hn h8 hdisc] at h
  exact execute_ok_policy_sol p ts f hn s s' hL hsp h

/-- **Denied ⇒ error.** If the policy denies the decoded transfer (for the list shape the
validation account declares), the entrypoint returns an error code, never success. -/
theorem entrypoint_execute_denied (p : Profile) (ts : TxState) (f : Frame)
    (hn : f.accounts.length ≤ 255) (s : SvmState) (hL : Loaded s (serialize .v1 p ts f))
    (hsp : s.stackSp.toNat = STACK_HI) (h8 : 8 ≤ f.data.length)
    (hdisc : du64 f.data 0 = EXECUTE_DISC)
    (hdeny : policy (cfgOfData (accOf ts f 5).data)
      (xferSol ts f ((du32 (accOf ts f 4).data 12).toUInt64 != 1)) = false) :
    ∃ c t, entrypoint (inAt 0) s = .err c t := by
  cases hr : entrypoint (inAt 0) s with
  | err c t => exact ⟨c, t, rfl⟩
  | ok u t =>
    exfalso
    have := entrypoint_execute_ok_policy p ts f hn s t hL hsp h8 hdisc hr
    rcases this with ⟨h1, hp⟩ | ⟨h3, _, hp⟩
    · rw [h1] at hdeny; simp at hdeny; rw [hdeny] at hp; cases hp
    · rw [h3] at hdeny; simp at hdeny; rw [hdeny] at hp; cases hp

end HookVerif
