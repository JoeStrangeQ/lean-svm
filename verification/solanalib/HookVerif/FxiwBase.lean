/-
  HookVerif.FxiwBase
  Shared pieces for the `SetWallet` and `Initialize` parts of `EntryEffect`.
  * `fxiw_EntryRunC`: an `EntryRun` whose lean-svm crypto (`primsOf s`) is `C`. The address
    facts (`setWallet_ok_pda`, `initialize_ok_pda`) are about `primsOf s`; `EntryRun` alone does
    not tie the state's curve oracle to `C`, so the creating paths need this link.
  * `fxiw_hookEffect`: read-back to `HookEffect` with the per-record step left to the caller
    (records whose owner or length the run rewrites, i.e. created accounts).
  * byte helpers: keys and program id read at entry, `u64` loads to bytes across states.
-/
import HookVerif.EntryEffectNoCpi
import HookVerif.Pda

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice leNat records recordOffset instrDataOffset serialize slotOf
  Frame TxState Profile Account Pubkey MM_INPUT_START MAX_PERMITTED_DATA_INCREASE rentEpochField
  CryptoPrimitives)

/-- An `EntryRun` whose state's crypto primitives are `C`. -/
def fxiw_EntryRunC (C : CryptoPrimitives) (p : Profile) (ts : TxState) (f : Frame)
    (ts' : TxState) : Prop :=
  ∃ s s', Loaded s (serialize .v1 p ts f) ∧ s.stackSp.toNat = STACK_HI ∧
    f.accounts.length ≤ 255 ∧ s.cpiHandler = defaultCpiHandler ∧ primsOf s = C ∧
    entrypoint (inAt 0) s = .ok () s' ∧ ReadBack p ts f s' ts'

theorem fxiw_EntryRunC.run {C : CryptoPrimitives} {p : Profile} {ts : TxState} {f : Frame}
    {ts' : TxState} (h : fxiw_EntryRunC C p ts f ts') : EntryRun p ts f ts' := by
  obtain ⟨s, s', a, b, c, d, _, e, g⟩ := h
  exact ⟨s, s', a, b, c, d, e, g⟩

/-- `PartEffect` over runs whose crypto is `C`. -/
def fxiw_PartEffectC (C : CryptoPrimitives) (P : Pubkey) (d : UInt64) : Prop :=
  ∀ (p : Profile) ts f ts', ts.key f.programIdx = P → fxiw_EntryRunC C p ts f ts' →
    8 ≤ f.data.length → du64 f.data 0 = d → HookEffect C P ts ts'

/-- A `PartEffect` gives the `C`-linked one. -/
theorem fxiw_partEffectC_of {C : CryptoPrimitives} {P : Pubkey} {d : UInt64}
    (h : PartEffect C P d) : fxiw_PartEffectC C P d :=
  fun p ts f ts' hk hr h8 hd => h p ts f ts' hk ⟨hr.run, h8, hd⟩

section
variable {s t : SvmState} {p : Profile} {ts ts' : TxState} {f : Frame}

/-- **Read-back to `HookEffect`, general form**: every full record steps by a `HookAcctStep`. -/
theorem fxiw_hookEffect {C : CryptoPrimitives} {P : Pubkey} (hR : ReadBack p ts f t ts')
    (hstep : ∀ j (hj : j < f.accounts.length),
      slotOf f j (f.accounts[j]) = .acct (f.accounts[j]) →
      HookAcctStep C P (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
        (ts'.acct (f.accounts[j]).txIdx)) :
    HookEffect C P ts ts' := by
  refine ⟨hR.keys, fun i => ?_⟩
  by_cases hin : ∃ ia ∈ f.accounts, ia.txIdx = i
  · obtain ⟨j, hj, htx, hacct⟩ := rb_first_slot hin
    rw [← htx]; exact hstep j hj hacct
  · have := hR.untouched i (fun ia hm he => hin ⟨ia, hm, he⟩)
    rw [this]; exact .same rfl rfl

/-- The key of a full record, read at entry. -/
theorem fxiw_key_bytes (hL : Loaded s (serialize .v1 p ts f)) {j : Nat}
    (hj : j < f.accounts.length) (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    s.readBytes (inAt (recordOffset .v1 p ts f j) + 8) 32 =
      (ts.key (f.accounts[j]).txIdx).bytes := by
  have hroom := hL.room
  have hend := rb_rec_end (p := p) (ts := ts) hj hacct
  unfold MAX_PERMITTED_DATA_INCREASE at hend
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := acct_record (p := p) (ts := ts) hj hacct
  have hfields := Solanalib.Runtime.recordV1_fields (f.accounts[j]).signer
    (f.accounts[j]).writable (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
    (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
  have hrl := rb_rec_len (p := p) (ts := ts) hj hacct
  rw [inAt_add 8 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  apply rb_loaded_readBytes hL _ (by omega)
  rw [Solanalib.Runtime.slice_serialize_record hj' (by rw [hrl]; omega), hrec, hfields.2.1]

/-- The program id, read at entry. -/
theorem fxiw_prog_bytes (hL : Loaded s (serialize .v1 p ts f)) :
    s.readBytes (inAt (instrDataOffset .v1 p ts f + f.data.length)) 32 =
      (ts.key f.programIdx).bytes := by
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  have hk := (ts.key f.programIdx).length_eq
  apply rb_readBytes_ext (by omega) hk
  intro k hk'
  exact hL.prog_byte hk'

end

/-- Equal `u64` loads in two states mean equal bytes. -/
theorem fxiw_readBytes8 {s t : SvmState} {a b : UInt64} (h : t.readU64 a = s.readU64 b) :
    t.readBytes a 8 = s.readBytes b 8 := by
  have ha := readU64_leNat t a
  have hb := readU64_leNat s b
  rw [h] at ha
  rw [readBytes8, readBytes8]
  exact leNat_inj (by rfl) (ha.symm.trans hb)

/-- Four equal `u64` loads in two states mean 32 equal bytes. -/
theorem fxiw_readBytes32 {s t : SvmState} {a b : UInt64} (h0 : t.readU64 a = s.readU64 b)
    (h1 : t.readU64 (a + 8) = s.readU64 (b + 8)) (h2 : t.readU64 (a + 16) = s.readU64 (b + 16))
    (h3 : t.readU64 (a + 24) = s.readU64 (b + 24)) : t.readBytes a 32 = s.readBytes b 32 := by
  have e : ∀ (S : SvmState) (x : UInt64), S.readBytes x 32 = S.readBytes x 8 ++
      (S.readBytes (x + 8) 8 ++ (S.readBytes (x + 16) 8 ++ S.readBytes (x + 24) 8)) := by
    intro S x
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, readBytes_append, readBytes_append,
      readBytes_append]
    simp only [UInt64.add_assoc]
    rfl
  rw [e t a, e s b, fxiw_readBytes8 h0, fxiw_readBytes8 h1, fxiw_readBytes8 h2,
    fxiw_readBytes8 h3]

/-- `readBytes` prefix and window. -/
theorem fxiw_readBytes_window (S : SvmState) (x : UInt64) (o n m : Nat) (h : o + n ≤ m) :
    ((S.readBytes x m).drop o).take n = S.readBytes (x + UInt64.ofNat o) n := by
  obtain ⟨r, rfl⟩ : ∃ r, m = o + (n + r) := ⟨m - o - n, by omega⟩
  rw [readBytes_append, readBytes_append, List.drop_left' (readBytes_length' _ _ _),
    List.take_left' (readBytes_length' _ _ _)]

end HookVerif
