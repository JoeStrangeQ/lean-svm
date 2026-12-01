/-
  HookVerif.WriterFrame
  The validation-list writer changes nothing outside its `[d, d + size)` range, at any base `d`
  (no wrap past 2^64).
-/
import HookVerif.Shift
import HookVerif.PdaRead
namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem writer_base_frame0 (s : SvmState) (x : UInt64)
    (hx : x.toNat < 0x400000060 ∨ 0x400000060 + 51 ≤ x.toNat) :
    (stateAfter (writeValidationList specBase 0) s).mem x = s.mem x := by
  unfold stateAfter writeValidationList writeMetaListHeader writeMetaSeeded seedLiteralHeader seedAccountKey
    seedAccountData metaEntry storeU8 storeU16 storeU32 storeU64
  simp only [bind_assoc', rawStoreU8_bind, rawStoreU16_bind, rawStoreU32_bind,
      rawStoreU64_bind, rawStoreU8_eq, rawStoreU16_eq, rawStoreU32_eq, rawStoreU64_eq,
      SvmState.writeU32, SvmState.writeU16, specBase, META_LIST_HEADER_LEN, EXTRA_META_LEN,
      UInt64.reduceAdd, UInt64.reduceMul,
      bne_self_eq_false, Bool.false_eq_true, ite_false, Pure.pure, SolanaM.pure]
  simp (config := { maxSteps := 10000000 })
    (disch := first | omega | (simp only [UInt64.reduceToNat]; omega))
    only [mem_writeU64_gen, mem_writeU8_gen, UInt64.reduceToNat, HookVerif.ite_f, HookVerif.ite_t]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem writer_base_frame1 (s : SvmState) (x : UInt64)
    (hx : x.toNat < 0x400000060 ∨ 0x400000060 + 121 ≤ x.toNat) :
    (stateAfter (writeValidationList specBase 1) s).mem x = s.mem x := by
  unfold stateAfter writeValidationList writeMetaListHeader writeMetaSeeded seedLiteralHeader seedAccountKey
    seedAccountData metaEntry storeU8 storeU16 storeU32 storeU64
  simp only [bind_assoc', rawStoreU8_bind, rawStoreU16_bind, rawStoreU32_bind,
      rawStoreU64_bind, rawStoreU8_eq, rawStoreU16_eq, rawStoreU32_eq, rawStoreU64_eq,
      SvmState.writeU32, SvmState.writeU16, specBase, META_LIST_HEADER_LEN, EXTRA_META_LEN,
      UInt64.reduceAdd, UInt64.reduceMul,
      show ((1 : UInt8) != 0) = true from rfl, show ((1 : UInt8) == 0) = false from rfl,
      Bool.false_eq_true, ite_false, ite_true, Pure.pure, SolanaM.pure]
  simp (config := { maxSteps := 10000000 })
    (disch := first | omega | (simp only [UInt64.reduceToNat]; omega))
    only [mem_writeU64_gen, mem_writeU8_gen, UInt64.reduceToNat, HookVerif.ite_f, HookVerif.ite_t]


theorem writer_base_frame (shape : UInt8) (hs : shape = 0 ∨ shape = 1) (s : SvmState) (x : UInt64)
    (hx : x.toNat < 0x400000060 ∨ 0x400000060 + (listSize shape).toNat ≤ x.toNat) :
    (stateAfter (writeValidationList specBase shape) s).mem x = s.mem x := by
  rcases hs with rfl | rfl
  · exact writer_base_frame0 s x hx
  · exact writer_base_frame1 s x hx

/-- **The writer touches only its range, at any base.** For every `d` with `d + size ≤ 2^64`,
both shapes and every memory, after `writeValidationList d shape` every byte outside
`[d, d + size)` is unchanged (and the bytes inside are `shapeBytes shape`,
`writeValidationList_any`). -/
theorem writeValidationList_any_frame (d : UInt64) (shape : UInt8) (hs : shape = 0 ∨ shape = 1)
    (s : SvmState) (hd : d.toNat + (listSize shape).toNat ≤ 2 ^ 64) :
    ∃ t, writeValidationList d shape s = .ok () t ∧
      t.readBytes d (listSize shape).toNat = shapeBytes shape ∧
      ∀ x : UInt64, (x.toNat < d.toNat ∨ d.toNat + (listSize shape).toNat ≤ x.toNat) →
        t.mem x = s.mem x := by
  have hL : (listSize shape).toNat ≤ 121 := by rcases hs with rfl | rfl <;> decide
  obtain ⟨t0, h0, r0⟩ := writer_base shape hs (shiftS (0 - (d - specBase)) s)
  have hdd : specBase + (d - specBase) = d := by
    rw [UInt64.add_comm]; exact UInt64.sub_add_cancel d specBase
  refine ⟨shiftS (d - specBase) t0, ?_, ?_, ?_⟩
  · have := writeValidationList_shift specBase (d - specBase) shape
      (shiftS (0 - (d - specBase)) s)
    rw [shift_shift, hdd, h0] at this
    exact this
  · have e := readBytes_shift (d - specBase) t0 specBase (listSize shape).toNat
    rw [hdd] at e
    rw [e, r0]
  · intro x hx
    have fr := writer_base_frame shape hs (shiftS (0 - (d - specBase)) s) (x - (d - specBase))
    unfold stateAfter at fr
    rw [h0] at fr
    show t0.mem (x - (d - specBase)) = s.mem x
    rw [fr (by
      simp only [UInt64.toNat_sub, specBase, UInt64.reduceToNat] at hx ⊢
      have := x.toNat_lt; have := d.toNat_lt
      omega)]
    show s.mem (x - (d - specBase) - (0 - (d - specBase))) = s.mem x
    congr 1
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_sub, specBase, UInt64.reduceToNat, Nat.reducePow]
    have := x.toNat_lt; have := d.toNat_lt
    omega

end HookVerif
