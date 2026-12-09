/-
  LeanSVM.Verify.TypedIx
  Zero-Overhead Typed Instruction-Data Decoders & `TxSlotBundle` / `serializeTx` Readback (`Gap 8`):
    1. `@[inline]` wraparound-free decoders: `ixRequireMinLen`, `ixReadU8`, `ixReadU16`,
       `ixReadU32`, `ixReadU64`, `ixReadOptU8`, `ixReadOptU64`, `ixReadPubkey`
       (all accepting optional `err : UInt64 := Err.invalidInstructionData`).
    2. Bidirectional `*_ok_iff` specs, `PureM`, `MemStackOr s s' (fun _ => False)`,
       `SvmMetaPres`, and `SvmCpiPres` theorems.
    3. Direct `serializeTx` & `TxSlotBundle` readback lemmas bridging directly to
       `ixData : ByteArray` (both at `b.sPre` and across `MemStackOr` / `AccMemUnchanged`).
    4. Self-contained pure-kernel smoke test (`smoke_typed_ix_decode`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.TxUnpack
import LeanSVM.Verify.MonadPres

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Zero-Overhead `@[inline]` Instruction-Data Decoders -/

/-- Require that `ix` contains at least `minLen` bytes, else fail with `err`. -/
@[inline] def ixRequireMinLen (ix : ByteSlice) (minLen : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  SolanaM.require (ix.len >= minLen) err

/-- Read a `UInt8` at byte offset `off` from `ix` (with wraparound-free bounds check). -/
@[inline] def ixReadU8 (ix : ByteSlice) (off : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt8 := do
  SolanaM.require (off < ix.len) err
  loadU8 ix.ptr off

/-- Read a little-endian `UInt16` at byte offset `off` from `ix` (wraparound-free). -/
@[inline] def ixReadU16 (ix : ByteSlice) (off : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt16 := do
  SolanaM.require (ix.len >= 2 && off <= ix.len - 2) err
  loadU16 ix.ptr off

/-- Read a little-endian `UInt32` at byte offset `off` from `ix` (wraparound-free). -/
@[inline] def ixReadU32 (ix : ByteSlice) (off : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt32 := do
  SolanaM.require (ix.len >= 4 && off <= ix.len - 4) err
  loadU32 ix.ptr off

/-- Read a little-endian `UInt64` at byte offset `off` from `ix` (wraparound-free). -/
@[inline] def ixReadU64 (ix : ByteSlice) (off : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt64 := do
  SolanaM.require (ix.len >= 8 && off <= ix.len - 8) err
  loadU64 ix.ptr off

/-- Read a Borsh `Option UInt8` at byte offset `off`: `0` → `none`, `1` → `some byte@(off+1)`,
    any other tag or truncated payload fails with `err`. -/
@[inline] def ixReadOptU8 (ix : ByteSlice) (off : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM (Option UInt8) := do
  SolanaM.require (off < ix.len) err
  let tag ← loadU8 ix.ptr off
  if tag == 0 then
    return none
  else if tag == 1 then
    SolanaM.require (ix.len >= 2 && off <= ix.len - 2) err
    let v ← loadU8 ix.ptr (off + 1)
    return some v
  else
    SolanaM.fail err

/-- Read a Borsh `Option UInt64` at byte offset `off`: `0` → `none`, `1` → `some u64@(off+1)`,
    any other tag or truncated payload fails with `err`. -/
@[inline] def ixReadOptU64 (ix : ByteSlice) (off : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM (Option UInt64) := do
  SolanaM.require (off < ix.len) err
  let tag ← loadU8 ix.ptr off
  if tag == 0 then
    return none
  else if tag == 1 then
    SolanaM.require (ix.len >= 9 && off <= ix.len - 9) err
    let v ← loadU64 ix.ptr (off + 1)
    return some v
  else
    SolanaM.fail err

/-- Read a 32-byte `Pubkey` at byte offset `off` from `ix` (wraparound-free). -/
@[inline] def ixReadPubkey (ix : ByteSlice) (off : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Pubkey := do
  SolanaM.require (ix.len >= 32 && off <= ix.len - 32) err
  let w0 ← loadU64 ix.ptr off
  let w1 ← loadU64 ix.ptr (off + 8)
  let w2 ← loadU64 ix.ptr (off + 16)
  let w3 ← loadU64 ix.ptr (off + 24)
  return ⟨w0, w1, w2, w3⟩

/-! ### 2. Purity, `MemStackOr`, `SvmMetaPres`, & `SvmCpiPres` -/

theorem PureM_ixRequireMinLen (ix : ByteSlice) (minLen err : UInt64) :
    PureM (ixRequireMinLen ix minLen err) :=
  PureM.require _ err

theorem PureM_ixReadU8 (ix : ByteSlice) (off err : UInt64) :
    PureM (ixReadU8 ix off err) :=
  PureM.bind (PureM.require _ err) fun _ => PureM.loadU8 _ _

theorem PureM_ixReadU16 (ix : ByteSlice) (off err : UInt64) :
    PureM (ixReadU16 ix off err) :=
  PureM.bind (PureM.require _ err) fun _ => PureM.loadU16 _ _

theorem PureM_ixReadU32 (ix : ByteSlice) (off err : UInt64) :
    PureM (ixReadU32 ix off err) :=
  PureM.bind (PureM.require _ err) fun _ => PureM.loadU32 _ _

theorem PureM_ixReadU64 (ix : ByteSlice) (off err : UInt64) :
    PureM (ixReadU64 ix off err) :=
  PureM.bind (PureM.require _ err) fun _ => PureM.loadU64 _ _

theorem PureM_ixReadOptU8 (ix : ByteSlice) (off err : UInt64) :
    PureM (ixReadOptU8 ix off err) :=
  PureM.bind (PureM.require _ err) fun _ =>
    PureM.bind (PureM.loadU8 _ _) fun tag =>
      PureM.cond (tag == 0) (fun _ => PureM.pure none)
        (fun _ => PureM.cond (tag == 1)
          (fun _ => PureM.bind (PureM.require _ err) fun _ =>
            PureM.bind (PureM.loadU8 _ _) fun v => PureM.pure (some v))
          (fun _ => PureM.fail err))

theorem PureM_ixReadOptU64 (ix : ByteSlice) (off err : UInt64) :
    PureM (ixReadOptU64 ix off err) :=
  PureM.bind (PureM.require _ err) fun _ =>
    PureM.bind (PureM.loadU8 _ _) fun tag =>
      PureM.cond (tag == 0) (fun _ => PureM.pure none)
        (fun _ => PureM.cond (tag == 1)
          (fun _ => PureM.bind (PureM.require _ err) fun _ =>
            PureM.bind (PureM.loadU64 _ _) fun v => PureM.pure (some v))
          (fun _ => PureM.fail err))

theorem PureM_ixReadPubkey (ix : ByteSlice) (off err : UInt64) :
    PureM (ixReadPubkey ix off err) :=
  PureM.bind (PureM.require _ err) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.bind (PureM.loadU64 _ _) fun _ =>
        PureM.bind (PureM.loadU64 _ _) fun _ =>
          PureM.bind (PureM.loadU64 _ _) fun _ => PureM.pure _

theorem memStackOr_of_pureM {α : Type} {m : SolanaM α} (hp : PureM m)
    {s s' : SvmState} {r : α} (h : m s = .ok r s') :
    MemStackOr s s' (fun _ => False) := by
  rw [hp s r s' h]; exact MemStackOr.refl s _

theorem SvmMetaPres.ixRequireMinLen (ix : ByteSlice) (minLen err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.ixRequireMinLen ix minLen err) :=
  SvmMetaPres.of_pureM (PureM_ixRequireMinLen ix minLen err)
theorem SvmMetaPres.ixReadU8 (ix : ByteSlice) (off err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.ixReadU8 ix off err) :=
  SvmMetaPres.of_pureM (PureM_ixReadU8 ix off err)
theorem SvmMetaPres.ixReadU16 (ix : ByteSlice) (off err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.ixReadU16 ix off err) :=
  SvmMetaPres.of_pureM (PureM_ixReadU16 ix off err)
theorem SvmMetaPres.ixReadU32 (ix : ByteSlice) (off err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.ixReadU32 ix off err) :=
  SvmMetaPres.of_pureM (PureM_ixReadU32 ix off err)
theorem SvmMetaPres.ixReadU64 (ix : ByteSlice) (off err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.ixReadU64 ix off err) :=
  SvmMetaPres.of_pureM (PureM_ixReadU64 ix off err)
theorem SvmMetaPres.ixReadOptU8 (ix : ByteSlice) (off err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.ixReadOptU8 ix off err) :=
  SvmMetaPres.of_pureM (PureM_ixReadOptU8 ix off err)
theorem SvmMetaPres.ixReadOptU64 (ix : ByteSlice) (off err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.ixReadOptU64 ix off err) :=
  SvmMetaPres.of_pureM (PureM_ixReadOptU64 ix off err)
theorem SvmMetaPres.ixReadPubkey (ix : ByteSlice) (off err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.ixReadPubkey ix off err) :=
  SvmMetaPres.of_pureM (PureM_ixReadPubkey ix off err)

theorem SvmCpiPres.ixRequireMinLen (ix : ByteSlice) (minLen err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.ixRequireMinLen ix minLen err) :=
  (SvmMetaPres.ixRequireMinLen ix minLen err).to_cpiPres
theorem SvmCpiPres.ixReadU8 (ix : ByteSlice) (off err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.ixReadU8 ix off err) :=
  (SvmMetaPres.ixReadU8 ix off err).to_cpiPres
theorem SvmCpiPres.ixReadU16 (ix : ByteSlice) (off err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.ixReadU16 ix off err) :=
  (SvmMetaPres.ixReadU16 ix off err).to_cpiPres
theorem SvmCpiPres.ixReadU32 (ix : ByteSlice) (off err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.ixReadU32 ix off err) :=
  (SvmMetaPres.ixReadU32 ix off err).to_cpiPres
theorem SvmCpiPres.ixReadU64 (ix : ByteSlice) (off err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.ixReadU64 ix off err) :=
  (SvmMetaPres.ixReadU64 ix off err).to_cpiPres
theorem SvmCpiPres.ixReadOptU8 (ix : ByteSlice) (off err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.ixReadOptU8 ix off err) :=
  (SvmMetaPres.ixReadOptU8 ix off err).to_cpiPres
theorem SvmCpiPres.ixReadOptU64 (ix : ByteSlice) (off err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.ixReadOptU64 ix off err) :=
  (SvmMetaPres.ixReadOptU64 ix off err).to_cpiPres
theorem SvmCpiPres.ixReadPubkey (ix : ByteSlice) (off err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.ixReadPubkey ix off err) :=
  (SvmMetaPres.ixReadPubkey ix off err).to_cpiPres

/-! ### 3. State-Level `*_ok_iff` Specifications -/

private theorem bounds_u64_iff (len off width : UInt64) :
    (len >= width && off <= len - width) = true ↔ off.toNat + width.toNat ≤ len.toNat := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  change width ≤ len ∧ off ≤ len - width ↔ _
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨hw, ho⟩; rw [u64_sub_toNat_noWrap hw] at ho; omega
  · intro h; refine ⟨by omega, ?_⟩; rw [u64_sub_toNat_noWrap (by omega)]; omega

theorem ixRequireMinLen_ok_iff (ix : ByteSlice) (minLen err : UInt64) (s s' : SvmState) :
    ixRequireMinLen ix minLen err s = .ok () s' ↔ minLen.toNat ≤ ix.len.toNat ∧ s' = s := by
  unfold ixRequireMinLen
  rw [require_ok_iff, decide_eq_true_eq]
  change minLen ≤ ix.len ∧ s' = s ↔ _
  rw [UInt64.le_iff_toNat_le]

theorem ixReadU8_ok_iff (ix : ByteSlice) (off err : UInt64) (v : UInt8) (s s' : SvmState) :
    ixReadU8 ix off err s = .ok v s' ↔
      off.toNat + 1 ≤ ix.len.toNat ∧ v = s.readU8 (ix.ptr + off) ∧ s' = s := by
  unfold ixReadU8
  simp only [bind_ok_iff, require_ok_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, loadU8_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨hlt, rfl⟩, rfl, rfl⟩; exact ⟨hlt, rfl, rfl⟩
  · rintro ⟨hlt, rfl, rfl⟩; exact ⟨(), s', ⟨hlt, rfl⟩, rfl, rfl⟩

private theorem ixRead_scalar_ok_iff {α : Type} (ix : ByteSlice) (off width err : UInt64)
    (rd : Ptr → UInt64 → SolanaM α) (rdFn : SvmState → Ptr → α)
    (hRd : ∀ p o v st st', rd p o st = .ok v st' ↔ v = rdFn st (p + o) ∧ st' = st)
    (v : α) (s s' : SvmState) :
    (do SolanaM.require (ix.len >= width && off <= ix.len - width) err; rd ix.ptr off) s = .ok v s' ↔
      off.toNat + width.toNat ≤ ix.len.toNat ∧ v = rdFn s (ix.ptr + off) ∧ s' = s := by
  simp only [bind_ok_iff, require_ok_iff, bounds_u64_iff, hRd]
  constructor
  · rintro ⟨_, _, ⟨hB, rfl⟩, rfl, rfl⟩; exact ⟨hB, rfl, rfl⟩
  · rintro ⟨hB, rfl, rfl⟩; exact ⟨(), s', ⟨hB, rfl⟩, rfl, rfl⟩

theorem ixReadU16_ok_iff (ix : ByteSlice) (off err : UInt64) (v : UInt16) (s s' : SvmState) :
    ixReadU16 ix off err s = .ok v s' ↔
      off.toNat + 2 ≤ ix.len.toNat ∧ v = s.readU16 (ix.ptr + off) ∧ s' = s :=
  ixRead_scalar_ok_iff ix off 2 err (fun p o => loadU16 p o) (fun st p => st.readU16 p) loadU16_ok_iff v s s'

theorem ixReadU32_ok_iff (ix : ByteSlice) (off err : UInt64) (v : UInt32) (s s' : SvmState) :
    ixReadU32 ix off err s = .ok v s' ↔
      off.toNat + 4 ≤ ix.len.toNat ∧ v = s.readU32 (ix.ptr + off) ∧ s' = s :=
  ixRead_scalar_ok_iff ix off 4 err (fun p o => loadU32 p o) (fun st p => st.readU32 p) loadU32_ok_iff v s s'

theorem ixReadU64_ok_iff (ix : ByteSlice) (off err : UInt64) (v : UInt64) (s s' : SvmState) :
    ixReadU64 ix off err s = .ok v s' ↔
      off.toNat + 8 ≤ ix.len.toNat ∧ v = s.readU64 (ix.ptr + off) ∧ s' = s :=
  ixRead_scalar_ok_iff ix off 8 err (fun p o => loadU64 p o) (fun st p => st.readU64 p) loadU64_ok_iff v s s'

theorem ixReadOptU8_ok_iff (ix : ByteSlice) (off err : UInt64) (v : Option UInt8) (s s' : SvmState) :
    ixReadOptU8 ix off err s = .ok v s' ↔
      s' = s ∧ off.toNat + 1 ≤ ix.len.toNat ∧
      ((s.readU8 (ix.ptr + off) = 0 ∧ v = none) ∨
       (s.readU8 (ix.ptr + off) = 1 ∧ off.toNat + 2 ≤ ix.len.toNat ∧
        v = some (s.readU8 (ix.ptr + (off + 1))))) := by
  unfold ixReadOptU8
  simp only [bind_ok_iff, require_ok_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, loadU8_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨hlt, rfl⟩, tag, _, ⟨htag, rfl⟩, hBr⟩
    by_cases ht0 : tag = 0
    · simp only [ht0, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hBr
      rcases hBr with ⟨rfl, rfl⟩
      exact ⟨rfl, hlt, Or.inl ⟨htag.symm.trans ht0, rfl⟩⟩
    · have hbf0 : (tag == 0) = false := beq_false_of_ne ht0
      simp only [hbf0, Bool.false_eq_true, ↓reduceIte] at hBr
      by_cases ht1 : tag = 1
      · simp only [ht1, beq_self_eq_true, ↓reduceIte, bind_ok_iff, require_ok_iff,
          bounds_u64_iff, loadU8_ok_iff, pure_ok_iff] at hBr
        rcases hBr with ⟨_, _, ⟨hB, rfl⟩, w, _, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, hlt, Or.inr ⟨htag.symm.trans ht1, hB, rfl⟩⟩
      · have hbf1 : (tag == 1) = false := beq_false_of_ne ht1
        simp only [hbf1, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at hBr
  · rintro ⟨rfl, hlt, ⟨ht0, rfl⟩ | ⟨ht1, hB, rfl⟩⟩
    · refine ⟨(), s', ⟨hlt, rfl⟩, 0, s', ⟨ht0.symm, rfl⟩, ?_⟩
      simp [pure_ok_iff]
    · refine ⟨(), s', ⟨hlt, rfl⟩, 1, s', ⟨ht1.symm, rfl⟩, ?_⟩
      simp only [show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, bind_ok_iff, require_ok_iff, bounds_u64_iff, loadU8_ok_iff, pure_ok_iff]
      exact ⟨(), s', ⟨hB, rfl⟩, s'.readU8 (ix.ptr + (off + 1)), s', ⟨rfl, rfl⟩, rfl, rfl⟩

theorem ixReadOptU64_ok_iff (ix : ByteSlice) (off err : UInt64) (v : Option UInt64) (s s' : SvmState) :
    ixReadOptU64 ix off err s = .ok v s' ↔
      s' = s ∧ off.toNat + 1 ≤ ix.len.toNat ∧
      ((s.readU8 (ix.ptr + off) = 0 ∧ v = none) ∨
       (s.readU8 (ix.ptr + off) = 1 ∧ off.toNat + 9 ≤ ix.len.toNat ∧
        v = some (s.readU64 (ix.ptr + (off + 1))))) := by
  unfold ixReadOptU64
  simp only [bind_ok_iff, require_ok_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, loadU8_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨hlt, rfl⟩, tag, _, ⟨htag, rfl⟩, hBr⟩
    by_cases ht0 : tag = 0
    · simp only [ht0, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hBr
      rcases hBr with ⟨rfl, rfl⟩
      exact ⟨rfl, hlt, Or.inl ⟨htag.symm.trans ht0, rfl⟩⟩
    · have hbf0 : (tag == 0) = false := beq_false_of_ne ht0
      simp only [hbf0, Bool.false_eq_true, ↓reduceIte] at hBr
      by_cases ht1 : tag = 1
      · simp only [ht1, beq_self_eq_true, ↓reduceIte, bind_ok_iff, require_ok_iff,
          bounds_u64_iff, loadU64_ok_iff, pure_ok_iff] at hBr
        rcases hBr with ⟨_, _, ⟨hB, rfl⟩, w, _, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, hlt, Or.inr ⟨htag.symm.trans ht1, hB, rfl⟩⟩
      · have hbf1 : (tag == 1) = false := beq_false_of_ne ht1
        simp only [hbf1, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at hBr
  · rintro ⟨rfl, hlt, ⟨ht0, rfl⟩ | ⟨ht1, hB, rfl⟩⟩
    · refine ⟨(), s', ⟨hlt, rfl⟩, 0, s', ⟨ht0.symm, rfl⟩, ?_⟩
      simp [pure_ok_iff]
    · refine ⟨(), s', ⟨hlt, rfl⟩, 1, s', ⟨ht1.symm, rfl⟩, ?_⟩
      simp only [show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, bind_ok_iff, require_ok_iff, bounds_u64_iff, loadU64_ok_iff, pure_ok_iff]
      exact ⟨(), s', ⟨hB, rfl⟩, s'.readU64 (ix.ptr + (off + 1)), s', ⟨rfl, rfl⟩, rfl, rfl⟩

theorem ixReadPubkey_ok_iff (ix : ByteSlice) (off err : UInt64) (v : Pubkey) (s s' : SvmState) :
    ixReadPubkey ix off err s = .ok v s' ↔
      off.toNat + 32 ≤ ix.len.toNat ∧ v = readPubkey s (ix.ptr + off) ∧ s' = s := by
  unfold ixReadPubkey readPubkey
  simp only [bind_ok_iff, require_ok_iff, bounds_u64_iff, loadU64_ok_iff, pure_ok_iff,
    ← u64_add_assoc ix.ptr off 8, ← u64_add_assoc ix.ptr off 16, ← u64_add_assoc ix.ptr off 24]
  constructor
  · rintro ⟨_, _, ⟨hB, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨hB, rfl, rfl⟩
  · rintro ⟨hB, rfl, rfl⟩
    exact ⟨(), s', ⟨hB, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩,
      _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ### 4. `serializeTx` & `TxSlotBundle` Readback Bridge to `ixData : ByteArray` -/

private theorem afterAccsPtr_add8_toNat {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ixData : ByteArray}
    (hB : AgaveTxBounds c metas signers ixData) :
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
  have hNoWrap := hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]

private theorem serializeTx_ix_byte_of_agree
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ixData : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ixData) {s : SvmState}
    (hAgree : AccMemUnchanged (serializeTx c metas signers ixData progId) s
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ixData.size))
    {i : Nat} (hi : i < ixData.size) :
    s.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat i) =
      byteArrayRead ixData i := by
  have hNoWrap := hB.2.2
  have hBase := afterAccsPtr_add8_toNat hB
  have hSz : (UInt64.ofNat ixData.size).toNat = ixData.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hIn : inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)
      (UInt64.ofNat ixData.size)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat i) := by
    unfold inSpan
    rw [u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega), hSz]
    omega
  rw [← hAgree _ hIn]
  exact serializeTx_ix_byte c metas signers ixData progId hNoWrap hi

theorem serializeTx_ix_readU8
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ixData : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ixData) {s : SvmState}
    (hAgree : AccMemUnchanged (serializeTx c metas signers ixData progId) s
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ixData.size))
    {off : Nat} (hfit : off + 1 ≤ ixData.size) :
    s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
      byteArrayRead ixData off :=
  serializeTx_ix_byte_of_agree hB hAgree hfit

theorem serializeTx_ix_readU16
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ixData : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ixData) {s : SvmState}
    (hAgree : AccMemUnchanged (serializeTx c metas signers ixData progId) s
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ixData.size))
    {off : Nat} (hfit : off + 2 ≤ ixData.size) :
    s.readU16 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
      byteArrayReadU16 ixData off := by
  have hBase := afterAccsPtr_add8_toNat hB
  have hNoWrap := hB.2.2
  have hStep : ∀ k : Nat, off + k < ixData.size →
      s.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k) =
        byteArrayRead ixData (off + k) := fun k hk => by
    have hEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat (off + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap, u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega)]
      · omega
      · rw [u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega), hBase]; omega
    rw [hEq]
    exact serializeTx_ix_byte_of_agree hB hAgree hk
  unfold SvmState.readU16 byteArrayReadU16
  have h0 := hStep 0 (by omega)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at h0
  have h1 := hStep 1 (by omega)
  rw [show (UInt64.ofNat 1) = 1 from rfl] at h1
  rw [h0, h1]

theorem serializeTx_ix_readU32
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ixData : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ixData) {s : SvmState}
    (hAgree : AccMemUnchanged (serializeTx c metas signers ixData progId) s
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ixData.size))
    {off : Nat} (hfit : off + 4 ≤ ixData.size) :
    s.readU32 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
      byteArrayReadU32 ixData off := by
  have hBase := afterAccsPtr_add8_toNat hB
  have hNoWrap := hB.2.2
  have hStep : ∀ k : Nat, off + k < ixData.size →
      s.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k) =
        byteArrayRead ixData (off + k) := fun k hk => by
    have hEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat (off + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap, u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega)]
      · omega
      · rw [u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega), hBase]; omega
    rw [hEq]
    exact serializeTx_ix_byte_of_agree hB hAgree hk
  unfold SvmState.readU32 byteArrayReadU32
  have h0 := hStep 0 (by omega); rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at h0
  have h1 := hStep 1 (by omega); rw [show UInt64.ofNat 1 = 1 from rfl] at h1
  have h2 := hStep 2 (by omega); rw [show UInt64.ofNat 2 = 2 from rfl] at h2
  have h3 := hStep 3 (by omega); rw [show UInt64.ofNat 3 = 3 from rfl] at h3
  rw [h0, h1, h2, h3]

theorem serializeTx_ix_readU64
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ixData : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ixData) {s : SvmState}
    (hAgree : AccMemUnchanged (serializeTx c metas signers ixData progId) s
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ixData.size))
    {off : Nat} (hfit : off + 8 ≤ ixData.size) :
    s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
      byteArrayReadU64 ixData off := by
  have hBase := afterAccsPtr_add8_toNat hB
  have hNoWrap := hB.2.2
  have hLo := serializeTx_ix_readU32 hB hAgree (off := off) (by omega)
  have hHi := serializeTx_ix_readU32 hB hAgree (off := off + 4) (by omega)
  have hEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + 4 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat (off + 4) := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap, u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega),
        u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega)]
    · have : (4 : UInt64).toNat = 4 := rfl; omega
    · rw [u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega), hBase]; have : (4 : UInt64).toNat = 4 := rfl; omega
  unfold SvmState.readU64 byteArrayReadU64
  rw [hEq, hLo, hHi]

theorem serializeTx_ix_readPubkey
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ixData : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ixData) {s : SvmState}
    (hAgree : AccMemUnchanged (serializeTx c metas signers ixData progId) s
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ixData.size))
    {off : Nat} (hfit : off + 32 ≤ ixData.size) :
    readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
      byteArrayReadPubkey ixData off := by
  have hBase := afterAccsPtr_add8_toNat hB
  have hNoWrap := hB.2.2
  have hStep : ∀ k : Nat, off + k + 8 ≤ ixData.size →
      s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k) =
        byteArrayReadU64 ixData (off + k) := fun k hk => by
    have hEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat (off + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap, u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega)]
      · omega
      · rw [u64_add_ofNat_toNat_noWrap (by rw [hBase]; omega), hBase]; omega
    rw [hEq]
    exact serializeTx_ix_readU64 hB hAgree hk
  unfold readPubkey byteArrayReadPubkey
  have h0 := hStep 0 (by omega); rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at h0
  have h8 := hStep 8 (by omega); rw [show UInt64.ofNat 8 = 8 from rfl] at h8
  have h16 := hStep 16 (by omega); rw [show UInt64.ofNat 16 = 16 from rfl] at h16
  have h24 := hStep 24 (by omega); rw [show UInt64.ofNat 24 = 24 from rfl] at h24
  rw [h0, h8, h16, h24]

namespace TxSlotBundle

section IxReadback

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ixData : ByteArray} {progId : Pubkey} {k : Nat}
  (b : TxSlotBundle c metas signers ixData progId k)

/-- Canonical `ByteSlice` corresponding to `ixData` in `TxSlotBundle b`. -/
def ixSlice : ByteSlice :=
  { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ixData.size }

theorem ixSlice_len_toNat : b.ixSlice.len.toNat = ixData.size := by
  have hNoWrap := b.hB.2.2
  change (UInt64.ofNat ixData.size).toNat = ixData.size
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem ixSpanValid : SpanValid b.ixSlice.ptr b.ixSlice.len := by
  have hNoWrap := b.hB.2.2
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hBase := afterAccsPtr_add8_toNat b.hB
  change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _ at hBase
  rw [SpanValid, b.ixSlice_len_toNat]
  change STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat ∧
    (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat + ixData.size < 2 ^ 64
  exact ⟨by omega, by omega⟩

/-- Any `MemStackOr b.sPre s (b.inDirtySlots dirty)` leaves the entire `ixData` buffer
    byte-for-byte identical to `b.sPre`. -/
theorem ix_unchanged_of_memStackOr {s : SvmState} {dirty : List Nat}
    (hMem : MemStackOr b.sPre s (b.inDirtySlots dirty)) :
    AccMemUnchanged b.sPre s b.ixSlice.ptr b.ixSlice.len := by
  apply hMem.accMemUnchanged b.ixSpanValid
  rintro x hx ⟨j, _, hjNd, hjIn⟩
  have hI := b.slot_info hjNd
  have hBase := afterAccsPtr_add8_toNat b.hB
  have hjTot := accOffsetNat_add_stride_le_total (accs := b.specs)
    (k := j.val) (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le j.isLt b.hLen)
  have hJPtr := b.validInput.accPtr_toNat (k := j.val)
    (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hNdJ := b.hNonDup j hjNd
  have hStride : (b.specs[j.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le j.isLt b.hLen)).stride =
      ((b.specs[j.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le j.isLt b.hLen)).dataLen +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride
    change (if ((txAccSpecs c metas signers)[j.val]'(by rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le j.isLt b.hLen)).isDup then _ else _) = _
    rw [hNdJ]; rfl
  have hField := txAccSpecs_nonDup_fields c metas signers
    (Nat.lt_of_lt_of_le j.isLt b.hLen) hNdJ
  have hSzJ : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hBnd := accStride_bounds (b.acct j).data.size.toUInt64 (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
    exact hSzJ)
  have hDL : (b.specs[j.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le j.isLt b.hLen)).dataLen =
      UInt64.ofNat (b.acct j).data.size := hField.2.2.2.2.2.2
  have hAcctsSz : (b.acct j).data.size.toUInt64.toNat = (b.acct j).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hBnd1 : 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      (UInt64.ofNat (b.acct j).data.size + ABI.accStrideRoundAdd &&& ABI.align8Mask).toNat := by
    have := hBnd.1
    rw [hAcctsSz] at this
    exact this
  have hSlotPtrEq : b.slotPtr j.val = accPtr ACC_MEM_LO b.specs j.val := rfl
  have hSlotEnd : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs := by
    rw [hSlotPtrEq, hJPtr]
    have hStrideEq : (b.specs[j.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le j.isLt b.hLen)).stride =
        UInt64.ofNat (b.acct j).data.size + ABI.accStrideRoundAdd &&& ABI.align8Mask := by
      rw [hStride, hDL]
    rw [hStrideEq] at hjTot
    omega
  unfold inSpan at hx; unfold inSlotFull inSpanNat at hjIn
  rw [b.ixSlice_len_toNat] at hx
  change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat ≤ x.toNat ∧ x.toNat < (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat + ixData.size at hx
  unfold TxSlotBundle.specs at hx
  rw [hBase] at hx
  have hLe1 : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 ≤ x.toNat := hx.1
  have hLt2 : x.toNat < (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) := hjIn.2
  have hTotEq : totalAccsBytes b.specs = totalAccsBytes (txAccSpecs c metas signers) := rfl
  rw [hTotEq] at hSlotEnd
  have hSlotEnd' : (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) ≤
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    simpa [Nat.add_assoc] using hSlotEnd
  exact absurd hLt2 (Nat.not_lt.mpr (Nat.le_trans hSlotEnd' (Nat.le_trans (Nat.le_add_right _ 8) hLe1)))

private theorem off_add1_ofNat' {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ixData : ByteArray} (hB : AgaveTxBounds c metas signers ixData)
    {off : UInt64} (hFit : off.toNat + 2 ≤ ixData.size) :
    UInt64.ofNat (off.toNat + 1) = off + 1 := by
  have hNoWrap := hB.2.2
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]
  rfl

theorem lift_ixRequireMinLen_of_agree {s s' : SvmState} {minLen err : UInt64}
    (h : ixRequireMinLen b.ixSlice minLen err s = .ok () s') :
    minLen.toNat ≤ ixData.size ∧ s' = s := by
  rcases (ixRequireMinLen_ok_iff b.ixSlice minLen err s s').mp h with ⟨hLen, hs⟩
  rw [b.ixSlice_len_toNat] at hLen; exact ⟨hLen, hs⟩

theorem lift_ixRequireMinLen {minLen err : UInt64} {s' : SvmState}
    (h : ixRequireMinLen b.ixSlice minLen err b.sPre = .ok () s') :
    minLen.toNat ≤ ixData.size ∧ s' = b.sPre :=
  b.lift_ixRequireMinLen_of_agree h

theorem lift_ixReadU8_of_agree {s s' : SvmState}
    (hAgree : AccMemUnchanged b.sPre s b.ixSlice.ptr b.ixSlice.len)
    {off err : UInt64} {v : UInt8}
    (h : ixReadU8 b.ixSlice off err s = .ok v s') :
    off.toNat + 1 ≤ ixData.size ∧ v = byteArrayRead ixData off.toNat ∧ s' = s := by
  rcases (ixReadU8_ok_iff b.ixSlice off err v s s').mp h with ⟨hBnd, rfl, hs⟩
  rw [b.ixSlice_len_toNat] at hBnd
  refine ⟨hBnd, ?_, hs⟩
  have hR := serializeTx_ix_readU8 b.hB hAgree hBnd
  rwa [UInt64.ofNat_toNat] at hR

theorem lift_ixReadU8 {off err : UInt64} {v : UInt8} {s' : SvmState}
    (h : ixReadU8 b.ixSlice off err b.sPre = .ok v s') :
    off.toNat + 1 ≤ ixData.size ∧ v = byteArrayRead ixData off.toNat ∧ s' = b.sPre :=
  b.lift_ixReadU8_of_agree (AccMemUnchanged.refl _ _ _) h

theorem lift_ixReadU16_of_agree {s s' : SvmState}
    (hAgree : AccMemUnchanged b.sPre s b.ixSlice.ptr b.ixSlice.len)
    {off err : UInt64} {v : UInt16}
    (h : ixReadU16 b.ixSlice off err s = .ok v s') :
    off.toNat + 2 ≤ ixData.size ∧ v = byteArrayReadU16 ixData off.toNat ∧ s' = s := by
  rcases (ixReadU16_ok_iff b.ixSlice off err v s s').mp h with ⟨hBnd, rfl, hs⟩
  rw [b.ixSlice_len_toNat] at hBnd
  refine ⟨hBnd, ?_, hs⟩
  have hR := serializeTx_ix_readU16 b.hB hAgree hBnd
  rwa [UInt64.ofNat_toNat] at hR

theorem lift_ixReadU16 {off err : UInt64} {v : UInt16} {s' : SvmState}
    (h : ixReadU16 b.ixSlice off err b.sPre = .ok v s') :
    off.toNat + 2 ≤ ixData.size ∧ v = byteArrayReadU16 ixData off.toNat ∧ s' = b.sPre :=
  b.lift_ixReadU16_of_agree (AccMemUnchanged.refl _ _ _) h

theorem lift_ixReadU32_of_agree {s s' : SvmState}
    (hAgree : AccMemUnchanged b.sPre s b.ixSlice.ptr b.ixSlice.len)
    {off err : UInt64} {v : UInt32}
    (h : ixReadU32 b.ixSlice off err s = .ok v s') :
    off.toNat + 4 ≤ ixData.size ∧ v = byteArrayReadU32 ixData off.toNat ∧ s' = s := by
  rcases (ixReadU32_ok_iff b.ixSlice off err v s s').mp h with ⟨hBnd, rfl, hs⟩
  rw [b.ixSlice_len_toNat] at hBnd
  refine ⟨hBnd, ?_, hs⟩
  have hR := serializeTx_ix_readU32 b.hB hAgree hBnd
  rwa [UInt64.ofNat_toNat] at hR

theorem lift_ixReadU32 {off err : UInt64} {v : UInt32} {s' : SvmState}
    (h : ixReadU32 b.ixSlice off err b.sPre = .ok v s') :
    off.toNat + 4 ≤ ixData.size ∧ v = byteArrayReadU32 ixData off.toNat ∧ s' = b.sPre :=
  b.lift_ixReadU32_of_agree (AccMemUnchanged.refl _ _ _) h

theorem lift_ixReadU64_of_agree {s s' : SvmState}
    (hAgree : AccMemUnchanged b.sPre s b.ixSlice.ptr b.ixSlice.len)
    {off err : UInt64} {v : UInt64}
    (h : ixReadU64 b.ixSlice off err s = .ok v s') :
    off.toNat + 8 ≤ ixData.size ∧ v = byteArrayReadU64 ixData off.toNat ∧ s' = s := by
  rcases (ixReadU64_ok_iff b.ixSlice off err v s s').mp h with ⟨hBnd, rfl, hs⟩
  rw [b.ixSlice_len_toNat] at hBnd
  refine ⟨hBnd, ?_, hs⟩
  have hR := serializeTx_ix_readU64 b.hB hAgree hBnd
  rwa [UInt64.ofNat_toNat] at hR

theorem lift_ixReadU64 {off err : UInt64} {v : UInt64} {s' : SvmState}
    (h : ixReadU64 b.ixSlice off err b.sPre = .ok v s') :
    off.toNat + 8 ≤ ixData.size ∧ v = byteArrayReadU64 ixData off.toNat ∧ s' = b.sPre :=
  b.lift_ixReadU64_of_agree (AccMemUnchanged.refl _ _ _) h

theorem lift_ixReadOptU8_of_agree {s s' : SvmState}
    (hAgree : AccMemUnchanged b.sPre s b.ixSlice.ptr b.ixSlice.len)
    {off err : UInt64} {v : Option UInt8}
    (h : ixReadOptU8 b.ixSlice off err s = .ok v s') :
    s' = s ∧ off.toNat + 1 ≤ ixData.size ∧
    ((byteArrayRead ixData off.toNat = 0 ∧ v = none) ∨
     (byteArrayRead ixData off.toNat = 1 ∧ off.toNat + 2 ≤ ixData.size ∧
      v = some (byteArrayRead ixData (off.toNat + 1)))) := by
  rcases (ixReadOptU8_ok_iff b.ixSlice off err v s s').mp h with ⟨hs, hBnd, hCases⟩
  rw [b.ixSlice_len_toNat] at hBnd
  have hTag : s.readU8 (b.ixSlice.ptr + off) = byteArrayRead ixData off.toNat := by
    have hR := serializeTx_ix_readU8 b.hB hAgree hBnd
    rwa [UInt64.ofNat_toNat] at hR
  refine ⟨hs, hBnd, ?_⟩
  rcases hCases with ⟨ht0, rfl⟩ | ⟨ht1, hB2, rfl⟩
  · exact Or.inl ⟨hTag.symm.trans ht0, rfl⟩
  · rw [b.ixSlice_len_toNat] at hB2
    have hVal : s.readU8 (b.ixSlice.ptr + (off + 1)) = byteArrayRead ixData (off.toNat + 1) := by
      rw [← off_add1_ofNat' b.hB hB2]
      exact serializeTx_ix_readU8 b.hB hAgree hB2
    exact Or.inr ⟨hTag.symm.trans ht1, hB2, by rw [hVal]⟩

theorem lift_ixReadOptU8 {off err : UInt64} {v : Option UInt8} {s' : SvmState}
    (h : ixReadOptU8 b.ixSlice off err b.sPre = .ok v s') :
    s' = b.sPre ∧ off.toNat + 1 ≤ ixData.size ∧
    ((byteArrayRead ixData off.toNat = 0 ∧ v = none) ∨
     (byteArrayRead ixData off.toNat = 1 ∧ off.toNat + 2 ≤ ixData.size ∧
      v = some (byteArrayRead ixData (off.toNat + 1)))) :=
  b.lift_ixReadOptU8_of_agree (AccMemUnchanged.refl _ _ _) h

theorem lift_ixReadOptU64_of_agree {s s' : SvmState}
    (hAgree : AccMemUnchanged b.sPre s b.ixSlice.ptr b.ixSlice.len)
    {off err : UInt64} {v : Option UInt64}
    (h : ixReadOptU64 b.ixSlice off err s = .ok v s') :
    s' = s ∧ off.toNat + 1 ≤ ixData.size ∧
    ((byteArrayRead ixData off.toNat = 0 ∧ v = none) ∨
     (byteArrayRead ixData off.toNat = 1 ∧ off.toNat + 9 ≤ ixData.size ∧
      v = some (byteArrayReadU64 ixData (off.toNat + 1)))) := by
  rcases (ixReadOptU64_ok_iff b.ixSlice off err v s s').mp h with ⟨hs, hBnd, hCases⟩
  rw [b.ixSlice_len_toNat] at hBnd
  have hTag : s.readU8 (b.ixSlice.ptr + off) = byteArrayRead ixData off.toNat := by
    have hR := serializeTx_ix_readU8 b.hB hAgree hBnd
    rwa [UInt64.ofNat_toNat] at hR
  refine ⟨hs, hBnd, ?_⟩
  rcases hCases with ⟨ht0, rfl⟩ | ⟨ht1, hB9, rfl⟩
  · exact Or.inl ⟨hTag.symm.trans ht0, rfl⟩
  · rw [b.ixSlice_len_toNat] at hB9
    have hVal : s.readU64 (b.ixSlice.ptr + (off + 1)) = byteArrayReadU64 ixData (off.toNat + 1) := by
      rw [← off_add1_ofNat' b.hB (by omega)]
      exact serializeTx_ix_readU64 b.hB hAgree hB9
    exact Or.inr ⟨hTag.symm.trans ht1, hB9, by rw [hVal]⟩

theorem lift_ixReadOptU64 {off err : UInt64} {v : Option UInt64} {s' : SvmState}
    (h : ixReadOptU64 b.ixSlice off err b.sPre = .ok v s') :
    s' = b.sPre ∧ off.toNat + 1 ≤ ixData.size ∧
    ((byteArrayRead ixData off.toNat = 0 ∧ v = none) ∨
     (byteArrayRead ixData off.toNat = 1 ∧ off.toNat + 9 ≤ ixData.size ∧
      v = some (byteArrayReadU64 ixData (off.toNat + 1)))) :=
  b.lift_ixReadOptU64_of_agree (AccMemUnchanged.refl _ _ _) h

theorem lift_ixReadPubkey_of_agree {s s' : SvmState}
    (hAgree : AccMemUnchanged b.sPre s b.ixSlice.ptr b.ixSlice.len)
    {off err : UInt64} {v : Pubkey}
    (h : ixReadPubkey b.ixSlice off err s = .ok v s') :
    off.toNat + 32 ≤ ixData.size ∧ v = byteArrayReadPubkey ixData off.toNat ∧ s' = s := by
  rcases (ixReadPubkey_ok_iff b.ixSlice off err v s s').mp h with ⟨hBnd, rfl, hs⟩
  rw [b.ixSlice_len_toNat] at hBnd
  refine ⟨hBnd, ?_, hs⟩
  have hR := serializeTx_ix_readPubkey b.hB hAgree hBnd
  rwa [UInt64.ofNat_toNat] at hR

theorem lift_ixReadPubkey {off err : UInt64} {v : Pubkey} {s' : SvmState}
    (h : ixReadPubkey b.ixSlice off err b.sPre = .ok v s') :
    off.toNat + 32 ≤ ixData.size ∧ v = byteArrayReadPubkey ixData off.toNat ∧ s' = b.sPre :=
  b.lift_ixReadPubkey_of_agree (AccMemUnchanged.refl _ _ _) h

end IxReadback

end TxSlotBundle

/-! ### 5. Smoke Test: Zero-Boilerplate Instruction Decoding + `ByteArray` Readback -/

private def sampleIxDecoder (ix : ByteSlice) :
    SolanaM (UInt8 × UInt64 × Option UInt64 × Pubkey) := do
  let tag ← ixReadU8 ix 0
  let amt ← ixReadU64 ix 1
  let optFee ← ixReadOptU64 ix 9
  let dest ← ixReadPubkey ix 18
  return (tag, amt, optFee, dest)

theorem smoke_typed_ix_decode
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ixData : ByteArray} {progId : Pubkey}
    (b : TxSlotBundle c metas signers ixData progId 0)
    {res : UInt8 × UInt64 × Option UInt64 × Pubkey} {sPost : SvmState}
    (hOk : sampleIxDecoder b.ixSlice b.sPre = .ok res sPost) :
    sPost = b.sPre ∧
    MemStackOr b.sPre sPost (fun _ => False) ∧
    res.1 = byteArrayRead ixData 0 ∧
    res.2.1 = byteArrayReadU64 ixData 1 ∧
    ((byteArrayRead ixData 9 = 0 ∧ res.2.2.1 = none) ∨
     (byteArrayRead ixData 9 = 1 ∧ res.2.2.1 = some (byteArrayReadU64 ixData 10))) ∧
    res.2.2.2 = byteArrayReadPubkey ixData 18 := by
  unfold sampleIxDecoder at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨tag, s1, h1, hOk⟩
  obtain ⟨_, hTag, rfl⟩ := b.lift_ixReadU8 h1
  rcases (bind_ok_iff ..).mp hOk with ⟨amt, s2, h2, hOk⟩
  obtain ⟨_, hAmt, rfl⟩ := b.lift_ixReadU64 h2
  rcases (bind_ok_iff ..).mp hOk with ⟨optFee, s3, h3, hOk⟩
  obtain ⟨rfl, _, hFee⟩ := b.lift_ixReadOptU64 h3
  rcases (bind_ok_iff ..).mp hOk with ⟨dest, s4, h4, hOk⟩
  obtain ⟨_, hDest, rfl⟩ := b.lift_ixReadPubkey h4
  rcases (pure_ok_iff ..).mp hOk with ⟨rfl, rfl⟩
  refine ⟨rfl, MemStackOr.refl _ _, hTag, hAmt, ?_, hDest⟩
  rcases hFee with ⟨h0, rfl⟩ | ⟨h1, _, rfl⟩
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr ⟨h1, rfl⟩

end LeanSVM.Verify
