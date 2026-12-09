/-
  LeanSVM.Verify.TypedCpiExt
  Extended Typed CPI & Sysvar Framing Combinators (`Gaps 5 & 6`):
    1. Canonical Program-ID Check Lifters:
       `checkSystemProgWithErr`, `checkTokenProgWithErr` + `PureM` / `SvmMetaPres` / `SvmCpiPres`
       + `TxSlotBundle` lifters proving `b.key i = Pubkey.zero` / `splTokenProgId` and
       `MemStackOr s s' (fun _ => False)`.
    2. Typed `Clock.slot` Bundle Wrapper (`Gap 6`):
       `getClockSlotWithErr` + `getClockSlotWithErr_ok_iff`, `getClockSlotWithErr_preserves_bundle`
       (`MemStackOr s s' (fun _ => False) ∧ s'.slot = s.slot ∧ r = s.slot` + `SvmMetaPres` / `SvmCpiPres`).
    3. Vault-Creation Bundle Frames (`Op 0`):
       `systemAllocateSigned_bundle_frame` / `_preserves_struct` / `_preserves_array` (with PDA +
       `ConcreteIsOffCurvePda`), `systemAssignSigned_bundle_frame` / `_preserves_struct` /
       `_preserves_array`, and `tokenInitializeAccount3_bundle_frame` / `_preserves_struct` /
       `_preserves_array`.
    4. Generic External Callee Wrapper (`Op 23` matcher CPI):
       `callExternalSigned` (1..3 account infos, 0 signer seeds, arbitrary writability mask) +
       `callExternalSigned1/2/3` + `callExternalSigned_bundle_preserves_other_slots` discharging
       `hWrtConfined` for `cpi_preserves_other_slots`.
    5. Self-contained pure-kernel smoke test (`smoke_typed_cpi_ext`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.TypedCpi

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Canonical Program-ID Check Lifters & `getClockSlotWithErr` (`Gap 6`) -/

/-- Pin `sysProg` to canonical Solana System Program (`Pubkey.zero`), failing with `err`. -/
@[inline] def checkSystemProgWithErr (sysProg : AccountView)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit := do
  let k := AccountView.keyPtr sysProg
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3) == 0) err

/-- Pin `tokProg` strictly to canonical SPL Token (`Tokenkeg...`), failing with `err`. -/
@[inline] def checkTokenProgWithErr (tokProg : AccountView)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit := do
  let k := AccountView.keyPtr tokProg
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == CPI.TOKEN_PROG_W0 && w1 == CPI.TOKEN_PROG_W1 &&
                   w2 == CPI.TOKEN_PROG_W2 && w3 == CPI.TOKEN_PROG_W3) err

/-- Read current Solana `Clock.slot` via `sysGetClock` into a 40-byte stack buffer, failing with `err`. -/
@[inline] def getClockSlotWithErr (err : UInt64 := Err.invalidAccountData) : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) err
  rawLoadU64 buf

theorem PureM_checkSystemProgWithErr (sysProg : AccountView) (err : UInt64) :
    PureM (checkSystemProgWithErr sysProg err) := by
  unfold checkSystemProgWithErr
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.require _ err

theorem PureM_checkTokenProgWithErr (tokProg : AccountView) (err : UInt64) :
    PureM (checkTokenProgWithErr tokProg err) := by
  unfold checkTokenProgWithErr
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.require _ err

theorem SvmMetaPres.checkSystemProgWithErr (sysProg : AccountView) (err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.checkSystemProgWithErr sysProg err) :=
  SvmMetaPres.of_pureM (PureM_checkSystemProgWithErr sysProg err)

theorem SvmMetaPres.checkTokenProgWithErr (tokProg : AccountView) (err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.checkTokenProgWithErr tokProg err) :=
  SvmMetaPres.of_pureM (PureM_checkTokenProgWithErr tokProg err)

theorem SvmMetaPres.getClockSlotWithErr (err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.getClockSlotWithErr err) :=
  SvmMetaPres.bind (SvmMetaPres.stackAlloc 40) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.getClock _) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.rawLoadU64 _

theorem SvmCpiPres.checkSystemProgWithErr (sysProg : AccountView) (err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.checkSystemProgWithErr sysProg err) :=
  (SvmMetaPres.checkSystemProgWithErr sysProg err).to_cpiPres

theorem SvmCpiPres.checkTokenProgWithErr (tokProg : AccountView) (err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.checkTokenProgWithErr tokProg err) :=
  (SvmMetaPres.checkTokenProgWithErr tokProg err).to_cpiPres

theorem SvmCpiPres.getClockSlotWithErr (err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.getClockSlotWithErr err) :=
  (SvmMetaPres.getClockSlotWithErr err).to_cpiPres

private theorem or4_eq_zero_iff (a b c d : UInt64) :
    (a ||| b ||| c ||| d) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hor0 : ∀ x y : UInt64, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
    constructor
    · intro h
      constructor
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
          BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.1
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
          BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.2
    · rintro ⟨rfl, rfl⟩; decide
  rw [hor0, hor0, hor0, and_assoc, and_assoc]

theorem checkSystemProgWithErr_ok_iff (sysProg : AccountView) (err : UInt64) (s s' : SvmState) :
    checkSystemProgWithErr sysProg err s = .ok () s' ↔
      accKey s sysProg = systemProgId ∧ s' = s := by
  unfold checkSystemProgWithErr accKey readPubkey systemProgId Pubkey.zero
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq, u64_add_0,
    or4_eq_zero_iff, Pubkey.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, h0, rfl⟩
    exact ⟨h0, rfl⟩
  · rintro ⟨h0, rfl⟩
    exact ⟨_, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, h0, rfl⟩

theorem checkTokenProgWithErr_ok_iff (tokProg : AccountView) (err : UInt64) (s s' : SvmState) :
    checkTokenProgWithErr tokProg err s = .ok () s' ↔
      accKey s tokProg = splTokenProgId ∧ s' = s := by
  unfold checkTokenProgWithErr accKey readPubkey splTokenProgId
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, Bool.and_eq_true, beq_iff_eq,
    u64_add_0, Pubkey.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
      ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
    exact ⟨⟨h0, h1, h2, h3⟩, rfl⟩
  · rintro ⟨⟨h0, h1, h2, h3⟩, rfl⟩
    exact ⟨_, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩,
      ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩

/-- Exact bidirectional `getClockSlotWithErr` specification under standard stack invariants
    (`41 ≤ stackSp < ACC_MEM_LO`, 8-byte aligned). -/
theorem getClockSlotWithErr_ok_iff (err r : UInt64) (s s' : SvmState)
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpAcc : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hSpAlign : s.stackSp.toNat % 8 = 0) :
    getClockSlotWithErr err s = .ok r s' ↔
      r = s.slot ∧
      s' = (((({ s with stackSp := s.stackSp - 40 }.writeU64 (s.stackSp - 40) s.slot).writeU64
        (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
        (s.stackSp - 40 + 16) s.epoch).writeU64
        (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64
        (s.stackSp - 40 + 32) s.unixTimestamp := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; omega), h40]
  have hNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat h0; rw [hSubNat] at this; change s.stackSp.toNat - 40 = 0 at this; omega
  have hAcc : (s.stackSp - 40).toNat < ACC_MEM_LO.toNat := by omega
  have hMod : (s.stackSp - 40).toNat % 8 = 0 := by omega
  have hNeB : (s.stackSp - 40 == 0) = false := beq_false_of_ne hNe
  have hBadF : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
      ((s.stackSp - 40).toNat % 8 != 0)) = false := by
    simp [decide_eq_false (Nat.not_le.mpr hAcc), hMod]
  unfold getClockSlotWithErr getClock sysGetClock
  simp only [bind_ok_iff, stackAlloc_ok_iff, hAlign40, require_ok_iff, rawLoadU64_ok_iff]
  constructor
  · rintro ⟨buf, s1, ⟨rfl, rfl⟩, rc, s2, hClk, _, s3, ⟨hrc, rfl⟩, rfl, rfl⟩
    simp only [hNeB, hBadF, Bool.false_eq_true, ↓reduceIte] at hClk
    cases hClk
    have hSlotRead :
        (((((({ s with stackSp := s.stackSp - 40 }.writeU64 (s.stackSp - 40) s.slot).writeU64
          (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
          (s.stackSp - 40 + 16) s.epoch).writeU64
          (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64
          (s.stackSp - 40 + 32) s.unixTimestamp)).readU64 (s.stackSp - 40) = s.slot := by
      rcases (sysGetClock_spec (s.stackSp - 40) { s with stackSp := s.stackSp - 40 }).2 hNe hAcc hMod with
        ⟨sClk, hEq, hSlot, _, _, _, _⟩
      unfold sysGetClock at hEq
      simp only [hNeB, hBadF, Bool.false_eq_true, ↓reduceIte] at hEq
      cases hEq; exact hSlot
    exact ⟨hSlotRead, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨s.stackSp - 40, { s with stackSp := s.stackSp - 40 }, ⟨rfl, rfl⟩, 0, _, ?_, (), _, ⟨rfl, rfl⟩, ?_, rfl⟩
    · simp only [hNeB, hBadF, Bool.false_eq_true, ↓reduceIte]
    · rcases (sysGetClock_spec (s.stackSp - 40) { s with stackSp := s.stackSp - 40 }).2 hNe hAcc hMod with
        ⟨sClk, hEq, hSlot, _, _, _, _⟩
      unfold sysGetClock at hEq
      simp only [hNeB, hBadF, Bool.false_eq_true, ↓reduceIte] at hEq
      cases hEq; exact hSlot.symm

theorem getClockSlotWithErr_ok_spec {err r : UInt64} {s s' : SvmState}
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpAcc : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hSpAlign : s.stackSp.toNat % 8 = 0)
    (h : getClockSlotWithErr err s = .ok r s') :
    r = s.slot ∧ s'.slot = s.slot ∧ s'.stackSp = s.stackSp - 40 ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    memEqOutside s'.mem s.mem (inSpan (s.stackSp - 40) 40) := by
  rcases (getClockSlotWithErr_ok_iff err r s s' hSpLo hSpAcc hSpAlign).mp h with ⟨hr, hs'⟩
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; omega), h40]
  have hMax : (s.stackSp - 40).toNat + 40 < 2 ^ 64 := by
    have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega
  have hOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 32 →
      (s.stackSp - 40 + c).toNat = (s.stackSp - 40).toNat + n :=
    fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hOut : ∀ (x c : UInt64) (n : Nat), c.toNat = n → n ≤ 32 →
      ¬ inSpan (s.stackSp - 40) 40 x → ¬ inSpan (s.stackSp - 40 + c) 8 x := by
    intro x c n hc hn hx hin; apply hx; unfold inSpan at hin ⊢
    rw [hOff c n hc hn, h8] at hin; rw [h40]; omega
  refine ⟨hr, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hs']; rfl
  · rw [hs']; rfl
  · rw [hs']; rfl
  · rw [hs']; rfl
  · rw [hs']
    rw [mem_writeU64_outside_span _ _ x _ (by rw [hOff 32 32 rfl (by omega)]; omega) (hOut x 32 32 rfl (by omega) hx),
        mem_writeU64_outside_span _ _ x _ (by rw [hOff 24 24 rfl (by omega)]; omega) (hOut x 24 24 rfl (by omega) hx),
        mem_writeU64_outside_span _ _ x _ (by rw [hOff 16 16 rfl (by omega)]; omega) (hOut x 16 16 rfl (by omega) hx),
        mem_writeU64_outside_span _ _ x _ (by rw [hOff 8 8 rfl (by omega)]; omega) (hOut x 8 8 rfl (by omega) hx),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx (inSpan_mono (Nat.le_refl _) (by omega) hin))]

/-- **`TxSlotBundle` / `MemStackOr` Preservation for `getClockSlotWithErr` (`Gap 6`)**. -/
theorem getClockSlotWithErr_preserves_bundle
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {dirty : List Nat} {err r : UInt64} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpAlign : s.stackSp.toNat % 8 = 0)
    (hOk : getClockSlotWithErr err s = .ok r s') :
    r = s.slot ∧ s'.slot = s.slot ∧ s'.stackSp = s.stackSp - 40 ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    MemStackOr s s' (fun _ => False) ∧
    MemStackOr b.sPre s' (b.inDirtySlots dirty) := by
  have hStackAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨hr, hSl, hSp, hH, hC, hOut⟩ := getClockSlotWithErr_ok_spec hSpLo (by omega) hSpAlign hOk
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; omega), h40]
  have hMem : MemStackOr s s' (fun _ => False) := fun x hx =>
    hOut x (fun hin => hx (Or.inl (by unfold inSpan at hin; rw [hSubNat, h40] at hin; omega)))
  exact ⟨hr, hSl, hSp, hH, hC, hMem, hPre.trans_same (hMem.weaken fun _ h => False.elim h)⟩

namespace TxSlotBundle

section ProgChecks

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

theorem lift_checkSystemProgWithErr_of_agree {i : Fin k} (hnd : b.nonDup i = true)
    {s s' : SvmState} (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    {err : UInt64} (h : checkSystemProgWithErr (b.slotPtr i.val) err s = .ok () s') :
    b.key i = Pubkey.zero ∧ s' = s ∧ MemStackOr s s' (fun _ => False) := by
  rcases (checkSystemProgWithErr_ok_iff (b.slotPtr i.val) err s s').mp h with ⟨hKey, rfl⟩
  have hInfo := b.slot_hdr_info_of_unchanged hnd hHdr
  exact ⟨hInfo.1.symm.trans hKey, rfl, MemStackOr.refl s' _⟩

theorem lift_checkSystemProgWithErr {i : Fin k} (hnd : b.nonDup i = true)
    {err : UInt64} {s' : SvmState}
    (h : checkSystemProgWithErr (b.slotPtr i.val) err b.sPre = .ok () s') :
    b.key i = Pubkey.zero ∧ s' = b.sPre ∧ MemStackOr b.sPre s' (fun _ => False) :=
  b.lift_checkSystemProgWithErr_of_agree hnd (AccMemUnchanged.refl _ _ _) h

theorem lift_checkSystemProg_of_agree {i : Fin k} (hnd : b.nonDup i = true)
    {s s' : SvmState} (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (h : CPI.checkSystemProg (b.slotPtr i.val) s = .ok () s') :
    b.key i = Pubkey.zero ∧ s' = s ∧ MemStackOr s s' (fun _ => False) := by
  have hs := CPI.checkSystemProg_sound (b.slotPtr i.val) s s' h
  have hs' : s' = s := hs.1
  subst hs'
  have hI := b.slot_hdr_info_of_unchanged hnd hHdr
  have hEq : accKey s' (b.slotPtr i.val) = Pubkey.zero := by
    unfold accKey readPubkey Pubkey.zero
    dsimp only at hs
    rw [u64_add_0] at hs
    rw [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
  exact ⟨hI.1.symm.trans hEq, rfl, MemStackOr.refl s' _⟩

theorem lift_checkSystemProg {i : Fin k} (hnd : b.nonDup i = true) {s' : SvmState}
    (h : CPI.checkSystemProg (b.slotPtr i.val) b.sPre = .ok () s') :
    b.key i = Pubkey.zero ∧ s' = b.sPre ∧ MemStackOr b.sPre s' (fun _ => False) :=
  b.lift_checkSystemProg_of_agree hnd (AccMemUnchanged.refl _ _ _) h

theorem lift_checkTokenProgWithErr_of_agree {i : Fin k} (hnd : b.nonDup i = true)
    {s s' : SvmState} (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    {err : UInt64} (h : checkTokenProgWithErr (b.slotPtr i.val) err s = .ok () s') :
    b.key i = splTokenProgId ∧ s' = s ∧ MemStackOr s s' (fun _ => False) := by
  rcases (checkTokenProgWithErr_ok_iff (b.slotPtr i.val) err s s').mp h with ⟨hKey, rfl⟩
  have hInfo := b.slot_hdr_info_of_unchanged hnd hHdr
  exact ⟨hInfo.1.symm.trans hKey, rfl, MemStackOr.refl s' _⟩

theorem lift_checkTokenProgWithErr {i : Fin k} (hnd : b.nonDup i = true)
    {err : UInt64} {s' : SvmState}
    (h : checkTokenProgWithErr (b.slotPtr i.val) err b.sPre = .ok () s') :
    b.key i = splTokenProgId ∧ s' = b.sPre ∧ MemStackOr b.sPre s' (fun _ => False) :=
  b.lift_checkTokenProgWithErr_of_agree hnd (AccMemUnchanged.refl _ _ _) h

theorem lift_checkTokenProg_of_agree {i : Fin k} (hnd : b.nonDup i = true)
    {s s' : SvmState} (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (h : CPI.checkTokenProg (b.slotPtr i.val) s = .ok () s') :
    b.key i = splTokenProgId ∧ s' = s ∧ MemStackOr s s' (fun _ => False) := by
  have hs := CPI.checkTokenProg_sound (b.slotPtr i.val) s s' h
  have hs' : s' = s := hs.1
  subst hs'
  have hI := b.slot_hdr_info_of_unchanged hnd hHdr
  have hEq : accKey s' (b.slotPtr i.val) = splTokenProgId := by
    unfold accKey readPubkey splTokenProgId
    dsimp only at hs
    rw [u64_add_0] at hs
    rw [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
  exact ⟨hI.1.symm.trans hEq, rfl, MemStackOr.refl s' _⟩

theorem lift_checkTokenProg_ext {i : Fin k} (hnd : b.nonDup i = true) {s' : SvmState}
    (h : CPI.checkTokenProg (b.slotPtr i.val) b.sPre = .ok () s') :
    b.key i = splTokenProgId ∧ s' = b.sPre ∧ MemStackOr b.sPre s' (fun _ => False) :=
  b.lift_checkTokenProg_of_agree hnd (AccMemUnchanged.refl _ _ _) h

end ProgChecks

end TxSlotBundle

/-! ### 2. Shared Stack-Prep & Pre-CPI Helpers -/

private theorem ptr_add {b : Ptr} (c : UInt64) (n : Nat) (hc : c.toNat = n)
    (hNW : b.toNat + n < 2 ^ 64) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

private theorem stackAlloc_ok' {n : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hGe : n.toNat ≤ s.stackSp.toNat)
    (hOk : stackAlloc n s = .ok p s') :
    p = s.stackSp - n ∧ p.toNat + n.toNat = s.stackSp.toNat ∧ s' = { s with stackSp := p } := by
  unfold stackAlloc rawStackAlloc at hOk; rw [hAlign] at hOk; cases hOk
  exact ⟨rfl, by rw [u64_sub_toNat_noWrap hGe]; omega, rfl⟩

private theorem require_ok_elim {cond : Bool} {err : UInt64} {s s' : SvmState}
    (h : SolanaM.require cond err s = .ok () s') : cond = true ∧ s' = s :=
  (require_ok_iff cond err () s s').mp h

private theorem writePdaSigner3_ok_spec (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr)
    (bump : UInt8) (s s' : SvmState) (ret : Ptr) (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : CPI.writePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret s') :
    ret = sbuf + 56 ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) := by
  unfold CPI.writePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at hOk
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, u64_add_0, u64_add_assoc,
    show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl,
    show (8 : UInt64) + 24 = 32 from rfl, show (8 : UInt64) + 32 = 40 from rfl,
    show (8 : UInt64) + 40 = 48 from rfl, show (56 : UInt64) + 8 = 64 from rfl] at hOk
  cases hOk
  have h4 : (sbuf + 4).toNat = sbuf.toNat + 4 := by
    rw [u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)]; rfl
  have hOut64 : ∀ (st : SvmState) (off v x : UInt64), 8 ≤ off.toNat → off.toNat + 8 ≤ 72 →
      ¬ inSpanNat sbuf 72 x → (st.writeU64 (sbuf + off) v).mem x = st.mem x := by
    intro st off v x h1 h2 hx
    have ho : (sbuf + off).toNat = sbuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span st _ x v (by omega) fun hin =>
      hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  rw [hOut64 _ 64 _ x (by decide) (by decide) hx, hOut64 _ 56 _ x (by decide) (by decide) hx,
      hOut64 _ 48 _ x (by decide) (by decide) hx, hOut64 _ 40 _ x (by decide) (by decide) hx,
      hOut64 _ 32 _ x (by decide) (by decide) hx, hOut64 _ 24 _ x (by decide) (by decide) hx,
      hOut64 _ 16 _ x (by decide) (by decide) hx, hOut64 _ 8 _ x (by decide) (by decide) hx,
      mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, h4]; omega, by rw [heq, h4]; omega⟩),
      mem_writeU32_outside _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]

private theorem stack_writes_eq_memStackOr {s0 sPrep : SvmState} {b : Ptr} {sz : Nat}
    (hHi : b.toNat + sz ≤ STACK_MEM_HI.toNat)
    (hOut : ∀ x : UInt64, ¬ inSpanNat b sz x → sPrep.mem x = s0.mem x) :
    MemStackOr s0 sPrep (fun _ => False) := fun x hx =>
  hOut x fun hin => hx (Or.inl (by unfold inSpanNat at hin; omega))

private theorem writeMeta_slot {m : Ptr} {a : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m a w sg s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h; cases h; rfl

private theorem writeAccountInfo_slot {p : Ptr} {a : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h; rfl

private theorem writeInstruction_slot {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h; cases h; rfl

private theorem decodeOneInfo_eq {sPrep sInfo s0 : SvmState} {ptr : Ptr} {acc : AccountView}
    (hNW : ptr.toNat + 51 < 2 ^ 64) (hEq : ∀ x, inSpanNat ptr 51 x → sPrep.mem x = sInfo.mem x)
    (h0 : sInfo.readU64 ptr = AccountView.keyPtr acc) (h1 : sInfo.readU64 (ptr + 8) = acc + ABI.accLamportsOffset)
    (h2 : sInfo.readU64 (ptr + 16) = s0.readU64 (acc + ABI.accDataLenOffset))
    (h3 : sInfo.readU64 (ptr + 24) = AccountView.dataPtr acc) (h4 : sInfo.readU64 (ptr + 32) = AccountView.ownerPtr acc)
    (h5 : sInfo.mem (ptr + 48) = s0.mem (acc + ABI.accIsSignerOffset))
    (h6 : sInfo.mem (ptr + 49) = s0.mem (acc + ABI.accIsWritableOffset)) :
    ({ infoPtr := ptr, keyPtr := memReadU64 sPrep.mem ptr, lamportsPtr := memReadU64 sPrep.mem (ptr + 8),
       dataLen := memReadU64 sPrep.mem (ptr + 16), dataPtr := memReadU64 sPrep.mem (ptr + 24),
       ownerPtr := memReadU64 sPrep.mem (ptr + 32), isSigner := sPrep.mem (ptr + 48) != 0,
       isWritable := sPrep.mem (ptr + 49) != 0 } : CpiAccountInfo) =
    { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
      dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
      ownerPtr := AccountView.ownerPtr acc, isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0,
      isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } := by
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (ptr + off) = sInfo.readU64 (ptr + off) := fun off ho => by
    have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have hR8 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (ptr + off) = sInfo.mem (ptr + off) := fun off ho =>
    hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  rw [show memReadU64 sPrep.mem ptr = sInfo.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
      hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
      hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]

/-! ### 3. Vault-Creation Bundle Frames (`Op 0`: Allocate, Assign, InitializeAccount3) -/

private theorem memStackOr_of_cpi_proposed {s0 sPrep s1 : SvmState}
    {proposedMem : UInt64 → UInt8} {inv : CpiInvocation} {P Q : UInt64 → Prop}
    (hMemPre : MemStackOr s0 sPrep (fun _ => False))
    (hMem1 : ∀ a, s1.mem a = if cpiAddrWritable sPrep.mem proposedMem inv a then proposedMem a else sPrep.mem a)
    (hFr : memEqOutside proposedMem sPrep.mem P)
    (hPQ : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → P x → Q x) :
    MemStackOr s0 s1 Q := fun x hx => by
  have hSt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
  have hNotP : ¬ P x := fun hp => hx (Or.inr (hPQ x hSt hp))
  have hPreEq : sPrep.mem x = s0.mem x := hMemPre x fun hor => by
    rcases hor with h | h
    · omega
    · exact False.elim h
  rw [hMem1 x]; split
  · exact (hFr x hNotP).trans hPreEq
  · exact hPreEq

private theorem systemAllocateSigned_prep_and_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 201 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 200 ∧ s1.slot = s0.slot ∧
    s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    space.toNat ≤ 10240 ∧
    (pdaAcc.toNat + 88 + space.toNat < 2 ^ 64 →
      MemStackOr s0 s1 (fun x =>
        inSpan (pdaAcc + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x)) := by
  unfold CPI.systemAllocateSigned at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have ⟨hBufEq, hBufHi, hsA⟩ := stackAlloc_ok' (n := 200) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩; cases hD0
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩; cases hD1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM, hM, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI, hI, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sIx, hIx, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨signersArr, sPrep, hPda, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, sPost, hSys, hReq⟩
  rcases require_ok_elim hReq with ⟨hRc0, hEq1⟩; subst hEq1; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  rw [h200] at hBufHi
  have hBFit : b.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have h40 := ptr_add (b := b) 40 40 rfl (by omega)
  have h56 := ptr_add (b := b) 56 56 rfl (by omega)
  have h112 := ptr_add (b := b) 112 112 rfl (by omega)
  have h116 : (b + 112 + 4).toNat = b.toNat + 116 := by
    rw [ptr_add (b := b + 112) 4 4 rfl (by omega), h112]
  have h128 := ptr_add (b := b) 128 128 rfl (by omega)
  have hS_M := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM
  have hS_I := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  obtain ⟨hSign, hPSp, hPSl, hPH, hPC, _, hPdaOut⟩ :=
    writePdaSigner3_ok_spec (b + 128) tagU32 keySeedPtr bump sIx sPrep signersArr (by omega) hPda
  subst hSign
  have hPreOut : ∀ x : UInt64, ¬ inSpanNat b 200 x → sPrep.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hS_M.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; omega⟩),
        mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega) (fun hin => hx ⟨by unfold inSpan at hin; rw [u64_add_0] at hin; omega, by unfold inSpan at hin; rw [u64_add_0] at hin; omega⟩),
        hsA]
  have hMemPre : MemStackOr s0 sPrep (fun _ => False) := stack_writes_eq_memStackOr (by omega) hPreOut
  have hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx =>
    hPreOut x (fun hin => by unfold inSpanNat at hin; omega)
  have hAbvM : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = s0.mem x := fun x hx => by
    rw [hS_M.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
        mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega) (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; omega), hsA]
  have hDataEq : ∀ x, inSpanNat (b + 112) 12 x →
      sPrep.mem x = (({ s0 with stackSp := b }.writeU32 (b + 112 + 0) 8).writeU64 (b + 112 + 4) space).mem x := fun x hx => by
    unfold inSpanNat at hx
    rw [hPdaOut x (fun hin => by unfold inSpanNat at hin; omega),
        hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_M.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
    rw [← hsA]
  have hOp8 : memReadU32 sPrep.mem (b + 112) = 8 := by
    rw [memReadU32_eq_readU32]
    rw [readU32_eq_of_memEqRange (s1 := sPrep) (s2 := { s0 with stackSp := b }.writeU32 (b + 112 + 0) 8) (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [hDataEq x ⟨by omega, by omega⟩, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega)]),
      u64_add_0, readU32_writeU32_same]
  have hSpace : memReadU64 sPrep.mem (b + 112 + 4) = space := by
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep)
      (s2 := ({ s0 with stackSp := b }.writeU32 (b + 112 + 0) 8).writeU64 (b + 112 + 4) space) (by omega) (fun x hx =>
      hDataEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩),
      SvmState.readU64_writeU64_same]
  have hDL0 : sM.readU64 (pdaAcc + ABI.accDataLenOffset) = s0.readU64 (pdaAcc + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := pdaAcc) ABI.accDataLenOffset 80 rfl (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hAbvM x (by unfold inSpan at hx; omega))
  have hSig0 : sM.mem (pdaAcc + ABI.accIsSignerOffset) = s0.mem (pdaAcc + ABI.accIsSignerOffset) :=
    hAbvM _ (by rw [ptr_add (b := pdaAcc) ABI.accIsSignerOffset 1 rfl (by omega)]; omega)
  have hWrt0 : sM.mem (pdaAcc + ABI.accIsWritableOffset) = s0.mem (pdaAcc + ABI.accIsWritableOffset) :=
    hAbvM _ (by rw [ptr_add (b := pdaAcc) ABI.accIsWritableOffset 2 rfl (by omega)]; omega)
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI) (s0 := s0) (ptr := b + 56) (acc := pdaAcc) (by omega)
    (fun x hx => by rw [hPdaOut x (fun hin => by unfold inSpanNat at hx hin; omega), hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)])
    hS_I.2.2.2.2.1 hS_I.2.2.2.2.2.1 (hS_I.2.2.2.2.2.2.1.trans hDL0) hS_I.2.2.2.2.2.2.2.1 hS_I.2.2.2.2.2.2.2.2.1
    (hS_I.2.2.2.2.2.2.2.2.2.1.trans hSig0) (hS_I.2.2.2.2.2.2.2.2.2.2.1.trans hWrt0)
  obtain ⟨_, _, _, proposedMem, hHandCall, hSp1, hH1, hC1, hSl1, hMem1⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 56) 1 (b + 128 + 56) 1 sPrep s1 hSys
  have hPrepSp : sPrep.stackSp = b := by
    rw [hPSp, hS_Ix.1, hS_I.1, hS_M.1, hsA]; rfl
  have hPrepHand : sPrep.cpiHandler = hCpi := by
    rw [hPH, hS_Ix.2.1, hS_I.2.1, hS_M.2.1, hsA]; exact hHand
  have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by
    rw [hPC, hS_Ix.2.2.1, hS_I.2.2.1, hS_M.2.2.1, hsA]; rfl
  have hPrepSlot : sPrep.slot = s0.slot := by
    rw [hPSl, writeInstruction_slot hIx, writeAccountInfo_slot hI, writeMeta_slot hM, hsA]; rfl
  let inv := decodeCpiInvocation sPrep.mem b (b + 56) 1 (b + 128 + 56) 1 sPrep.callerProgramId sPrep.txDataAllocated
  have hIxEq : ∀ c : UInt64, c.toNat + 8 ≤ 40 → memReadU64 sPrep.mem (b + c) = sIx.readU64 (b + c) := fun c hc => by
    have hbc := u64_add_toNat_noWrap (a := b) (b := c) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 sPrep.mem b = _; rw [show b = b + 0 from (u64_add_0 b).symm, hIxEq 0 (by decide), u64_add_0]; exact hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 112 := (hIxEq 24 (by decide)).trans hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 12 := (hIxEq 32 (by decide)).trans hS_Ix.2.2.2.2.2.2.2.2.1
  have hInvInfos : inv.infos = [
      { infoPtr := b + 56, keyPtr := AccountView.keyPtr pdaAcc, lamportsPtr := pdaAcc + ABI.accLamportsOffset,
        dataLen := s0.readU64 (pdaAcc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pdaAcc,
        ownerPtr := AccountView.ownerPtr pdaAcc,
        isSigner := s0.mem (pdaAcc + ABI.accIsSignerOffset) != 0,
        isWritable := s0.mem (pdaAcc + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos sPrep.mem (b + 56) 1 = _; unfold decodeCpiInfos; rw [hInfo0]; rfl
  have hProgSys : isSystemProgInv sPrep.mem inv := by
    rw [isSystemProgInv_iff_readPubkey sPrep inv, hInvProg]
    have hKP := keyPtr_toNat_of_lt (a := sysProg) (by omega)
    rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s0) (by omega) (fun x hx => hAbv x (by unfold inSpan at hx; omega))]
    exact hSysId
  have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
    rw [hPrepHand] at hHandCall; exact (hPol.1 sPrep.mem inv (Or.inr hProgSys)).symm.trans hHandCall
  have hSpaceLe : space.toNat ≤ 10240 := by
    have hDefCopy := hDefOk
    have hSysB : ((memReadU64 sPrep.mem inv.progKeyPtr ||| memReadU64 sPrep.mem (inv.progKeyPtr + 8) |||
        memReadU64 sPrep.mem (inv.progKeyPtr + 16) ||| memReadU64 sPrep.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
    unfold defaultCpiHandler at hDefCopy
    simp only [hSysB, hInvDL, hInvDP, hOp8, hInvInfos, hSpace, Bool.false_eq_true, ↓reduceIte,
      show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
      show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hDefCopy
    split at hDefCopy
    · cases hDefCopy
    · rename_i hNotBad
      have hF : ¬ (decide (space > MAX_PERMITTED_DATA_INCREASE)) = true := fun hb =>
        hNotBad (by simp [hb])
      have hLe : space ≤ MAX_PERMITTED_DATA_INCREASE :=
        UInt64.not_lt.mp (fun hlt => hF (decide_eq_true hlt))
      have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      rw [← hM]; exact UInt64.le_iff_toNat_le.mp hLe
  refine ⟨hSp1.trans (hPrepSp.trans hBufEq), hSl1.trans hPrepSlot,
    hH1.trans (hPrepHand.trans hHand.symm), hC1.trans hPrepCaller, hSpaceLe, fun hSpNW => ?_⟩
  have hDP := dataPtr_toNat_of_lt (a := pdaAcc) (by omega)
  have hLam8 : pdaAcc + ABI.accLamportsOffset + 8 = pdaAcc + ABI.accDataLenOffset := by
    rw [u64_add_assoc]; rfl
  have h80 := ptr_add (b := pdaAcc) ABI.accDataLenOffset 80 rfl (by omega)
  have h56_16 := ptr_add (b := b + 56) 16 16 rfl (by omega)
  rcases defaultCpiHandler_systemAllocate_frame_ok sPrep.mem proposedMem inv _ [] hProgSys
      (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp8) hInvInfos
      (by dsimp only; omega) (by dsimp only; rw [hLam8]; omega)
      (by dsimp only; rw [hInvDP, hSpace]; omega) hDefOk with
    ⟨_, _, _, _, _, _, _, hFr⟩
  rw [hInvDP, hSpace] at hFr
  refine memStackOr_of_cpi_proposed hMemPre hMem1 hFr fun x hSt hp => ?_
  rcases hp with h1 | h2 | h3
  · unfold inSpan at h1; dsimp only at h1; omega
  · rw [hLam8] at h2; exact Or.inl h2
  · exact Or.inr h3

theorem systemAllocateSigned_memStackOr
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 201 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 200 ∧ s1.slot = s0.slot ∧
    s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    space.toNat ≤ 10240 ∧
    s0.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∧ accOwner s0 pdaAcc = systemProgId ∧
    s0.mem (pdaAcc + ABI.accIsWritableOffset) ≠ 0 ∧
    s1.readU64 (pdaAcc + ABI.accDataLenOffset) = space ∧
    (∀ x : UInt64, inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x → s1.mem x = 0) ∧
    (s0.mem (pdaAcc + ABI.accIsSignerOffset) = 0 →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
        pubkeyToBytes (accKey s0 pdaAcc) ∧
      ConcreteIsOffCurvePda (accKey s0 pdaAcc)) ∧
    MemStackOr s0 s1 (fun x =>
      inSpan (pdaAcc + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x) := by
  obtain ⟨_, hSl, _, _, hSpaceLe, hMemFn⟩ := systemAllocateSigned_prep_and_frame hPol
    hHand hSpLo hSpHi hSysLo hSysNW hSysId hAccLo (by omega) hOk
  obtain ⟨hSp, hH, hC, hDL0, hOwn0, hWrt0, hDL1, hZero, hPda, _⟩ :=
    SplTokenSpecs.systemAllocateSigned_ok_spec hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId
      hAccLo hAccNW hSeedLo hSeedNW hOk
  exact ⟨hSp, hSl, hH, hC, hSpaceLe, hDL0, hOwn0, hWrt0, hDL1, hZero, hPda, hMemFn hAccNW⟩

theorem systemAllocateSigned_preserves_struct
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 s1 : SvmState} {base sz : UInt64} (hv : SpanValid base sz)
    (hDisj : spansDisjoint base sz pdaAcc (88 + space))
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 201 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s0 = .ok () s1) :
    AccMemUnchanged s0 s1 base sz ∧
    s1.stackSp = s0.stackSp - 200 ∧ s1.slot = s0.slot ∧
    s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId := by
  obtain ⟨hSp, hSl, hH, hC, _, _, _, _, _, _, _, hMem⟩ :=
    systemAllocateSigned_memStackOr hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId hAccLo hAccNW hSeedLo hSeedNW hOk
  have hUnch : AccMemUnchanged s0 s1 base sz := hMem.accMemUnchanged hv fun x hx hin => by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h88s : (88 + space).toNat = 88 + space.toNat := u64_add_toNat_noWrap (by omega)
    have hSub : inSpan pdaAcc (88 + space) x := by
      have h80 := ptr_add (b := pdaAcc) ABI.accDataLenOffset 80 rfl (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hDP := dataPtr_toNat_of_lt (a := pdaAcc) (by omega)
      rcases hin with hDL | hData
      · unfold inSpan at hDL ⊢; rw [h88s]; omega
      · unfold inSpanNat at hData; unfold inSpan; rw [h88s]; omega
    exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj) hx hSub
  exact ⟨hUnch, hSp, hSl, hH, hC⟩

theorem systemAllocateSigned_preserves_array
    {α : Type} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 s1 : SvmState} {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    (hDisj : spansDisjoint base (count * stride) pdaAcc (88 + space))
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 201 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s0 = .ok () s1) :
    AccMemUnchanged s0 s1 base (count * stride) ∧
    arrayView s1 base count.toNat stride decodeElem = arrayView s0 base count.toNat stride decodeElem ∧
    arraySnapshot s1 base count.toNat stride decodeElem = arraySnapshot s0 base count.toNat stride decodeElem := by
  have ⟨hUnch, _⟩ := systemAllocateSigned_preserves_struct hPol hf.array_spanValid hDisj
    hHand hSpLo hSpHi hSysLo hSysNW hSysId hAccLo hAccNW hSeedLo hSeedNW hOk
  exact ⟨hUnch, (arrayView_eq_of_memEqRange hf hLocal hUnch).symm, (arraySnapshot_eq_of_memEqRange hf hLocal hUnch).symm⟩

private theorem systemAssignSigned_slot_and_memStackOr
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 225 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s0 = .ok () s1) :
    s1.slot = s0.slot ∧ MemStackOr s0 s1 (fun x => inSpanNat (AccountView.ownerPtr pdaAcc) 32 x) := by
  unfold CPI.systemAssignSigned at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have ⟨_, hBufHi, hsA⟩ := stackAlloc_ok' (n := 224) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩; have hsD0 : sD0 = sA.writeU32 (b + 112 + 0) 1 := by cases hD0; rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM, hM, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI, hI, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sIx, hIx, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨signersArr, sPrep, hPda, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, sPost, hSys, hReq⟩
  rcases require_ok_elim hReq with ⟨hRc0, hEq1⟩; subst hEq1; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  rw [h224] at hBufHi
  have hBFit : b.toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  have h40 := ptr_add (b := b) 40 40 rfl (by omega)
  have h56 := ptr_add (b := b) 56 56 rfl (by omega)
  have h112 := ptr_add (b := b) 112 112 rfl (by omega)
  have h116 : (b + 112 + 4).toNat = b.toNat + 116 := by
    rw [ptr_add (b := b + 112) 4 4 rfl (by omega), h112]
  have h152 := ptr_add (b := b) 152 152 rfl (by omega)
  have hsD1 := (pubkeyCopy_ok_iff (b + 112 + 4) newOwnerKeyPtr sD0 sD1
    (by unfold spansDisjoint; left; omega) (by omega) (by omega)).mp hD1
  have hS_M := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM
  have hS_I := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  obtain ⟨hSign, _, hPSl, hPH, _, _, hPdaOut⟩ :=
    writePdaSigner3_ok_spec (b + 152) tagU32 keySeedPtr bump sIx sPrep signersArr (by omega) hPda
  subst hSign
  have hPreOut : ∀ x : UInt64, ¬ inSpanNat b 224 x → sPrep.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hS_M.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; omega⟩),
        hsD0, hsA, mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega) (fun hin => hx ⟨by unfold inSpan at hin; rw [u64_add_0] at hin; omega, by unfold inSpan at hin; rw [u64_add_0] at hin; omega⟩)]
  have hMemPre : MemStackOr s0 sPrep (fun _ => False) := stack_writes_eq_memStackOr (by omega) hPreOut
  have hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx =>
    hPreOut x (fun hin => by unfold inSpanNat at hin; omega)
  have hAbvM : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = s0.mem x := fun x hx => by
    rw [hS_M.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega), hsD1,
        mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
        hsD0, hsA, mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega) (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; omega)]
  have hDataEq : ∀ x, inSpanNat (b + 112) 36 x → sPrep.mem x = sD1.mem x := fun x hx => by
    unfold inSpanNat at hx
    rw [hPdaOut x (fun hin => by unfold inSpanNat at hin; omega),
        hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_M.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
  have hOp1 : memReadU32 sPrep.mem (b + 112) = 1 := by
    rw [memReadU32_eq_readU32]
    rw [readU32_eq_of_memEqRange (s1 := sPrep) (s2 := sD0) (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [hDataEq x ⟨by omega, by omega⟩, hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega)]),
      hsD0, u64_add_0, readU32_writeU32_same]
  have hDL0 : sM.readU64 (pdaAcc + ABI.accDataLenOffset) = s0.readU64 (pdaAcc + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := pdaAcc) ABI.accDataLenOffset 80 rfl (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hAbvM x (by unfold inSpan at hx; omega))
  have hSig0 : sM.mem (pdaAcc + ABI.accIsSignerOffset) = s0.mem (pdaAcc + ABI.accIsSignerOffset) :=
    hAbvM _ (by rw [ptr_add (b := pdaAcc) ABI.accIsSignerOffset 1 rfl (by omega)]; omega)
  have hWrt0 : sM.mem (pdaAcc + ABI.accIsWritableOffset) = s0.mem (pdaAcc + ABI.accIsWritableOffset) :=
    hAbvM _ (by rw [ptr_add (b := pdaAcc) ABI.accIsWritableOffset 2 rfl (by omega)]; omega)
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI) (s0 := s0) (ptr := b + 56) (acc := pdaAcc) (by omega)
    (fun x hx => by rw [hPdaOut x (fun hin => by unfold inSpanNat at hx hin; omega), hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)])
    hS_I.2.2.2.2.1 hS_I.2.2.2.2.2.1 (hS_I.2.2.2.2.2.2.1.trans hDL0) hS_I.2.2.2.2.2.2.2.1 hS_I.2.2.2.2.2.2.2.2.1
    (hS_I.2.2.2.2.2.2.2.2.2.1.trans hSig0) (hS_I.2.2.2.2.2.2.2.2.2.2.1.trans hWrt0)
  obtain ⟨_, _, _, proposedMem, hHandCall, _, _, _, hSl1, hMem1⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 56) 1 (b + 152 + 56) 1 sPrep s1 hSys
  have hPrepHand : sPrep.cpiHandler = hCpi := by
    rw [hPH, hS_Ix.2.1, hS_I.2.1, hS_M.2.1]; change sD1.cpiHandler = hCpi
    rw [hsD1, hsD0, hsA]; exact hHand
  have hPrepSlot : sPrep.slot = s0.slot := by
    rw [hPSl, writeInstruction_slot hIx, writeAccountInfo_slot hI, writeMeta_slot hM]
    change sD1.slot = s0.slot; rw [hsD1, hsD0, hsA]; rfl
  let inv := decodeCpiInvocation sPrep.mem b (b + 56) 1 (b + 152 + 56) 1 sPrep.callerProgramId sPrep.txDataAllocated
  have hIxEq : ∀ c : UInt64, c.toNat + 8 ≤ 40 → memReadU64 sPrep.mem (b + c) = sIx.readU64 (b + c) := fun c hc => by
    have hbc := u64_add_toNat_noWrap (a := b) (b := c) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 sPrep.mem b = _; rw [show b = b + 0 from (u64_add_0 b).symm, hIxEq 0 (by decide), u64_add_0]; exact hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 112 := (hIxEq 24 (by decide)).trans hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 36 := (hIxEq 32 (by decide)).trans hS_Ix.2.2.2.2.2.2.2.2.1
  have hInvInfos : inv.infos = [
      { infoPtr := b + 56, keyPtr := AccountView.keyPtr pdaAcc, lamportsPtr := pdaAcc + ABI.accLamportsOffset,
        dataLen := s0.readU64 (pdaAcc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pdaAcc,
        ownerPtr := AccountView.ownerPtr pdaAcc,
        isSigner := s0.mem (pdaAcc + ABI.accIsSignerOffset) != 0,
        isWritable := s0.mem (pdaAcc + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos sPrep.mem (b + 56) 1 = _; unfold decodeCpiInfos; rw [hInfo0]; rfl
  have hProgSys : isSystemProgInv sPrep.mem inv := by
    rw [isSystemProgInv_iff_readPubkey sPrep inv, hInvProg]
    have hKP := keyPtr_toNat_of_lt (a := sysProg) (by omega)
    rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s0) (by omega) (fun x hx => hAbv x (by unfold inSpan at hx; omega))]
    exact hSysId
  have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
    rw [hPrepHand] at hHandCall; exact (hPol.1 sPrep.mem inv (Or.inr hProgSys)).symm.trans hHandCall
  have hOwnN := ownerPtr_toNat_of_lt (a := pdaAcc) (by omega)
  refine ⟨hSl1.trans hPrepSlot, ?_⟩
  rcases defaultCpiHandler_systemAssign_exact_ok sPrep.mem proposedMem inv _ [] hProgSys
      (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp1) hInvInfos hDefOk with
    ⟨_, hPropSame⟩ | ⟨_, _, _, _, hFr⟩
  · subst hPropSame
    exact memStackOr_of_cpi_proposed hMemPre hMem1 (fun _ _ => rfl) (fun _ _ h => False.elim h)
  · exact memStackOr_of_cpi_proposed hMemPre hMem1 (hFr (by dsimp only; omega)) (fun _ _ h => h)

theorem systemAssignSigned_memStackOr
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 225 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 224 ∧ s1.slot = s0.slot ∧
    s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    accOwner s1 pdaAcc = readPubkey s0 newOwnerKeyPtr ∧
    (accOwner s0 pdaAcc ≠ readPubkey s0 newOwnerKeyPtr →
      accOwner s0 pdaAcc = systemProgId ∧ s0.mem (pdaAcc + ABI.accIsWritableOffset) ≠ 0 ∧
      (s0.mem (pdaAcc + ABI.accIsSignerOffset) = 0 →
        pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
          pubkeyToBytes (accKey s0 pdaAcc) ∧
        ConcreteIsOffCurvePda (accKey s0 pdaAcc))) ∧
    MemStackOr s0 s1 (fun x => inSpanNat (AccountView.ownerPtr pdaAcc) 32 x) := by
  have ⟨hSl, hMem⟩ := systemAssignSigned_slot_and_memStackOr hPol hHand hSpLo hSpHi
    hSysLo hSysNW hSysId hAccLo hAccNW hNewLo hNewNW hOk
  obtain ⟨hSp, hH, hC, hOwn, hNe, _⟩ :=
    SplTokenSpecs.systemAssignSigned_ok_spec hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId
      hAccLo hAccNW hNewLo hNewNW hSeedLo hSeedNW hOk
  exact ⟨hSp, hSl, hH, hC, hOwn, hNe, hMem⟩

theorem systemAssignSigned_preserves_struct
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 s1 : SvmState} {base sz : UInt64} (hv : SpanValid base sz)
    (hDisj : spansDisjoint base sz (AccountView.ownerPtr pdaAcc) 32)
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 225 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s0 = .ok () s1) :
    AccMemUnchanged s0 s1 base sz ∧
    s1.stackSp = s0.stackSp - 224 ∧ s1.slot = s0.slot ∧
    s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId := by
  obtain ⟨hSp, hSl, hH, hC, _, _, hMem⟩ :=
    systemAssignSigned_memStackOr hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId
      hAccLo hAccNW hNewLo hNewNW hSeedLo hSeedNW hOk
  have hUnch : AccMemUnchanged s0 s1 base sz := hMem.accMemUnchanged hv fun x hx hin => by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj) hx ⟨hin.1, by rw [h32]; exact hin.2⟩
  exact ⟨hUnch, hSp, hSl, hH, hC⟩

theorem systemAssignSigned_preserves_array
    {α : Type} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 s1 : SvmState} {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    (hDisj : spansDisjoint base (count * stride) (AccountView.ownerPtr pdaAcc) 32)
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 225 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s0 = .ok () s1) :
    AccMemUnchanged s0 s1 base (count * stride) ∧
    arrayView s1 base count.toNat stride decodeElem = arrayView s0 base count.toNat stride decodeElem ∧
    arraySnapshot s1 base count.toNat stride decodeElem = arraySnapshot s0 base count.toNat stride decodeElem := by
  have ⟨hUnch, _⟩ := systemAssignSigned_preserves_struct hPol hf.array_spanValid hDisj
    hHand hSpLo hSpHi hSysLo hSysNW hSysId hAccLo hAccNW hNewLo hNewNW hSeedLo hSeedNW hOk
  exact ⟨hUnch, (arrayView_eq_of_memEqRange hf hLocal hUnch).symm, (arraySnapshot_eq_of_memEqRange hf hLocal hUnch).symm⟩

private theorem tokenInitializeAccount3_slot_and_memStackOr
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    s1.slot = s0.slot ∧ MemStackOr s0 s1 (fun x => inSpanNat (AccountView.dataPtr acc) 165 x) := by
  unfold CPI.tokenInitializeAccount3 at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have ⟨_, hBufHi, hsA⟩ := stackAlloc_ok' (n := 224) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩; have hsD0 : sD0 = sA.writeU8 (b + 184 + 0) 18 := by cases hD0; rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM0, hM0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI0, hI0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, sPost, hSys, hReq⟩
  rcases require_ok_elim hReq with ⟨hRc0, hEq1⟩; subst hEq1; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h224] at hBufHi
  have hBFit : b.toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  have h40 := ptr_add (b := b) 40 40 rfl (by omega)
  have h56_add : (b + 40 + 16).toNat = b.toNat + 56 := by
    rw [ptr_add (b := b + 40) 16 16 rfl (by omega), h40]
  have h72 := ptr_add (b := b) 72 72 rfl (by omega)
  have h128 : (b + 72 + 56).toNat = b.toNat + 128 := by
    rw [ptr_add (b := b + 72) 56 56 rfl (by omega), h72]
  have h184 := ptr_add (b := b) 184 184 rfl (by omega)
  have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by
    rw [ptr_add (b := b + 184) 1 1 rfl (by omega), h184]
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) ownerKeyPtr sD0 sD1
    (by unfold spansDisjoint; left; omega) (by omega) (by omega)).mp hD1
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hPreOut : ∀ x : UInt64, ¬ inSpanNat b 224 x → sPrep.mem x = s0.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hS_M1.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hS_M0.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; omega⟩),
        hsD0, hsA, mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h, u64_add_0]; omega, by rw [h, u64_add_0]; omega⟩)]
  have hMemPre : MemStackOr s0 sPrep (fun _ => False) := stack_writes_eq_memStackOr (by omega) hPreOut
  have hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx =>
    hPreOut x (fun hin => by unfold inSpanNat at hin; omega)
  have hAbvM1 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sM1.mem x = s0.mem x := fun x hx => by
    rw [hS_M1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_M0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
        hsD0, hsA, mem_writeU8_ne _ _ x _ (fun h => by subst h; rw [u64_add_0] at *; omega)]
  have hAbvI0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sI0.mem x = s0.mem x := fun x hx => by
    rw [hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]; exact hAbvM1 x hx
  have hHdrEq : ∀ {st : SvmState} {p : AccountView},
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st.mem x = s0.mem x) →
      ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 88 < 2 ^ 64 →
      st.readU64 (p + ABI.accDataLenOffset) = s0.readU64 (p + ABI.accDataLenOffset) ∧
      st.mem (p + ABI.accIsSignerOffset) = s0.mem (p + ABI.accIsSignerOffset) ∧
      st.mem (p + ABI.accIsWritableOffset) = s0.mem (p + ABI.accIsWritableOffset) := fun {st} {p} hA hpLo hpNW => by
    have h80 := ptr_add (b := p) ABI.accDataLenOffset 80 rfl (by omega)
    exact ⟨readU64_eq_of_memEqRange (by omega) (fun x hx => hA x (by unfold inSpan at hx; omega)),
      hA _ (by rw [ptr_add (b := p) ABI.accIsSignerOffset 1 rfl (by omega)]; omega),
      hA _ (by rw [ptr_add (b := p) ABI.accIsWritableOffset 2 rfl (by omega)]; omega)⟩
  have hRS0 := hHdrEq hAbvM1 hAccLo (by omega)
  have hRS1 := hHdrEq hAbvI0 hMintLo (by omega)
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := s0) (ptr := b + 72) (acc := acc) (by omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega), hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := s0) (ptr := b + 72 + 56) (acc := mint) (by omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega))
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.1
    (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1) (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
  have hOp18 : sPrep.mem (b + 184) = 18 := by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega),
        hS_M1.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega),
        hS_M0.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega),
        hsD1, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by unfold inSpan at hin; omega),
        hsD0, u64_add_0, mem_writeU8_same]
  obtain ⟨_, _, _, proposedMem, hHandCall, _, _, _, hSl1, hMem1⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 72) 2 0 0 sPrep s1 hSys
  have hPrepHand : sPrep.cpiHandler = hCpi := by
    rw [hS_Ix.2.1, hS_I1.2.1, hS_I0.2.1, hS_M1.2.1, hS_M0.2.1, hsD1, hsD0, hsA]; exact hHand
  have hPrepSlot : sPrep.slot = s0.slot := by
    rw [writeInstruction_slot hIx, writeAccountInfo_slot hI1, writeAccountInfo_slot hI0,
        writeMeta_slot hM1, writeMeta_slot hM0]
    change sD1.slot = s0.slot; rw [hsD1, hsD0, hsA]; rfl
  let inv := decodeCpiInvocation sPrep.mem b (b + 72) 2 0 0 sPrep.callerProgramId sPrep.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 184 := hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 33 := hS_Ix.2.2.2.2.2.2.2.2.1
  have hInvInfos : inv.infos = [
      ({ infoPtr := b + 72, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
         dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc, ownerPtr := AccountView.ownerPtr acc,
         isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } : CpiAccountInfo),
      { infoPtr := b + 72 + 56, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
        dataLen := s0.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
        isSigner := s0.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (mint + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos sPrep.mem (b + 72) 2 = _; unfold decodeCpiInfos; rw [hInfo0]; unfold decodeCpiInfos; rw [hInfo1]; rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]
    have hKP := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s0) (by omega) (fun x hx => hAbv x (by unfold inSpan at hx; omega))]
    exact hTokId
  have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
    rw [hPrepHand] at hHandCall; exact (hPol.1 sPrep.mem inv (Or.inl hProgSpl)).symm.trans hHandCall
  have hAccD := dataPtr_toNat_of_lt (a := acc) (by omega)
  rcases defaultCpiHandler_splInitializeAccount3_frame_ok sPrep.mem proposedMem inv _ _ [] hProgSpl
      (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp18) hInvInfos (by dsimp only; omega) hDefOk with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hFr⟩
  exact ⟨hSl1.trans hPrepSlot, memStackOr_of_cpi_proposed hMemPre hMem1 hFr (fun _ _ h => h)⟩

theorem tokenInitializeAccount3_memStackOr
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 224 ∧ s1.slot = s0.slot ∧
    s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    accOwner s1 acc = splTokenProgId ∧ s1.readU64 (acc + ABI.accDataLenOffset) = 165 ∧
    s0.mem (acc + ABI.accIsWritableOffset) ≠ 0 ∧
    splMint s1 acc = accKey s0 mint ∧ splOwner s1 acc = readPubkey s0 ownerKeyPtr ∧
    splBalance s1 acc = 0 ∧ splState s1 acc = 1 ∧
    s1.readU32 (AccountView.dataPtr acc + 72) = 0 ∧ s1.readU32 (AccountView.dataPtr acc + 109) = 0 ∧
    MemStackOr s0 s1 (fun x => inSpanNat (AccountView.dataPtr acc) 165 x) := by
  have ⟨hSl, hMem⟩ := tokenInitializeAccount3_slot_and_memStackOr hPol hHand hSpLo hSpHi
    hTokLo hTokNW hTokId hAccLo hAccNW hMintLo hMintNW hOwnLo hOwnNW hOk
  obtain ⟨hSp, hH, hC, hOwn, hLen, hWrt, hMint, hSpOwn, hBal, hSt, hDel, hNat, _⟩ :=
    SplTokenSpecs.tokenInitializeAccount3_ok hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId
      hAccLo hAccNW hMintLo hMintNW hOwnLo hOwnNW hOk
  exact ⟨hSp, hSl, hH, hC, hOwn, hLen, hWrt, hMint, hSpOwn, hBal, hSt, hDel, hNat, hMem⟩

theorem tokenInitializeAccount3_preserves_struct
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    {base sz : UInt64} (hv : SpanValid base sz)
    (hDisj : spansDisjoint base sz (AccountView.dataPtr acc) 165)
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    AccMemUnchanged s0 s1 base sz ∧
    s1.stackSp = s0.stackSp - 224 ∧ s1.slot = s0.slot ∧
    s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId := by
  obtain ⟨hSp, hSl, hH, hC, _, _, _, _, _, _, _, _, _, hMem⟩ :=
    tokenInitializeAccount3_memStackOr hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId
      hAccLo hAccNW hMintLo hMintNW hOwnLo hOwnNW hOk
  have hUnch : AccMemUnchanged s0 s1 base sz := hMem.accMemUnchanged hv fun x hx hin => by
    have h165 : (165 : UInt64).toNat = 165 := rfl
    exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj) hx ⟨hin.1, by rw [h165]; exact hin.2⟩
  exact ⟨hUnch, hSp, hSl, hH, hC⟩

theorem tokenInitializeAccount3_preserves_array
    {α : Type} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    (hDisj : spansDisjoint base (count * stride) (AccountView.dataPtr acc) 165)
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    AccMemUnchanged s0 s1 base (count * stride) ∧
    arrayView s1 base count.toNat stride decodeElem = arrayView s0 base count.toNat stride decodeElem ∧
    arraySnapshot s1 base count.toNat stride decodeElem = arraySnapshot s0 base count.toNat stride decodeElem := by
  have ⟨hUnch, _⟩ := tokenInitializeAccount3_preserves_struct hPol hf.array_spanValid hDisj
    hHand hSpLo hSpHi hTokLo hTokNW hTokId hAccLo hAccNW hMintLo hMintNW hOwnLo hOwnNW hOk
  exact ⟨hUnch, (arrayView_eq_of_memEqRange hf hLocal hUnch).symm, (arraySnapshot_eq_of_memEqRange hf hLocal hUnch).symm⟩

namespace TxSlotBundle

section VaultCreation

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

private theorem slot_hdr_unchanged_of_memStackOr {s : SvmState} {dirty : List Nat}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    {i : Fin k} (hnd : b.nonDup i = true) (hClean : i.val ∉ dirty) :
    AccMemUnchanged b.sPre s (b.slotPtr i.val) 88 := by
  have hSzI := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hSzI
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hS88 : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSub := (b.slot_unchanged_of_memStackOr hPre hnd hClean).1.subspan (b.slot_spanValid hnd).2
    (off := 0) (subSz := 88) (by rw [show (0 : UInt64).toNat = 0 from rfl, h88, hS88]; omega)
  rwa [u64_add_0] at hSub

private theorem memStackOr_singleton_trans {s0 s1 s2 : SvmState} {dirty : List Nat} {j : Fin k}
    (hPre : MemStackOr s0 s1 (b.inDirtySlots dirty))
    (hStep : MemStackOr s1 s2 (b.inDirtySlots [j.val])) :
    MemStackOr s0 s2 (b.inDirtySlots (j.val :: dirty)) := by
  have h1 : MemStackOr s0 s1 (b.inDirtySlots (j.val :: dirty)) :=
    hPre.weaken fun _ ⟨m, hm, hnd, hin⟩ => ⟨m, List.mem_cons_of_mem _ hm, hnd, hin⟩
  have h2 : MemStackOr s1 s2 (b.inDirtySlots (j.val :: dirty)) :=
    hStep.weaken fun _ ⟨m, hm, hnd, hin⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact ⟨m, by simp [hm], hnd, hin⟩
  exact h1.trans_same h2

/-- Zero-boilerplate `TxSlotBundle` frame for `CPI.systemAllocateSigned`. -/
theorem systemAllocateSigned_bundle_frame
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iSys iPda : Fin k} (hNdSys : b.nonDup iSys = true) (hNdPda : b.nonDup iPda = true)
    (hSysId : b.key iSys = systemProgId)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanSys : iSys.val ∉ dirty) (hCleanPda : iPda.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 201 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned (b.slotPtr iSys.val) (b.slotPtr iPda.val)
      space tagU32 keySeedPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp - 200 ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    space.toNat ≤ 10240 ∧
    (b.acct iPda).data.size = 0 ∧ (b.acct iPda).owner = systemProgId ∧
    metaIsWritable metas (b.key iPda) = true ∧
    s'.readU64 (b.slotPtr iPda.val + ABI.accDataLenOffset) = space ∧
    (∀ x : UInt64, inSpanNat (b.dataPtr iPda.val) space.toNat x → s'.mem x = 0) ∧
    (b.key iPda ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId =
        pubkeyToBytes (b.key iPda) ∧
      ConcreteIsOffCurvePda (b.key iPda)) ∧
    MemStackOr s s' (b.inDirtySlots [iPda.val]) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iPda.val :: dirty)) := by
  have hSysI := b.slot_info hNdSys
  have hPdaI := b.slot_info hNdPda
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSysU := b.slot_hdr_unchanged_of_memStackOr hPre hNdSys hCleanSys
  have hPdaU := b.slot_hdr_unchanged_of_memStackOr hPre hNdPda hCleanPda
  have hSysHdr := b.slot_hdr_info_of_unchanged hNdSys hSysU
  have hPdaHdr := b.slot_hdr_info_of_unchanged hNdPda hPdaU
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSysSv : SpanValid (b.slotPtr iSys.val) 88 := ⟨by omega, by omega⟩
  have hPdaSv : SpanValid (b.slotPtr iPda.val) 88 := ⟨by omega, by omega⟩
  have hSpaceLe := (systemAllocateSigned_prep_and_frame hPol hHand hSpLo hSpHi
    hSysI.1 (by omega) (hSysHdr.1.trans hSysId) hPdaI.1 (by omega) hOk).2.2.2.2.1
  have hPdaNW : (b.slotPtr iPda.val).toNat + 88 + space.toNat < 2 ^ 64 := by omega
  obtain ⟨hSp, hSl, hH, hC, _, hDL0, hOwn0, hWrt0, hDL1, hZero, hPda, hMem⟩ :=
    systemAllocateSigned_memStackOr hPol hHand hSpLo hSpHi hSysI.1 (by omega) (hSysHdr.1.trans hSysId)
      hPdaI.1 hPdaNW hSeedLo hSeedNW hOk
  have hSz0 : (b.acct iPda).data.size = 0 := by
    have hSzB := b.hB.2.1 (b.accMeta iPda) (List.getElem_mem (Nat.lt_of_lt_of_le iPda.isLt b.hLen))
    change (b.acct iPda).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hSzB
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hE := hPdaHdr.2.2.1.symm.trans hDL0
    have := congrArg UInt64.toNat hE
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hWrtByte : s.mem (b.slotPtr iPda.val + ABI.accIsWritableOffset) =
      b.sPre.mem (b.slotPtr iPda.val + ABI.accIsWritableOffset) :=
    (hPdaU.readU8 hPdaSv (by decide)).symm
  have hSigByte : s.mem (b.slotPtr iPda.val + ABI.accIsSignerOffset) =
      b.sPre.mem (b.slotPtr iPda.val + ABI.accIsSignerOffset) :=
    (hPdaU.readU8 hPdaSv (by decide)).symm
  have hCpiSlots : MemStackOr s s' (b.inDirtySlots [iPda.val]) := by
    refine hMem.weaken fun x hx => ⟨iPda, List.mem_cons_self .., hNdPda, ?_⟩
    unfold inSlotFull inSpanNat
    have h80 := ptr_add (b := b.slotPtr iPda.val) ABI.accDataLenOffset 80 rfl (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hDP := dataPtr_toNat_of_lt (a := b.slotPtr iPda.val) (by omega)
    rcases hx with hDL | hData
    · unfold inSpan at hDL; omega
    · unfold inSpanNat at hData; change _ at hData; rw [hDP] at hData; omega
  refine ⟨hSp, hSl, hH, hC, hSpaceLe, hSz0, hPdaHdr.2.1.symm.trans hOwn0,
    hPdaI.2.2.2.2.2.2.2.2.1.mp (by rw [← hWrtByte]; exact hWrt0),
    hDL1, hZero, fun hNotSig => ?_, hCpiSlots, b.memStackOr_singleton_trans hPre hCpiSlots⟩
  have hSig0 : s.mem (b.slotPtr iPda.val + ABI.accIsSignerOffset) = 0 := by
    rw [hSigByte]
    exact Classical.byContradiction fun hne => hNotSig (hPdaI.2.2.2.2.2.2.2.1.mp hne)
  simpa [hPdaHdr.1] using hPda hSig0

theorem systemAllocateSigned_bundle_preserves_struct
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iSys iPda iTarget : Fin k}
    (hNdSys : b.nonDup iSys = true) (hNdPda : b.nonDup iPda = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTP : iTarget ≠ iPda) (hSysId : b.key iSys = systemProgId)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanSys : iSys.val ∉ dirty) (hCleanPda : iPda.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 201 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned (b.slotPtr iSys.val) (b.slotPtr iPda.val)
      space tagU32 keySeedPtr bump s = .ok () s') :
    AccMemUnchanged s s' (b.dataPtr iTarget.val) (UInt64.ofNat (b.acct iTarget).data.size) ∧
    AccMemUnchanged s s' (b.slotPtr iTarget.val) (UInt64.ofNat (88 + (b.acct iTarget).data.size)) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iPda.val :: dirty)) := by
  have hF := b.systemAllocateSigned_bundle_frame hPol hNdSys hNdPda hSysId hPre hCleanSys hCleanPda
    hHand hSpLo hSpHi hSeedLo hSeedNW hOk
  have hNotIn : iTarget.val ∉ [iPda.val] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun h => hNeTP (Fin.ext h)
  have ⟨hSlotU, hDataU⟩ := b.slot_unchanged_of_memStackOr hF.2.2.2.2.2.2.2.2.2.2.2.1 hNdTgt hNotIn
  exact ⟨hDataU, hSlotU, hF.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem systemAllocateSigned_bundle_preserves_array
    {α : Type} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iSys iPda iTarget : Fin k}
    (hNdSys : b.nonDup iSys = true) (hNdPda : b.nonDup iPda = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTP : iTarget ≠ iPda) (hSysId : b.key iSys = systemProgId)
    {hdrSz stride count : UInt64} (hf : ArraySlotFrame (b.dataPtr iTarget.val) hdrSz stride count)
    (hFit : hdrSz.toNat + count.toNat * stride.toNat ≤ (b.acct iTarget).data.size)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanSys : iSys.val ∉ dirty) (hCleanPda : iPda.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 201 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned (b.slotPtr iSys.val) (b.slotPtr iPda.val)
      space tagU32 keySeedPtr bump s = .ok () s') :
    arraySnapshot s' (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem =
      arraySnapshot s (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iPda.val :: dirty)) := by
  have ⟨hDataU, _, hAll⟩ := b.systemAllocateSigned_bundle_preserves_struct hPol hNdSys hNdPda hNdTgt
    hNeTP hSysId hPre hCleanSys hCleanPda hHand hSpLo hSpHi hSeedLo hSeedNW hOk
  exact ⟨(b.arraySnapshot_of_unchanged hNdTgt hDataU hf hFit decodeElem hLocal).symm, hAll⟩

/-- Zero-boilerplate `TxSlotBundle` frame for `CPI.systemAssignSigned`
    (composable immediately after `systemAllocateSigned_bundle_frame`, so `iPda` may be in `dirty`). -/
theorem systemAssignSigned_bundle_frame
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iSys iPda : Fin k} (hNdSys : b.nonDup iSys = true) (hNdPda : b.nonDup iPda = true)
    (hSysId : b.key iSys = systemProgId)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanSys : iSys.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 225 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned (b.slotPtr iSys.val) (b.slotPtr iPda.val)
      newOwnerKeyPtr tagU32 keySeedPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp - 224 ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    accOwner s' (b.slotPtr iPda.val) = readPubkey s newOwnerKeyPtr ∧
    (accOwner s (b.slotPtr iPda.val) ≠ readPubkey s newOwnerKeyPtr →
      accOwner s (b.slotPtr iPda.val) = systemProgId ∧
      s.mem (b.slotPtr iPda.val + ABI.accIsWritableOffset) ≠ 0 ∧
      (s.mem (b.slotPtr iPda.val + ABI.accIsSignerOffset) = 0 →
        pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId =
          pubkeyToBytes (accKey s (b.slotPtr iPda.val)) ∧
        ConcreteIsOffCurvePda (accKey s (b.slotPtr iPda.val)))) ∧
    MemStackOr s s' (b.inDirtySlots [iPda.val]) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iPda.val :: dirty)) := by
  have hSysI := b.slot_info hNdSys
  have hPdaI := b.slot_info hNdPda
  have hSysU := b.slot_hdr_unchanged_of_memStackOr hPre hNdSys hCleanSys
  have hSysHdr := b.slot_hdr_info_of_unchanged hNdSys hSysU
  obtain ⟨hSp, hSl, hH, hC, hOwn, hNe, hMem⟩ := systemAssignSigned_memStackOr hPol hHand hSpLo hSpHi
    hSysI.1 (by omega) (hSysHdr.1.trans hSysId) hPdaI.1 (by omega) hNewLo hNewNW hSeedLo hSeedNW hOk
  have hCpiSlots : MemStackOr s s' (b.inDirtySlots [iPda.val]) := by
    refine hMem.weaken fun x hx => ⟨iPda, List.mem_cons_self .., hNdPda, ?_⟩
    unfold inSlotFull inSpanNat at hx ⊢
    have hOw := ownerPtr_toNat_of_lt (a := b.slotPtr iPda.val) (by omega)
    omega
  exact ⟨hSp, hSl, hH, hC, hOwn, hNe, hCpiSlots, b.memStackOr_singleton_trans hPre hCpiSlots⟩

theorem systemAssignSigned_bundle_preserves_struct
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iSys iPda iTarget : Fin k}
    (hNdSys : b.nonDup iSys = true) (hNdPda : b.nonDup iPda = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTP : iTarget ≠ iPda) (hSysId : b.key iSys = systemProgId)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanSys : iSys.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 225 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned (b.slotPtr iSys.val) (b.slotPtr iPda.val)
      newOwnerKeyPtr tagU32 keySeedPtr bump s = .ok () s') :
    AccMemUnchanged s s' (b.dataPtr iTarget.val) (UInt64.ofNat (b.acct iTarget).data.size) ∧
    AccMemUnchanged s s' (b.slotPtr iTarget.val) (UInt64.ofNat (88 + (b.acct iTarget).data.size)) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iPda.val :: dirty)) := by
  have hF := b.systemAssignSigned_bundle_frame hPol hNdSys hNdPda hSysId hPre hCleanSys
    hHand hSpLo hSpHi hNewLo hNewNW hSeedLo hSeedNW hOk
  have hNotIn : iTarget.val ∉ [iPda.val] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun h => hNeTP (Fin.ext h)
  have ⟨hSlotU, hDataU⟩ := b.slot_unchanged_of_memStackOr hF.2.2.2.2.2.2.1 hNdTgt hNotIn
  exact ⟨hDataU, hSlotU, hF.2.2.2.2.2.2.2⟩

theorem systemAssignSigned_bundle_preserves_array
    {α : Type} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iSys iPda iTarget : Fin k}
    (hNdSys : b.nonDup iSys = true) (hNdPda : b.nonDup iPda = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTP : iTarget ≠ iPda) (hSysId : b.key iSys = systemProgId)
    {hdrSz stride count : UInt64} (hf : ArraySlotFrame (b.dataPtr iTarget.val) hdrSz stride count)
    (hFit : hdrSz.toNat + count.toNat * stride.toNat ≤ (b.acct iTarget).data.size)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanSys : iSys.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 225 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned (b.slotPtr iSys.val) (b.slotPtr iPda.val)
      newOwnerKeyPtr tagU32 keySeedPtr bump s = .ok () s') :
    arraySnapshot s' (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem =
      arraySnapshot s (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iPda.val :: dirty)) := by
  have ⟨hDataU, _, hAll⟩ := b.systemAssignSigned_bundle_preserves_struct hPol hNdSys hNdPda hNdTgt
    hNeTP hSysId hPre hCleanSys hHand hSpLo hSpHi hNewLo hNewNW hSeedLo hSeedNW hOk
  exact ⟨(b.arraySnapshot_of_unchanged hNdTgt hDataU hf hFit decodeElem hLocal).symm, hAll⟩

/-- Zero-boilerplate `TxSlotBundle` frame for `CPI.tokenInitializeAccount3`
    (composable immediately after `systemAssignSigned_bundle_frame`, so `iAcc` may be in `dirty`). -/
theorem tokenInitializeAccount3_bundle_frame
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iAcc iMint : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdAcc : b.nonDup iAcc = true) (hNdMint : b.nonDup iMint = true)
    (hTokId : b.key iTok = splTokenProgId)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanTok : iTok.val ∉ dirty) (hCleanMint : iMint.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 224 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {ownerKeyPtr : Ptr}
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 (b.slotPtr iTok.val) (b.slotPtr iAcc.val)
      (b.slotPtr iMint.val) ownerKeyPtr s = .ok () s') :
    s'.stackSp = s.stackSp - 224 ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    accOwner s' (b.slotPtr iAcc.val) = splTokenProgId ∧
    s'.readU64 (b.slotPtr iAcc.val + ABI.accDataLenOffset) = 165 ∧
    splMint s' (b.slotPtr iAcc.val) = b.key iMint ∧
    splOwner s' (b.slotPtr iAcc.val) = readPubkey s ownerKeyPtr ∧
    splBalance s' (b.slotPtr iAcc.val) = 0 ∧ splState s' (b.slotPtr iAcc.val) = 1 ∧
    s'.readU32 (b.dataPtr iAcc.val + 72) = 0 ∧ s'.readU32 (b.dataPtr iAcc.val + 109) = 0 ∧
    MemStackOr s s' (b.inDirtySlots [iAcc.val]) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iAcc.val :: dirty)) := by
  have hTokI := b.slot_info hNdTok
  have hAccI := b.slot_info hNdAcc
  have hMintI := b.slot_info hNdMint
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hTokU := b.slot_hdr_unchanged_of_memStackOr hPre hNdTok hCleanTok
  have hMintU := b.slot_hdr_unchanged_of_memStackOr hPre hNdMint hCleanMint
  have hTokHdr := b.slot_hdr_info_of_unchanged hNdTok hTokU
  have hMintHdr := b.slot_hdr_info_of_unchanged hNdMint hMintU
  have hAccNW : (b.slotPtr iAcc.val).toNat + 253 < 2 ^ 64 := by omega
  have hMintNW : (b.slotPtr iMint.val).toNat + 170 < 2 ^ 64 := by omega
  obtain ⟨hSp, hSl, hH, hC, hOwn, hLen, _, hMint, hSpOwn, hBal, hSt, hDel, hNat, hMem⟩ :=
    tokenInitializeAccount3_memStackOr hPol hHand hSpLo hSpHi
      hTokI.1 (by omega) (hTokHdr.1.trans hTokId)
      hAccI.1 hAccNW hMintI.1 hMintNW hOwnLo hOwnNW hOk
  have hCpiSlots : MemStackOr s s' (b.inDirtySlots [iAcc.val]) := by
    refine hMem.weaken fun x hx => ⟨iAcc, List.mem_cons_self .., hNdAcc, ?_⟩
    unfold inSlotFull inSpanNat at hx ⊢
    have hDP := dataPtr_toNat_of_lt (a := b.slotPtr iAcc.val) (by omega)
    omega
  refine ⟨hSp, hSl, hH, hC, hOwn, hLen, hMint.trans hMintHdr.1, hSpOwn, hBal, hSt, hDel, hNat,
    hCpiSlots, b.memStackOr_singleton_trans hPre hCpiSlots⟩

theorem tokenInitializeAccount3_bundle_preserves_struct
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iAcc iMint iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdAcc : b.nonDup iAcc = true)
    (hNdMint : b.nonDup iMint = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTA : iTarget ≠ iAcc) (hTokId : b.key iTok = splTokenProgId)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanTok : iTok.val ∉ dirty) (hCleanMint : iMint.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 224 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {ownerKeyPtr : Ptr}
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 (b.slotPtr iTok.val) (b.slotPtr iAcc.val)
      (b.slotPtr iMint.val) ownerKeyPtr s = .ok () s') :
    AccMemUnchanged s s' (b.dataPtr iTarget.val) (UInt64.ofNat (b.acct iTarget).data.size) ∧
    AccMemUnchanged s s' (b.slotPtr iTarget.val) (UInt64.ofNat (88 + (b.acct iTarget).data.size)) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iAcc.val :: dirty)) := by
  have hF := b.tokenInitializeAccount3_bundle_frame hPol hNdTok hNdAcc hNdMint hTokId
    hPre hCleanTok hCleanMint hHand hSpLo hSpHi hOwnLo hOwnNW hOk
  have hNotIn : iTarget.val ∉ [iAcc.val] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun h => hNeTA (Fin.ext h)
  have ⟨hSlotU, hDataU⟩ := b.slot_unchanged_of_memStackOr hF.2.2.2.2.2.2.2.2.2.2.2.2.1 hNdTgt hNotIn
  exact ⟨hDataU, hSlotU, hF.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem tokenInitializeAccount3_bundle_preserves_array
    {α : Type} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iAcc iMint iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdAcc : b.nonDup iAcc = true)
    (hNdMint : b.nonDup iMint = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTA : iTarget ≠ iAcc) (hTokId : b.key iTok = splTokenProgId)
    {hdrSz stride count : UInt64} (hf : ArraySlotFrame (b.dataPtr iTarget.val) hdrSz stride count)
    (hFit : hdrSz.toNat + count.toNat * stride.toNat ≤ (b.acct iTarget).data.size)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hCleanTok : iTok.val ∉ dirty) (hCleanMint : iMint.val ∉ dirty)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 224 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {ownerKeyPtr : Ptr}
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 (b.slotPtr iTok.val) (b.slotPtr iAcc.val)
      (b.slotPtr iMint.val) ownerKeyPtr s = .ok () s') :
    arraySnapshot s' (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem =
      arraySnapshot s (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iAcc.val :: dirty)) := by
  have ⟨hDataU, _, hAll⟩ := b.tokenInitializeAccount3_bundle_preserves_struct hPol
    hNdTok hNdAcc hNdMint hNdTgt hNeTA hTokId hPre hCleanTok hCleanMint
    hHand hSpLo hSpHi hOwnLo hOwnNW hOk
  exact ⟨(b.arraySnapshot_of_unchanged hNdTgt hDataU hf hFit decodeElem hLocal).symm, hAll⟩

end VaultCreation

end TxSlotBundle

/-! ### 4. Generic External Callee Wrapper (`Op 23` Matcher CPI) -/

/-- Invoke an external callee program with `numAccs ∈ {1, 2, 3}` account infos, 0 signer seeds,
    and per-account writability flags `w0, w1, w2 : UInt8` (e.g. `[1, 0, 0]` for `[W, R, R]`). -/
@[noinline] def callExternalSigned (calleeProg : AccountView) (ixData : ByteSlice)
    (numAccs : UInt64)
    (a0 : AccountView) (w0 : UInt8)
    (a1 : AccountView := 0) (w1 : UInt8 := 0)
    (a2 : AccountView := 0) (w2 : UInt8 := 0) : SolanaM Unit :=
  -- 40B SolInstruction + 48B SolAccountMeta*3 + 168B SolAccountInfo*3 = 256 bytes
  SolanaM.require (numAccs == 1 || numAccs == 2 || numAccs == 3) Err.invalidInstructionData >>= fun _ =>
  stackAlloc 256 >>= fun buf =>
  let metas := buf + 40
  let infos := buf + 88
  CPI.writeMeta metas a0 w0 0 >>= fun _ =>
  CPI.writeAccountInfo infos a0 >>= fun _ =>
  (if numAccs == 2 || numAccs == 3 then
    CPI.writeMeta (metas + 16) a1 w1 0 >>= fun _ =>
    CPI.writeAccountInfo (infos + 56) a1
  else pure ()) >>= fun _ =>
  (if numAccs == 3 then
    CPI.writeMeta (metas + 32) a2 w2 0 >>= fun _ =>
    CPI.writeAccountInfo (infos + 112) a2
  else pure ()) >>= fun _ =>
  CPI.writeInstruction buf (AccountView.keyPtr calleeProg) metas numAccs ixData.ptr ixData.len >>= fun _ =>
  sysInvokeSignedC buf infos numAccs 0 0 >>= fun rc =>
  SolanaM.require (rc == 0) rc

@[inline] def callExternalSigned1 (calleeProg : AccountView) (ixData : ByteSlice)
    (a0 : AccountView) (w0 : UInt8) : SolanaM Unit :=
  callExternalSigned calleeProg ixData 1 a0 w0

@[inline] def callExternalSigned2 (calleeProg : AccountView) (ixData : ByteSlice)
    (a0 : AccountView) (w0 : UInt8) (a1 : AccountView) (w1 : UInt8) : SolanaM Unit :=
  callExternalSigned calleeProg ixData 2 a0 w0 a1 w1

@[inline] def callExternalSigned3 (calleeProg : AccountView) (ixData : ByteSlice)
    (a0 : AccountView) (w0 : UInt8) (a1 : AccountView) (w1 : UInt8)
    (a2 : AccountView) (w2 : UInt8) : SolanaM Unit :=
  callExternalSigned calleeProg ixData 3 a0 w0 a1 w1 a2 w2

private theorem decodeOneMeta_eq {sPrep sMeta : SvmState} {ptr : Ptr} {acc : AccountView} {w sg : UInt8}
    (hNW : ptr.toNat + 10 < 2 ^ 64) (hEq : ∀ x, inSpanNat ptr 10 x → sPrep.mem x = sMeta.mem x)
    (h0 : sMeta.readU64 ptr = AccountView.keyPtr acc)
    (h1 : sMeta.mem (ptr + 8) = w) (h2 : sMeta.mem (ptr + 9) = sg) :
    ({ pubkeyPtr := memReadU64 sPrep.mem ptr,
       isWritable := sPrep.mem (ptr + 8) != 0,
       isSigner := sPrep.mem (ptr + 9) != 0 } : CpiAccountMeta) =
    { pubkeyPtr := AccountView.keyPtr acc,
      isWritable := w != 0,
      isSigner := sg != 0 } := by
  have h8 : (ptr + 8).toNat = ptr.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have h9 : (ptr + 9).toNat = ptr.toNat + 9 := u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega)
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h9n : (9 : UInt64).toNat = 9 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hR64 : memReadU64 sPrep.mem ptr = sMeta.readU64 ptr := by
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hEq x ⟨hx.1, by have := hx.2; omega⟩
  rw [hR64, hEq _ ⟨by omega, by omega⟩, hEq _ ⟨by omega, by omega⟩, h0, h1, h2]

private theorem writeSlotCpi_ok {mp ip : Ptr} {a : AccountView} {w : UInt8}
    {s s' : SvmState}
    (hMNW : mp.toNat + 16 ≤ 2 ^ 64) (hINW : ip.toNat + 56 ≤ 2 ^ 64)
    (hDisj : mp.toNat + 10 ≤ ip.toNat ∨ ip.toNat + 51 ≤ mp.toNat)
    (hAccLo : ACC_MEM_LO.toNat ≤ a.toNat) (hAccNW : a.toNat + 88 < 2 ^ 64)
    (hStackHi : mp.toNat + 10 ≤ STACK_MEM_HI.toNat ∧ ip.toNat + 51 ≤ STACK_MEM_HI.toNat)
    (hOk : (do CPI.writeMeta mp a w 0; CPI.writeAccountInfo ip a) s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    s'.readU64 mp = AccountView.keyPtr a ∧ s'.mem (mp + 8) = w ∧ s'.mem (mp + 9) = 0 ∧
    s'.readU64 ip = AccountView.keyPtr a ∧ s'.readU64 (ip + 8) = a + ABI.accLamportsOffset ∧
    s'.readU64 (ip + 16) = s.readU64 (a + ABI.accDataLenOffset) ∧
    s'.readU64 (ip + 24) = AccountView.dataPtr a ∧ s'.readU64 (ip + 32) = AccountView.ownerPtr a ∧
    s'.mem (ip + 48) = s.mem (a + ABI.accIsSignerOffset) ∧
    s'.mem (ip + 49) = s.mem (a + ABI.accIsWritableOffset) ∧
    (∀ x, ¬ inSpanNat mp 10 x → ¬ inSpanNat ip 51 x → s'.mem x = s.mem x) := by
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM, hM, hI⟩
  have hS_M := writeMeta_ok_spec mp a w 0 s sM hMNW hM
  have hS_I := writeAccountInfo_ok_spec ip a sM s' hINW hI
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAbvM : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = s.mem x := fun x hx =>
    hS_M.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
  have hDL0 : sM.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := a) ABI.accDataLenOffset 80 rfl (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hAbvM x (by unfold inSpan at hx; omega))
  have hSig0 : sM.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) :=
    hAbvM _ (by rw [ptr_add (b := a) ABI.accIsSignerOffset 1 rfl (by omega)]; omega)
  have hWrt0 : sM.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) :=
    hAbvM _ (by rw [ptr_add (b := a) ABI.accIsWritableOffset 2 rfl (by omega)]; omega)
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h9n : (9 : UInt64).toNat = 9 := rfl
  have h8m : (mp + 8).toNat = mp.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have h9m : (mp + 9).toNat = mp.toNat + 9 := u64_add_toNat_noWrap (by omega)
  have hOutI : ∀ x, inSpanNat mp 10 x → s'.mem x = sM.mem x := fun x hx =>
    hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)
  refine ⟨hS_I.1.trans hS_M.1, (writeAccountInfo_slot hI).trans (writeMeta_slot hM),
    hS_I.2.1.trans hS_M.2.1, hS_I.2.2.1.trans hS_M.2.2.1, hS_I.2.2.2.1.trans hS_M.2.2.2.1,
    ?_, ?_, ?_, hS_I.2.2.2.2.1, hS_I.2.2.2.2.2.1, hS_I.2.2.2.2.2.2.1.trans hDL0,
    hS_I.2.2.2.2.2.2.2.1, hS_I.2.2.2.2.2.2.2.2.1,
    hS_I.2.2.2.2.2.2.2.2.2.1.trans hSig0, hS_I.2.2.2.2.2.2.2.2.2.2.1.trans hWrt0,
    fun x h1 h2 => (hS_I.2.2.2.2.2.2.2.2.2.2.2 x h2).trans (hS_M.2.2.2.2.2.2.2 x h1)⟩
  · rw [readU64_eq_of_memEqRange (by omega) (fun x hx => hOutI x ⟨hx.1, by have := hx.2; omega⟩)]; exact hS_M.2.2.2.2.1
  · rw [hOutI _ ⟨by omega, by omega⟩]; exact hS_M.2.2.2.2.2.1
  · rw [hOutI _ ⟨by omega, by omega⟩]; exact hS_M.2.2.2.2.2.2.1

private theorem cpiMetaAllowsWrite_ok_elim {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (h : cpiMetaAllowsWrite origMem inv info = true) :
    info.isWritable = true ∧
    (decodeCpiMetas origMem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isWritable && memEq32 origMem info.keyPtr m.pubkeyPtr) = true := by
  unfold cpiMetaAllowsWrite at h
  by_cases hc : (!info.isWritable || inv.metasLen == 0 || inv.metasPtr == 0) = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h
    have hcF : (!info.isWritable || inv.metasLen == 0 || inv.metasPtr == 0) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcF
    exact ⟨hcF.1.1, h⟩

namespace TxSlotBundle

section ExternalCpi

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

/-- Exact list of `TxSlotBundle` slot indices marked writable by `(numAccs, w0, w1, w2)`. -/
def extDirtySlots (_b : TxSlotBundle c metas signers ix progId k)
    (numAccs : UInt64) (i0 : Fin k) (w0 : UInt8)
    (i1 : Fin k) (w1 : UInt8) (i2 : Fin k) (w2 : UInt8) : List Nat :=
  (if w0 != 0 then [i0.val] else []) ++
  (if numAccs == 2 || numAccs == 3 then (if w1 != 0 then [i1.val] else []) else []) ++
  (if numAccs == 3 then (if w2 != 0 then [i2.val] else []) else [])

/-- **Generic External Callee Wrapper Bundle Isolation (`callExternalSigned_bundle_preserves_other_slots`)**:
    Automatically discharges `hWrtConfined` for `cpi_preserves_other_slots` (`TypedCpi.lean`) across
    arbitrary CPI handlers (`s.cpiHandler`, including `CpiPolicyAgave` and arbitrary untrusted callees).
    Any slot not passed OR passed read-only (`w_q = 0`) is preserved byte-for-byte in 1 line. -/
theorem callExternalSigned_bundle_preserves_other_slots
    (numAccs : UInt64) {calleeProg : AccountView} {ixData : ByteSlice}
    {i0 : Fin k} {w0 : UInt8}
    (i1 : Fin k) (w1 : UInt8) (a1 : AccountView)
    (i2 : Fin k) (w2 : UInt8) (a2 : AccountView)
    (hNd0 : b.nonDup i0 = true)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hHdr0 : AccMemUnchanged b.sPre s (b.slotPtr i0.val) 88)
    (hA1 : (numAccs == 2 || numAccs == 3) = true →
      b.nonDup i1 = true ∧ a1 = b.slotPtr i1.val ∧ AccMemUnchanged b.sPre s (b.slotPtr i1.val) 88)
    (hA2 : numAccs = 3 →
      b.nonDup i2 = true ∧ a2 = b.slotPtr i2.val ∧ AccMemUnchanged b.sPre s (b.slotPtr i2.val) 88)
    (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : callExternalSigned calleeProg ixData numAccs (b.slotPtr i0.val) w0 a1 w1 a2 w2 s = .ok () s') :
    let dirtyExt := b.extDirtySlots numAccs i0 w0 i1 w1 i2 w2
    s'.stackSp = s.stackSp - 256 ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    (numAccs = 1 ∨ numAccs = 2 ∨ numAccs = 3) ∧
    MemStackOr s s' (b.inDirtySlots dirtyExt) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (dirtyExt ++ dirty)) ∧
    (∀ i : Fin k, b.nonDup i = true → i.val ∉ dirtyExt →
      AccMemUnchanged s s' (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) ∧
      AccMemUnchanged s s' (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) := by
  unfold callExternalSigned at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sReq, hReq0, hOk1⟩
  rcases require_ok_elim hReq0 with ⟨hNumB, hEqReq⟩
  rw [hEqReq] at hOk1
  rcases (bind_ok_iff ..).mp hOk1 with ⟨buf, sA, hAlloc, hOk2⟩
  have h256 : (256 : UInt64).toNat = 256 := rfl
  have ⟨hBufEq, hBufHi, hsA⟩ := stackAlloc_ok' (n := 256) (by decide) (by omega) hAlloc
  rw [h256] at hBufHi
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBFit : buf.toNat + 256 ≤ STACK_MEM_HI.toNat := by omega
  have h40 := ptr_add (b := buf) 40 40 rfl (by omega)
  have h56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by
    rw [ptr_add (b := buf + 40) 16 16 rfl (by omega), h40]
  have h72 : (buf + 40 + 32).toNat = buf.toNat + 72 := by
    rw [ptr_add (b := buf + 40) 32 32 rfl (by omega), h40]
  have h88 := ptr_add (b := buf) 88 88 rfl (by omega)
  have h144 : (buf + 88 + 56).toNat = buf.toNat + 144 := by
    rw [ptr_add (b := buf + 88) 56 56 rfl (by omega), h88]
  have h200 : (buf + 88 + 112).toNat = buf.toNat + 200 := by
    rw [ptr_add (b := buf + 88) 112 112 rfl (by omega), h88]
  rcases (bind_ok_iff ..).mp hOk2 with ⟨_, s0m, hM0, hOk3⟩
  rcases (bind_ok_iff ..).mp hOk3 with ⟨_, s0, hI0, hOk4⟩
  have hSlot0 := writeSlotCpi_ok (mp := buf + 40) (ip := buf + 88) (a := b.slotPtr i0.val) (w := w0)
    (s := sA) (s' := s0) (by omega) (by omega) (by omega)
    (b.slot_info hNd0).1 (by have := (b.slot_info hNd0).2.1; omega) ⟨by omega, by omega⟩
    ((bind_ok_iff ..).mpr ⟨(), s0m, hM0, hI0⟩)
  rcases (bind_ok_iff ..).mp hOk4 with ⟨_, s1, hSlot1Act, hOk5⟩
  rcases (bind_ok_iff ..).mp hOk5 with ⟨_, s2, hSlot2Act, hOk6⟩
  rcases (bind_ok_iff ..).mp hOk6 with ⟨_, sPrep, hIx, hOk7⟩
  rcases (bind_ok_iff ..).mp hOk7 with ⟨rc, sPost, hSys, hReq1⟩
  rcases require_ok_elim hReq1 with ⟨_, hEqPost⟩; subst hEqPost
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hNumDisj : numAccs = 1 ∨ numAccs = 2 ∨ numAccs = 3 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hNumB
    rcases hNumB with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- Per-stage preservation & metadata extraction
  have hS1 : s1.stackSp = s0.stackSp ∧ s1.slot = s0.slot ∧ s1.cpiHandler = s0.cpiHandler ∧
      s1.callerProgramId = s0.callerProgramId ∧
      (∀ x, ¬ inSpanNat (buf + 40 + 16) 10 x → ¬ inSpanNat (buf + 88 + 56) 51 x → s1.mem x = s0.mem x) := by
    by_cases hc : (numAccs == 2 || numAccs == 3) = true
    · rw [ite_eq_left hc] at hSlot1Act
      obtain ⟨hNd1, ha1, _⟩ := hA1 hc
      have h1I := b.slot_info hNd1
      have hw1 := writeSlotCpi_ok (mp := buf + 40 + 16) (ip := buf + 88 + 56) (a := a1) (w := w1)
        (s := s0) (s' := s1) (by omega) (by omega) (by omega)
        (by rw [ha1]; exact h1I.1) (by rw [ha1]; have := h1I.2.1; omega) ⟨by omega, by omega⟩ hSlot1Act
      exact ⟨hw1.1, hw1.2.1, hw1.2.2.1, hw1.2.2.2.1, hw1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [ite_eq_right hc] at hSlot1Act; cases hSlot1Act
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have hS2 : s2.stackSp = s1.stackSp ∧ s2.slot = s1.slot ∧ s2.cpiHandler = s1.cpiHandler ∧
      s2.callerProgramId = s1.callerProgramId ∧
      (∀ x, ¬ inSpanNat (buf + 40 + 32) 10 x → ¬ inSpanNat (buf + 88 + 112) 51 x → s2.mem x = s1.mem x) := by
    by_cases hc : (numAccs == 3) = true
    · rw [ite_eq_left hc] at hSlot2Act
      obtain ⟨hNd2, ha2, _⟩ := hA2 (beq_iff_eq.mp hc)
      have h2I := b.slot_info hNd2
      have hw2 := writeSlotCpi_ok (mp := buf + 40 + 32) (ip := buf + 88 + 112) (a := a2) (w := w2)
        (s := s1) (s' := s2) (by omega) (by omega) (by omega)
        (by rw [ha2]; exact h2I.1) (by rw [ha2]; have := h2I.2.1; omega) ⟨by omega, by omega⟩ hSlot2Act
      exact ⟨hw2.1, hw2.2.1, hw2.2.2.1, hw2.2.2.2.1, hw2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [ite_eq_right hc] at hSlot2Act; cases hSlot2Act
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have hPreOut : ∀ x : UInt64, ¬ inSpanNat buf 256 x → sPrep.mem x = s.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩)
                     (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hS1.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩)
                     (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hSlot0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩)
                                               (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hsA]
  have hMemPre : MemStackOr s sPrep (fun _ => False) := stack_writes_eq_memStackOr (by omega) hPreOut
  have hAbvPre : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx =>
    hPreOut x (fun hin => by unfold inSpanNat at hin; omega)
  have hPrepSp : sPrep.stackSp = buf := by
    rw [hS_Ix.1, hS2.1, hS1.1, hSlot0.1, hsA]
  have hPrepSlot : sPrep.slot = s.slot := by
    rw [writeInstruction_slot hIx, hS2.2.1, hS1.2.1, hSlot0.2.1, hsA]
  have hPrepHand : sPrep.cpiHandler = s.cpiHandler := by
    rw [hS_Ix.2.1, hS2.2.2.1, hS1.2.2.1, hSlot0.2.2.1, hsA]
  have hPrepCaller : sPrep.callerProgramId = s.callerProgramId := by
    rw [hS_Ix.2.2.1, hS2.2.2.2.1, hS1.2.2.2.1, hSlot0.2.2.2.1, hsA]
  -- Slot-0 preservation from `s0` to `sPrep`
  have hM0_eq :
      CpiAccountMeta.mk (memReadU64 sPrep.mem (buf + 40))
        (sPrep.mem (buf + 40 + 8) != 0) (sPrep.mem (buf + 40 + 9) != 0) =
      CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i0.val)) (w0 != 0) false :=
    decodeOneMeta_eq (sPrep := sPrep) (sMeta := s0) (ptr := buf + 40) (acc := b.slotPtr i0.val)
      (w := w0) (sg := 0) (by omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
            hS2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega) (fun hin => by unfold inSpanNat at hx hin; omega),
            hS1.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega) (fun hin => by unfold inSpanNat at hx hin; omega)])
      hSlot0.2.2.2.2.2.1 hSlot0.2.2.2.2.2.2.1 hSlot0.2.2.2.2.2.2.2.1
  have hI0_eq :
      CpiAccountInfo.mk (buf + 88) (memReadU64 sPrep.mem (buf + 88))
        (memReadU64 sPrep.mem (buf + 88 + 8)) (memReadU64 sPrep.mem (buf + 88 + 16))
        (memReadU64 sPrep.mem (buf + 88 + 24)) (memReadU64 sPrep.mem (buf + 88 + 32))
        (sPrep.mem (buf + 88 + 48) != 0) (sPrep.mem (buf + 88 + 49) != 0) =
      CpiAccountInfo.mk (buf + 88) (AccountView.keyPtr (b.slotPtr i0.val))
        (b.slotPtr i0.val + ABI.accLamportsOffset)
        (s.readU64 (b.slotPtr i0.val + ABI.accDataLenOffset))
        (b.dataPtr i0.val) (AccountView.ownerPtr (b.slotPtr i0.val))
        (s.mem (b.slotPtr i0.val + ABI.accIsSignerOffset) != 0)
        (s.mem (b.slotPtr i0.val + ABI.accIsWritableOffset) != 0) :=
    decodeOneInfo_eq (sPrep := sPrep) (sInfo := s0) (s0 := s) (ptr := buf + 88) (acc := b.slotPtr i0.val) (by omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
            hS2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega) (fun hin => by unfold inSpanNat at hx hin; omega),
            hS1.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega) (fun hin => by unfold inSpanNat at hx hin; omega)])
      hSlot0.2.2.2.2.2.2.2.2.1 hSlot0.2.2.2.2.2.2.2.2.2.1
      (hSlot0.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hsA]; rfl))
      hSlot0.2.2.2.2.2.2.2.2.2.2.2.1 hSlot0.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hSlot0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hsA]))
      (hSlot0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hsA]))
  have hHdr0Info := b.slot_hdr_info_of_unchanged hNd0 hHdr0
  -- Invoke `cpi_preserves_other_slots` cleanly over `sPrep -> s'`
  let dirtyExt := b.extDirtySlots numAccs i0 w0 i1 w1 i2 w2
  have hCpi : s'.stackSp = sPrep.stackSp ∧ s'.slot = sPrep.slot ∧
      s'.cpiHandler = sPrep.cpiHandler ∧ s'.callerProgramId = sPrep.callerProgramId ∧
      MemStackOr sPrep s' (b.inDirtySlots dirtyExt) ∧
      (∀ i : Fin k, b.nonDup i = true → i.val ∉ dirtyExt →
        AccMemUnchanged sPrep s' (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) ∧
        AccMemUnchanged sPrep s' (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) :=
    cpi_preserves_other_slots b dirtyExt hSys ?_
  · rcases hCpi with ⟨hCpiSp, hCpiSl, hCpiH, hCpiC, hMemCpi, _⟩
    have hMemS : MemStackOr s s' (b.inDirtySlots dirtyExt) :=
      (hMemPre.weaken fun _ h => False.elim h).trans_same hMemCpi
    have hPreAll : MemStackOr b.sPre s (b.inDirtySlots (dirtyExt ++ dirty)) :=
      hPre.weaken fun _ ⟨j, hjM, hjNd, hjIn⟩ => ⟨j, List.mem_append.mpr (Or.inr hjM), hjNd, hjIn⟩
    have hMemSAll : MemStackOr s s' (b.inDirtySlots (dirtyExt ++ dirty)) :=
      hMemS.weaken fun _ ⟨j, hjM, hjNd, hjIn⟩ => ⟨j, List.mem_append.mpr (Or.inl hjM), hjNd, hjIn⟩
    exact ⟨hCpiSp.trans (hPrepSp.trans hBufEq), hCpiSl.trans hPrepSlot,
      hCpiH.trans hPrepHand, hCpiC.trans hPrepCaller, hNumDisj, hMemS,
      hPreAll.trans_same hMemSAll, fun i hnd hClean => b.slot_unchanged_of_memStackOr hMemS hnd hClean⟩
  · -- Discharge `hWrtConfined` uniformly for `numAccs ∈ {1, 2, 3}`
    dsimp only; intro info hInInv hWrt
    let inv := decodeCpiInvocation sPrep.mem buf (buf + 88) numAccs 0 0
      sPrep.callerProgramId sPrep.txDataAllocated
    have hInvMP : inv.metasPtr = buf + 40 := hS_Ix.2.2.2.2.2.1
    have hInvML : inv.metasLen = numAccs := hS_Ix.2.2.2.2.2.2.1
    have hAbv0 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = s.mem x := fun x hx => by
      rw [hSlot0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
            (fun hin => by unfold inSpanNat at hin; omega), hsA]
    have hAbv1 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx => by
      rw [hS1.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega) (fun hin => by unfold inSpanNat at hin; omega)]
      exact hAbv0 x hx
    have hKeyEq : ∀ {j : Fin k} (hjNd : b.nonDup j = true),
        AccMemUnchanged b.sPre s (b.slotPtr j.val) 88 →
        readPubkey sPrep (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := fun {j} hjNd hHdr => by
      have hInfo := b.slot_hdr_info_of_unchanged hjNd hHdr
      have hKP := keyPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s) (by omega) (fun x hx =>
        hAbvPre x (by unfold inSpan at hx; omega))]
      exact hInfo.1
    have hMatchKey : ∀ {r q : Fin k}, b.nonDup r = true → b.nonDup q = true →
        AccMemUnchanged b.sPre s (b.slotPtr r.val) 88 → AccMemUnchanged b.sPre s (b.slotPtr q.val) 88 →
        memEq32 sPrep.mem (AccountView.keyPtr (b.slotPtr r.val)) (AccountView.keyPtr (b.slotPtr q.val)) = true →
        r = q := fun {r} {q} hrNd hqNd hrHdr hqHdr hEq => by
      have hPk := (memEq32_iff_readPubkey sPrep _ _).mp hEq
      rw [hKeyEq hrNd hrHdr, hKeyEq hqNd hqHdr] at hPk
      exact Classical.byContradiction fun hne => b.key_ne hne hrNd hqNd hPk
    -- Handle `numAccs = 1`, `numAccs = 2`, `numAccs = 3`
    rcases hNumDisj with rfl | rfl | rfl
    · -- `numAccs = 1`
      have hInfos1 : inv.infos = [CpiAccountInfo.mk (buf + 88) (AccountView.keyPtr (b.slotPtr i0.val))
          (b.slotPtr i0.val + ABI.accLamportsOffset)
          (s.readU64 (b.slotPtr i0.val + ABI.accDataLenOffset))
          (b.dataPtr i0.val) (AccountView.ownerPtr (b.slotPtr i0.val))
          (s.mem (b.slotPtr i0.val + ABI.accIsSignerOffset) != 0)
          (s.mem (b.slotPtr i0.val + ABI.accIsWritableOffset) != 0)] := by
        show decodeCpiInfos sPrep.mem (buf + 88) 1 = _; unfold decodeCpiInfos; rw [hI0_eq]; rfl
      have hMetas1 : decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat =
          [CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i0.val)) (w0 != 0) false] := by
        rw [hInvMP, hInvML]; show decodeCpiMetas sPrep.mem (buf + 40) 1 = _
        unfold decodeCpiMetas; rw [hM0_eq]; rfl
      rw [hInfos1, List.mem_singleton] at hInInv; subst hInInv
      obtain ⟨_, hAny⟩ := cpiMetaAllowsWrite_ok_elim hWrt
      rw [hMetas1] at hAny
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at hAny
      have h88_16 : (buf + 88 + 16).toNat = buf.toNat + 104 := by rw [ptr_add (b := buf + 88) 16 16 rfl (by omega), h88]
      exact ⟨i0, by simp [dirtyExt, extDirtySlots, hAny.1], hNd0, by dsimp only; omega,
        rfl, rfl, rfl, hHdr0Info.2.2.1⟩
    · -- `numAccs = 2`
      obtain ⟨hNd1, ha1, hHdr1⟩ := hA1 (by decide)
      have h1I := b.slot_info hNd1
      have hHdr1Info := b.slot_hdr_info_of_unchanged hNd1 hHdr1
      rw [ite_eq_left (by decide)] at hSlot1Act
      have hw1 := writeSlotCpi_ok (mp := buf + 40 + 16) (ip := buf + 88 + 56) (a := a1) (w := w1)
        (s := s0) (s' := s1) (by omega) (by omega) (by omega)
        (by rw [ha1]; exact h1I.1) (by rw [ha1]; have := h1I.2.1; omega) ⟨by omega, by omega⟩ hSlot1Act
      subst ha1
      have hM1_eq :
          CpiAccountMeta.mk (memReadU64 sPrep.mem (buf + 40 + 16))
            (sPrep.mem (buf + 40 + 16 + 8) != 0) (sPrep.mem (buf + 40 + 16 + 9) != 0) =
          CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i1.val)) (w1 != 0) false :=
        decodeOneMeta_eq (sPrep := sPrep) (sMeta := s1) (ptr := buf + 40 + 16) (acc := b.slotPtr i1.val)
          (w := w1) (sg := 0) (by omega)
          (fun x hx => by
            rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
                hS2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega) (fun hin => by unfold inSpanNat at hx hin; omega)])
          hw1.2.2.2.2.2.1 hw1.2.2.2.2.2.2.1 hw1.2.2.2.2.2.2.2.1
      have hI1_eq :
          CpiAccountInfo.mk (buf + 88 + 56) (memReadU64 sPrep.mem (buf + 88 + 56))
            (memReadU64 sPrep.mem (buf + 88 + 56 + 8)) (memReadU64 sPrep.mem (buf + 88 + 56 + 16))
            (memReadU64 sPrep.mem (buf + 88 + 56 + 24)) (memReadU64 sPrep.mem (buf + 88 + 56 + 32))
            (sPrep.mem (buf + 88 + 56 + 48) != 0) (sPrep.mem (buf + 88 + 56 + 49) != 0) =
          CpiAccountInfo.mk (buf + 88 + 56) (AccountView.keyPtr (b.slotPtr i1.val))
            (b.slotPtr i1.val + ABI.accLamportsOffset)
            (s.readU64 (b.slotPtr i1.val + ABI.accDataLenOffset))
            (b.dataPtr i1.val) (AccountView.ownerPtr (b.slotPtr i1.val))
            (s.mem (b.slotPtr i1.val + ABI.accIsSignerOffset) != 0)
            (s.mem (b.slotPtr i1.val + ABI.accIsWritableOffset) != 0) :=
        decodeOneInfo_eq (sPrep := sPrep) (sInfo := s1) (s0 := s) (ptr := buf + 88 + 56) (acc := b.slotPtr i1.val) (by omega)
          (fun x hx => by
            rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
                hS2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega) (fun hin => by unfold inSpanNat at hx hin; omega)])
          hw1.2.2.2.2.2.2.2.2.1 hw1.2.2.2.2.2.2.2.2.2.1
          (hw1.2.2.2.2.2.2.2.2.2.2.1.trans (readU64_eq_of_memEqRange (by have := (ptr_add (b := b.slotPtr i1.val) ABI.accDataLenOffset 80 rfl (by have := h1I.2.1; omega)); have : (8 : UInt64).toNat = 8 := rfl; omega) (fun x hx => hAbv0 x (by have := ptr_add (b := b.slotPtr i1.val) ABI.accDataLenOffset 80 rfl (by have := h1I.2.1; omega); unfold inSpan at hx; omega))))
          hw1.2.2.2.2.2.2.2.2.2.2.2.1 hw1.2.2.2.2.2.2.2.2.2.2.2.2.1
          (hw1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hAbv0 _ (by rw [ptr_add (b := b.slotPtr i1.val) ABI.accIsSignerOffset 1 rfl (by have := h1I.2.1; omega)]; have := h1I.1; omega)))
          (hw1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hAbv0 _ (by rw [ptr_add (b := b.slotPtr i1.val) ABI.accIsWritableOffset 2 rfl (by have := h1I.2.1; omega)]; have := h1I.1; omega)))
      have hInfos2 : inv.infos = [
          CpiAccountInfo.mk (buf + 88) (AccountView.keyPtr (b.slotPtr i0.val))
            (b.slotPtr i0.val + ABI.accLamportsOffset) (s.readU64 (b.slotPtr i0.val + ABI.accDataLenOffset))
            (b.dataPtr i0.val) (AccountView.ownerPtr (b.slotPtr i0.val))
            (s.mem (b.slotPtr i0.val + ABI.accIsSignerOffset) != 0) (s.mem (b.slotPtr i0.val + ABI.accIsWritableOffset) != 0),
          CpiAccountInfo.mk (buf + 88 + 56) (AccountView.keyPtr (b.slotPtr i1.val))
            (b.slotPtr i1.val + ABI.accLamportsOffset) (s.readU64 (b.slotPtr i1.val + ABI.accDataLenOffset))
            (b.dataPtr i1.val) (AccountView.ownerPtr (b.slotPtr i1.val))
            (s.mem (b.slotPtr i1.val + ABI.accIsSignerOffset) != 0) (s.mem (b.slotPtr i1.val + ABI.accIsWritableOffset) != 0)] := by
        show decodeCpiInfos sPrep.mem (buf + 88) 2 = _
        unfold decodeCpiInfos; rw [hI0_eq]; unfold decodeCpiInfos; rw [hI1_eq]; rfl
      have hMetas2 : decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat = [
          CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i0.val)) (w0 != 0) false,
          CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i1.val)) (w1 != 0) false] := by
        rw [hInvMP, hInvML]; show decodeCpiMetas sPrep.mem (buf + 40) 2 = _
        unfold decodeCpiMetas; rw [hM0_eq]; unfold decodeCpiMetas; rw [hM1_eq]; rfl
      have h88_16 : (buf + 88 + 16).toNat = buf.toNat + 104 := by rw [ptr_add (b := buf + 88) 16 16 rfl (by omega), h88]
      have h144_16 : (buf + 88 + 56 + 16).toNat = buf.toNat + 160 := by rw [ptr_add (b := buf + 88 + 56) 16 16 rfl (by omega), h144]
      obtain ⟨_, hAny⟩ := cpiMetaAllowsWrite_ok_elim hWrt
      rw [hMetas2] at hAny
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at hAny
      rw [hInfos2] at hInInv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hInInv
      rcases hInInv with rfl | rfl
      · rcases hAny with ⟨hw0, _⟩ | ⟨hw1, hk⟩
        · exact ⟨i0, by simp [dirtyExt, extDirtySlots, hw0], hNd0, by dsimp only; omega, rfl, rfl, rfl, hHdr0Info.2.2.1⟩
        · have heq := hMatchKey hNd0 hNd1 hHdr0 hHdr1 hk
          exact ⟨i1, by simp [dirtyExt, extDirtySlots, hw1], hNd1, by dsimp only; omega,
            by rw [heq], by rw [heq], by rw [heq], by rw [heq]; exact hHdr1Info.2.2.1⟩
      · rcases hAny with ⟨hw0, hk⟩ | ⟨hw1, _⟩
        · have heq := hMatchKey hNd1 hNd0 hHdr1 hHdr0 hk
          exact ⟨i0, by simp [dirtyExt, extDirtySlots, hw0], hNd0, by dsimp only; omega,
            by rw [heq], by rw [heq], by rw [heq], by rw [heq]; exact hHdr0Info.2.2.1⟩
        · exact ⟨i1, by simp [dirtyExt, extDirtySlots, hw1], hNd1, by dsimp only; omega, rfl, rfl, rfl, hHdr1Info.2.2.1⟩
    · -- `numAccs = 3`
      obtain ⟨hNd1, ha1, hHdr1⟩ := hA1 (by decide)
      obtain ⟨hNd2, ha2, hHdr2⟩ := hA2 rfl
      have h1I := b.slot_info hNd1; have h2I := b.slot_info hNd2
      have hHdr1Info := b.slot_hdr_info_of_unchanged hNd1 hHdr1
      have hHdr2Info := b.slot_hdr_info_of_unchanged hNd2 hHdr2
      rw [ite_eq_left (by decide)] at hSlot1Act
      rw [ite_eq_left (by decide)] at hSlot2Act
      have hw1 := writeSlotCpi_ok (mp := buf + 40 + 16) (ip := buf + 88 + 56) (a := a1) (w := w1)
        (s := s0) (s' := s1) (by omega) (by omega) (by omega)
        (by rw [ha1]; exact h1I.1) (by rw [ha1]; have := h1I.2.1; omega) ⟨by omega, by omega⟩ hSlot1Act
      have hw2 := writeSlotCpi_ok (mp := buf + 40 + 32) (ip := buf + 88 + 112) (a := a2) (w := w2)
        (s := s1) (s' := s2) (by omega) (by omega) (by omega)
        (by rw [ha2]; exact h2I.1) (by rw [ha2]; have := h2I.2.1; omega) ⟨by omega, by omega⟩ hSlot2Act
      subst ha1 ha2
      have hM1_eq :
          CpiAccountMeta.mk (memReadU64 sPrep.mem (buf + 40 + 16))
            (sPrep.mem (buf + 40 + 16 + 8) != 0) (sPrep.mem (buf + 40 + 16 + 9) != 0) =
          CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i1.val)) (w1 != 0) false :=
        decodeOneMeta_eq (sPrep := sPrep) (sMeta := s1) (ptr := buf + 40 + 16) (acc := b.slotPtr i1.val)
          (w := w1) (sg := 0) (by omega)
          (fun x hx => by
            rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
                hS2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega) (fun hin => by unfold inSpanNat at hx hin; omega)])
          hw1.2.2.2.2.2.1 hw1.2.2.2.2.2.2.1 hw1.2.2.2.2.2.2.2.1
      have hM2_eq :
          CpiAccountMeta.mk (memReadU64 sPrep.mem (buf + 40 + 32))
            (sPrep.mem (buf + 40 + 32 + 8) != 0) (sPrep.mem (buf + 40 + 32 + 9) != 0) =
          CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i2.val)) (w2 != 0) false :=
        decodeOneMeta_eq (sPrep := sPrep) (sMeta := s2) (ptr := buf + 40 + 32) (acc := b.slotPtr i2.val)
          (w := w2) (sg := 0) (by omega)
          (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega))
          hw2.2.2.2.2.2.1 hw2.2.2.2.2.2.2.1 hw2.2.2.2.2.2.2.2.1
      have hI1_eq :
          CpiAccountInfo.mk (buf + 88 + 56) (memReadU64 sPrep.mem (buf + 88 + 56))
            (memReadU64 sPrep.mem (buf + 88 + 56 + 8)) (memReadU64 sPrep.mem (buf + 88 + 56 + 16))
            (memReadU64 sPrep.mem (buf + 88 + 56 + 24)) (memReadU64 sPrep.mem (buf + 88 + 56 + 32))
            (sPrep.mem (buf + 88 + 56 + 48) != 0) (sPrep.mem (buf + 88 + 56 + 49) != 0) =
          CpiAccountInfo.mk (buf + 88 + 56) (AccountView.keyPtr (b.slotPtr i1.val))
            (b.slotPtr i1.val + ABI.accLamportsOffset)
            (s.readU64 (b.slotPtr i1.val + ABI.accDataLenOffset))
            (b.dataPtr i1.val) (AccountView.ownerPtr (b.slotPtr i1.val))
            (s.mem (b.slotPtr i1.val + ABI.accIsSignerOffset) != 0)
            (s.mem (b.slotPtr i1.val + ABI.accIsWritableOffset) != 0) :=
        decodeOneInfo_eq (sPrep := sPrep) (sInfo := s1) (s0 := s) (ptr := buf + 88 + 56) (acc := b.slotPtr i1.val) (by omega)
          (fun x hx => by
            rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
                hS2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega) (fun hin => by unfold inSpanNat at hx hin; omega)])
          hw1.2.2.2.2.2.2.2.2.1 hw1.2.2.2.2.2.2.2.2.2.1
          (hw1.2.2.2.2.2.2.2.2.2.2.1.trans (readU64_eq_of_memEqRange (by have := (ptr_add (b := b.slotPtr i1.val) ABI.accDataLenOffset 80 rfl (by have := h1I.2.1; omega)); have : (8 : UInt64).toNat = 8 := rfl; omega) (fun x hx => hAbv0 x (by have := ptr_add (b := b.slotPtr i1.val) ABI.accDataLenOffset 80 rfl (by have := h1I.2.1; omega); unfold inSpan at hx; omega))))
          hw1.2.2.2.2.2.2.2.2.2.2.2.1 hw1.2.2.2.2.2.2.2.2.2.2.2.2.1
          (hw1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hAbv0 _ (by rw [ptr_add (b := b.slotPtr i1.val) ABI.accIsSignerOffset 1 rfl (by have := h1I.2.1; omega)]; have := h1I.1; omega)))
          (hw1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hAbv0 _ (by rw [ptr_add (b := b.slotPtr i1.val) ABI.accIsWritableOffset 2 rfl (by have := h1I.2.1; omega)]; have := h1I.1; omega)))
      have hI2_eq :
          CpiAccountInfo.mk (buf + 88 + 112) (memReadU64 sPrep.mem (buf + 88 + 112))
            (memReadU64 sPrep.mem (buf + 88 + 112 + 8)) (memReadU64 sPrep.mem (buf + 88 + 112 + 16))
            (memReadU64 sPrep.mem (buf + 88 + 112 + 24)) (memReadU64 sPrep.mem (buf + 88 + 112 + 32))
            (sPrep.mem (buf + 88 + 112 + 48) != 0) (sPrep.mem (buf + 88 + 112 + 49) != 0) =
          CpiAccountInfo.mk (buf + 88 + 112) (AccountView.keyPtr (b.slotPtr i2.val))
            (b.slotPtr i2.val + ABI.accLamportsOffset)
            (s.readU64 (b.slotPtr i2.val + ABI.accDataLenOffset))
            (b.dataPtr i2.val) (AccountView.ownerPtr (b.slotPtr i2.val))
            (s.mem (b.slotPtr i2.val + ABI.accIsSignerOffset) != 0)
            (s.mem (b.slotPtr i2.val + ABI.accIsWritableOffset) != 0) :=
        decodeOneInfo_eq (sPrep := sPrep) (sInfo := s2) (s0 := s) (ptr := buf + 88 + 112) (acc := b.slotPtr i2.val) (by omega)
          (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega))
          hw2.2.2.2.2.2.2.2.2.1 hw2.2.2.2.2.2.2.2.2.2.1
          (hw2.2.2.2.2.2.2.2.2.2.2.1.trans (readU64_eq_of_memEqRange (by have := (ptr_add (b := b.slotPtr i2.val) ABI.accDataLenOffset 80 rfl (by have := h2I.2.1; omega)); have : (8 : UInt64).toNat = 8 := rfl; omega) (fun x hx => hAbv1 x (by have := ptr_add (b := b.slotPtr i2.val) ABI.accDataLenOffset 80 rfl (by have := h2I.2.1; omega); unfold inSpan at hx; omega))))
          hw2.2.2.2.2.2.2.2.2.2.2.2.1 hw2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (hw2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hAbv1 _ (by rw [ptr_add (b := b.slotPtr i2.val) ABI.accIsSignerOffset 1 rfl (by have := h2I.2.1; omega)]; have := h2I.1; omega)))
          (hw2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hAbv1 _ (by rw [ptr_add (b := b.slotPtr i2.val) ABI.accIsWritableOffset 2 rfl (by have := h2I.2.1; omega)]; have := h2I.1; omega)))
      have hInfos3 : inv.infos = [
          CpiAccountInfo.mk (buf + 88) (AccountView.keyPtr (b.slotPtr i0.val))
            (b.slotPtr i0.val + ABI.accLamportsOffset) (s.readU64 (b.slotPtr i0.val + ABI.accDataLenOffset))
            (b.dataPtr i0.val) (AccountView.ownerPtr (b.slotPtr i0.val))
            (s.mem (b.slotPtr i0.val + ABI.accIsSignerOffset) != 0) (s.mem (b.slotPtr i0.val + ABI.accIsWritableOffset) != 0),
          CpiAccountInfo.mk (buf + 88 + 56) (AccountView.keyPtr (b.slotPtr i1.val))
            (b.slotPtr i1.val + ABI.accLamportsOffset) (s.readU64 (b.slotPtr i1.val + ABI.accDataLenOffset))
            (b.dataPtr i1.val) (AccountView.ownerPtr (b.slotPtr i1.val))
            (s.mem (b.slotPtr i1.val + ABI.accIsSignerOffset) != 0) (s.mem (b.slotPtr i1.val + ABI.accIsWritableOffset) != 0),
          CpiAccountInfo.mk (buf + 88 + 112) (AccountView.keyPtr (b.slotPtr i2.val))
            (b.slotPtr i2.val + ABI.accLamportsOffset) (s.readU64 (b.slotPtr i2.val + ABI.accDataLenOffset))
            (b.dataPtr i2.val) (AccountView.ownerPtr (b.slotPtr i2.val))
            (s.mem (b.slotPtr i2.val + ABI.accIsSignerOffset) != 0) (s.mem (b.slotPtr i2.val + ABI.accIsWritableOffset) != 0)] := by
        show decodeCpiInfos sPrep.mem (buf + 88) 3 = _
        have hIAdd : buf + 88 + 56 + 56 = buf + 88 + 112 := by rw [UInt64.add_assoc]; rfl
        unfold decodeCpiInfos; rw [hI0_eq]; unfold decodeCpiInfos; rw [hI1_eq]; unfold decodeCpiInfos; rw [hIAdd, hI2_eq]; rfl
      have hMetas3 : decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat = [
          CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i0.val)) (w0 != 0) false,
          CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i1.val)) (w1 != 0) false,
          CpiAccountMeta.mk (AccountView.keyPtr (b.slotPtr i2.val)) (w2 != 0) false] := by
        rw [hInvMP, hInvML]; show decodeCpiMetas sPrep.mem (buf + 40) 3 = _
        have hMAdd : buf + 40 + 16 + 16 = buf + 40 + 32 := by rw [UInt64.add_assoc]; rfl
        unfold decodeCpiMetas; rw [hM0_eq]; unfold decodeCpiMetas; rw [hM1_eq]; unfold decodeCpiMetas; rw [hMAdd, hM2_eq]; rfl
      have h88_16 : (buf + 88 + 16).toNat = buf.toNat + 104 := by rw [ptr_add (b := buf + 88) 16 16 rfl (by omega), h88]
      have h144_16 : (buf + 88 + 56 + 16).toNat = buf.toNat + 160 := by rw [ptr_add (b := buf + 88 + 56) 16 16 rfl (by omega), h144]
      have h200_16 : (buf + 88 + 112 + 16).toNat = buf.toNat + 216 := by rw [ptr_add (b := buf + 88 + 112) 16 16 rfl (by omega), h200]
      obtain ⟨_, hAny⟩ := cpiMetaAllowsWrite_ok_elim hWrt
      rw [hMetas3] at hAny
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at hAny
      rw [hInfos3] at hInInv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hInInv
      rcases hInInv with rfl | rfl | rfl
      · rcases hAny with ⟨hw0, _⟩ | ⟨hw1, hk⟩ | ⟨hw2, hk⟩
        · exact ⟨i0, by simp [dirtyExt, extDirtySlots, hw0], hNd0, by dsimp only; omega, rfl, rfl, rfl, hHdr0Info.2.2.1⟩
        · have heq := hMatchKey hNd0 hNd1 hHdr0 hHdr1 hk
          exact ⟨i1, by simp [dirtyExt, extDirtySlots, hw1], hNd1, by dsimp only; omega,
            by rw [heq], by rw [heq], by rw [heq], by rw [heq]; exact hHdr1Info.2.2.1⟩
        · have heq := hMatchKey hNd0 hNd2 hHdr0 hHdr2 hk
          exact ⟨i2, by simp [dirtyExt, extDirtySlots, hw2], hNd2, by dsimp only; omega,
            by rw [heq], by rw [heq], by rw [heq], by rw [heq]; exact hHdr2Info.2.2.1⟩
      · rcases hAny with ⟨hw0, hk⟩ | ⟨hw1, _⟩ | ⟨hw2, hk⟩
        · have heq := hMatchKey hNd1 hNd0 hHdr1 hHdr0 hk
          exact ⟨i0, by simp [dirtyExt, extDirtySlots, hw0], hNd0, by dsimp only; omega,
            by rw [heq], by rw [heq], by rw [heq], by rw [heq]; exact hHdr0Info.2.2.1⟩
        · exact ⟨i1, by simp [dirtyExt, extDirtySlots, hw1], hNd1, by dsimp only; omega, rfl, rfl, rfl, hHdr1Info.2.2.1⟩
        · have heq := hMatchKey hNd1 hNd2 hHdr1 hHdr2 hk
          exact ⟨i2, by simp [dirtyExt, extDirtySlots, hw2], hNd2, by dsimp only; omega,
            by rw [heq], by rw [heq], by rw [heq], by rw [heq]; exact hHdr2Info.2.2.1⟩
      · rcases hAny with ⟨hw0, hk⟩ | ⟨hw1, hk⟩ | ⟨hw2, _⟩
        · have heq := hMatchKey hNd2 hNd0 hHdr2 hHdr0 hk
          exact ⟨i0, by simp [dirtyExt, extDirtySlots, hw0], hNd0, by dsimp only; omega,
            by rw [heq], by rw [heq], by rw [heq], by rw [heq]; exact hHdr0Info.2.2.1⟩
        · have heq := hMatchKey hNd2 hNd1 hHdr2 hHdr1 hk
          exact ⟨i1, by simp [dirtyExt, extDirtySlots, hw1], hNd1, by dsimp only; omega,
            by rw [heq], by rw [heq], by rw [heq], by rw [heq]; exact hHdr1Info.2.2.1⟩
        · exact ⟨i2, by simp [dirtyExt, extDirtySlots, hw2], hNd2, by dsimp only; omega, rfl, rfl, rfl, hHdr2Info.2.2.1⟩

theorem callExternalSigned1_bundle_preserves_other_slots
    {calleeProg : AccountView} {ixData : ByteSlice} {i0 : Fin k} {w0 : UInt8}
    (hNd0 : b.nonDup i0 = true)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hHdr0 : AccMemUnchanged b.sPre s (b.slotPtr i0.val) 88)
    (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : callExternalSigned1 calleeProg ixData (b.slotPtr i0.val) w0 s = .ok () s') :
    let dirtyExt := if w0 != 0 then [i0.val] else []
    s'.stackSp = s.stackSp - 256 ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    MemStackOr s s' (b.inDirtySlots dirtyExt) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (dirtyExt ++ dirty)) ∧
    (∀ i : Fin k, b.nonDup i = true → i.val ∉ dirtyExt →
      AccMemUnchanged s s' (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) ∧
      AccMemUnchanged s s' (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) := by
  have h := b.callExternalSigned_bundle_preserves_other_slots 1 i0 0 0 i0 0 0 hNd0
    hPre hHdr0 (fun hc => by contradiction) (fun hc => by contradiction) hSpLo hSpHi hOk
  have hExtDef : b.extDirtySlots 1 i0 w0 i0 0 i0 0 = (if w0 != 0 then [i0.val] else []) := by
    unfold extDirtySlots
    rw [show ((1 : UInt64) == 2 || (1 : UInt64) == 3) = false by decide,
        show ((1 : UInt64) == 3) = false by decide]
    simp
  rw [hExtDef] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem callExternalSigned2_bundle_preserves_other_slots
    {calleeProg : AccountView} {ixData : ByteSlice}
    {i0 i1 : Fin k} {w0 w1 : UInt8}
    (hNd0 : b.nonDup i0 = true) (hNd1 : b.nonDup i1 = true)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hHdr0 : AccMemUnchanged b.sPre s (b.slotPtr i0.val) 88)
    (hHdr1 : AccMemUnchanged b.sPre s (b.slotPtr i1.val) 88)
    (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : callExternalSigned2 calleeProg ixData (b.slotPtr i0.val) w0 (b.slotPtr i1.val) w1 s = .ok () s') :
    let dirtyExt := (if w0 != 0 then [i0.val] else []) ++ (if w1 != 0 then [i1.val] else [])
    s'.stackSp = s.stackSp - 256 ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    MemStackOr s s' (b.inDirtySlots dirtyExt) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (dirtyExt ++ dirty)) ∧
    (∀ i : Fin k, b.nonDup i = true → i.val ∉ dirtyExt →
      AccMemUnchanged s s' (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) ∧
      AccMemUnchanged s s' (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) := by
  have h := b.callExternalSigned_bundle_preserves_other_slots 2 i1 w1 (b.slotPtr i1.val) i0 0 0 hNd0
    hPre hHdr0 (fun _ => ⟨hNd1, rfl, hHdr1⟩) (fun hc => by contradiction) hSpLo hSpHi hOk
  have hExtDef : b.extDirtySlots 2 i0 w0 i1 w1 i0 0 =
      (if w0 != 0 then [i0.val] else []) ++ (if w1 != 0 then [i1.val] else []) := by
    unfold extDirtySlots
    rw [show ((2 : UInt64) == 2 || (2 : UInt64) == 3) = true by decide,
        show ((2 : UInt64) == 3) = false by decide]
    simp
  rw [hExtDef] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem callExternalSigned3_bundle_preserves_other_slots
    {calleeProg : AccountView} {ixData : ByteSlice}
    {i0 i1 i2 : Fin k} {w0 w1 w2 : UInt8}
    (hNd0 : b.nonDup i0 = true) (hNd1 : b.nonDup i1 = true) (hNd2 : b.nonDup i2 = true)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hHdr0 : AccMemUnchanged b.sPre s (b.slotPtr i0.val) 88)
    (hHdr1 : AccMemUnchanged b.sPre s (b.slotPtr i1.val) 88)
    (hHdr2 : AccMemUnchanged b.sPre s (b.slotPtr i2.val) 88)
    (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : callExternalSigned3 calleeProg ixData
      (b.slotPtr i0.val) w0 (b.slotPtr i1.val) w1 (b.slotPtr i2.val) w2 s = .ok () s') :
    let dirtyExt := (if w0 != 0 then [i0.val] else []) ++
      (if w1 != 0 then [i1.val] else []) ++ (if w2 != 0 then [i2.val] else [])
    s'.stackSp = s.stackSp - 256 ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    MemStackOr s s' (b.inDirtySlots dirtyExt) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (dirtyExt ++ dirty)) ∧
    (∀ i : Fin k, b.nonDup i = true → i.val ∉ dirtyExt →
      AccMemUnchanged s s' (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) ∧
      AccMemUnchanged s s' (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) := by
  have h := b.callExternalSigned_bundle_preserves_other_slots 3 i1 w1 (b.slotPtr i1.val) i2 w2 (b.slotPtr i2.val)
    hNd0 hPre hHdr0 (fun _ => ⟨hNd1, rfl, hHdr1⟩) (fun _ => ⟨hNd2, rfl, hHdr2⟩) hSpLo hSpHi hOk
  have hExtDef : b.extDirtySlots 3 i0 w0 i1 w1 i2 w2 =
      (if w0 != 0 then [i0.val] else []) ++
      (if w1 != 0 then [i1.val] else []) ++ (if w2 != 0 then [i2.val] else []) := by
    unfold extDirtySlots
    rw [show ((3 : UInt64) == 2 || (3 : UInt64) == 3) = true by decide,
        show ((3 : UInt64) == 3) = true by decide]
    simp
  rw [hExtDef] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem callExternalSigned_bundle_preserves_array
    {α : Type} (numAccs : UInt64) {calleeProg : AccountView} {ixData : ByteSlice}
    {i0 : Fin k} {w0 : UInt8}
    (i1 : Fin k) (w1 : UInt8) (a1 : AccountView)
    (i2 : Fin k) (w2 : UInt8) (a2 : AccountView)
    {iTarget : Fin k} (hNd0 : b.nonDup i0 = true) (hNdTgt : b.nonDup iTarget = true)
    (hCleanTgt : iTarget.val ∉ b.extDirtySlots numAccs i0 w0 i1 w1 i2 w2)
    {hdrSz stride count : UInt64} (hf : ArraySlotFrame (b.dataPtr iTarget.val) hdrSz stride count)
    (hFit : hdrSz.toNat + count.toNat * stride.toNat ≤ (b.acct iTarget).data.size)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtySlots dirty))
    (hHdr0 : AccMemUnchanged b.sPre s (b.slotPtr i0.val) 88)
    (hA1 : (numAccs == 2 || numAccs == 3) = true →
      b.nonDup i1 = true ∧ a1 = b.slotPtr i1.val ∧ AccMemUnchanged b.sPre s (b.slotPtr i1.val) 88)
    (hA2 : numAccs = 3 →
      b.nonDup i2 = true ∧ a2 = b.slotPtr i2.val ∧ AccMemUnchanged b.sPre s (b.slotPtr i2.val) 88)
    (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : callExternalSigned calleeProg ixData numAccs (b.slotPtr i0.val) w0 a1 w1 a2 w2 s = .ok () s') :
    arraySnapshot s' (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem =
      arraySnapshot s (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem ∧
    MemStackOr b.sPre s' (b.inDirtySlots (b.extDirtySlots numAccs i0 w0 i1 w1 i2 w2 ++ dirty)) := by
  have hF := b.callExternalSigned_bundle_preserves_other_slots numAccs i1 w1 a1 i2 w2 a2
    hNd0 hPre hHdr0 hA1 hA2 hSpLo hSpHi hOk
  have hUnch := (hF.2.2.2.2.2.2.2 iTarget hNdTgt hCleanTgt).2
  exact ⟨(b.arraySnapshot_of_unchanged hNdTgt hUnch hf hFit decodeElem hLocal).symm, hF.2.2.2.2.2.2.1⟩

end ExternalCpi

end TxSlotBundle

/-! ### 5. Self-Contained Pure-Kernel Smoke Test -/

theorem smoke_typed_cpi_ext
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iSys iTok iVault iMint iExtProg iSlab : Fin k}
    (hNdSys : b.nonDup iSys = true) (hNdTok : b.nonDup iTok = true)
    (hNdVault : b.nonDup iVault = true) (hNdMint : b.nonDup iMint = true)
    (hNdSlab : b.nonDup iSlab = true)
    (hDistinct : iSlab ≠ iVault ∧ iSys ≠ iVault ∧ iTok ≠ iVault ∧ iMint ≠ iVault ∧ iSlab ≠ iMint)
    (hSpLo : 1024 ≤ b.sPre.stackSp.toNat) (hSpHi : b.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpAlign : b.sPre.stackSp.toNat % 8 = 0)
    (hHand : b.sPre.cpiHandler = hCpi)
    {tagU32 : UInt32} {keySeedPtr ownerKeyPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    {ixExt : ByteSlice}
    {s1 s2 s3 s4 s5 s6 s7 : SvmState} {clkSlot : UInt64}
    (hChkSys : checkSystemProgWithErr (b.slotPtr iSys.val) Err.incorrectProgramId b.sPre = .ok () s1)
    (hChkTok : checkTokenProgWithErr (b.slotPtr iTok.val) Err.incorrectProgramId s1 = .ok () s2)
    (hClk : getClockSlotWithErr Err.invalidAccountData s2 = .ok clkSlot s3)
    (hAlloc : CPI.systemAllocateSigned (b.slotPtr iSys.val) (b.slotPtr iVault.val) 165 tagU32 keySeedPtr bump s3 = .ok () s4)
    (hAssign : CPI.systemAssignSigned (b.slotPtr iSys.val) (b.slotPtr iVault.val)
      (AccountView.keyPtr (b.slotPtr iTok.val)) tagU32 keySeedPtr bump s4 = .ok () s5)
    (hInit3 : CPI.tokenInitializeAccount3 (b.slotPtr iTok.val) (b.slotPtr iVault.val)
      (b.slotPtr iMint.val) ownerKeyPtr s5 = .ok () s6)
    (hExt : callExternalSigned2 (b.slotPtr iExtProg.val) ixExt
      (b.slotPtr iMint.val) 1 (b.slotPtr iSlab.val) 0 s6 = .ok () s7) :
    b.key iSys = Pubkey.zero ∧ b.key iTok = splTokenProgId ∧
    clkSlot = b.sPre.slot ∧ s7.slot = b.sPre.slot ∧
    splMint s6 (b.slotPtr iVault.val) = b.key iMint ∧
    splState s6 (b.slotPtr iVault.val) = 1 ∧
    AccMemUnchanged b.sPre s7 (b.dataPtr iSlab.val) (UInt64.ofNat (b.acct iSlab).data.size) := by
  have hPre0 : MemStackOr b.sPre b.sPre (b.inDirtySlots []) := MemStackOr.refl b.sPre _
  rcases b.lift_checkSystemProgWithErr hNdSys hChkSys with ⟨hSysKey, rfl, _⟩
  rcases b.lift_checkTokenProgWithErr hNdTok hChkTok with ⟨hTokKey, rfl, _⟩
  rcases getClockSlotWithErr_preserves_bundle b hPre0 (by omega) hSpHi hSpAlign hClk with
    ⟨rfl, hSl3, hSp3, hH3, _, _, hPre3⟩
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have hSp3N : s3.stackSp.toNat = b.sPre.stackSp.toNat - 40 := by rw [hSp3, u64_sub_toNat_noWrap (by omega), h40]
  rcases b.systemAllocateSigned_bundle_frame hPol hNdSys hNdVault hSysKey hPre3 (by simp) (by simp)
      (hH3.trans hHand) (by omega) (by omega) hSeedLo hSeedNW hAlloc with
    ⟨hSp4, hSl4, hH4, _, _, _, _, _, _, _, _, _, hPre4⟩
  have hTokI := b.slot_info hNdTok
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hTokKP := keyPtr_toNat_of_lt (a := b.slotPtr iTok.val) (by omega)
  have hSp4N : s4.stackSp.toNat = s3.stackSp.toNat - 200 := by rw [hSp4, u64_sub_toNat_noWrap (by omega), h200]
  rcases b.systemAssignSigned_bundle_frame hPol hNdSys hNdVault hSysKey hPre4 (by simp; exact fun h => hDistinct.2.1 (Fin.ext h))
      (hH4.trans (hH3.trans hHand)) (by omega) (by omega)
      (by have := hTokI.1; omega) (by have := hTokI.2.1; omega)
      hSeedLo hSeedNW hAssign with
    ⟨hSp5, hSl5, hH5, _, _, _, _, hPre5⟩
  have hSp5N : s5.stackSp.toNat = s4.stackSp.toNat - 224 := by rw [hSp5, u64_sub_toNat_noWrap (by omega), h224]
  rcases b.tokenInitializeAccount3_bundle_frame hPol hNdTok hNdVault hNdMint hTokKey hPre5
      (by simp; exact fun h => hDistinct.2.2.1 (Fin.ext h))
      (by simp; exact fun h => hDistinct.2.2.2.1 (Fin.ext h))
      (hH5.trans (hH4.trans (hH3.trans hHand))) (by omega) (by omega) hOwnLo hOwnNW hInit3 with
    ⟨hSp6, hSl6, hH6, _, _, _, hMint6, _, _, hState6, _, _, _, hPre6⟩
  have hSp6N : s6.stackSp.toNat = s5.stackSp.toNat - 224 := by rw [hSp6, u64_sub_toNat_noWrap (by omega), h224]
  have hHdrMint := b.slot_hdr_unchanged_of_memStackOr hPre6 hNdMint (by simp; exact fun h => hDistinct.2.2.2.1 (Fin.ext h))
  have hHdrSlab := b.slot_hdr_unchanged_of_memStackOr hPre6 hNdSlab (by simp; exact fun h => hDistinct.1 (Fin.ext h))
  rcases b.callExternalSigned2_bundle_preserves_other_slots hNdMint hNdSlab hPre6 hHdrMint hHdrSlab
      (by omega) (by omega) hExt with
    ⟨_, hSl7, _, _, _, _, hExtOther⟩
  have hSlab36 := (b.slot_unchanged_of_memStackOr hPre6 hNdSlab (by simp; exact fun h => hDistinct.1 (Fin.ext h))).2
  have hSlab67 := (hExtOther iSlab hNdSlab (by simp; exact fun h => hDistinct.2.2.2.2 (Fin.ext h))).2
  exact ⟨hSysKey, hTokKey, rfl, hSl7.trans (hSl6.trans (hSl5.trans (hSl4.trans hSl3))),
    hMint6, hState6, hSlab36.trans hSlab67⟩

end LeanSVM.Verify



