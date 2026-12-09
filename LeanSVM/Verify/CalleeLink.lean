/-
  LeanSVM.Verify.CalleeLink
  Concrete Agave CPI Callee-Linking & Generic Reusable CPI Call-Site SDK (Proof D):

  1. **Concrete Agave CPI Marshaler (`marshalCpiCalleeState`) & Writeback (`commitCpiCalleeWritable`)**:
     - Builds a real Agave `SvmState` at `ACC_MEM_LO` for `calleeProgId` directly from `(mem, inv)`
       with exact account `key`, `owner`, `lamports`, `data`, `isSigner` (`cpiMetaAllowsSign`),
       `isWritable` (`cpiMetaAllowsWrite`), instruction data `inv.dataPtr[0..inv.dataLen)`, and
       trailing 32-byte `calleeProgId`.
     - Proves `marshalCpiCalleeState_valid_input` (`ValidSerializedInput`), exact account data/ix/progId
       readback, and exact writable-only writeback (`commitCpiCalleeWritable`).
  2. **Callee-Linked `VerifyCpiHandler` (`calleeLinkedCpiHandler` & `calleeLinkedProgramCpiHandler`)**:
     - Dispatches CPIs targeting `calleeProgId` directly to the real `calleeEntry : SolanaM UInt64`
       (or `calleeProg : SvmProgram`) and delegates all other programs to `fallback`.
     - Proves:
       * `calleeLinkedCpiHandler_fallback`
       * `calleeLinkedCpiHandler_callee_ok` (+ `calleeLinkedCpiHandler_callee_succeeds`)
       * `calleeLinkedCpiHandler_preserves_readonly` & `calleeLinkedCpiHandler_satisfies_cpiPolicyAgave`
       * `calleeLinked_contract_from_spec` (+ `calleeLinkedProgram_contract_from_spec` &
         `sysInvokeSignedC_calleeLinked_contract`) — eliminating assumed CPI contracts!
  3. **Generic Reusable CPI Call-Site Specs (`cpi_setup_and_invoke_spec`, 1–4 Accounts)**:
     - Combines `CPI.writeMeta`, `CPI.writeAccountInfo`, `CPI.writeInstruction`, and
       `sysInvokeSignedC_ok0_elim` into single-call lemmas for arbitrary account lists AND
       concrete 1-, 2-, 3-, and 4-account `do`-blocks (`cpi_setup_and_invoke{1,2,3,4}_spec`
       and `cpi_setup_and_invoke{1,2,3,4}_require_spec`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.CalleeLinkResolve
import LeanSVM.Verify.ProgramTrace

namespace LeanSVM.Verify

open LeanSVM

/-! ===========================================================================
    SECTION 1: CONCRETE AGAVE CPI MARSHALER (`marshalCpiCalleeState`)
    =========================================================================== -/

/-- Decidable `Bool` predicate matching `isProgInv progId mem inv`. -/
def isProgInvBool (progId : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  memReadU64 mem inv.progKeyPtr == progId.w0 &&
  memReadU64 mem (inv.progKeyPtr + 8) == progId.w1 &&
  memReadU64 mem (inv.progKeyPtr + 16) == progId.w2 &&
  memReadU64 mem (inv.progKeyPtr + 24) == progId.w3

theorem isProgInvBool_eq_true_iff (progId : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    isProgInvBool progId mem inv = true ↔ isProgInv progId mem inv := by
  unfold isProgInvBool isProgInv
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem isProgInvBool_eq_false_iff (progId : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    isProgInvBool progId mem inv = false ↔ ¬ isProgInv progId mem inv := by
  rw [← isProgInvBool_eq_true_iff]
  cases isProgInvBool progId mem inv <;> simp

theorem isProgInv_eq_of_both {p1 p2 : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h1 : isProgInv p1 mem inv) (h2 : isProgInv p2 mem inv) : p1 = p2 := by
  rcases p1 with ⟨a0, a1, a2, a3⟩
  rcases p2 with ⟨b0, b1, b2, b3⟩
  rcases h1 with ⟨h10, h11, h12, h13⟩
  rcases h2 with ⟨h20, h21, h22, h23⟩
  simp only [Pubkey.mk.injEq]
  exact ⟨h10.symm.trans h20, h11.symm.trans h21, h12.symm.trans h22, h13.symm.trans h23⟩

theorem isProgInv_not_spl_of_ne {progId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hne : progId ≠ splTokenProgId) (h : isProgInv progId mem inv) :
    ¬ isSplTokenV1Inv mem inv := fun hSpl =>
  hne (isProgInv_eq_of_both h hSpl)

theorem isProgInv_not_sys_of_ne {progId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hne : progId ≠ systemProgId) (h : isProgInv progId mem inv) :
    ¬ isSystemProgInv mem inv := fun hSys => by
  let s : SvmState := { SvmState.empty with mem := mem }
  have h1 : readPubkey s inv.progKeyPtr = progId := (isProgInv_iff_readPubkey progId s inv).mp h
  have h2 : readPubkey s inv.progKeyPtr = systemProgId := (isSystemProgInv_iff_readPubkey s inv).mp hSys
  exact hne (h1.symm.trans h2)

/-- Byte value at relative offset `off` inside one marshaled callee account slot
    (8-byte `[dupIdx, 0..0]` alias when `spec.isDup = true`, full serialized slot otherwise). -/
def cpiSlotByte (mem : UInt64 → UInt8) (spec : SerializedAccSpec) (info : CpiAccountInfo)
    (off : Nat) : UInt8 :=
  if spec.isDup then
    if off == 0 then spec.dupIdx else 0
  else
    if off == 0 then ABI.nonDupMarker
    else if off == 1 then spec.isSigner
    else if off == 2 then spec.isWritable
    else if off == 3 then spec.isExecutable
    else if off < 8 then 0
    else if off < 40 then pubkeyByte spec.key (off - 8)
    else if off < 72 then pubkeyByte spec.owner (off - 40)
    else if off < 80 then u64Byte spec.lamports (off - 72)
    else if off < 88 then u64Byte spec.dataLen (off - 80)
    else if off < 88 + info.dataLen.toNat then mem (info.dataPtr + UInt64.ofNat (off - 88))
    else 0

/-- Piecewise byte reader across marshaled callee `(info, spec)` slots at relative byte offset `rel`. -/
def readCpiAccsMem (mem : UInt64 → UInt8) (rel : Nat) :
    List (CpiAccountInfo × SerializedAccSpec) → UInt8
  | [] => 0
  | (info, spec) :: rest =>
    if rel < spec.stride.toNat then
      cpiSlotByte mem spec info rel
    else
      readCpiAccsMem mem (rel - spec.stride.toNat) rest

/-- Pure Agave sBPF v1 callee serialized input memory image `[ACC_MEM_LO, ...)`. -/
def marshalCpiCalleeMem (calleeProgId : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : UInt64 → UInt8 :=
  let resolved := (resolveCpiInfos mem inv).getD []
  let specs := cpiCalleeAccSpecs mem inv
  let pairs := resolved.zip specs
  let totalAccs := totalAccsBytes specs
  let ixLen := inv.dataLen.toNat
  fun addr =>
    if addr.toNat < ACC_MEM_LO.toNat then 0
    else
      let r := addr.toNat - ACC_MEM_LO.toNat
      if r < 8 then
        u64Byte (UInt64.ofNat specs.length) r
      else if r < 8 + totalAccs then
        readCpiAccsMem mem (r - 8) pairs
      else if r < 8 + totalAccs + 8 then
        u64Byte inv.dataLen (r - (8 + totalAccs))
      else if r < 8 + totalAccs + 8 + ixLen then
        mem (inv.dataPtr + UInt64.ofNat (r - (8 + totalAccs + 8)))
      else if r < 8 + totalAccs + 8 + ixLen + 32 then
        pubkeyByte calleeProgId (r - (8 + totalAccs + 8 + ixLen))
      else 0

/-- Exact Agave resolution & serialization bounds required for `marshalCpiCalleeState` to succeed. -/
def CpiCalleeMarshalBounds (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  match resolveCpiInfos mem inv with
  | none => False
  | some resolved =>
    resolved.length ≤ 255 ∧
    (∀ info ∈ resolved, info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64) ∧
    ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + 32 < 2 ^ 64

/-- Computable `Bool` check for `CpiCalleeMarshalBounds`. -/
def cpiCalleeMarshalBoundsBool (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  match resolveCpiInfos mem inv with
  | none => false
  | some resolved =>
    decide (resolved.length ≤ 255) &&
    resolved.all (fun info => decide (info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) &&
    decide (ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + 32 < 2 ^ 64)

theorem cpiCalleeMarshalBoundsBool_eq_true_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    cpiCalleeMarshalBoundsBool mem inv = true ↔ CpiCalleeMarshalBounds mem inv := by
  unfold cpiCalleeMarshalBoundsBool CpiCalleeMarshalBounds
  cases resolveCpiInfos mem inv with
  | none => simp
  | some resolved =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Concrete Agave CPI callee state marshaler with configurable nested `innerCpi` handler. -/
def marshalCpiCalleeStateWith (calleeProgId : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (innerCpi : VerifyCpiHandler) : Option SvmState :=
  if cpiCalleeMarshalBoundsBool mem inv then
    some {
      mem             := marshalCpiCalleeMem calleeProgId mem inv
      stackSp         := STACK_MEM_HI
      callerProgramId := pubkeyToBytes calleeProgId
      txDataAllocated := inv.txDataAllocated
      cpiHandler      := innerCpi
    }
  else
    none

/-- **Concrete Agave CPI Callee State Marshaler (`marshalCpiCalleeState`)**:
    Builds a fresh `SvmState` for `calleeProgId` from caller `(mem, inv)` with `defaultCpiHandler`
    for nested SPL Token / System Program CPIs (returns `none` if Agave serialization bounds fail). -/
def marshalCpiCalleeState (calleeProgId : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : Option SvmState :=
  marshalCpiCalleeStateWith calleeProgId mem inv defaultCpiHandler

/-! #### 1.1 Marshaler Soundness (`ValidSerializedInput` & Exact Readback) -/

private theorem cpi_u64_reconstruct (w : UInt64) :
    (((u64Byte w 0).toUInt32 ||| (u64Byte w 1).toUInt32 <<< 8 |||
      (u64Byte w 2).toUInt32 <<< 16 ||| (u64Byte w 3).toUInt32 <<< 24).toUInt64 |||
     ((u64Byte w 4).toUInt32 ||| (u64Byte w 5).toUInt32 <<< 8 |||
      (u64Byte w 6).toUInt32 <<< 16 ||| (u64Byte w 7).toUInt32 <<< 24).toUInt64 <<< 32) = w := by
  unfold u64Byte
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h8 : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · simp [h, hk, show k < 16 by omega, show k < 24 by omega, show k < 32 by omega]
  · simp [show ¬ (k < 8) by omega, show k < 16 by omega, show k < 24 by omega, show k < 32 by omega,
          show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega, hk]
  · simp [show ¬ (k < 8) by omega, show ¬ (k < 16) by omega, show k < 24 by omega, show k < 32 by omega,
          show ¬ (k - 8 < 8) by omega, show k - 16 < 8 by omega, show 16 + (k - 16) = k by omega, hk]
  · simp [show ¬ (k < 8) by omega, show ¬ (k < 16) by omega, show ¬ (k < 24) by omega, show k < 32 by omega,
          show ¬ (k - 8 < 8) by omega, show ¬ (k - 16 < 8) by omega, show k - 24 < 8 by omega,
          show 24 + (k - 24) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show k - 32 < 8 by omega, show k - 32 < 16 by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show k - 32 < 16 by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show k - 32 - 8 < 8 by omega,
          show 40 + (k - 32 - 8) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show ¬ (k - 32 < 16) by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show ¬ (k - 32 - 8 < 8) by omega,
          show k - 32 - 16 < 8 by omega, show 48 + (k - 32 - 16) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show ¬ (k - 32 < 16) by omega,
          show ¬ (k - 32 < 24) by omega, show k - 32 < 32 by omega, show ¬ (k - 32 - 8 < 8) by omega,
          show ¬ (k - 32 - 16 < 8) by omega, show k - 32 - 24 < 8 by omega,
          show 56 + (k - 32 - 24) = k by omega, hk]

private theorem cpi_readU64_of_u64Byte (s : SvmState) (p v : UInt64)
    (hb : ∀ i : Nat, i < 8 → s.mem (p + UInt64.ofNat i) = u64Byte v i) :
    s.readU64 p = v := by
  have h0 : s.mem p = u64Byte v 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (p + 1) = u64Byte v 1 := hb 1 (by decide)
  have h2 : s.mem (p + 2) = u64Byte v 2 := hb 2 (by decide)
  have h3 : s.mem (p + 3) = u64Byte v 3 := hb 3 (by decide)
  have h4 : s.mem (p + 4) = u64Byte v 4 := hb 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = u64Byte v 5 := by rw [u64_add_assoc]; exact hb 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = u64Byte v 6 := by rw [u64_add_assoc]; exact hb 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = u64Byte v 7 := by rw [u64_add_assoc]; exact hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact cpi_u64_reconstruct v

private theorem cpi_readPubkey_of_pubkeyByte (s : SvmState) (p : Ptr) (pk : Pubkey)
    (hp : p.toNat + 32 ≤ 2 ^ 64)
    (hb : ∀ i : Nat, i < 32 → s.mem (p + UInt64.ofNat i) = pubkeyByte pk i) :
    readPubkey s p = pk := by
  have hOff : ∀ c i : Nat, c ≤ 24 → i < 8 →
      p + UInt64.ofNat c + UInt64.ofNat i = p + UInt64.ofNat (c + i) := by
    intro c i hc hi
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rcases pk with ⟨w0, w1, w2, w3⟩
  unfold readPubkey
  congr 1
  · exact cpi_readU64_of_u64Byte s p w0 fun i hi => by
      have := hb i (by omega); simpa [pubkeyByte, hi] using this
  · exact cpi_readU64_of_u64Byte s (p + 8) w1 fun i hi => by
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, hOff 8 i (by decide) hi, hb (8 + i) (by omega)]
      unfold pubkeyByte; simp [show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]
  · exact cpi_readU64_of_u64Byte s (p + 16) w2 fun i hi => by
      rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, hOff 16 i (by decide) hi, hb (16 + i) (by omega)]
      unfold pubkeyByte; simp [show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega]
  · exact cpi_readU64_of_u64Byte s (p + 24) w3 fun i hi => by
      rw [show (24 : UInt64) = UInt64.ofNat 24 from rfl, hOff 24 i (by decide) hi, hb (24 + i) (by omega)]
      unfold pubkeyByte; simp [show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega]

private theorem readCpiAccsMem_at (mem : UInt64 → UInt8) :
    ∀ (infos : List CpiAccountInfo) (specs : List SerializedAccSpec),
      infos.length = specs.length →
      ∀ (k : Nat) (hk : k < specs.length) (hik : k < infos.length) (off : Nat),
        off < (specs[k]'hk).stride.toNat →
        readCpiAccsMem mem (accOffsetNat specs k + off) (infos.zip specs) =
          cpiSlotByte mem (specs[k]'hk) (infos[k]'hik) off := by
  intro infos
  induction infos with
  | nil => intro specs hlen k hk; cases specs <;> simp at hk hlen
  | cons info rest ih =>
    intro specs hlen k hk hik off hoff
    cases specs with
    | nil => simp at hlen
    | cons sp srest =>
      have hlen' : rest.length = srest.length := by simpa using hlen
      cases k with
      | zero =>
        simp only [List.zip_cons_cons, readCpiAccsMem, accOffsetNat, Nat.zero_add,
          List.getElem_cons_zero] at hoff ⊢
        simp [hoff]
      | succ k' =>
        have hk' : k' < srest.length := by simpa using hk
        have hik' : k' < rest.length := by simpa using hik
        simp only [List.zip_cons_cons, readCpiAccsMem, accOffsetNat, List.getElem_cons_succ] at hoff ⊢
        have hNotLt : ¬ (sp.stride.toNat + accOffsetNat srest k' + off < sp.stride.toNat) := by omega
        simp only [hNotLt, ↓reduceIte]
        have hSub : sp.stride.toNat + accOffsetNat srest k' + off - sp.stride.toNat =
            accOffsetNat srest k' + off := by omega
        rw [hSub]
        exact ih srest hlen' k' hk' hik' off hoff

/-- Unpack fields and Agave bounds from `marshalCpiCalleeStateWith ... = some cs`. -/
theorem marshalCpiCalleeStateWith_elim {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs) :
    CpiCalleeMarshalBounds mem inv ∧
    cs.mem = marshalCpiCalleeMem calleeProgId mem inv ∧
    cs.stackSp = STACK_MEM_HI ∧
    cs.callerProgramId = pubkeyToBytes calleeProgId ∧
    cs.txDataAllocated = inv.txDataAllocated ∧
    cs.cpiHandler = innerCpi := by
  unfold marshalCpiCalleeStateWith at h
  cases hb : cpiCalleeMarshalBoundsBool mem inv with
  | false => simp [hb] at h
  | true =>
    simp only [hb, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨(cpiCalleeMarshalBoundsBool_eq_true_iff mem inv).mp hb, rfl, rfl, rfl, rfl, rfl⟩

/-- Unpack fields and Agave bounds from `marshalCpiCalleeState ... = some cs`. -/
theorem marshalCpiCalleeState_fields {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState}
    (h : marshalCpiCalleeState calleeProgId mem inv = some cs) :
    CpiCalleeMarshalBounds mem inv ∧
    cs.mem = marshalCpiCalleeMem calleeProgId mem inv ∧
    cs.stackSp = STACK_MEM_HI ∧
    cs.callerProgramId = pubkeyToBytes calleeProgId ∧
    cs.txDataAllocated = inv.txDataAllocated ∧
    cs.cpiHandler = defaultCpiHandler :=
  marshalCpiCalleeStateWith_elim h

private theorem marshalCpiCalleeMem_slot_byte (calleeProgId : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) {resolved : List CpiAccountInfo}
    (hRes : resolveCpiInfos mem inv = some resolved)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + 32 < 2 ^ 64)
    {k : Nat} (hk : k < resolved.length) {off : Nat}
    (hoff : off < ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hk)).stride.toNat) :
    marshalCpiCalleeMem calleeProgId mem inv
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat off) =
      cpiSlotByte mem ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hk))
        (resolved[k]'hk) off := by
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by rw [cpiCalleeAccSpecs_length hRes]; exact hk
  have hTot := accOffsetNat_add_stride_le_total hk'
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hPk : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs mem inv) k := by
    unfold accPtr
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  have hAddr : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat off).toNat =
      ACC_MEM_LO.toNat + 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]; omega
  unfold marshalCpiCalleeMem
  dsimp only
  rw [hRes, Option.getD_some, hAddr]
  have h1 : ¬ (ACC_MEM_LO.toNat + 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) < ACC_MEM_LO.toNat) := by omega
  have hSubLo : ACC_MEM_LO.toNat + 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) - ACC_MEM_LO.toNat =
      8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) := by omega
  have h2 : ¬ (8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) < 8) := by omega
  have h3 : 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) <
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) := by omega
  have hSub8 : 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) - 8 =
      accOffsetNat (cpiCalleeAccSpecs mem inv) k + off := by omega
  simp only [h1, hSubLo, h2, h3, hSub8, ↓reduceIte]
  exact readCpiAccsMem_at mem resolved (cpiCalleeAccSpecs mem inv)
    (cpiCalleeAccSpecs_length hRes).symm k hk' hk off hoff

/-- **THEOREM (`marshalCpiCalleeState_valid_input`)**:
    Whenever `marshalCpiCalleeState calleeProgId mem inv = some cs`, the marshaled callee state `cs`
    unconditionally satisfies `ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen`!
    Downstream callee proofs written over `ValidSerializedInput` apply directly with ZERO extra layout assumptions. -/
theorem marshalCpiCalleeState_valid_input {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs) :
    ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen := by
  obtain ⟨hB, hMem, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  cases hRes : resolveCpiInfos mem inv with
  | none => simp [CpiCalleeMarshalBounds, hRes] at hB
  | some resolved =>
    simp only [CpiCalleeMarshalBounds, hRes] at hB
    obtain ⟨hMaxAccs, hDataSmall, hNoWrap⟩ := hB
    have hLenEq : (cpiCalleeAccSpecs mem inv).length = resolved.length := cpiCalleeAccSpecs_length hRes
    have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
      simp [cpiCalleeAccSpecs, hRes]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
    refine
      { aboveAccLo := Nat.le_refl _
        noWrap     := hNoWrap
        lenLt64    := by omega
        numAccsEq  := ?_
        slotsValid := ?_
        ixLenEq    := ?_ }
    · -- numAccsEq
      exact cpi_readU64_of_u64Byte cs ACC_MEM_LO (UInt64.ofNat (cpiCalleeAccSpecs mem inv).length) fun i hi => by
        rw [hMem]
        have hAddr : (ACC_MEM_LO + UInt64.ofNat i).toNat = ACC_MEM_LO.toNat + i :=
          u64_add_ofNat_toNat_noWrap (by omega)
        unfold marshalCpiCalleeMem; dsimp only; rw [hAddr]
        have h1 : ¬ (ACC_MEM_LO.toNat + i < ACC_MEM_LO.toNat) := by omega
        have h2 : ACC_MEM_LO.toNat + i - ACC_MEM_LO.toNat = i := by omega
        simp [h1, h2, hi]
    · -- slotsValid
      intro k hk
      have hki : k < resolved.length := by omega
      have hPk : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k).toNat =
          ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs mem inv) k := by
        have hle := accOffsetNat_le_total (Nat.le_of_lt hk)
        unfold accPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
      cases hDup : ((cpiCalleeAccSpecs mem inv)[k]'hk).isDup with
      | true =>
        have hStride8 : ((cpiCalleeAccSpecs mem inv)[k]'hk).stride = 8 := by
          simp [SerializedAccSpec.stride, hDup]
        have hSlot0 : cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) =
            cpiSlotByte mem ((cpiCalleeAccSpecs mem inv)[k]'hk) (resolved[k]'hki) 0 := by
          rw [← u64_add_0 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k), hMem]
          exact marshalCpiCalleeMem_slot_byte calleeProgId mem inv hRes hNoWrap hki (by rw [hStride8]; decide)
        unfold ValidAccSlot
        simp only [hDup, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · simpa [SvmState.readU8, cpiSlotByte, hDup] using hSlot0
        · simp only [hSpecOf] at hDup ⊢
          exact cpiCalleeAccSpecsOf_dupIdx_ne_marker mem inv resolved hMaxAccs (by rw [← hSpecOf]; exact hk) hDup
      | false =>
        have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk = cpiCalleeAccSpec mem inv (resolved[k]'hki) := by
          simp only [hSpecOf] at hDup ⊢
          exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hki hDup
        have hDsz : (resolved[k]'hki).dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
          hDataSmall (resolved[k]'hki) (List.getElem_mem hki)
        have hStrBd := accStride_bounds (resolved[k]'hki).dataLen hDsz
        have hStrEq : (cpiCalleeAccSpec mem inv (resolved[k]'hki)).stride =
            ((resolved[k]'hki).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
        have hStrGe88 : 88 ≤ ((cpiCalleeAccSpecs mem inv)[k]'hk).stride.toNat := by
          rw [hSpecEq, hStrEq]; omega
        have hTot := accOffsetNat_add_stride_le_total hk
        have hOffAdd : ∀ c0 i : Nat, c0 + i < 88 →
            accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat c0 + UInt64.ofNat i =
            accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat (c0 + i) := by
          intro c0 i hci
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]; omega),
              u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega),
              u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]
          omega
        have hSlotAt : ∀ off : Nat, off < 88 →
            cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat off) =
              cpiSlotByte mem (cpiCalleeAccSpec mem inv (resolved[k]'hki)) (resolved[k]'hki) off := by
          intro off hoff
          rw [hMem]
          have hoff' : off < ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hki)).stride.toNat := by
            change off < ((cpiCalleeAccSpecs mem inv)[k]'hk).stride.toNat; omega
          have hmb := marshalCpiCalleeMem_slot_byte calleeProgId mem inv hRes hNoWrap hki hoff'
          rwa [hSpecEq] at hmb
        rw [hSpecEq]
        unfold ValidAccSlot
        simp only [cpiCalleeAccSpec, Bool.false_eq_true, ↓reduceIte]
        have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
        have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDsz⟩
        · simpa [SvmState.readU8, u64_add_0, cpiSlotByte, cpiCalleeAccSpec] using hSlotAt 0 (by decide)
        · simpa [SvmState.readU8, ABI.accIsSignerOffset, cpiSlotByte, cpiCalleeAccSpec] using hSlotAt 1 (by decide)
        · simpa [SvmState.readU8, ABI.accIsWritableOffset, cpiSlotByte, cpiCalleeAccSpec] using hSlotAt 2 (by decide)
        · simpa [SvmState.readU8, ABI.accIsExecutableOffset, cpiSlotByte, cpiCalleeAccSpec] using hSlotAt 3 (by decide)
        · unfold AccountView.keyPtr
          exact cpi_readPubkey_of_pubkeyByte cs
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accKeyOffset)
            (memReadPubkey mem (resolved[k]'hki).keyPtr)
            (by rw [u64_add_toNat_noWrap (by rw [hPk, hKeyOff]; omega), hPk, hKeyOff]; omega)
            fun i hi => by
              rw [show ABI.accKeyOffset = UInt64.ofNat 8 from rfl, hOffAdd 8 i (by omega),
                  hSlotAt (8 + i) (by omega)]
              unfold cpiSlotByte cpiCalleeAccSpec
              simp [show 8 + i < 40 by omega, show ¬ (8 + i < 8) by omega,
                show ¬ (8 + i = 1) by omega, show ¬ (8 + i = 2) by omega, show ¬ (8 + i = 3) by omega]
        · unfold AccountView.ownerPtr
          exact cpi_readPubkey_of_pubkeyByte cs
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accOwnerOffset)
            (memReadPubkey mem (resolved[k]'hki).ownerPtr)
            (by rw [u64_add_toNat_noWrap (by rw [hPk, hOwnOff]; omega), hPk, hOwnOff]; omega)
            fun i hi => by
              rw [show ABI.accOwnerOffset = UInt64.ofNat 40 from rfl, hOffAdd 40 i (by omega),
                  hSlotAt (40 + i) (by omega)]
              unfold cpiSlotByte cpiCalleeAccSpec
              simp [show 40 + i < 72 by omega, show ¬ (40 + i < 40) by omega,
                show ¬ (40 + i < 8) by omega, show ¬ (40 + i = 1) by omega,
                show ¬ (40 + i = 2) by omega, show ¬ (40 + i = 3) by omega]
        · exact cpi_readU64_of_u64Byte cs
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accLamportsOffset)
            (memReadU64 mem (resolved[k]'hki).lamportsPtr)
            fun i hi => by
              rw [show ABI.accLamportsOffset = UInt64.ofNat 72 from rfl, hOffAdd 72 i (by omega),
                  hSlotAt (72 + i) (by omega)]
              unfold cpiSlotByte cpiCalleeAccSpec
              simp [show 72 + i < 80 by omega, show ¬ (72 + i < 72) by omega,
                show ¬ (72 + i < 40) by omega, show ¬ (72 + i < 8) by omega,
                show ¬ (72 + i = 1) by omega, show ¬ (72 + i = 2) by omega, show ¬ (72 + i = 3) by omega]
        · exact cpi_readU64_of_u64Byte cs
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataLenOffset)
            (resolved[k]'hki).dataLen
            fun i hi => by
              rw [show ABI.accDataLenOffset = UInt64.ofNat 80 from rfl, hOffAdd 80 i (by omega),
                  hSlotAt (80 + i) (by omega)]
              unfold cpiSlotByte cpiCalleeAccSpec
              simp [show 80 + i < 88 by omega, show ¬ (80 + i < 80) by omega,
                show ¬ (80 + i < 72) by omega, show ¬ (80 + i < 40) by omega, show ¬ (80 + i < 8) by omega,
                show ¬ (80 + i = 1) by omega, show ¬ (80 + i = 2) by omega, show ¬ (80 + i = 3) by omega]
    · -- ixLenEq
      have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)).toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) := by
        unfold afterAccsPtr accPtr
        change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (cpiCalleeAccSpecs mem inv))).toNat = _
        rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
      exact cpi_readU64_of_u64Byte cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)) inv.dataLen
        fun i hi => by
          rw [hMem]
          have hAddr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + UInt64.ofNat i).toNat =
              ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i := by
            rw [u64_add_ofNat_toNat_noWrap (by rw [hAfter]; omega), hAfter]
          unfold marshalCpiCalleeMem; dsimp only; rw [hAddr]
          have h1 : ¬ (ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i < ACC_MEM_LO.toNat) := by omega
          have hSub : ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i - ACC_MEM_LO.toNat =
              8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i := by omega
          have h2 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i < 8) := by omega
          have h3 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i <
              8 + totalAccsBytes (cpiCalleeAccSpecs mem inv)) := by omega
          have h4 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i <
              8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by omega
          have h5 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i -
              (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv)) = i := by omega
          simp [h1, hSub, h2, h3, h4, h5]

/-- Every data byte `off < info.dataLen` of non-duplicate resolved account `k` is copied verbatim
    from caller `mem` into the marshaled callee state `cs`. -/
theorem marshalCpiCalleeState_data_byte {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs)
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNonDup : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hk)).isDup = false)
    {off : Nat} (hoff : off < (resolved[k]'hk).dataLen.toNat) :
    cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off) =
      mem ((resolved[k]'hk).dataPtr + UInt64.ofNat off) := by
  obtain ⟨hB, hMem, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  simp only [CpiCalleeMarshalBounds, hRes] at hB
  obtain ⟨_, hDataSmall, hNoWrap⟩ := hB
  have hv := marshalCpiCalleeState_valid_input h
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by rw [cpiCalleeAccSpecs_length hRes]; exact hk
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk' = cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
    simp only [hSpecOf] at hNonDup ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hk hNonDup
  have hDsz := hDataSmall (resolved[k]'hk) (List.getElem_mem hk)
  have hStrBd := accStride_bounds (resolved[k]'hk).dataLen hDsz
  have hStrEq : (cpiCalleeAccSpec mem inv (resolved[k]'hk)).stride =
      ((resolved[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
  have hTot := accOffsetNat_add_stride_le_total hk'
  rw [hSpecEq, hStrEq] at hTot
  have hPk := hv.accPtr_toNat (Nat.le_of_lt hk')
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hAddrEq : AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off =
      accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat (88 + off) := by
    unfold AccountView.dataPtr
    apply UInt64.toNat_inj.mp
    have hD : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataOffset).toNat =
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k).toNat + 88 := by
      rw [u64_add_toNat_noWrap (by rw [h88, hPk]; omega), h88]
    rw [u64_add_ofNat_toNat_noWrap (by rw [hD, hPk]; omega), hD,
        u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega)]
    omega
  rw [hAddrEq, hMem, marshalCpiCalleeMem_slot_byte calleeProgId mem inv hRes hNoWrap hk
    (by rw [hSpecEq, hStrEq]; omega), hSpecEq]
  unfold cpiSlotByte
  simp only [cpiCalleeAccSpec, show ¬ (88 + off = 0) by omega, show ¬ (88 + off = 1) by omega,
    show ¬ (88 + off = 2) by omega, show ¬ (88 + off = 3) by omega,
    show ¬ (88 + off < 8) by omega, show ¬ (88 + off < 40) by omega,
    show ¬ (88 + off < 72) by omega, show ¬ (88 + off < 80) by omega,
    show ¬ (88 + off < 88) by omega, show 88 + off < 88 + (resolved[k]'hk).dataLen.toNat by omega,
    Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
  rw [show 88 + off - 88 = off by omega]

/-- Every instruction data byte `off < inv.dataLen` is copied verbatim from caller `mem`
    into the marshaled callee state `cs`. -/
theorem marshalCpiCalleeState_ix_byte {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs)
    {off : Nat} (hoff : off < inv.dataLen.toNat) :
    cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off) =
      mem (inv.dataPtr + UInt64.ofNat off) := by
  obtain ⟨hB, hMem, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  have hv := marshalCpiCalleeState_valid_input h
  have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) :=
    hv.accPtr_toNat (Nat.le_refl _)
  have hNoWrap := hv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hAddr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hA8]; omega), hA8]
  rw [hMem]
  unfold marshalCpiCalleeMem; dsimp only; rw [hAddr]
  have h1 : ¬ (ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off < ACC_MEM_LO.toNat) := by omega
  have hSub : ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off - ACC_MEM_LO.toNat =
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off := by omega
  have h2 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off < 8) := by omega
  have h3 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off <
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv)) := by omega
  have h4 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off <
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8) := by omega
  have h5 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off <
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat := by omega
  have h6 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off -
      (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8) = off := by omega
  simp [h1, hSub, h2, h3, h4, h5, h6]

/-- The trailing 32-byte program ID in the marshaled callee state `cs` equals `calleeProgId`. -/
theorem marshalCpiCalleeState_progId {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs) :
    readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen) =
      calleeProgId := by
  obtain ⟨_, hMem, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  have hv := marshalCpiCalleeState_valid_input h
  have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) :=
    hv.accPtr_toNat (Nat.le_refl _)
  have hNoWrap := hv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hP : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hA8]; omega), hA8]
  exact cpi_readPubkey_of_pubkeyByte cs _ calleeProgId (by rw [hP]; omega) fun i hi => by
    rw [hMem]
    have hAddr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen + UInt64.ofNat i).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [hP]; omega), hP]
    unfold marshalCpiCalleeMem; dsimp only; rw [hAddr]
    have h1 : ¬ (ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i < ACC_MEM_LO.toNat) := by omega
    have hSub : ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i - ACC_MEM_LO.toNat =
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i := by omega
    have h2 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i < 8) := by omega
    have h3 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i <
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv)) := by omega
    have h4 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i <
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8) := by omega
    have h5 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i <
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat) := by omega
    have h6 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i <
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + 32 := by omega
    have h7 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i -
        (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat) = i := by omega
    simp [h1, hSub, h2, h3, h4, h5, h6, h7]

/-- 8-byte `UInt64` data readback from `marshalCpiCalleeState` for non-duplicate resolved account `k`. -/
theorem marshalCpiCalleeState_data_u64 {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs)
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNonDup : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hk)).isDup = false)
    {off : Nat} (hoff : off + 8 ≤ (resolved[k]'hk).dataLen.toNat)
    (hSrcNW : (resolved[k]'hk).dataPtr.toNat + off + 8 ≤ 2 ^ 64) :
    cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off) =
      memReadU64 mem ((resolved[k]'hk).dataPtr + UInt64.ofNat off) := by
  obtain ⟨hB, _, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  simp only [CpiCalleeMarshalBounds, hRes] at hB
  obtain ⟨_, hDataSmall, hNoWrap⟩ := hB
  have hv := marshalCpiCalleeState_valid_input h
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by rw [cpiCalleeAccSpecs_length hRes]; exact hk
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk' = cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
    simp only [hSpecOf] at hNonDup ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hk hNonDup
  have hDsz := hDataSmall (resolved[k]'hk) (List.getElem_mem hk)
  have hStrBd := accStride_bounds (resolved[k]'hk).dataLen hDsz
  have hStrEq : (cpiCalleeAccSpec mem inv (resolved[k]'hk)).stride =
      ((resolved[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
  have hTot := accOffsetNat_add_stride_le_total hk'
  rw [hSpecEq, hStrEq] at hTot
  have hPk := hv.accPtr_toNat (Nat.le_of_lt hk')
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDstNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k)).toNat + off + 8 ≤ 2 ^ 64 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by rw [hPk, h88]; omega), hPk, h88]
    omega
  have hByte : ∀ i : Nat, i < 8 →
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off + UInt64.ofNat i) =
        mem ((resolved[k]'hk).dataPtr + UInt64.ofNat off + UInt64.ofNat i) := by
    intro i hi
    have hD : AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off + UInt64.ofNat i =
        AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat (off + i) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
          u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have hS : (resolved[k]'hk).dataPtr + UInt64.ofNat off + UInt64.ofNat i =
        (resolved[k]'hk).dataPtr + UInt64.ofNat (off + i) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
          u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hD, hS]
    exact marshalCpiCalleeState_data_byte h hRes hk hNonDup (by omega)
  let dp := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off
  let sp := (resolved[k]'hk).dataPtr + UInt64.ofNat off
  have h0 : cs.mem dp = mem sp := by simpa [dp, sp, u64_add_0] using hByte 0 (by decide)
  have h1 : cs.mem (dp + 1) = mem (sp + 1) := hByte 1 (by decide)
  have h2 : cs.mem (dp + 2) = mem (sp + 2) := hByte 2 (by decide)
  have h3 : cs.mem (dp + 3) = mem (sp + 3) := hByte 3 (by decide)
  have h4 : cs.mem (dp + 4) = mem (sp + 4) := hByte 4 (by decide)
  have h5 : cs.mem (dp + 4 + 1) = mem (sp + 4 + 1) := by
    rw [u64_add_assoc dp 4 1, u64_add_assoc sp 4 1]; exact hByte 5 (by decide)
  have h6 : cs.mem (dp + 4 + 2) = mem (sp + 4 + 2) := by
    rw [u64_add_assoc dp 4 2, u64_add_assoc sp 4 2]; exact hByte 6 (by decide)
  have h7 : cs.mem (dp + 4 + 3) = mem (sp + 4 + 3) := by
    rw [u64_add_assoc dp 4 3, u64_add_assoc sp 4 3]; exact hByte 7 (by decide)
  change cs.readU64 dp = memReadU64 mem sp
  unfold SvmState.readU64 SvmState.readU32 memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ===========================================================================
    SECTION 2: WRITABLE-ONLY WRITEBACK (`commitCpiCalleeWritable`) & ISOLATION
    =========================================================================== -/

/-- Patch `len` bytes at `[dst, dst + len)` (in exact `Nat` coordinates) of `baseMem`
    by copying from `srcMem` starting at `src`. Leaves all bytes outside `inSpanNat dst len` untouched. -/
def memPatchRange (baseMem srcMem : UInt64 → UInt8) (dst src : UInt64) (len : Nat) :
    UInt64 → UInt8 :=
  fun a =>
    if dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len then
      srcMem (src + UInt64.ofNat (a.toNat - dst.toNat))
    else
      baseMem a

theorem memPatchRange_outside (baseMem srcMem : UInt64 → UInt8) (dst src x : UInt64) (len : Nat)
    (hx : ¬ inSpanNat dst len x) :
    memPatchRange baseMem srcMem dst src len x = baseMem x := by
  unfold memPatchRange
  unfold inSpanNat at hx
  simp [hx]

theorem memPatchRange_inside_of_lt (baseMem srcMem : UInt64 → UInt8) (dst src : UInt64)
    (len off : Nat) (hNW : dst.toNat + len ≤ 2 ^ 64) (hoff : off < len) :
    memPatchRange baseMem srcMem dst src len (dst + UInt64.ofNat off) =
      srcMem (src + UInt64.ofNat off) := by
  unfold memPatchRange
  have hA : (dst + UInt64.ofNat off).toNat = dst.toNat + off :=
    u64_add_ofNat_toNat_noWrap (by omega)
  rw [hA]
  have hIn : dst.toNat ≤ dst.toNat + off ∧ dst.toNat + off < dst.toNat + len := by omega
  simp only [hIn, and_self, ↓reduceIte, show dst.toNat + off - dst.toNat = off by omega]

/-- Commit one CPI account `info` (at callee slot `slotPtr`) from callee post-state `cs'`
    into `curMem`, enforcing Agave's exact writability (`cpiMetaAllowsWrite`) and ownership
    (`memEq32 origMem info.ownerPtr inv.progKeyPtr`) rules:
    - Read-only accounts (`cpiMetaAllowsWrite = false`): ZERO mutations.
    - Writable callee-owned accounts: commits updated data `[0..dataLen)` and updated lamports.
    - Writable non-callee-owned accounts: commits lamports ONLY if non-decreasing; ZERO data mutations. -/
def commitOneCpiAccount (origMem : UInt64 → UInt8) (inv : CpiInvocation) (cs' : SvmState)
    (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : UInt64 → UInt8) : UInt64 → UInt8 :=
  if !cpiMetaAllowsWrite origMem inv info then
    curMem
  else
    let isOwned := memEq32 origMem info.ownerPtr inv.progKeyPtr
    let newLam  := cs'.readU64 (slotPtr + ABI.accLamportsOffset)
    let m1 :=
      if isOwned then
        memPatchRange curMem cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat
      else
        curMem
    let lamAllowed := isOwned || decide ((memReadU64 origMem info.lamportsPtr).toNat ≤ newLam.toNat)
    if lamAllowed && decide (info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) then
      memWriteU64 m1 info.lamportsPtr newLam
    else
      m1

/-- Sequential writeback loop over resolved `(info, spec)` pairs starting at callee slot index `idx`.
    Duplicate alias slots (`spec.isDup = true`) are skipped so canonical state is committed once. -/
def commitCpiCalleeWritableGo (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (allSpecs : List SerializedAccSpec) (cs' : SvmState) :
    Nat → List CpiAccountInfo → List SerializedAccSpec → (UInt64 → UInt8) → (UInt64 → UInt8)
  | _, [], _, curMem => curMem
  | _, _, [], curMem => curMem
  | idx, info :: restInfos, spec :: restSpecs, curMem =>
    let nextMem :=
      if spec.isDup then curMem
      else
        let slotPtr := accPtr ACC_MEM_LO allSpecs idx
        commitOneCpiAccount origMem inv cs' slotPtr info curMem
    commitCpiCalleeWritableGo origMem inv allSpecs cs' (idx + 1) restInfos restSpecs nextMem

/-- **Concrete Agave Writable Writeback (`commitCpiCalleeWritable`)**:
    Resolves CPI `AccountMeta`s against `inv.infos`, skips duplicate alias slots (`isDup = true`),
    and commits ONLY `cpiMetaAllowsWrite`-writable first-occurrence accounts from `cs'` back into
    caller memory `origMem` while strictly enforcing Agave ownership & non-debit lamport rules. -/
def commitCpiCalleeWritable (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) : UInt64 → UInt8 :=
  match resolveCpiInfos origMem inv with
  | none => origMem
  | some resolved =>
    let specs := cpiCalleeAccSpecsOf origMem inv resolved
    commitCpiCalleeWritableGo origMem inv specs cs' 0 resolved specs origMem

private theorem commitOneCpiAccount_outside (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : UInt64 → UInt8) (x : UInt64)
    (hDataOut : cpiMetaAllowsWrite origMem inv info = true →
      memEq32 origMem info.ownerPtr inv.progKeyPtr = true →
      ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (hLamOut : cpiMetaAllowsWrite origMem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = curMem x := by
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hM1 : (if memEq32 origMem info.ownerPtr inv.progKeyPtr = true then
        memPatchRange curMem cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat
      else curMem) x = curMem x := by
      cases hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        exact memPatchRange_outside curMem cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) x
          info.dataLen.toNat (hDataOut hW hOwn)
    split
    · rename_i hLamCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLamCond
      rw [memWriteU64_outside _ info.lamportsPtr x _ hLamCond.2 (hLamOut hW)]
      exact hM1
    · exact hM1

private theorem commitCpiCalleeWritableGo_outside (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (allSpecs : List SerializedAccSpec) (cs' : SvmState) (x : UInt64) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8),
      (∀ info ∈ infos, cpiMetaAllowsWrite origMem inv info = true →
        memEq32 origMem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat info.dataPtr info.dataLen.toNat x) →
      (∀ info ∈ infos, cpiMetaAllowsWrite origMem inv info = true →
        ¬ inSpan info.lamportsPtr 8 x) →
      commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specsTail curMem x = curMem x := by
  intro idx infos
  induction infos generalizing idx with
  | nil => intro specsTail curMem _ _; cases specsTail <;> rfl
  | cons info rest ih =>
    intro specsTail curMem hData hLam
    cases specsTail with
    | nil => rfl
    | cons spec restSpecs =>
      unfold commitCpiCalleeWritableGo
      dsimp only
      rw [ih (idx + 1) restSpecs _
            (fun i hi => hData i (List.mem_cons_of_mem info hi))
            (fun i hi => hLam i (List.mem_cons_of_mem info hi))]
      cases spec.isDup with
      | true => rfl
      | false =>
        exact commitOneCpiAccount_outside origMem inv cs' _ info curMem x
          (hData info List.mem_cons_self) (hLam info List.mem_cons_self)

/-- **Universal Frame Theorem for `commitCpiCalleeWritable`**:
    Every byte `x` outside all writable callee-owned `info.dataPtr[0..dataLen)` spans and all
    writable `info.lamportsPtr[0..8)` spans is unconditionally UNCHANGED! -/
theorem commitCpiCalleeWritable_preserves_outside (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) (x : UInt64)
    (hDataOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      memEq32 origMem info.ownerPtr inv.progKeyPtr = true →
      ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (hLamOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x) :
    commitCpiCalleeWritable origMem inv cs' x = origMem x := by
  unfold commitCpiCalleeWritable
  cases hRes : resolveCpiInfos origMem inv with
  | none => rfl
  | some resolved =>
    have hSub := resolveCpiInfos_mem_subset hRes
    exact commitCpiCalleeWritableGo_outside origMem inv (cpiCalleeAccSpecsOf origMem inv resolved)
      cs' x 0 resolved _ origMem
      (fun info hIn => hDataOut info (hSub info hIn))
      (fun info hIn => hLamOut info (hSub info hIn))

private theorem memReadU64_eq_of_8bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 := by
  have h0 : m1 p1 = m2 p2 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : m1 (p1 + 1) = m2 (p2 + 1) := hb 1 (by decide)
  have h2 : m1 (p1 + 2) = m2 (p2 + 2) := hb 2 (by decide)
  have h3 : m1 (p1 + 3) = m2 (p2 + 3) := hb 3 (by decide)
  have h4 : m1 (p1 + 4) = m2 (p2 + 4) := hb 4 (by decide)
  have h5 : m1 (p1 + 4 + 1) = m2 (p2 + 4 + 1) := by
    rw [u64_add_assoc p1 4 1, u64_add_assoc p2 4 1]; exact hb 5 (by decide)
  have h6 : m1 (p1 + 4 + 2) = m2 (p2 + 4 + 2) := by
    rw [u64_add_assoc p1 4 2, u64_add_assoc p2 4 2]; exact hb 6 (by decide)
  have h7 : m1 (p1 + 4 + 3) = m2 (p2 + 4 + 3) := by
    rw [u64_add_assoc p1 4 3, u64_add_assoc p2 4 3]; exact hb 7 (by decide)
  unfold memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem memReadU64_eq_of_8bytes {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p :=
  memReadU64_eq_of_8bytes_ptrs hb

private theorem commitCpiCalleeWritableGo_lamports_non_decreasing
    (origMem : UInt64 → UInt8) (inv : CpiInvocation) (allSpecs : List SerializedAccSpec)
    (cs' : SvmState) (lamPtr : UInt64) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8),
      (memReadU64 origMem lamPtr).toNat ≤ (memReadU64 curMem lamPtr).toNat →
      (∀ info' ∈ infos, cpiMetaAllowsWrite origMem inv info' = true →
        memEq32 origMem info'.ownerPtr inv.progKeyPtr = true →
        ∀ k : Nat, k < 8 → ¬ inSpanNat info'.dataPtr info'.dataLen.toNat (lamPtr + UInt64.ofNat k)) →
      (∀ info' ∈ infos, cpiMetaAllowsWrite origMem inv info' = true →
        info'.lamportsPtr ≠ lamPtr →
        ∀ k : Nat, k < 8 → ¬ inSpan info'.lamportsPtr 8 (lamPtr + UInt64.ofNat k)) →
      (∀ info' ∈ infos, cpiMetaAllowsWrite origMem inv info' = true →
        info'.lamportsPtr = lamPtr → memEq32 origMem info'.ownerPtr inv.progKeyPtr = false) →
      (memReadU64 origMem lamPtr).toNat ≤
        (memReadU64 (commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specsTail curMem) lamPtr).toNat := by
  intro idx infos
  induction infos generalizing idx with
  | nil => intro specsTail curMem hLe _ _ _; cases specsTail <;> exact hLe
  | cons info' rest ih =>
    intro specsTail curMem hLe hDisjOwn hDisjOther hSameNotOwn
    cases specsTail with
    | nil => exact hLe
    | cons spec restSpecs =>
      unfold commitCpiCalleeWritableGo
      dsimp only
      apply ih (idx + 1) restSpecs _ _
        (fun i hi => hDisjOwn i (List.mem_cons_of_mem info' hi))
        (fun i hi => hDisjOther i (List.mem_cons_of_mem info' hi))
        (fun i hi => hSameNotOwn i (List.mem_cons_of_mem info' hi))
      cases spec.isDup with
      | true => exact hLe
      | false =>
        unfold commitOneCpiAccount
        cases hW : cpiMetaAllowsWrite origMem inv info' with
        | false => simp [hLe]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          let m1 := if memEq32 origMem info'.ownerPtr inv.progKeyPtr = true then
            memPatchRange curMem cs'.mem info'.dataPtr (AccountView.dataPtr (accPtr ACC_MEM_LO allSpecs idx)) info'.dataLen.toNat
          else curMem
          have hM1Eq : memReadU64 m1 lamPtr = memReadU64 curMem lamPtr := by
            apply memReadU64_eq_of_8bytes; intro k hk
            dsimp only [m1]
            cases hOwn : memEq32 origMem info'.ownerPtr inv.progKeyPtr with
            | false => rfl
            | true =>
              simp only [↓reduceIte]
              exact memPatchRange_outside curMem cs'.mem info'.dataPtr _ _ info'.dataLen.toNat
                (hDisjOwn info' List.mem_cons_self hW hOwn k hk)
          split
          · rename_i hLamCond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hLamCond
            by_cases hSame : info'.lamportsPtr = lamPtr
            · have hNotOwn := hSameNotOwn info' List.mem_cons_self hW hSame
              rw [hNotOwn, Bool.false_or, decide_eq_true_eq, hSame] at hLamCond
              rw [hSame, memReadU64_writeU64_same]
              exact hLamCond.1
            · have hEq : memReadU64 (memWriteU64 m1 info'.lamportsPtr
                  (cs'.readU64 (accPtr ACC_MEM_LO allSpecs idx + ABI.accLamportsOffset))) lamPtr =
                  memReadU64 m1 lamPtr := by
                apply memReadU64_eq_of_8bytes; intro k hk
                exact memWriteU64_outside m1 info'.lamportsPtr (lamPtr + UInt64.ofNat k) _
                  hLamCond.2 (hDisjOther info' List.mem_cons_self hW hSame k hk)
              rw [hEq, hM1Eq]; exact hLe
          · change (memReadU64 origMem lamPtr).toNat ≤ (memReadU64 m1 lamPtr).toNat
            rw [hM1Eq]; exact hLe

/-- Exact byte readback through `commitCpiCalleeWritableGo` at non-duplicate index `i`
    (skipping all duplicate alias slots `spec.isDup = true` and requiring non-overlap only from
    later non-duplicate writable accounts `j > i`). -/
private theorem commitCpiCalleeWritableGo_data_byte (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (allSpecs : List SerializedAccSpec) (cs' : SvmState) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8) (i : Nat) (hi : i < infos.length) (hs : i < specsTail.length) (off : Nat),
      (specsTail[i]'hs).isDup = false →
      cpiMetaAllowsWrite origMem inv (infos[i]'hi) = true →
      memEq32 origMem (infos[i]'hi).ownerPtr inv.progKeyPtr = true →
      (infos[i]'hi).dataPtr.toNat + (infos[i]'hi).dataLen.toNat ≤ 2 ^ 64 →
      off < (infos[i]'hi).dataLen.toNat →
      ¬ inSpan (infos[i]'hi).lamportsPtr 8 ((infos[i]'hi).dataPtr + UInt64.ofNat off) →
      (∀ (j : Nat) (hj : j < infos.length) (hjs : j < specsTail.length), i < j →
        (specsTail[j]'hjs).isDup = false →
        cpiMetaAllowsWrite origMem inv (infos[j]'hj) = true →
        ¬ inSpan (infos[j]'hj).lamportsPtr 8 ((infos[i]'hi).dataPtr + UInt64.ofNat off) ∧
        (memEq32 origMem (infos[j]'hj).ownerPtr inv.progKeyPtr = true →
          ¬ inSpanNat (infos[j]'hj).dataPtr (infos[j]'hj).dataLen.toNat ((infos[i]'hi).dataPtr + UInt64.ofNat off))) →
      commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specsTail curMem ((infos[i]'hi).dataPtr + UInt64.ofNat off) =
        cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO allSpecs (idx + i)) + UInt64.ofNat off) := by
  intro idx infos
  induction infos generalizing idx with
  | nil => intro _ _ i hi; simp at hi
  | cons info0 rest ih =>
    intro specsTail curMem i hi hs off hNonDup hW hOwn hNW hoff hSelfLam hLater
    cases specsTail with
    | nil => simp at hs
    | cons spec0 restSpecs =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero] at hNonDup hW hOwn hNW hoff hSelfLam hLater ⊢
        unfold commitCpiCalleeWritableGo
        dsimp only
        simp only [hNonDup, Bool.false_eq_true, ↓reduceIte]
        have hRest : ∀ (idx' : Nat) (rs : List CpiAccountInfo) (ss : List SerializedAccSpec) (cm : UInt64 → UInt8),
            (∀ (j : Nat) (hj : j < rs.length) (hjs : j < ss.length),
              (ss[j]'hjs).isDup = false → cpiMetaAllowsWrite origMem inv (rs[j]'hj) = true →
              ¬ inSpan (rs[j]'hj).lamportsPtr 8 (info0.dataPtr + UInt64.ofNat off) ∧
              (memEq32 origMem (rs[j]'hj).ownerPtr inv.progKeyPtr = true →
                ¬ inSpanNat (rs[j]'hj).dataPtr (rs[j]'hj).dataLen.toNat (info0.dataPtr + UInt64.ofNat off))) →
            commitCpiCalleeWritableGo origMem inv allSpecs cs' idx' rs ss cm (info0.dataPtr + UInt64.ofNat off) =
              cm (info0.dataPtr + UInt64.ofNat off) := by
          intro idx' rs
          induction rs generalizing idx' with
          | nil => intro ss cm _; cases ss <;> rfl
          | cons r0 rs' ihr =>
            intro ss cm hDisj
            cases ss with
            | nil => rfl
            | cons s0 ss' =>
              unfold commitCpiCalleeWritableGo; dsimp only
              rw [ihr (idx' + 1) ss' _ fun j hj hjs hnd hwr =>
                hDisj (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjs) hnd hwr]
              cases hs0 : s0.isDup with
              | true => rfl
              | false =>
                have h0 := hDisj 0 (by simp) (by simp) hs0
                exact commitOneCpiAccount_outside origMem inv cs' _ r0 cm _
                  (fun hw hown => (h0 hw).2 hown) (fun hw => (h0 hw).1)
        rw [hRest (idx + 1) rest restSpecs _ fun j hj hjs hnd hwr =>
          hLater (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjs) (Nat.zero_lt_succ _) hnd hwr]
        unfold commitOneCpiAccount
        simp only [hW, hOwn, Bool.not_true, Bool.false_eq_true, Bool.true_or, Bool.true_and, ↓reduceIte]
        split
        · rename_i hLamNW
          rw [memWriteU64_outside _ info0.lamportsPtr _ _ (of_decide_eq_true hLamNW) hSelfLam]
          exact memPatchRange_inside_of_lt curMem cs'.mem info0.dataPtr _ info0.dataLen.toNat off hNW hoff
        · exact memPatchRange_inside_of_lt curMem cs'.mem info0.dataPtr _ info0.dataLen.toNat off hNW hoff
      | succ i' =>
        have hi' : i' < rest.length := by simpa using hi
        have hs' : i' < restSpecs.length := by simpa using hs
        simp only [List.getElem_cons_succ] at hNonDup hW hOwn hNW hoff hSelfLam hLater ⊢
        unfold commitCpiCalleeWritableGo
        dsimp only
        rw [show idx + (i' + 1) = idx + 1 + i' by omega]
        exact ih (idx + 1) restSpecs _ i' hi' hs' off hNonDup hW hOwn hNW hoff hSelfLam
          fun j hj hjs hlt hnd hWJ =>
            hLater (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjs) (Nat.succ_lt_succ hlt) hnd hWJ

/-- **Exact Data-Byte Readback for `commitCpiCalleeWritable`**:
    For any writable callee-owned non-duplicate resolved account `i < resolved.length` whose data
    byte at `off < dataLen` does not overlap its own lamports or any later non-duplicate writable
    account `j > i` (duplicate alias slots `j' > i` are skipped!), reading `proposedMem` at
    `resolved[i].dataPtr + off` returns the EXACT byte written by the callee in `cs'.mem`! -/
theorem commitCpiCalleeWritable_data_byte (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) {resolved : List CpiAccountInfo}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    {i : Nat} (hi : i < resolved.length) (off : Nat)
    (hNonDup : ((cpiCalleeAccSpecs origMem inv)[i]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hi)).isDup = false)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
    (hOwn : memEq32 origMem (resolved[i]'hi).ownerPtr inv.progKeyPtr = true)
    (hNW : (resolved[i]'hi).dataPtr.toNat + (resolved[i]'hi).dataLen.toNat ≤ 2 ^ 64)
    (hoff : off < (resolved[i]'hi).dataLen.toNat)
    (hSelfLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8 ((resolved[i]'hi).dataPtr + UInt64.ofNat off))
    (hLater : ∀ (j : Nat) (hj : j < resolved.length), i < j →
      ((cpiCalleeAccSpecs origMem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hj)).isDup = false →
      cpiMetaAllowsWrite origMem inv (resolved[j]'hj) = true →
      ¬ inSpan (resolved[j]'hj).lamportsPtr 8 ((resolved[i]'hi).dataPtr + UInt64.ofNat off) ∧
      (memEq32 origMem (resolved[j]'hj).ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
            ((resolved[i]'hi).dataPtr + UInt64.ofNat off))) :
    commitCpiCalleeWritable origMem inv cs' ((resolved[i]'hi).dataPtr + UInt64.ofNat off) =
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat off) := by
  have hSpecOf : cpiCalleeAccSpecs origMem inv = cpiCalleeAccSpecsOf origMem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hs : i < (cpiCalleeAccSpecsOf origMem inv resolved).length := by
    rw [cpiCalleeAccSpecsOf_length]; exact hi
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  rw [hSpecOf]
  have h := commitCpiCalleeWritableGo_data_byte origMem inv (cpiCalleeAccSpecsOf origMem inv resolved)
    cs' 0 resolved (cpiCalleeAccSpecsOf origMem inv resolved) origMem i hi hs off
    (by simpa [hSpecOf] using hNonDup) hW hOwn hNW hoff hSelfLam
    (fun j hj hjs hlt hnd => by simpa [hSpecOf] using hLater j hj hlt (by simpa [hSpecOf] using hnd))
  rw [Nat.zero_add] at h
  exact h

/-- **Exact `UInt64` Data Readback for `commitCpiCalleeWritable`**:
    8-byte `memReadU64` lift of `commitCpiCalleeWritable_data_byte`. -/
theorem commitCpiCalleeWritable_data_u64 (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) {resolved : List CpiAccountInfo}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    {i : Nat} (hi : i < resolved.length) (off : Nat)
    (hNonDup : ((cpiCalleeAccSpecs origMem inv)[i]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hi)).isDup = false)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
    (hOwn : memEq32 origMem (resolved[i]'hi).ownerPtr inv.progKeyPtr = true)
    (hNW : (resolved[i]'hi).dataPtr.toNat + (resolved[i]'hi).dataLen.toNat ≤ 2 ^ 64)
    (hSlotNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i)).toNat + off + 8 ≤ 2 ^ 64)
    (hoff : off + 8 ≤ (resolved[i]'hi).dataLen.toNat)
    (hSelfLam : ∀ k : Nat, k < 8 →
      ¬ inSpan (resolved[i]'hi).lamportsPtr 8 ((resolved[i]'hi).dataPtr + UInt64.ofNat (off + k)))
    (hLater : ∀ (j : Nat) (hj : j < resolved.length), i < j →
      ((cpiCalleeAccSpecs origMem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hj)).isDup = false →
      cpiMetaAllowsWrite origMem inv (resolved[j]'hj) = true →
      ∀ k : Nat, k < 8 →
        ¬ inSpan (resolved[j]'hj).lamportsPtr 8 ((resolved[i]'hi).dataPtr + UInt64.ofNat (off + k)) ∧
        (memEq32 origMem (resolved[j]'hj).ownerPtr inv.progKeyPtr = true →
          ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
              ((resolved[i]'hi).dataPtr + UInt64.ofNat (off + k)))) :
    memReadU64 (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + UInt64.ofNat off) =
      cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat off) := by
  rw [← memReadU64_eq_readU64]
  apply memReadU64_eq_of_8bytes_ptrs
  intro k hk
  have hD : (resolved[i]'hi).dataPtr + UInt64.ofNat off + UInt64.ofNat k =
      (resolved[i]'hi).dataPtr + UInt64.ofNat (off + k) := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hS : AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat off + UInt64.ofNat k =
      AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat (off + k) := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rw [hD, hS]
  exact commitCpiCalleeWritable_data_byte origMem inv cs' hRes hi (off + k) hNonDup hW hOwn hNW (by omega)
    (hSelfLam k hk) (fun j hj hlt hnd hWJ => hLater j hj hlt hnd hWJ k hk)

private theorem commitCpiCalleeWritableGo_lamports_u64 (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (allSpecs : List SerializedAccSpec) (cs' : SvmState) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8) (i : Nat) (hi : i < infos.length) (hs : i < specsTail.length),
      (specsTail[i]'hs).isDup = false →
      cpiMetaAllowsWrite origMem inv (infos[i]'hi) = true →
      memEq32 origMem (infos[i]'hi).ownerPtr inv.progKeyPtr = true →
      (infos[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64 →
      (∀ (j : Nat) (hj : j < infos.length) (hjs : j < specsTail.length), i < j →
        (specsTail[j]'hjs).isDup = false →
        cpiMetaAllowsWrite origMem inv (infos[j]'hj) = true →
        ∀ k : Nat, k < 8 →
          ¬ inSpan (infos[j]'hj).lamportsPtr 8 ((infos[i]'hi).lamportsPtr + UInt64.ofNat k) ∧
          (memEq32 origMem (infos[j]'hj).ownerPtr inv.progKeyPtr = true →
            ¬ inSpanNat (infos[j]'hj).dataPtr (infos[j]'hj).dataLen.toNat ((infos[i]'hi).lamportsPtr + UInt64.ofNat k))) →
      memReadU64 (commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specsTail curMem) (infos[i]'hi).lamportsPtr =
        cs'.readU64 (accPtr ACC_MEM_LO allSpecs (idx + i) + ABI.accLamportsOffset) := by
  intro idx infos
  induction infos generalizing idx with
  | nil => intro _ _ i hi; simp at hi
  | cons info0 rest ih =>
    intro specsTail curMem i hi hs hNonDup hW hOwn hNW hLater
    cases specsTail with
    | nil => simp at hs
    | cons spec0 restSpecs =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero] at hNonDup hW hOwn hNW hLater ⊢
        unfold commitCpiCalleeWritableGo
        dsimp only
        simp only [hNonDup, Bool.false_eq_true, ↓reduceIte]
        have hRest : ∀ (idx' : Nat) (rs : List CpiAccountInfo) (ss : List SerializedAccSpec) (cm : UInt64 → UInt8),
            (∀ (j : Nat) (hj : j < rs.length) (hjs : j < ss.length),
              (ss[j]'hjs).isDup = false → cpiMetaAllowsWrite origMem inv (rs[j]'hj) = true →
              ∀ k : Nat, k < 8 →
                ¬ inSpan (rs[j]'hj).lamportsPtr 8 (info0.lamportsPtr + UInt64.ofNat k) ∧
                (memEq32 origMem (rs[j]'hj).ownerPtr inv.progKeyPtr = true →
                  ¬ inSpanNat (rs[j]'hj).dataPtr (rs[j]'hj).dataLen.toNat (info0.lamportsPtr + UInt64.ofNat k))) →
            memReadU64 (commitCpiCalleeWritableGo origMem inv allSpecs cs' idx' rs ss cm) info0.lamportsPtr =
              memReadU64 cm info0.lamportsPtr := by
          intro idx' rs
          induction rs generalizing idx' with
          | nil => intro ss cm _; cases ss <;> rfl
          | cons r0 rs' ihr =>
            intro ss cm hDisj
            cases ss with
            | nil => rfl
            | cons s0 ss' =>
              unfold commitCpiCalleeWritableGo; dsimp only
              rw [ihr (idx' + 1) ss' _ fun j hj hjs hnd hwr =>
                hDisj (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjs) hnd hwr]
              cases hs0 : s0.isDup with
              | true => rfl
              | false =>
                apply memReadU64_eq_of_8bytes; intro k hk
                have h0 := hDisj 0 (by simp) (by simp) hs0
                exact commitOneCpiAccount_outside origMem inv cs' _ r0 cm _
                  (fun hw hown => (h0 hw k hk).2 hown) (fun hw => (h0 hw k hk).1)
        rw [hRest (idx + 1) rest restSpecs _ fun j hj hjs hnd hwr =>
          hLater (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjs) (Nat.zero_lt_succ _) hnd hwr]
        unfold commitOneCpiAccount
        simp only [hW, hOwn, hNW, Bool.not_true, Bool.false_eq_true, Bool.true_or, Bool.true_and,
          decide_true, ↓reduceIte]
        exact memReadU64_writeU64_same _ info0.lamportsPtr _
      | succ i' =>
        have hi' : i' < rest.length := by simpa using hi
        have hs' : i' < restSpecs.length := by simpa using hs
        simp only [List.getElem_cons_succ] at hNonDup hW hOwn hNW hLater ⊢
        unfold commitCpiCalleeWritableGo
        dsimp only
        rw [show idx + (i' + 1) = idx + 1 + i' by omega]
        exact ih (idx + 1) restSpecs _ i' hi' hs' hNonDup hW hOwn hNW fun j hj hjs hlt hnd hWJ k hk =>
          hLater (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjs) (Nat.succ_lt_succ hlt) hnd hWJ k hk

/-- **Exact Lamports Readback for `commitCpiCalleeWritable`**:
    For any writable callee-owned non-duplicate resolved account `i < resolved.length` not
    overlapped by later non-duplicate writable accounts, `memReadU64 (commitCpiCalleeWritable ...)`
    equals `cs'.readU64 (accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset)`. -/
theorem commitCpiCalleeWritable_lamports_u64 (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) {resolved : List CpiAccountInfo}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    {i : Nat} (hi : i < resolved.length)
    (hNonDup : ((cpiCalleeAccSpecs origMem inv)[i]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hi)).isDup = false)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
    (hOwn : memEq32 origMem (resolved[i]'hi).ownerPtr inv.progKeyPtr = true)
    (hNW : (resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hLater : ∀ (j : Nat) (hj : j < resolved.length), i < j →
      ((cpiCalleeAccSpecs origMem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hj)).isDup = false →
      cpiMetaAllowsWrite origMem inv (resolved[j]'hj) = true →
      ∀ k : Nat, k < 8 →
        ¬ inSpan (resolved[j]'hj).lamportsPtr 8 ((resolved[i]'hi).lamportsPtr + UInt64.ofNat k) ∧
        (memEq32 origMem (resolved[j]'hj).ownerPtr inv.progKeyPtr = true →
          ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
              ((resolved[i]'hi).lamportsPtr + UInt64.ofNat k))) :
    memReadU64 (commitCpiCalleeWritable origMem inv cs') (resolved[i]'hi).lamportsPtr =
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accLamportsOffset) := by
  have hSpecOf : cpiCalleeAccSpecs origMem inv = cpiCalleeAccSpecsOf origMem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hs : i < (cpiCalleeAccSpecsOf origMem inv resolved).length := by
    rw [cpiCalleeAccSpecsOf_length]; exact hi
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  rw [hSpecOf]
  have h := commitCpiCalleeWritableGo_lamports_u64 origMem inv (cpiCalleeAccSpecsOf origMem inv resolved)
    cs' 0 resolved (cpiCalleeAccSpecsOf origMem inv resolved) origMem i hi hs
    (by simpa [hSpecOf] using hNonDup) hW hOwn hNW
    (fun j hj hjs hlt hnd => by simpa [hSpecOf] using hLater j hj hlt (by simpa [hSpecOf] using hnd))
  rw [Nat.zero_add] at h
  exact h

/-! ===========================================================================
    SECTION 3: CALLEE-LINKED `VerifyCpiHandler` & ZERO-ASSUMPTION BRIDGE
    =========================================================================== -/

theorem memEq32_iff_memReadPubkey (mem : UInt64 → UInt8) (p1 p2 : UInt64) :
    memEq32 mem p1 p2 = true ↔ memReadPubkey mem p1 = memReadPubkey mem p2 :=
  memEq32_iff_readPubkey { SvmState.empty with mem := mem } p1 p2

/-- Check one CPI `SolAccountMeta` against the corresponding `SolAccountInfo` at the same index:
    1. Exact pubkey match (`memEq32 mem info.keyPtr m.pubkeyPtr`).
    2. No writable privilege escalation (`!m.isWritable || info.isWritable`).
    3. No signer privilege escalation (`!m.isSigner || info.isSigner || cpiSignedBySeeds ...`). -/
def cpiMetaMatchesInfo (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (m : CpiAccountMeta) (info : CpiAccountInfo) : Bool :=
  memEq32 mem info.keyPtr m.pubkeyPtr &&
  (!m.isWritable || info.isWritable) &&
  (!m.isSigner || info.isSigner ||
    cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)

/-- Elementwise check that decoded `AccountMeta`s match `AccountInfo`s in exact order, keys,
    and privilege compatibility. -/
def cpiMetaListMatchesInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    List CpiAccountMeta → List CpiAccountInfo → Bool
  | [], [] => true
  | m :: ms, info :: infos =>
    cpiMetaMatchesInfo mem inv m info && cpiMetaListMatchesInfos mem inv ms infos
  | _, _ => false

/-- Positional CPI `AccountMeta` vs `AccountInfo` order, key, and privilege-compatibility check
    (kept for backwards compatibility with unique-key positional callers). -/
def cpiMetasMatchInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  if inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0) then false
  else if inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0) then false
  else
    let metas := decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat
    cpiMetaListMatchesInfos mem inv metas inv.infos

theorem cpiMetaListMatchesInfos_eq_true_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ (ms : List CpiAccountMeta) (infos : List CpiAccountInfo),
      cpiMetaListMatchesInfos mem inv ms infos = true ↔
        ms.length = infos.length ∧
        ∀ (i : Nat) (hm : i < ms.length) (hi : i < infos.length),
          cpiMetaMatchesInfo mem inv (ms[i]'hm) (infos[i]'hi) = true
  | [], [] => by simp [cpiMetaListMatchesInfos]
  | [], _ :: _ => by simp [cpiMetaListMatchesInfos]
  | _ :: _, [] => by simp [cpiMetaListMatchesInfos]
  | m :: ms, info :: infos => by
    have ih := cpiMetaListMatchesInfos_eq_true_iff mem inv ms infos
    unfold cpiMetaListMatchesInfos
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hHead, hLen, hTail⟩
      refine ⟨by simp [hLen], fun i hm hi => ?_⟩
      cases i with
      | zero => exact hHead
      | succ i' => exact hTail i' (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hLen, hAll⟩
      have hLen' : ms.length = infos.length := by simpa using hLen
      refine ⟨hAll 0 (by simp) (by simp), hLen', fun i hm hi =>
        hAll (i + 1) (Nat.succ_lt_succ hm) (Nat.succ_lt_succ hi)⟩

theorem cpiMetasMatchInfos_eq_true_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    cpiMetasMatchInfos mem inv = true ↔
      inv.seedsLen ≤ MAX_CPI_SIGNERS ∧
      (inv.seedsLen ≠ 0 → inv.seedsPtr ≠ 0) ∧
      inv.metasLen ≤ 255 ∧
      (inv.metasLen ≠ 0 → inv.metasPtr ≠ 0) ∧
      inv.metasLen.toNat = inv.infos.length ∧
      ∀ (i : Nat) (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
        (hi : i < inv.infos.length),
        cpiMetaMatchesInfo mem inv
          ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm)
          (inv.infos[i]'hi) = true := by
  unfold cpiMetasMatchInfos
  by_cases hSeed : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = true
  · simp only [hSeed, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hSeed
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2, _⟩
      rcases hSeed with hGt | ⟨hNe, hZero⟩
      · exact absurd (UInt64.not_lt.mpr h1) (by simpa [GT.gt] using hGt)
      · exact absurd hZero (h2 hNe)
  · simp only [hSeed, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
      not_or, not_and] at hSeed
    by_cases hMeta : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = true
    · simp only [hMeta, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hMeta
      constructor
      · intro h; cases h
      · rintro ⟨_, _, h3, h4, _⟩
        rcases hMeta with hGt | ⟨hNe, hZero⟩
        · exact absurd (UInt64.not_lt.mpr h3) (by simpa [GT.gt] using hGt)
        · exact absurd hZero (h4 hNe)
    · simp only [hMeta, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
        not_or, not_and] at hMeta
      rw [cpiMetaListMatchesInfos_eq_true_iff]
      rw (occs := .pos [1]) [decodeCpiMetas_length]
      have hSeedOk : inv.seedsLen ≤ MAX_CPI_SIGNERS ∧ (inv.seedsLen ≠ 0 → inv.seedsPtr ≠ 0) :=
        ⟨UInt64.not_lt.mp (by simpa [GT.gt] using hSeed.1), hSeed.2⟩
      have hMetaOk : inv.metasLen ≤ 255 ∧ (inv.metasLen ≠ 0 → inv.metasPtr ≠ 0) :=
        ⟨UInt64.not_lt.mp (by simpa [GT.gt] using hMeta.1), hMeta.2⟩
      exact ⟨fun h => ⟨hSeedOk.1, hSeedOk.2, hMetaOk.1, hMetaOk.2, h⟩, fun h => h.2.2.2.2⟩

/-- **Backwards Compatibility (`resolveCpiInfos_of_cpiMetasMatchInfos_of_nodup`)**:
    When `cpiMetasMatchInfos mem inv = true` and `inv.infos` has unique pubkeys, Agave
    key-resolution resolves identically to `inv.infos` in exact positional order. -/
theorem resolveCpiInfos_of_cpiMetasMatchInfos_of_nodup (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hMatch : cpiMetasMatchInfos mem inv = true)
    (hNd : (inv.infos.map (cpiInfoKey mem)).Nodup) :
    resolveCpiInfos mem inv = some inv.infos := by
  obtain ⟨_, _, _, _, hLen, hAll⟩ := (cpiMetasMatchInfos_eq_true_iff mem inv).mp hMatch
  have hDecLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = inv.infos.length := by
    rw [decodeCpiMetas_length, hLen]
  have hKeysEq : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) =
      inv.infos.map (cpiInfoKey mem) := by
    apply List.ext_getElem (by simp [hDecLen])
    intro i hm hi
    have hm' : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by simpa using hm
    have hi' : i < inv.infos.length := by simpa using hi
    have hPair := hAll i hm' hi'
    unfold cpiMetaMatchesInfo at hPair
    simp only [Bool.and_eq_true] at hPair
    simp only [List.getElem_map]
    exact ((memEq32_iff_memReadPubkey mem _ _).mp hPair.1.1).symm
  unfold resolveCpiInfos
  rw [hKeysEq]
  exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey mem) inv.infos hNd

/-- **Backwards Compatibility (`cpiMetasResolveOk_of_cpiMetasMatchInfos_of_nodup`)**:
    Every unique-key positional match under `cpiMetasMatchInfos` automatically satisfies
    Agave key resolution & privilege validation (`cpiMetasResolveOk mem inv = true`). -/
theorem cpiMetasResolveOk_of_cpiMetasMatchInfos_of_nodup (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hMatch : cpiMetasMatchInfos mem inv = true)
    (hNd : (inv.infos.map (cpiInfoKey mem)).Nodup) :
    cpiMetasResolveOk mem inv = true := by
  obtain ⟨hS1, hS2, hM1, hM2, hLen, hAll⟩ := (cpiMetasMatchInfos_eq_true_iff mem inv).mp hMatch
  have hRes := resolveCpiInfos_of_cpiMetasMatchInfos_of_nodup mem inv hMatch hNd
  refine (cpiMetasResolveOk_eq_true_iff mem inv).mpr ⟨hS1, hS2, hM1, hM2, inv.infos, hRes, ?_⟩
  intro i hm hi
  have hPair := hAll i hm hi
  unfold cpiMetaMatchesInfo at hPair
  simp only [Bool.and_eq_true] at hPair
  exact ⟨hPair.1.2, hPair.2⟩

/-- **Backwards Compatibility (`cpiCalleeAccSpecs_of_cpiMetasMatchInfos_of_nodup`)**:
    When `cpiMetasMatchInfos mem inv = true` and `inv.infos` has unique pubkeys,
    `cpiCalleeAccSpecs mem inv` equals `inv.infos.map (cpiCalleeAccSpec mem inv)`. -/
theorem cpiCalleeAccSpecs_of_cpiMetasMatchInfos_of_nodup (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hMatch : cpiMetasMatchInfos mem inv = true)
    (hNd : (inv.infos.map (cpiInfoKey mem)).Nodup) :
    cpiCalleeAccSpecs mem inv = inv.infos.map (cpiCalleeAccSpec mem inv) := by
  have hRes := resolveCpiInfos_of_cpiMetasMatchInfos_of_nodup mem inv hMatch hNd
  unfold cpiCalleeAccSpecs
  rw [hRes]
  exact cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv inv.infos hNd

/-- When `cpiMetasMatchInfos mem inv = true`, the marshaled callee `SerializedAccSpec` list
    has the EXACT same pubkeys in the EXACT same order and count as `decodeCpiMetas`. -/
theorem cpiMetasMatchInfos_keys_eq (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hMatch : cpiMetasMatchInfos mem inv = true) :
    (cpiCalleeAccSpecs mem inv).map (·.key) =
      (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (fun m => memReadPubkey mem m.pubkeyPtr) := by
  obtain ⟨_, _, _, _, hLen, hAll⟩ := (cpiMetasMatchInfos_eq_true_iff mem inv).mp hMatch
  have hDecLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = inv.infos.length := by
    rw [decodeCpiMetas_length, hLen]
  cases hRes : resolveCpiInfos mem inv with
  | some resolved => exact cpiCalleeAccSpecs_keys_eq hRes
  | none =>
    exfalso
    obtain ⟨m, hmMem, hMiss⟩ := (resolveCpiInfos_none_iff_exists_missing mem inv).mp hRes
    obtain ⟨i, hm, rfl⟩ := List.mem_iff_getElem.mp hmMem
    have hi : i < inv.infos.length := by omega
    have hPair := hAll i hm hi
    unfold cpiMetaMatchesInfo at hPair
    simp only [Bool.and_eq_true] at hPair
    exact hMiss (inv.infos[i]'hi) (List.getElem_mem hi) ((memEq32_iff_memReadPubkey mem _ _).mp hPair.1.1)

/-- Validate canonical slots before making any caller memory or return data visible. -/
def cpiCalleeHasIllegalDebit (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) : Bool :=
  match resolveCpiInfos mem inv with
  | none => false
  | some infos =>
    let specs := cpiCalleeAccSpecsOf mem inv infos
    (infos.zip specs).zipIdx.any fun ((info, spec), idx) =>
      !spec.isDup && !memEq32 mem info.ownerPtr inv.progKeyPtr &&
        decide ((cs'.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accLamportsOffset)).toNat <
          (memReadU64 mem info.lamportsPtr).toNat)

/-- CPI status, proposed caller memory, and optional return data produced by one evaluation. -/
abbrev VerifyCpiFullHandler :=
  (UInt64 → UInt8) → CpiInvocation →
    (UInt64 × (UInt64 → UInt8)) × Option (List UInt8 × List UInt8)

private def runCalleeLinkedCpi (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (prepare : SvmState → SvmState) (fallback : VerifyCpiFullHandler) : VerifyCpiFullHandler :=
  fun mem inv =>
    if isProgInvBool calleeProgId mem inv then
      let rejected := ((1, mem), none)
      if !cpiMetasResolveOk mem inv then rejected
      else
        match marshalCpiCalleeState calleeProgId mem inv with
        | none => rejected
        | some cs =>
          match calleeEntry (prepare cs) with
          | .ok rc cs' =>
            if rc == 0 && !cpiCalleeHasIllegalDebit mem inv cs' then
              let ret := if cs'.returnData.isEmpty then none
                else some (cs'.returnDataProgramId, cs'.returnData)
              ((0, commitCpiCalleeWritable mem inv cs'), ret)
            else rejected
          | .err _ _ => rejected
    else fallback mem inv

/-- Supply the caller's transaction sysvars to an already-marshaled callee state. -/
def mkCalleeState (caller cs : SvmState) : SvmState :=
  { cs with
    slot := caller.slot
    epochStartTimestamp := caller.epochStartTimestamp
    epoch := caller.epoch
    leaderScheduleEpoch := caller.leaderScheduleEpoch
    unixTimestamp := caller.unixTimestamp
    rent := caller.rent }

/-- Run a linked CPI with Clock and Rent supplied by the trusted caller state.
    The callee has its own memory, program ID, and return-data buffer. -/
def calleeLinkedCpiFullHandler (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (caller : SvmState) (fallback : VerifyCpiFullHandler) : VerifyCpiFullHandler :=
  runCalleeLinkedCpi calleeProgId calleeEntry (mkCalleeState caller) fallback

/-- Install the linked callee for the caller's current transaction, capturing its Clock and Rent.
    Both legacy syscall hooks project the same deterministic result. -/
def withCalleeLinkedCpi (caller : SvmState) (calleeProgId : Pubkey)
    (calleeEntry : SolanaM UInt64) : SvmState :=
  let handler := calleeLinkedCpiFullHandler calleeProgId calleeEntry caller fun mem inv =>
    (caller.cpiHandler mem inv, caller.cpiReturnDataHandler mem inv)
  { caller with
    cpiHandler := fun mem inv => (handler mem inv).1
    cpiReturnDataHandler := fun mem inv => (handler mem inv).2 }

/-- Legacy memory-only handler. Use `withCalleeLinkedCpi` when caller sysvars are available. -/
def calleeLinkedCpiHandler (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (fallback : VerifyCpiHandler) : VerifyCpiHandler :=
  fun mem inv =>
    (runCalleeLinkedCpi calleeProgId calleeEntry id
      (fun m i => (fallback m i, none)) mem inv).1

/-- A debit of a foreign-owned canonical account rejects the whole linked CPI,
    including its proposed writes and return data. -/
theorem calleeLinked_illegal_debit_reverts
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (caller : SvmState) (fallback : VerifyCpiFullHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState)
    (hProg : isProgInv calleeProgId mem inv)
    (hMarshal : marshalCpiCalleeState calleeProgId mem inv = some cs)
    (hRun : calleeEntry (mkCalleeState caller cs) = .ok 0 cs')
    {infos : List CpiAccountInfo} {info : CpiAccountInfo} {spec : SerializedAccSpec} {idx : Nat}
    (hResolved : resolveCpiInfos mem inv = some infos)
    (hSlot : ((info, spec), idx) ∈ (infos.zip (cpiCalleeAccSpecsOf mem inv infos)).zipIdx)
    (hCanonical : spec.isDup = false)
    (hForeign : memEq32 mem info.ownerPtr inv.progKeyPtr = false)
    (hDebit : (cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv infos) idx +
      ABI.accLamportsOffset)).toNat < (memReadU64 mem info.lamportsPtr).toNat) :
    calleeLinkedCpiFullHandler calleeProgId calleeEntry caller fallback mem inv =
      ((1, mem), none) := by
  have hIllegal : cpiCalleeHasIllegalDebit mem inv cs' = true := by
    unfold cpiCalleeHasIllegalDebit
    rw [hResolved]
    exact List.any_eq_true.mpr ⟨_, hSlot, by simp [hCanonical, hForeign, hDebit]⟩
  simp [calleeLinkedCpiFullHandler, runCalleeLinkedCpi,
    (isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg, hMarshal, hRun, hIllegal]

/-- A linked-handler rejection propagates through the syscall with the whole caller state intact. -/
theorem calleeLinked_syscall_rejection_preserves_caller
    (caller : SvmState) (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (hReject :
      let inv := decodeCpiInvocation caller.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        caller.callerProgramId caller.txDataAllocated
      (calleeLinkedCpiFullHandler calleeProgId calleeEntry caller
        (fun mem i => (caller.cpiHandler mem i, caller.cpiReturnDataHandler mem i))
        caller.mem inv).1.1 = 1) :
    let s := withCalleeLinkedCpi caller calleeProgId calleeEntry
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 1 s := by
  let s := withCalleeLinkedCpi caller calleeProgId calleeEntry
  have hRc : (s.cpiHandler s.mem (decodeCpiInvocation s.mem
      ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated)).1 = 1 := hReject
  change sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 1 s
  unfold sysInvokeSignedC
  split
  · rfl
  dsimp only
  split
  · rfl
  rw [hRc]
  rfl

/-- Adapt a standard `SvmProgram` (`Ptr → SolanaM Unit`) into a `SolanaM UInt64` callee entrypoint
    reading its serialized input buffer at `ACC_MEM_LO`. -/
def calleeEntryOfProgram (prog : SvmProgram) : SolanaM UInt64 :=
  fun s =>
    match prog ACC_MEM_LO s with
    | .ok () s' => .ok 0 s'
    | .err c s' => .err c s'

theorem calleeEntryOfProgram_ok0_iff (prog : SvmProgram) (cs cs' : SvmState) :
    calleeEntryOfProgram prog cs = .ok 0 cs' ↔ prog ACC_MEM_LO cs = .ok () cs' := by
  unfold calleeEntryOfProgram
  cases h : prog ACC_MEM_LO cs with
  | ok u st =>
    cases u
    simp
  | err c st => simp

/-- Convenience alias: callee-linked `VerifyCpiHandler` directly from a `SvmProgram`. -/
def calleeLinkedProgramCpiHandler (calleeProgId : Pubkey) (calleeProg : SvmProgram)
    (fallback : VerifyCpiHandler) : VerifyCpiHandler :=
  calleeLinkedCpiHandler calleeProgId (calleeEntryOfProgram calleeProg) fallback

/-- Legacy return-data projection, with the same acceptance checks as the memory handler. -/
def calleeLinkedCpiReturnDataHandler (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (fallbackRet : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) :
    (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8) :=
  fun mem inv =>
    (runCalleeLinkedCpi calleeProgId calleeEntry id
      (fun m i => ((0, m), fallbackRet m i)) mem inv).2

/-- **THEOREM 1 (`calleeLinkedCpiHandler_fallback`)**:
    When `inv` does NOT target `calleeProgId`, `calleeLinkedCpiHandler` delegates identically to `fallback`. -/
theorem calleeLinkedCpiHandler_fallback
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hNot : ¬ isProgInv calleeProgId mem inv) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = fallback mem inv := by
  unfold calleeLinkedCpiHandler runCalleeLinkedCpi
  rw [(isProgInvBool_eq_false_iff calleeProgId mem inv).mpr hNot]
  rfl

/-- **THEOREM 2 (`calleeLinkedCpiHandler_callee_ok`)**:
    Whenever `calleeLinkedCpiHandler` succeeds with `(0, proposedMem)` on an invocation targeting
    `calleeProgId`, there exist marshaled pre-state `cs` (satisfying `ValidSerializedInput`) and
    callee post-state `cs'` such that `calleeEntry cs = .ok 0 cs'` and
    `proposedMem = commitCpiCalleeWritable mem inv cs'`! -/
theorem calleeLinkedCpiHandler_callee_ok
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (0, proposedMem)) :
    ∃ cs cs',
      marshalCpiCalleeState calleeProgId mem inv = some cs ∧
      calleeEntry cs = .ok 0 cs' ∧
      proposedMem = commitCpiCalleeWritable mem inv cs' := by
  unfold calleeLinkedCpiHandler runCalleeLinkedCpi at hOk
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg] at hOk
  simp only [↓reduceIte] at hOk
  cases hResOk : cpiMetasResolveOk mem inv with
  | false => simp [hResOk] at hOk
  | true =>
    simp only [hResOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hM : marshalCpiCalleeState calleeProgId mem inv with
    | none => rw [hM] at hOk; cases hOk
    | some cs =>
      rw [hM] at hOk
      simp only [id_eq] at hOk
      cases hRun : calleeEntry cs with
      | err c st => rw [hRun] at hOk; cases hOk
      | ok rc cs' =>
        rw [hRun] at hOk
        by_cases hrc : (rc == 0 && !cpiCalleeHasIllegalDebit mem inv cs') = true
        · simp only [hrc, ↓reduceIte, Prod.mk.injEq] at hOk
          have hrc0 : rc = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hrc).1
          subst hrc0
          exact ⟨cs, cs', rfl, hRun, hOk.2.symm⟩
        · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk

/-- Whenever `calleeLinkedCpiHandler` succeeds with `(0, proposedMem)` on `calleeProgId`,
    `cpiMetasResolveOk mem inv = true` holds and there exists a resolved `CpiAccountInfo` list
    whose keys (and `cpiCalleeAccSpecs` keys) match `decodeCpiMetas` in exact order and count! -/
theorem calleeLinkedCpiHandler_callee_ok_resolved
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (0, proposedMem)) :
    cpiMetasResolveOk mem inv = true ∧
    ∃ resolved,
      resolveCpiInfos mem inv = some resolved ∧
      resolved.map (cpiInfoKey mem) =
        (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) ∧
      (cpiCalleeAccSpecs mem inv).map (·.key) =
        (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) := by
  unfold calleeLinkedCpiHandler runCalleeLinkedCpi at hOk
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg] at hOk
  simp only [↓reduceIte] at hOk
  cases hResOk : cpiMetasResolveOk mem inv with
  | false => simp [hResOk] at hOk
  | true =>
    obtain ⟨_, _, _, _, resolved, hRes, _⟩ := (cpiMetasResolveOk_eq_true_iff mem inv).mp hResOk
    exact ⟨rfl, resolved, hRes, resolveCpiInfos_keys_eq hRes, cpiCalleeAccSpecs_keys_eq hRes⟩

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_callee_ok`, also returning `ValidSerializedInput`. -/
theorem calleeLinkedProgramCpiHandler_callee_ok
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (0, proposedMem)) :
    ∃ cs cs',
      marshalCpiCalleeState calleeProgId mem inv = some cs ∧
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen ∧
      calleeProg ACC_MEM_LO cs = .ok () cs' ∧
      proposedMem = commitCpiCalleeWritable mem inv cs' := by
  obtain ⟨cs, cs', hM, hRun, hMem⟩ :=
    calleeLinkedCpiHandler_callee_ok calleeProgId (calleeEntryOfProgram calleeProg) fallback
      mem proposedMem inv hProg hOk
  exact ⟨cs, cs', hM, marshalCpiCalleeState_valid_input hM,
    (calleeEntryOfProgram_ok0_iff calleeProg cs cs').mp hRun, hMem⟩

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_callee_ok_resolved`. -/
theorem calleeLinkedProgramCpiHandler_callee_ok_resolved
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (0, proposedMem)) :
    cpiMetasResolveOk mem inv = true ∧
    ∃ resolved,
      resolveCpiInfos mem inv = some resolved ∧
      resolved.map (cpiInfoKey mem) =
        (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) ∧
      (cpiCalleeAccSpecs mem inv).map (·.key) =
        (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) :=
  calleeLinkedCpiHandler_callee_ok_resolved calleeProgId (calleeEntryOfProgram calleeProg)
    fallback mem proposedMem inv hProg hOk

/-- Converse liveness theorem for `calleeLinkedCpiHandler` (proves non-vacuity when Agave key
    resolution & privilege checks pass!). -/
theorem calleeLinkedCpiHandler_callee_succeeds
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState)
    (hProg : isProgInv calleeProgId mem inv)
    (hResOk : cpiMetasResolveOk mem inv = true)
    (hM : marshalCpiCalleeState calleeProgId mem inv = some cs)
    (hRun : calleeEntry cs = .ok 0 cs')
    (hDebit : cpiCalleeHasIllegalDebit mem inv cs' = false) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv =
      (0, commitCpiCalleeWritable mem inv cs') := by
  unfold calleeLinkedCpiHandler runCalleeLinkedCpi
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg]
  simp [hResOk, hM, hRun, hDebit]

/-- Backwards-compatible positional liveness corollary for unique-key callers. -/
theorem calleeLinkedCpiHandler_callee_succeeds_of_positional
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState)
    (hProg : isProgInv calleeProgId mem inv)
    (hMatch : cpiMetasMatchInfos mem inv = true)
    (hNd : (inv.infos.map (cpiInfoKey mem)).Nodup)
    (hM : marshalCpiCalleeState calleeProgId mem inv = some cs)
    (hRun : calleeEntry cs = .ok 0 cs')
    (hDebit : cpiCalleeHasIllegalDebit mem inv cs' = false) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv =
      (0, commitCpiCalleeWritable mem inv cs') :=
  calleeLinkedCpiHandler_callee_succeeds calleeProgId calleeEntry fallback mem inv cs cs' hProg
    (cpiMetasResolveOk_of_cpiMetasMatchInfos_of_nodup mem inv hMatch hNd) hM hRun hDebit

/-- **Fail-Closed Rejection Theorem**: whenever `cpiMetasResolveOk mem inv = false`,
    `calleeLinkedCpiHandler` rejects with `(1, mem)` without invoking `calleeEntry`. -/
theorem calleeLinkedCpiHandler_rejects_of_resolve_fail
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hFail : cpiMetasResolveOk mem inv = false) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  unfold calleeLinkedCpiHandler runCalleeLinkedCpi
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg]
  simp [hFail]

/-- **Agave `MissingAccount` Rejection (`calleeLinkedCpiHandler_rejects_of_missing_key`)**:
    If ANY decoded instruction `AccountMeta`'s pubkey is absent from `inv.infos`,
    `calleeLinkedCpiHandler` fails closed with `(1, mem)`. -/
theorem calleeLinkedCpiHandler_rejects_of_missing_key
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (m : CpiAccountMeta)
    (hm : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
    (hMissing : ∀ info ∈ inv.infos, memReadPubkey mem info.keyPtr ≠ memReadPubkey mem m.pubkeyPtr) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  apply calleeLinkedCpiHandler_rejects_of_resolve_fail calleeProgId calleeEntry fallback mem inv hProg
  cases hResOk : cpiMetasResolveOk mem inv with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, _, _, _, resolved, hRes, _⟩ := (cpiMetasResolveOk_eq_true_iff mem inv).mp hResOk
    have hNone : resolveCpiInfos mem inv = none :=
      (resolveCpiInfos_none_iff_exists_missing mem inv).mpr ⟨m, hm, hMissing⟩
    rw [hNone] at hRes; cases hRes

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_rejects_of_missing_key`. -/
theorem calleeLinkedProgramCpiHandler_rejects_of_missing_key
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (m : CpiAccountMeta)
    (hm : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
    (hMissing : ∀ info ∈ inv.infos, memReadPubkey mem info.keyPtr ≠ memReadPubkey mem m.pubkeyPtr) :
    calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (1, mem) :=
  calleeLinkedCpiHandler_rejects_of_missing_key calleeProgId (calleeEntryOfProgram calleeProg)
    fallback mem inv hProg m hm hMissing

/-- **Agave Writable Escalation Rejection (`calleeLinkedCpiHandler_rejects_of_writable_escalation`)**:
    If `m ∈ metas` requests `isWritable = true` while its resolved canonical `info` has
    `info.isWritable = false`, `calleeLinkedCpiHandler` fails closed with `(1, mem)`. -/
theorem calleeLinkedCpiHandler_rejects_of_writable_escalation
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (m : CpiAccountMeta) (info : CpiAccountInfo)
    (hm : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
    (hResolve : resolveCpiInfo mem inv m.pubkeyPtr = some info)
    (hMetaW : m.isWritable = true)
    (hInfoRo : info.isWritable = false) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  apply calleeLinkedCpiHandler_rejects_of_resolve_fail calleeProgId calleeEntry fallback mem inv hProg
  cases hResOk : cpiMetasResolveOk mem inv with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, _, _, _, resolved, hRes, hPriv⟩ := (cpiMetasResolveOk_eq_true_iff mem inv).mp hResOk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hr : i < resolved.length := by
      rw [resolveCpiInfos_length hRes, ← decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat]
      exact hi
    have hEq := resolveCpiInfos_getElem hRes hi hr
    rw [hResolve, Option.some.injEq] at hEq
    have hW := (hPriv i hi hr).1
    rw [← hEq, hMetaW, hInfoRo] at hW
    cases hW

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_rejects_of_writable_escalation`. -/
theorem calleeLinkedProgramCpiHandler_rejects_of_writable_escalation
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (m : CpiAccountMeta) (info : CpiAccountInfo)
    (hm : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
    (hResolve : resolveCpiInfo mem inv m.pubkeyPtr = some info)
    (hMetaW : m.isWritable = true)
    (hInfoRo : info.isWritable = false) :
    calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (1, mem) :=
  calleeLinkedCpiHandler_rejects_of_writable_escalation calleeProgId (calleeEntryOfProgram calleeProg)
    fallback mem inv hProg m info hm hResolve hMetaW hInfoRo

/-- **Agave Signer Escalation Rejection (`calleeLinkedCpiHandler_rejects_of_signer_escalation`)**:
    If `m ∈ metas` requests `isSigner = true` while its resolved canonical `info` has
    `info.isSigner = false` and no valid PDA signer seeds authorize `info.keyPtr`,
    `calleeLinkedCpiHandler` fails closed with `(1, mem)`. -/
theorem calleeLinkedCpiHandler_rejects_of_signer_escalation
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (m : CpiAccountMeta) (info : CpiAccountInfo)
    (hm : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
    (hResolve : resolveCpiInfo mem inv m.pubkeyPtr = some info)
    (hMetaS : m.isSigner = true)
    (hInfoNoS : info.isSigner = false)
    (hNoPda : cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = false) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  apply calleeLinkedCpiHandler_rejects_of_resolve_fail calleeProgId calleeEntry fallback mem inv hProg
  cases hResOk : cpiMetasResolveOk mem inv with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, _, _, _, resolved, hRes, hPriv⟩ := (cpiMetasResolveOk_eq_true_iff mem inv).mp hResOk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hr : i < resolved.length := by
      rw [resolveCpiInfos_length hRes, ← decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat]
      exact hi
    have hEq := resolveCpiInfos_getElem hRes hi hr
    rw [hResolve, Option.some.injEq] at hEq
    have hS := (hPriv i hi hr).2
    rw [← hEq, hMetaS, hInfoNoS, hNoPda] at hS
    cases hS

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_rejects_of_signer_escalation`. -/
theorem calleeLinkedProgramCpiHandler_rejects_of_signer_escalation
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (m : CpiAccountMeta) (info : CpiAccountInfo)
    (hm : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
    (hResolve : resolveCpiInfo mem inv m.pubkeyPtr = some info)
    (hMetaS : m.isSigner = true)
    (hInfoNoS : info.isSigner = false)
    (hNoPda : cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = false) :
    calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (1, mem) :=
  calleeLinkedCpiHandler_rejects_of_signer_escalation calleeProgId (calleeEntryOfProgram calleeProg)
    fallback mem inv hProg m info hm hResolve hMetaS hInfoNoS hNoPda

/-! #### 3.1 Unique-Key Permutation & Extra-Unused-Info Invariance -/

private theorem cpiMetaAllowsSign_congr (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId) :
    cpiMetaAllowsSign mem inv₂ = cpiMetaAllowsSign mem inv₁ := by
  funext info
  unfold cpiMetaAllowsSign
  rw [hMetasPtr, hMetasLen, hSeedsPtr, hSeedsLen, hCaller]

private theorem cpiMetaAllowsWrite_congr (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen) :
    cpiMetaAllowsWrite mem inv₂ = cpiMetaAllowsWrite mem inv₁ := by
  funext info
  unfold cpiMetaAllowsWrite
  rw [hMetasPtr, hMetasLen]

private theorem cpiCalleeAccSpec_congr (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId) :
    cpiCalleeAccSpec mem inv₂ = cpiCalleeAccSpec mem inv₁ := by
  funext info
  unfold cpiCalleeAccSpec
  rw [cpiMetaAllowsSign_congr mem inv₁ inv₂ hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller,
      cpiMetaAllowsWrite_congr mem inv₁ inv₂ hMetasPtr hMetasLen]

private theorem cpiCalleeAccSpecsAux_congr (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId) :
    ∀ (seenRev : List Pubkey) (infos : List CpiAccountInfo),
      cpiCalleeAccSpecsAux mem inv₂ seenRev infos = cpiCalleeAccSpecsAux mem inv₁ seenRev infos := by
  intro seenRev infos
  induction infos generalizing seenRev with
  | nil => rfl
  | cons info rest ih =>
    unfold cpiCalleeAccSpecsAux
    dsimp only
    rw [cpiCalleeAccSpec_congr mem inv₁ inv₂ hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller,
        ih (cpiInfoKey mem info :: seenRev)]

theorem cpiCalleeAccSpecs_eq_of_subset_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    {resolved : List CpiAccountInfo}
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup) (hNd2 : (inv₂.infos.map (cpiInfoKey mem)).Nodup)
    (hSub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos)
    (hRes1 : resolveCpiInfos mem inv₁ = some resolved) :
    cpiCalleeAccSpecs mem inv₂ = cpiCalleeAccSpecs mem inv₁ := by
  have hRes2 := resolveCpiInfos_eq_of_subset_unique mem inv₁ inv₂ resolved
    hMetasPtr hMetasLen hNd1 hNd2 hSub hRes1
  unfold cpiCalleeAccSpecs cpiCalleeAccSpecsOf
  rw [hRes1, hRes2]
  exact cpiCalleeAccSpecsAux_congr mem inv₁ inv₂ hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller [] resolved

theorem marshalCpiCalleeStateWith_eq_of_subset_unique (calleeProgId : Pubkey)
    (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation) (innerCpi : VerifyCpiHandler)
    {resolved : List CpiAccountInfo}
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hDataLen : inv₂.dataLen = inv₁.dataLen) (hDataPtr : inv₂.dataPtr = inv₁.dataPtr)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hTxAlloc : inv₂.txDataAllocated = inv₁.txDataAllocated)
    (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup) (hNd2 : (inv₂.infos.map (cpiInfoKey mem)).Nodup)
    (hSub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos)
    (hRes1 : resolveCpiInfos mem inv₁ = some resolved) :
    marshalCpiCalleeStateWith calleeProgId mem inv₂ innerCpi =
      marshalCpiCalleeStateWith calleeProgId mem inv₁ innerCpi := by
  have hRes2 := resolveCpiInfos_eq_of_subset_unique mem inv₁ inv₂ resolved
    hMetasPtr hMetasLen hNd1 hNd2 hSub hRes1
  have hSpecsEq := cpiCalleeAccSpecs_eq_of_subset_unique mem inv₁ inv₂
    hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller hNd1 hNd2 hSub hRes1
  have hB : cpiCalleeMarshalBoundsBool mem inv₂ = cpiCalleeMarshalBoundsBool mem inv₁ := by
    unfold cpiCalleeMarshalBoundsBool
    rw [hRes1, hRes2, hSpecsEq, hDataLen]
  have hM : marshalCpiCalleeMem calleeProgId mem inv₂ = marshalCpiCalleeMem calleeProgId mem inv₁ := by
    funext addr
    unfold marshalCpiCalleeMem
    rw [hRes1, hRes2, hSpecsEq, hDataLen, hDataPtr]
  unfold marshalCpiCalleeStateWith
  rw [hB, hM, hTxAlloc]

theorem commitCpiCalleeWritable_eq_of_subset_unique (origMem : UInt64 → UInt8)
    (inv₁ inv₂ : CpiInvocation) (cs' : SvmState) {resolved : List CpiAccountInfo}
    (hProgKey : inv₂.progKeyPtr = inv₁.progKeyPtr)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hNd1 : (inv₁.infos.map (cpiInfoKey origMem)).Nodup) (hNd2 : (inv₂.infos.map (cpiInfoKey origMem)).Nodup)
    (hSub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos)
    (hRes1 : resolveCpiInfos origMem inv₁ = some resolved) :
    commitCpiCalleeWritable origMem inv₂ cs' = commitCpiCalleeWritable origMem inv₁ cs' := by
  have hRes2 := resolveCpiInfos_eq_of_subset_unique origMem inv₁ inv₂ resolved
    hMetasPtr hMetasLen hNd1 hNd2 hSub hRes1
  have hGo : ∀ (allSpecs : List SerializedAccSpec) (idx : Nat) (infos : List CpiAccountInfo)
      (specsTail : List SerializedAccSpec) (curMem : UInt64 → UInt8),
      commitCpiCalleeWritableGo origMem inv₂ allSpecs cs' idx infos specsTail curMem =
        commitCpiCalleeWritableGo origMem inv₁ allSpecs cs' idx infos specsTail curMem := by
    intro allSpecs idx infos
    induction infos generalizing idx with
    | nil => intro specsTail curMem; cases specsTail <;> rfl
    | cons info rest ih =>
      intro specsTail curMem
      cases specsTail with
      | nil => rfl
      | cons sp ss =>
        unfold commitCpiCalleeWritableGo
        have hOne : commitOneCpiAccount origMem inv₂ cs' (accPtr ACC_MEM_LO allSpecs idx) info curMem =
            commitOneCpiAccount origMem inv₁ cs' (accPtr ACC_MEM_LO allSpecs idx) info curMem := by
          unfold commitOneCpiAccount
          rw [cpiMetaAllowsWrite_congr origMem inv₁ inv₂ hMetasPtr hMetasLen, hProgKey]
        cases sp.isDup with
        | true => exact ih (idx + 1) ss curMem
        | false => dsimp only; rw [hOne]; exact ih (idx + 1) ss _
  unfold commitCpiCalleeWritable
  rw [hRes1, hRes2]
  dsimp only
  have hSpecAux : cpiCalleeAccSpecsOf origMem inv₂ resolved = cpiCalleeAccSpecsOf origMem inv₁ resolved :=
    cpiCalleeAccSpecsAux_congr origMem inv₁ inv₂ hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller [] resolved
  rw [hSpecAux]
  exact hGo _ 0 resolved _ origMem

/-- **Extra-Unused-Info Invariance (`calleeLinkedCpiHandler_eq_of_subset_unique`)**:
    Whenever `inv₁` succeeds resolution with unique-key `inv₁.infos`, extending `inv₁.infos`
    to any unique-key superset `inv₂.infos` (extra unused accounts!) yields IDENTICAL behavior
    from `calleeLinkedCpiHandler`! -/
theorem calleeLinkedCpiHandler_eq_of_subset_unique
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hProgKey : inv₂.progKeyPtr = inv₁.progKeyPtr)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hDataPtr : inv₂.dataPtr = inv₁.dataPtr) (hDataLen : inv₂.dataLen = inv₁.dataLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hTxAlloc : inv₂.txDataAllocated = inv₁.txDataAllocated)
    (hProg : isProgInv calleeProgId mem inv₁)
    (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup)
    (hNd2 : (inv₂.infos.map (cpiInfoKey mem)).Nodup)
    (hSub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos)
    (hOk1 : cpiMetasResolveOk mem inv₁ = true) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv₂ =
      calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv₁ := by
  have hProg2 : isProgInv calleeProgId mem inv₂ := by
    unfold isProgInv at hProg ⊢; rw [hProgKey]; exact hProg
  have hOk2 : cpiMetasResolveOk mem inv₂ = true :=
    cpiMetasResolveOk_of_subset_unique mem inv₁ inv₂ hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller
      hNd1 hNd2 hSub hOk1
  obtain ⟨_, _, _, _, resolved, hRes1, _⟩ := (cpiMetasResolveOk_eq_true_iff mem inv₁).mp hOk1
  have hMar := marshalCpiCalleeStateWith_eq_of_subset_unique calleeProgId mem inv₁ inv₂
    defaultCpiHandler hMetasPtr hMetasLen hDataLen hDataPtr hSeedsPtr hSeedsLen hCaller hTxAlloc
    hNd1 hNd2 hSub hRes1
  unfold calleeLinkedCpiHandler runCalleeLinkedCpi
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv₁).mpr hProg,
      (isProgInvBool_eq_true_iff calleeProgId mem inv₂).mpr hProg2,
      hOk1, hOk2]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold marshalCpiCalleeState
  rw [hMar]
  cases marshalCpiCalleeStateWith calleeProgId mem inv₁ defaultCpiHandler with
  | none => rfl
  | some cs =>
    simp only [id_eq]
    cases calleeEntry cs with
    | err _ _ => rfl
    | ok rc cs' =>
      have hRes2 := resolveCpiInfos_eq_of_subset_unique mem inv₁ inv₂ resolved
        hMetasPtr hMetasLen hNd1 hNd2 hSub hRes1
      have hSpecs := cpiCalleeAccSpecsAux_congr mem inv₁ inv₂ hMetasPtr hMetasLen
        hSeedsPtr hSeedsLen hCaller [] resolved
      simp only [cpiCalleeHasIllegalDebit, hRes1, hRes2, cpiCalleeAccSpecsOf, hSpecs, hProgKey]
      rw [commitCpiCalleeWritable_eq_of_subset_unique mem inv₁ inv₂ cs'
        hProgKey hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller hNd1 hNd2 hSub hRes1]
      rfl

/-- **Permutation Invariance (`calleeLinkedCpiHandler_eq_of_perm_unique`)**:
    Reordering unique-key `inv.infos` yields IDENTICAL `calleeLinkedCpiHandler` results
    (both on success and on fail-closed rejection)! -/
theorem calleeLinkedCpiHandler_eq_of_perm_unique
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hProgKey : inv₂.progKeyPtr = inv₁.progKeyPtr)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hDataPtr : inv₂.dataPtr = inv₁.dataPtr) (hDataLen : inv₂.dataLen = inv₁.dataLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hTxAlloc : inv₂.txDataAllocated = inv₁.txDataAllocated)
    (hProg : isProgInv calleeProgId mem inv₁)
    (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup)
    (hPerm : inv₁.infos.Perm inv₂.infos) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv₂ =
      calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv₁ := by
  have hProg2 : isProgInv calleeProgId mem inv₂ := by
    unfold isProgInv at hProg ⊢; rw [hProgKey]; exact hProg
  have hNd2 : (inv₂.infos.map (cpiInfoKey mem)).Nodup := (hPerm.map _).nodup_iff.mp hNd1
  cases hOk1 : cpiMetasResolveOk mem inv₁ with
  | true =>
    exact calleeLinkedCpiHandler_eq_of_subset_unique calleeProgId calleeEntry fallback mem inv₁ inv₂
      hProgKey hMetasPtr hMetasLen hDataPtr hDataLen hSeedsPtr hSeedsLen hCaller hTxAlloc hProg
      hNd1 hNd2 (fun _ hx => hPerm.mem_iff.mp hx) hOk1
  | false =>
    have hOk2 : cpiMetasResolveOk mem inv₂ = false := by
      cases h2 : cpiMetasResolveOk mem inv₂ with
      | false => rfl
      | true =>
        exfalso
        have h1 := cpiMetasResolveOk_of_perm_unique mem inv₂ inv₁ hMetasPtr.symm hMetasLen.symm
          hSeedsPtr.symm hSeedsLen.symm hCaller.symm hNd2 hPerm.symm h2
        rw [hOk1] at h1; cases h1
    rw [calleeLinkedCpiHandler_rejects_of_resolve_fail calleeProgId calleeEntry fallback mem inv₁ hProg hOk1,
        calleeLinkedCpiHandler_rejects_of_resolve_fail calleeProgId calleeEntry fallback mem inv₂ hProg2 hOk2]

/-! #### 3.2 Duplicate-Meta Canonicalization & First-Occurrence Writeback Soundness -/

/-- **Duplicate-Meta Canonicalization Theorem**:
    If `i < j` are both resolved metas with the same pubkey and `i` is its first occurrence,
    then `resolved[j] = resolved[i]`, slot `i` is non-duplicate, and slot `j` is an 8-byte
    duplicate alias pointing to `i`. -/
theorem cpiCalleeAccSpecs_dup_canonical {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo}
    (hRes : resolveCpiInfos mem inv = some resolved) (hLen : resolved.length ≤ 255)
    {i j : Nat} (hij : i < j) (hj : j < resolved.length)
    (hSameKey : cpiInfoKey mem (resolved[i]'(by omega)) = cpiInfoKey mem (resolved[j]'hj))
    (hFirst : ∀ (t : Nat) (ht : t < i),
      cpiInfoKey mem (resolved[t]'(by omega)) ≠ cpiInfoKey mem (resolved[i]'(by omega))) :
    resolved[j]'hj = resolved[i]'(by omega) ∧
    ((cpiCalleeAccSpecs mem inv)[i]'(by rw [cpiCalleeAccSpecs_length hRes]; omega)).isDup = false ∧
    ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hj)).isDup = true ∧
    ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hj)).dupIdx = UInt8.ofNat i ∧
    ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hj)).dupIdx ≠ ABI.nonDupMarker := by
  have hi : i < resolved.length := by omega
  have hmLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = resolved.length := by
    rw [← resolveCpiInfos_length hRes]; exact decodeCpiMetas_length _ _ _
  have hmI : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by omega
  have hmJ : j < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by omega
  have hKeysEq := resolveCpiInfos_keys_eq hRes
  have hMiEq : cpiMetaKey mem ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hmI) =
      cpiInfoKey mem (resolved[i]'hi) := by simpa [hi, hmI] using (congrArg (·[i]?) hKeysEq).symm
  have hMjEq : cpiMetaKey mem ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[j]'hmJ) =
      cpiInfoKey mem (resolved[j]'hj) := by simpa [hj, hmJ] using (congrArg (·[j]?) hKeysEq).symm
  have hInfoEq : resolved[j]'hj = resolved[i]'hi := by
    have h1 : resolveCpiInfo mem inv ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hmI).pubkeyPtr =
        resolveCpiInfo mem inv ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[j]'hmJ).pubkeyPtr := by
      unfold resolveCpiInfo; change resolveKey _ _ (cpiMetaKey mem _) = resolveKey _ _ (cpiMetaKey mem _)
      rw [hMiEq, hMjEq, hSameKey]
    rw [resolveCpiInfos_getElem hRes hmI hi, resolveCpiInfos_getElem hRes hmJ hj] at h1
    exact (Option.some.inj h1).symm
  have hNoneI : findKeyIdx (cpiInfoKey mem (resolved[i]'hi)) (List.take i (resolved.map (cpiInfoKey mem))) = none := by
    apply findKeyIdx_eq_none_of_forall_ne; intro pk hpk
    obtain ⟨t, ht, hAt⟩ := List.mem_iff_getElem.mp hpk
    rw [← hAt, List.getElem_take, List.getElem_map]
    exact hFirst t (by simp only [List.length_take, List.length_map] at ht; omega)
  have hSomeJ : findKeyIdx (cpiInfoKey mem (resolved[j]'hj)) (List.take j (resolved.map (cpiInfoKey mem))) = some i := by
    apply findKeyIdx_eq_some_of_first _ _ i (by simp; omega)
    · simp [List.getElem_take, hSameKey]
    · intro t ht; simp only [List.getElem_take, List.getElem_map]; rw [← hSameKey]; exact hFirst t ht
  have hSpecEq : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  refine ⟨hInfoEq, ?_, ?_, ?_, ?_⟩
  · simp only [hSpecEq]; rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hi, hNoneI]; rfl
  · simp only [hSpecEq]; rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hj, hSomeJ]
  · simp only [hSpecEq]; rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hj, hSomeJ]
  · simp only [hSpecEq]
    exact cpiCalleeAccSpecsOf_dupIdx_ne_marker mem inv resolved hLen _ (by
      rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hj, hSomeJ])

/-- **Marshaled Duplicate Alias Readback**:
    Under `cpiCalleeAccSpecs_dup_canonical`, the marshaled callee state `cs` holds `UInt8.ofNat i`
    at byte 0 of slot `j` (8-byte dup stub pointing to canonical slot `i`). -/
theorem marshalCpiCalleeState_dup_stub {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs)
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {i j : Nat} (hij : i < j) (hj : j < resolved.length)
    (hSameKey : cpiInfoKey mem (resolved[i]'(by omega)) = cpiInfoKey mem (resolved[j]'hj))
    (hFirst : ∀ (t : Nat) (ht : t < i),
      cpiInfoKey mem (resolved[t]'(by omega)) ≠ cpiInfoKey mem (resolved[i]'(by omega))) :
    cs.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) = UInt8.ofNat i ∧
    UInt8.ofNat i ≠ ABI.nonDupMarker := by
  obtain ⟨hB, _, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  simp only [CpiCalleeMarshalBounds, hRes] at hB
  have hCan := cpiCalleeAccSpecs_dup_canonical hRes hB.1 hij hj hSameKey hFirst
  have hv := marshalCpiCalleeState_valid_input h
  have hSlot := hv.slotsValid j (by rw [cpiCalleeAccSpecs_length hRes]; exact hj)
  unfold ValidAccSlot at hSlot
  rw [hCan.2.2.1, hCan.2.2.2.1] at hSlot
  simpa using hSlot

/-- **First-Occurrence Duplicate Writeback Soundness**:
    When `i` is the first occurrence of a writable callee-owned account that ALSO has later
    duplicate `AccountMeta` occurrences `j > i`, `commitCpiCalleeWritable` skips all duplicate
    alias slots and commits canonical slot `i`'s `UInt64` data and lamports ONCE! -/
theorem commitCpiCalleeWritable_dup_first_occ_sound (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) {resolved : List CpiAccountInfo}
    (hRes : resolveCpiInfos origMem inv = some resolved) (hLen : resolved.length ≤ 255)
    {i : Nat} (hi : i < resolved.length)
    (hFirst : ∀ (t : Nat) (ht : t < i),
      cpiInfoKey origMem (resolved[t]'(by omega)) ≠ cpiInfoKey origMem (resolved[i]'hi))
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
    (hOwn : memEq32 origMem (resolved[i]'hi).ownerPtr inv.progKeyPtr = true)
    (hDataNW : (resolved[i]'hi).dataPtr.toNat + (resolved[i]'hi).dataLen.toNat ≤ 2 ^ 64)
    (hLamNW : (resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    {off : Nat}
    (hSlotNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i)).toNat + off + 8 ≤ 2 ^ 64)
    (hoff : off + 8 ≤ (resolved[i]'hi).dataLen.toNat)
    (hSelfLam : ∀ k : Nat, k < 8 →
      ¬ inSpan (resolved[i]'hi).lamportsPtr 8 ((resolved[i]'hi).dataPtr + UInt64.ofNat (off + k)))
    (hDistinct : ∀ (j : Nat) (hj : j < resolved.length), i < j →
      cpiInfoKey origMem (resolved[j]'hj) ≠ cpiInfoKey origMem (resolved[i]'hi) →
      cpiMetaAllowsWrite origMem inv (resolved[j]'hj) = true →
      ∀ k : Nat, k < 8 →
        ¬ inSpan (resolved[j]'hj).lamportsPtr 8 ((resolved[i]'hi).dataPtr + UInt64.ofNat (off + k)) ∧
        ¬ inSpan (resolved[j]'hj).lamportsPtr 8 ((resolved[i]'hi).lamportsPtr + UInt64.ofNat k) ∧
        (memEq32 origMem (resolved[j]'hj).ownerPtr inv.progKeyPtr = true →
          ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
              ((resolved[i]'hi).dataPtr + UInt64.ofNat (off + k)) ∧
          ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
              ((resolved[i]'hi).lamportsPtr + UInt64.ofNat k))) :
    memReadU64 (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + UInt64.ofNat off) =
      cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat off) ∧
    memReadU64 (commitCpiCalleeWritable origMem inv cs') (resolved[i]'hi).lamportsPtr =
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accLamportsOffset) := by
  have hSpecOf : cpiCalleeAccSpecs origMem inv = cpiCalleeAccSpecsOf origMem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hNonDupI : ((cpiCalleeAccSpecs origMem inv)[i]'(by
      rw [cpiCalleeAccSpecs_length hRes]; exact hi)).isDup = false := by
    have hNone : findKeyIdx (cpiInfoKey origMem (resolved[i]'hi))
        (List.take i (resolved.map (cpiInfoKey origMem))) = none := by
      apply findKeyIdx_eq_none_of_forall_ne; intro pk hpk
      obtain ⟨t, ht, hAt⟩ := List.mem_iff_getElem.mp hpk
      rw [← hAt, List.getElem_take, List.getElem_map]
      exact hFirst t (by simp only [List.length_take, List.length_map] at ht; omega)
    simp only [hSpecOf]; rw [cpiCalleeAccSpecsOf_getElem origMem inv resolved hi, hNone]; rfl
  have hKeyNe : ∀ (j : Nat) (hj : j < resolved.length), i < j →
      ((cpiCalleeAccSpecs origMem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]; exact hj)).isDup = false →
      cpiInfoKey origMem (resolved[j]'hj) ≠ cpiInfoKey origMem (resolved[i]'hi) := by
    intro j hj hlt hndJ hSame
    have hCan := cpiCalleeAccSpecs_dup_canonical hRes hLen hlt hj hSame.symm hFirst
    rw [hCan.2.2.1] at hndJ; cases hndJ
  refine ⟨?_, ?_⟩
  · exact commitCpiCalleeWritable_data_u64 origMem inv cs' hRes hi off hNonDupI hW hOwn hDataNW
      hSlotNW hoff hSelfLam fun j hj hlt hndJ hWJ k hk =>
        ⟨(hDistinct j hj hlt (hKeyNe j hj hlt hndJ) hWJ k hk).1,
         fun hOwnJ => (hDistinct j hj hlt (hKeyNe j hj hlt hndJ) hWJ k hk).2.2 hOwnJ |>.1⟩
  · exact commitCpiCalleeWritable_lamports_u64 origMem inv cs' hRes hi hNonDupI hW hOwn hLamNW
      fun j hj hlt hndJ hWJ k hk =>
        ⟨(hDistinct j hj hlt (hKeyNe j hj hlt hndJ) hWJ k hk).2.1,
         fun hOwnJ => (hDistinct j hj hlt (hKeyNe j hj hlt hndJ) hWJ k hk).2.2 hOwnJ |>.2⟩

/-- **THEOREM 3a (`calleeLinkedCpiHandler_preserves_readonly`)**:
    When `calleeLinkedCpiHandler` succeeds on `calleeProgId`, EVERY address `x` outside all
    writable callee-owned `info.dataPtr[0..dataLen)` spans and all writable `info.lamportsPtr[0..8)`
    spans (in particular, all read-only accounts and all non-CPI accounts) is UNCHANGED! -/
theorem calleeLinkedCpiHandler_preserves_readonly
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (0, proposedMem))
    (x : UInt64)
    (hDataOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (hLamOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x) :
    proposedMem x = mem x := by
  obtain ⟨_, cs', _, _, rfl⟩ :=
    calleeLinkedCpiHandler_callee_ok calleeProgId calleeEntry fallback mem proposedMem inv hProg hOk
  exact commitCpiCalleeWritable_preserves_outside mem inv cs' x hDataOut hLamOut

/-- **THEOREM 3b (`calleeLinkedCpiHandler_satisfies_cpiPolicyAgave`)**:
    For ANY non-SPL, non-System `calleeProgId` and ANY `calleeEntry : SolanaM UInt64`, if
    `fallback` satisfies `CpiPolicyAgave callerProgId fallback` (e.g., `defaultCpiHandler`),
    then `calleeLinkedCpiHandler calleeProgId calleeEntry fallback` ALSO satisfies
    `CpiPolicyAgave callerProgId` unconditionally! -/
theorem calleeLinkedCpiHandler_satisfies_cpiPolicyAgave
    (callerProgId calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (fallback : VerifyCpiHandler)
    (hNeSpl : calleeProgId ≠ splTokenProgId)
    (hNeSys : calleeProgId ≠ systemProgId)
    (hFallback : CpiPolicyAgave callerProgId fallback) :
    CpiPolicyAgave callerProgId (calleeLinkedCpiHandler calleeProgId calleeEntry fallback) := by
  constructor
  · -- Clause 1: agrees with `defaultCpiHandler` on SPL Token v1 and System Program
    intro mem inv hSplOrSys
    have hNotCallee : ¬ isProgInv calleeProgId mem inv := by
      rcases hSplOrSys with hSpl | hSys
      · intro hC; exact isProgInv_not_spl_of_ne hNeSpl hC hSpl
      · intro hC; exact isProgInv_not_sys_of_ne hNeSys hC hSys
    rw [calleeLinkedCpiHandler_fallback calleeProgId calleeEntry fallback mem inv hNotCallee]
    exact hFallback.1 mem inv hSplOrSys
  · -- Clause 2: Agave isolation on external callees (`¬ spl ∧ ¬ sys ∧ ¬ caller`)
    intro mem mem' inv hNotSpl hNotSys hNotCaller hOk
    by_cases hIsCallee : isProgInv calleeProgId mem inv
    · obtain ⟨_, cs', _, _, rfl⟩ :=
        calleeLinkedCpiHandler_callee_ok calleeProgId calleeEntry fallback mem mem' inv hIsCallee hOk
      refine ⟨?_, ?_, ?_⟩
      · -- 2a: Frame outside writable callee-owned data+realloc, writable lamports, dataLen, owner
        intro x hND hNL _ _
        exact commitCpiCalleeWritable_preserves_outside mem inv cs' x
          (fun info hIn hW hOwn hin =>
            hND info hIn hW hOwn ⟨hin.1, Nat.lt_of_lt_of_le hin.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩)
          hNL
      · -- 2b: Non-decreasing lamports on writable non-callee-owned infos
        intro info _ hW hNotOwn hDisjOwn hDisjOther hSameNotOwn
        unfold commitCpiCalleeWritable
        cases hRes : resolveCpiInfos mem inv with
        | none => simp
        | some resolved =>
          have hSub := resolveCpiInfos_mem_subset hRes
          exact commitCpiCalleeWritableGo_lamports_non_decreasing mem inv
            (cpiCalleeAccSpecsOf mem inv resolved) cs' info.lamportsPtr 0 resolved
            (cpiCalleeAccSpecsOf mem inv resolved) mem (Nat.le_refl _)
            (fun info' hIn' hW' hOwn' k hk hin =>
              (hDisjOwn info' (hSub info' hIn') hW' hOwn' k hk).1
                ⟨hin.1, Nat.lt_of_lt_of_le hin.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩)
            (fun info' hIn' => hDisjOther info' (hSub info' hIn'))
            (fun info' hIn' => hSameNotOwn info' (hSub info' hIn'))
      · -- 2c: Caller stack `< ACC_MEM_LO` untouched
        intro hAccLo x hxLt _
        exact commitCpiCalleeWritable_preserves_outside mem inv cs' x
          (fun info hIn _ _ hin => by
            have := (hAccLo info hIn).2.1; unfold inSpanNat at hin; omega)
          (fun info hIn _ hin => by
            have := (hAccLo info hIn).1; unfold inSpan at hin; omega)
    · rw [calleeLinkedCpiHandler_fallback calleeProgId calleeEntry fallback mem inv hIsCallee] at hOk
      exact hFallback.2 mem mem' inv hNotSpl hNotSys hNotCaller hOk

/-- **THEOREM 3c (`calleeLinkedCpiHandler_satisfies_cpiPolicyAgaveStrict`)**:
    Because `cpiMetasResolveOk = cpiPrivilegesValid`, `calleeLinkedCpiHandler` ALSO preserves
    `CpiPolicyAgaveStrict` (Agave C8 privilege-escalation rejection) whenever `fallback` does! -/
theorem calleeLinkedCpiHandler_satisfies_cpiPolicyAgaveStrict
    (callerProgId calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (fallback : VerifyCpiHandler)
    (hNeSpl : calleeProgId ≠ splTokenProgId)
    (hNeSys : calleeProgId ≠ systemProgId)
    (hFallback : CpiPolicyAgaveStrict callerProgId fallback) :
    CpiPolicyAgaveStrict callerProgId (calleeLinkedCpiHandler calleeProgId calleeEntry fallback) := by
  refine ⟨calleeLinkedCpiHandler_satisfies_cpiPolicyAgave callerProgId calleeProgId calleeEntry
    fallback hNeSpl hNeSys hFallback.1, ?_⟩
  intro mem inv hNotSpl hNotSys hPrivF
  by_cases hIsCallee : isProgInv calleeProgId mem inv
  · have hResF : cpiMetasResolveOk mem inv = false := hPrivF
    rw [calleeLinkedCpiHandler_rejects_of_resolve_fail calleeProgId calleeEntry fallback mem inv hIsCallee hResF]
    simp
  · rw [calleeLinkedCpiHandler_fallback calleeProgId calleeEntry fallback mem inv hIsCallee]
    exact hFallback.2 mem inv hNotSpl hNotSys hPrivF

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_satisfies_cpiPolicyAgave`. -/
theorem calleeLinkedProgramCpiHandler_satisfies_cpiPolicyAgave
    (callerProgId calleeProgId : Pubkey) (calleeProg : SvmProgram)
    (fallback : VerifyCpiHandler)
    (hNeSpl : calleeProgId ≠ splTokenProgId)
    (hNeSys : calleeProgId ≠ systemProgId)
    (hFallback : CpiPolicyAgave callerProgId fallback) :
    CpiPolicyAgave callerProgId (calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback) :=
  calleeLinkedCpiHandler_satisfies_cpiPolicyAgave callerProgId calleeProgId
    (calleeEntryOfProgram calleeProg) fallback hNeSpl hNeSys hFallback

/-- **THEOREM 4 (`calleeLinked_contract_from_spec` — ZERO Assumed CPI Contracts!)**:
    Generic bridge theorem: ANY caller-level CPI postcondition `Post mem proposedMem inv` that
    follows from `calleeEntry`'s own proved `SolanaM` specification `CalleePost cs cs'`
    automatically holds for `calleeLinkedCpiHandler` with ZERO assumed CPI contracts! -/
theorem calleeLinked_contract_from_spec
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (Pre : (UInt64 → UInt8) → CpiInvocation → Prop)
    (CalleePost : SvmState → SvmState → Prop)
    (Post : (UInt64 → UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop)
    (hCalleeSpec : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      calleeEntry cs = .ok 0 cs' →
      CalleePost cs cs')
    (hBridge : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      CalleePost cs cs' →
      Post mem (commitCpiCalleeWritable mem inv cs') inv)
    {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isProgInv calleeProgId mem inv)
    (hPre : Pre mem inv)
    (hOk : calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (0, proposedMem)) :
    Post mem proposedMem inv := by
  obtain ⟨cs, cs', hM, hRun, rfl⟩ :=
    calleeLinkedCpiHandler_callee_ok calleeProgId calleeEntry fallback mem proposedMem inv hProg hOk
  have hv := marshalCpiCalleeState_valid_input hM
  exact hBridge mem inv cs cs' hProg hPre hM hv (hCalleeSpec mem inv cs cs' hProg hPre hM hv hRun)

/-- `SvmProgram` specialization of `calleeLinked_contract_from_spec`. -/
theorem calleeLinkedProgram_contract_from_spec
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (Pre : (UInt64 → UInt8) → CpiInvocation → Prop)
    (CalleePost : SvmState → SvmState → Prop)
    (Post : (UInt64 → UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop)
    (hCalleeSpec : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      calleeProg ACC_MEM_LO cs = .ok () cs' →
      CalleePost cs cs')
    (hBridge : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      CalleePost cs cs' →
      Post mem (commitCpiCalleeWritable mem inv cs') inv)
    {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isProgInv calleeProgId mem inv)
    (hPre : Pre mem inv)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (0, proposedMem)) :
    Post mem proposedMem inv :=
  calleeLinked_contract_from_spec calleeProgId (calleeEntryOfProgram calleeProg) fallback
    Pre CalleePost Post
    (fun mem inv cs cs' hP hPr hM hv hRun =>
      hCalleeSpec mem inv cs cs' hP hPr hM hv ((calleeEntryOfProgram_ok0_iff calleeProg cs cs').mp hRun))
    hBridge hProg hPre hOk

/-- Direct `sysInvokeSignedC`-level callee-contract lift: combines `sysInvokeSignedC_ok0_elim`
    with `calleeLinked_contract_from_spec` in a single call. -/
theorem sysInvokeSignedC_calleeLinked_contract
    {calleeProgId : Pubkey} {calleeEntry : SolanaM UInt64} {fallback : VerifyCpiHandler}
    {Pre : (UInt64 → UInt8) → CpiInvocation → Prop}
    {CalleePost : SvmState → SvmState → Prop}
    {Post : (UInt64 → UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop}
    (hCalleeSpec : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      calleeEntry cs = .ok 0 cs' →
      CalleePost cs cs')
    (hBridge : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      CalleePost cs cs' →
      Post mem (commitCpiCalleeWritable mem inv cs') inv)
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    (hCpi : s.cpiHandler = calleeLinkedCpiHandler calleeProgId calleeEntry fallback)
    (hSys : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hProg : isProgInv calleeProgId s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated))
    (hPre : Pre s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated)) :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated
    ∃ proposedMem,
      Post s.mem proposedMem inv ∧
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable s.mem proposedMem inv a then proposedMem a else s.mem a) := by
  obtain ⟨_, _, _, proposedMem, hCall, hSp, hH, hPid, hSl, hMem⟩ :=
    sysInvokeSignedC_ok0_elim ixPtr infosPtr infosLen seedsPtr seedsLen s s' hSys
  rw [hCpi] at hCall
  exact ⟨proposedMem,
    calleeLinked_contract_from_spec calleeProgId calleeEntry fallback Pre CalleePost Post
      hCalleeSpec hBridge hProg hPre hCall,
    hSp, hH, hPid, hSl, hMem⟩

/-! ===========================================================================
    SECTION 4: GENERIC REUSABLE CPI CALL-SITE SPECS (1–4 ACCOUNTS)
    =========================================================================== -/

/-- Expected decoded `CpiAccountMeta` produced by `CPI.writeMeta _ acc w sg`. -/
def expectedCpiMeta (acc : AccountView) (w sg : UInt8) : CpiAccountMeta :=
  { pubkeyPtr  := AccountView.keyPtr acc
    isWritable := w != 0
    isSigner   := sg != 0 }

/-- Expected decoded `CpiAccountInfo` produced by `CPI.writeAccountInfo infoPtr acc` from state `s`. -/
def expectedCpiInfo (s : SvmState) (infoPtr : Ptr) (acc : AccountView) : CpiAccountInfo :=
  { infoPtr     := infoPtr
    keyPtr      := AccountView.keyPtr acc
    lamportsPtr := acc + ABI.accLamportsOffset
    dataLen     := s.readU64 (acc + ABI.accDataLenOffset)
    dataPtr     := AccountView.dataPtr acc
    ownerPtr    := AccountView.ownerPtr acc
    isSigner    := s.mem (acc + ABI.accIsSignerOffset) != 0
    isWritable  := s.mem (acc + ABI.accIsWritableOffset) != 0 }

/-- Write a list of `SolAccountMeta` entries at consecutive 16-byte offsets starting at `metasPtr`. -/
def writeMetasList (metasPtr : Ptr) : List (AccountView × UInt8 × UInt8) → SolanaM Unit
  | [] => pure ()
  | (acc, w, sg) :: rest => do
    CPI.writeMeta metasPtr acc w sg
    writeMetasList (metasPtr + 16) rest

/-- Write a list of `SolAccountInfo` entries at consecutive 56-byte offsets starting at `infosPtr`. -/
def writeInfosList (infosPtr : Ptr) : List AccountView → SolanaM Unit
  | [] => pure ()
  | acc :: rest => do
    CPI.writeAccountInfo infosPtr acc
    writeInfosList (infosPtr + 56) rest

/-- Expected `List CpiAccountMeta` decoded after `writeMetasList`. -/
def expectedCpiMetasList : List (AccountView × UInt8 × UInt8) → List CpiAccountMeta
  | [] => []
  | (acc, w, sg) :: rest => expectedCpiMeta acc w sg :: expectedCpiMetasList rest

/-- Expected `List CpiAccountInfo` decoded after `writeInfosList` from pre-state `s`. -/
def expectedCpiInfosList (s : SvmState) (infosPtr : Ptr) : List AccountView → List CpiAccountInfo
  | [] => []
  | acc :: rest => expectedCpiInfo s infosPtr acc :: expectedCpiInfosList s (infosPtr + 56) rest

theorem decodeCpiMetas_congr {m1 m2 : UInt64 → UInt8} :
    ∀ (p : Ptr) (n : Nat),
      p.toNat + 16 * n < 2 ^ 64 →
      (∀ x : UInt64, inSpanNat p (16 * n) x → m1 x = m2 x) →
      decodeCpiMetas m1 p n = decodeCpiMetas m2 p n := by
  intro p n
  induction n generalizing p with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hNW hEq
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hP16 : (p + 16).toNat = p.toNat + 16 := by rw [u64_add_toNat_noWrap (by rw [h16]; omega), h16]
    have hU64 : memReadU64 m1 p = memReadU64 m2 p := by
      apply memReadU64_eq_of_8bytes; intro j hj
      exact hEq (p + UInt64.ofNat j) ⟨by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega,
        by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega⟩
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h9 : (9 : UInt64).toNat = 9 := rfl
    have hB8 : m1 (p + 8) = m2 (p + 8) :=
      hEq (p + 8) ⟨by rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]; omega,
        by rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]; omega⟩
    have hB9 : m1 (p + 9) = m2 (p + 9) :=
      hEq (p + 9) ⟨by rw [u64_add_toNat_noWrap (by rw [h9]; omega), h9]; omega,
        by rw [u64_add_toNat_noWrap (by rw [h9]; omega), h9]; omega⟩
    unfold decodeCpiMetas
    rw [hU64, hB8, hB9, ih (p + 16) (by rw [hP16]; omega) fun x hx =>
      hEq x ⟨by unfold inSpanNat at hx; rw [hP16] at hx; omega,
        by unfold inSpanNat at hx; rw [hP16] at hx; omega⟩]

theorem decodeCpiInfos_congr {m1 m2 : UInt64 → UInt8} :
    ∀ (p : Ptr) (n : Nat),
      p.toNat + 56 * n < 2 ^ 64 →
      (∀ x : UInt64, inSpanNat p (56 * n) x → m1 x = m2 x) →
      decodeCpiInfos m1 p n = decodeCpiInfos m2 p n := by
  intro p n
  induction n generalizing p with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hNW hEq
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have hP56 : (p + 56).toNat = p.toNat + 56 := by rw [u64_add_toNat_noWrap (by rw [h56]; omega), h56]
    have hWord : ∀ c : UInt64, c.toNat + 8 ≤ 56 → memReadU64 m1 (p + c) = memReadU64 m2 (p + c) := by
      intro c hc
      have hPc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
      apply memReadU64_eq_of_8bytes; intro j hj
      exact hEq (p + c + UInt64.ofNat j)
        ⟨by rw [u64_add_ofNat_toNat_noWrap (by rw [hPc]; omega), hPc]; omega,
         by rw [u64_add_ofNat_toNat_noWrap (by rw [hPc]; omega), hPc]; omega⟩
    have hByte : ∀ c : UInt64, c.toNat < 56 → m1 (p + c) = m2 (p + c) := by
      intro c hc
      exact hEq (p + c)
        ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega,
         by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
    unfold decodeCpiInfos
    have hW0 : memReadU64 m1 p = memReadU64 m2 p := by simpa [u64_add_0] using hWord 0 (by decide)
    rw [hW0, hWord 8 (by decide), hWord 16 (by decide), hWord 24 (by decide), hWord 32 (by decide),
        hByte 48 (by decide), hByte 49 (by decide),
        ih (p + 56) (by rw [hP56]; omega) fun x hx =>
          hEq x ⟨by unfold inSpanNat at hx; rw [hP56] at hx; omega,
            by unfold inSpanNat at hx; rw [hP56] at hx; omega⟩]

/-- Exact spec & frame for `writeMetasList`. -/
theorem writeMetasList_ok_spec :
    ∀ (entries : List (AccountView × UInt8 × UInt8)) (metasPtr : Ptr) (s s' : SvmState),
      metasPtr.toNat + 16 * entries.length < 2 ^ 64 →
      writeMetasList metasPtr entries s = .ok () s' →
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.slot = s.slot ∧
      decodeCpiMetas s'.mem metasPtr entries.length = expectedCpiMetasList entries ∧
      (∀ x : UInt64, ¬ inSpanNat metasPtr (16 * entries.length) x → s'.mem x = s.mem x) := by
  intro entries
  induction entries with
  | nil =>
    intro metasPtr s s' _ h
    unfold writeMetasList at h
    rw [pure_ok_iff] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons entry rest ih =>
    rcases entry with ⟨acc, w, sg⟩
    intro metasPtr s s' hNW h
    unfold writeMetasList at h
    rcases (bind_ok_iff _ _ () s s').mp h with ⟨_, s1, h1, h2⟩
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hLen : (⟨acc, w, sg⟩ :: rest).length = rest.length + 1 := rfl
    have hP16 : (metasPtr + 16).toNat = metasPtr.toNat + 16 := by
      rw [u64_add_toNat_noWrap (by rw [h16]; simp only [hLen] at hNW; omega), h16]
    have hs1 := writeMeta_ok_spec metasPtr acc w sg s s1 (by simp only [hLen] at hNW; omega) h1
    have hSlot1 : s1.slot = s.slot := by
      unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h1
      simp only [Bind.bind, SolanaM.bind] at h1; cases h1; rfl
    have hs2 := ih (metasPtr + 16) s1 s' (by rw [hP16]; simp only [hLen] at hNW; omega) h2
    refine ⟨hs2.1.trans hs1.1, hs2.2.1.trans hs1.2.1, hs2.2.2.1.trans hs1.2.2.1,
      hs2.2.2.2.1.trans hs1.2.2.2.1, hs2.2.2.2.2.1.trans hSlot1, ?_, ?_⟩
    · rw [hLen]
      unfold decodeCpiMetas expectedCpiMetasList
      have hHead8 : memReadU64 s'.mem metasPtr = AccountView.keyPtr acc := by
        rw [← hs1.2.2.2.2.1, ← memReadU64_eq_readU64]
        apply memReadU64_eq_of_8bytes; intro j hj
        exact hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          rw [hP16, u64_add_ofNat_toNat_noWrap (by simp only [hLen] at hNW; omega)] at hin
          omega
      have hB8 : s'.mem (metasPtr + 8) = w := by
        rw [hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [hP16, u64_add_toNat_noWrap (by rw [h8]; simp only [hLen] at hNW; omega), h8] at hin
          omega]
        exact hs1.2.2.2.2.2.1
      have hB9 : s'.mem (metasPtr + 9) = sg := by
        rw [hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          have h9 : (9 : UInt64).toNat = 9 := rfl
          rw [hP16, u64_add_toNat_noWrap (by rw [h9]; simp only [hLen] at hNW; omega), h9] at hin
          omega]
        exact hs1.2.2.2.2.2.2.1
      rw [hHead8, hB8, hB9, hs2.2.2.2.2.2.1]; rfl
    · intro x hx
      rw [hs2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; rw [hP16] at hin; omega,
            by unfold inSpanNat at hin; rw [hP16] at hin; simp only [hLen]; omega⟩),
          hs1.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by simp only [hLen]; have := hin.2; omega⟩)]

/-- Exact spec & frame for `writeInfosList` when all accounts lie at `≥ ACC_MEM_LO` and
    `infosPtr + 56 * n ≤ ACC_MEM_LO` (stack-vs-account separation). -/
theorem writeInfosList_ok_spec :
    ∀ (accs : List AccountView) (infosPtr : Ptr) (s s' : SvmState),
      infosPtr.toNat + 56 * accs.length ≤ ACC_MEM_LO.toNat →
      (∀ acc ∈ accs, ACC_MEM_LO.toNat ≤ acc.toNat ∧ acc.toNat + 88 ≤ 2 ^ 64) →
      writeInfosList infosPtr accs s = .ok () s' →
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.slot = s.slot ∧
      decodeCpiInfos s'.mem infosPtr accs.length = expectedCpiInfosList s infosPtr accs ∧
      (∀ x : UInt64, ¬ inSpanNat infosPtr (56 * accs.length) x → s'.mem x = s.mem x) := by
  intro accs
  induction accs with
  | nil =>
    intro infosPtr s s' _ _ h
    unfold writeInfosList at h
    rw [pure_ok_iff] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons acc rest ih =>
    intro infosPtr s s' hLo hAccs h
    have hAccLoLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have hLen : (acc :: rest).length = rest.length + 1 := rfl
    have hP56 : (infosPtr + 56).toNat = infosPtr.toNat + 56 := by
      rw [u64_add_toNat_noWrap (by rw [h56]; simp only [hLen] at hLo; omega), h56]
    unfold writeInfosList at h
    rcases (bind_ok_iff _ _ () s s').mp h with ⟨_, s1, h1, h2⟩
    have hs1 := writeAccountInfo_ok_spec infosPtr acc s s1 (by simp only [hLen] at hLo; omega) h1
    have hSlot1 : s1.slot = s.slot := by
      unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64
        storeU8 rawStoreU8 at h1
      simp only [Bind.bind, SolanaM.bind] at h1; cases h1; rfl
    have hs2 := ih (infosPtr + 56) s1 s' (by rw [hP56]; simp only [hLen] at hLo; omega)
      (fun a ha => hAccs a (List.mem_cons_of_mem acc ha)) h2
    have hRestExp : expectedCpiInfosList s1 (infosPtr + 56) rest =
        expectedCpiInfosList s (infosPtr + 56) rest := by
      have hGen : ∀ (rs : List AccountView) (p : Ptr),
          (∀ a ∈ rs, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64) →
          expectedCpiInfosList s1 p rs = expectedCpiInfosList s p rs := by
        intro rs
        induction rs with
        | nil => intro _ _; rfl
        | cons r0 rs' ihr =>
          intro p hrs
          have hr0 := hrs r0 List.mem_cons_self
          have hOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx =>
            hs1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; simp only [hLen] at hLo; omega)
          have hDlenEq : s1.readU64 (r0 + ABI.accDataLenOffset) = s.readU64 (r0 + ABI.accDataLenOffset) := by
            have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
            have hR80 : (r0 + ABI.accDataLenOffset).toNat = r0.toNat + 80 := by
              rw [u64_add_toNat_noWrap (by rw [h80]; omega), h80]
            exact readU64_eq_of_memEqRange (by rw [hR80]; omega) fun x hx =>
              hOut x (by unfold inSpan at hx; rw [hR80] at hx; omega)
          have hSigEq : s1.mem (r0 + ABI.accIsSignerOffset) = s.mem (r0 + ABI.accIsSignerOffset) := by
            have h1o : ABI.accIsSignerOffset.toNat = 1 := rfl
            exact hOut _ (by rw [u64_add_toNat_noWrap (by rw [h1o]; omega), h1o]; omega)
          have hWrtEq : s1.mem (r0 + ABI.accIsWritableOffset) = s.mem (r0 + ABI.accIsWritableOffset) := by
            have h2o : ABI.accIsWritableOffset.toNat = 2 := rfl
            exact hOut _ (by rw [u64_add_toNat_noWrap (by rw [h2o]; omega), h2o]; omega)
          unfold expectedCpiInfosList expectedCpiInfo
          rw [hDlenEq, hSigEq, hWrtEq, ihr (p + 56) (fun a ha => hrs a (List.mem_cons_of_mem r0 ha))]
      exact hGen rest (infosPtr + 56) (fun a ha => hAccs a (List.mem_cons_of_mem acc ha))
    refine ⟨hs2.1.trans hs1.1, hs2.2.1.trans hs1.2.1, hs2.2.2.1.trans hs1.2.2.1,
      hs2.2.2.2.1.trans hs1.2.2.2.1, hs2.2.2.2.2.1.trans hSlot1, ?_, ?_⟩
    · rw [hLen]
      unfold decodeCpiInfos expectedCpiInfosList
      have hWord : ∀ c : UInt64, c.toNat + 8 ≤ 56 →
          memReadU64 s'.mem (infosPtr + c) = s1.readU64 (infosPtr + c) := by
        intro c hc
        rw [← memReadU64_eq_readU64]
        have hPc : (infosPtr + c).toNat = infosPtr.toNat + c.toNat :=
          u64_add_toNat_noWrap (by simp only [hLen] at hLo; omega)
        apply memReadU64_eq_of_8bytes; intro j hj
        exact hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          rw [hP56, u64_add_ofNat_toNat_noWrap (by rw [hPc]; simp only [hLen] at hLo; omega), hPc] at hin
          omega
      have hByte : ∀ c : UInt64, c.toNat < 56 → s'.mem (infosPtr + c) = s1.mem (infosPtr + c) := by
        intro c hc
        exact hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          rw [hP56, u64_add_toNat_noWrap (by simp only [hLen] at hLo; omega)] at hin; omega
      have hW0 : memReadU64 s'.mem infosPtr = s1.readU64 infosPtr := by
        simpa [u64_add_0] using hWord 0 (by decide)
      rw [hW0, hWord 8 (by decide), hWord 16 (by decide), hWord 24 (by decide), hWord 32 (by decide),
          hByte 48 (by decide), hByte 49 (by decide),
          hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1,
          hs1.2.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.2.2.1,
          hs2.2.2.2.2.2.1, hRestExp]
      rfl
    · intro x hx
      rw [hs2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; rw [hP56] at hin; omega,
            by unfold inSpanNat at hin; rw [hP56] at hin; simp only [hLen]; omega⟩),
          hs1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by simp only [hLen]; have := hin.2; omega⟩)]

/-- Eliminate `let rc ← m; SolanaM.require (rc == 0) err` cleanly to `m s = .ok 0 s'`. -/
theorem cpi_require_rc0_elim {m : SolanaM UInt64} {err : UInt64 → UInt64} {s s' : SvmState}
    (h : (do let rc ← m; SolanaM.require (rc == 0) (err rc)) s = .ok () s') :
    m s = .ok 0 s' := by
  rcases (bind_ok_iff m _ () s s').mp h with ⟨rc, s1, hm, hreq⟩
  unfold SolanaM.require SolanaM.fail at hreq
  by_cases h0 : (rc == 0) = true
  · simp only [h0, ↓reduceIte, SolanaM.pure] at hreq
    cases hreq
    rw [beq_iff_eq.mp h0] at hm
    exact hm
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hreq
    cases hreq

/-- **MASTER GENERIC CPI CALL-SITE SPEC (`cpi_setup_and_invoke_spec`)**:
    Combines `writeMetasList`, `writeInfosList`, `CPI.writeInstruction`, and `sysInvokeSignedC_ok0_elim`
    into ONE reusable theorem for ANY number `n ≤ 255` of accounts!
    Eliminates all scratch-frame marshaling & read-over-write boilerplate at every CPI call site. -/
theorem cpi_setup_and_invoke_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (entries : List (AccountView × UInt8 × UInt8))
    (s0 s' : SvmState)
    (hLenLe : entries.length ≤ 255)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 16 * entries.length ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 56 * entries.length ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 16 * entries.length ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 * entries.length ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 16 * entries.length ≤ infosPtr.toNat ∨
      infosPtr.toNat + 56 * entries.length ≤ metasPtr.toNat)
    (hAccs : ∀ e ∈ entries, ACC_MEM_LO.toNat ≤ e.1.toNat ∧ e.1.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      writeMetasList metasPtr entries
      writeInfosList infosPtr (entries.map Prod.fst)
      CPI.writeInstruction ixPtr progKeyPtr metasPtr (UInt64.ofNat entries.length) dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr (UInt64.ofNat entries.length) seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr (UInt64.ofNat entries.length)
        seedsPtr seedsLen s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧
      sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧
      sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr (16 * entries.length) x →
        ¬ inSpanNat infosPtr (56 * entries.length) x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧
      inv.metasPtr = metasPtr ∧
      inv.metasLen = UInt64.ofNat entries.length ∧
      inv.dataPtr = dataPtr ∧
      inv.dataLen = dataLen ∧
      inv.seedsPtr = seedsPtr ∧
      inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr entries.length = expectedCpiMetasList entries ∧
      inv.infos = expectedCpiInfosList s0 infosPtr (entries.map Prod.fst) ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧
      s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧
      s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have hAccLoLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  rcases (bind_ok_iff _ _ 0 s0 s').mp hOk with ⟨_, s1, hMetas, hRest1⟩
  rcases (bind_ok_iff _ _ 0 s1 s').mp hRest1 with ⟨_, s2, hInfos, hRest2⟩
  rcases (bind_ok_iff _ _ 0 s2 s').mp hRest2 with ⟨_, sPre, hIx, hSys⟩
  have hm1 := writeMetasList_ok_spec entries metasPtr s0 s1 (by omega) hMetas
  have hMapLen : (entries.map Prod.fst).length = entries.length := List.length_map _
  have hm2 := writeInfosList_ok_spec (entries.map Prod.fst) infosPtr s1 s2
    (by rw [hMapLen]; exact hInfosLo)
    (fun a ha => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha; exact hAccs e he) hInfos
  have hm3 := writeInstruction_ok_spec ixPtr progKeyPtr metasPtr (UInt64.ofNat entries.length)
    dataPtr dataLen s2 sPre (by omega) hIx
  have hSlot3 : sPre.slot = s2.slot := by
    unfold CPI.writeInstruction storeU64 rawStoreU64 at hIx
    simp only [Bind.bind, SolanaM.bind] at hIx; cases hIx; rfl
  have hSpPre : sPre.stackSp = s0.stackSp := hm3.1.trans (hm2.1.trans hm1.1)
  have hCpiPre : sPre.cpiHandler = s0.cpiHandler := hm3.2.1.trans (hm2.2.1.trans hm1.2.1)
  have hPidPre : sPre.callerProgramId = s0.callerProgramId := hm3.2.2.1.trans (hm2.2.2.1.trans hm1.2.2.1)
  have hTxPre : sPre.txDataAllocated = s0.txDataAllocated := hm3.2.2.2.1.trans (hm2.2.2.2.1.trans hm1.2.2.2.1)
  have hSlotPre : sPre.slot = s0.slot := hSlot3.trans (hm2.2.2.2.2.1.trans hm1.2.2.2.2.1)
  have hFramePre : ∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr (16 * entries.length) x →
      ¬ inSpanNat infosPtr (56 * entries.length) x → sPre.mem x = s0.mem x := fun x h1 h2 h3 => by
    rw [hm3.2.2.2.2.2.2.2.2.2 x h1, hm2.2.2.2.2.2.2 x (by rw [hMapLen]; exact h3), hm1.2.2.2.2.2.2 x h2]
  have hLenNat : (UInt64.ofNat entries.length).toNat = entries.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hExpInfosEq : expectedCpiInfosList s1 infosPtr (entries.map Prod.fst) =
      expectedCpiInfosList s0 infosPtr (entries.map Prod.fst) := by
    have hGen : ∀ (rs : List AccountView) (p : Ptr),
        (∀ a ∈ rs, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64) →
        expectedCpiInfosList s1 p rs = expectedCpiInfosList s0 p rs := by
      intro rs
      induction rs with
      | nil => intro _ _; rfl
      | cons r0 rs' ihr =>
        intro p hrs
        have hr0 := hrs r0 List.mem_cons_self
        have hOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s0.mem x := fun x hx =>
          hm1.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
        have hDlenEq : s1.readU64 (r0 + ABI.accDataLenOffset) = s0.readU64 (r0 + ABI.accDataLenOffset) := by
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hR80 : (r0 + ABI.accDataLenOffset).toNat = r0.toNat + 80 := by
            rw [u64_add_toNat_noWrap (by rw [h80]; omega), h80]
          exact readU64_eq_of_memEqRange (by rw [hR80]; omega) fun x hx =>
            hOut x (by unfold inSpan at hx; rw [hR80] at hx; omega)
        have hSigEq : s1.mem (r0 + ABI.accIsSignerOffset) = s0.mem (r0 + ABI.accIsSignerOffset) := by
          have h1o : ABI.accIsSignerOffset.toNat = 1 := rfl
          exact hOut _ (by rw [u64_add_toNat_noWrap (by rw [h1o]; omega), h1o]; omega)
        have hWrtEq : s1.mem (r0 + ABI.accIsWritableOffset) = s0.mem (r0 + ABI.accIsWritableOffset) := by
          have h2o : ABI.accIsWritableOffset.toNat = 2 := rfl
          exact hOut _ (by rw [u64_add_toNat_noWrap (by rw [h2o]; omega), h2o]; omega)
        unfold expectedCpiInfosList expectedCpiInfo
        rw [hDlenEq, hSigEq, hWrtEq, ihr (p + 56) (fun a ha => hrs a (List.mem_cons_of_mem r0 ha))]
    exact hGen _ infosPtr (fun a ha => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha; exact hAccs e he)
  have hDecMetas : decodeCpiMetas sPre.mem metasPtr entries.length = expectedCpiMetasList entries := by
    rw [decodeCpiMetas_congr (m1 := sPre.mem) (m2 := s1.mem) metasPtr entries.length (by omega)
          fun x hx => by
            have hNotIx : ¬ inSpanNat ixPtr 40 x := fun hin => by
              unfold inSpanNat at hx hin; rcases hDisjIxMetas with h | h <;> omega
            have hNotInf : ¬ inSpanNat infosPtr (56 * entries.length) x := fun hin => by
              unfold inSpanNat at hx hin; rcases hDisjMetasInfos with h | h <;> omega
            rw [hm3.2.2.2.2.2.2.2.2.2 x hNotIx, hm2.2.2.2.2.2.2 x (by rw [hMapLen]; exact hNotInf)],
        hm1.2.2.2.2.2.1]
  have hDecInfos : decodeCpiInfos sPre.mem infosPtr entries.length =
      expectedCpiInfosList s0 infosPtr (entries.map Prod.fst) := by
    rw [decodeCpiInfos_congr (m1 := sPre.mem) (m2 := s2.mem) infosPtr entries.length (by omega)
          fun x hx => hm3.2.2.2.2.2.2.2.2.2 x fun hin => by
            unfold inSpanNat at hx hin; rcases hDisjIxInfos with h | h <;> omega,
        ← hMapLen, hm2.2.2.2.2.2.1, hExpInfosEq]
  obtain ⟨_, _, hPriv, proposedMem, hCall, hSp', hCpi', hPid', hSlot', hMem'⟩ :=
    sysInvokeSignedC_ok0_elim ixPtr infosPtr (UInt64.ofNat entries.length) seedsPtr seedsLen sPre s' hSys
  rw [hPidPre, hTxPre] at hPriv hCall hMem'
  rw [hCpiPre] at hCall hCpi'
  rw [hSpPre] at hSp'
  rw [hPidPre] at hPid'
  rw [hSlotPre] at hSlot'
  refine ⟨sPre, proposedMem, hSpPre, hCpiPre, hPidPre, hTxPre, hSlotPre, hFramePre,
    hm3.2.2.2.2.1, hm3.2.2.2.2.2.1, hm3.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.2.2.1,
    rfl, rfl, ?_, ?_, hPriv, hCall, hSp', hCpi', hPid', hSlot', hMem'⟩
  · dsimp only [decodeCpiInvocation]
    rw [memReadU64_eq_readU64, hm3.2.2.2.2.2.1]
    exact hDecMetas
  · dsimp only [decodeCpiInvocation]
    rw [hLenNat]
    exact hDecInfos

/-! #### 4.1 Concrete 1-, 2-, 3-, and 4-Account CPI Call-Site Helpers -/

private theorem writeMetasList_1 (p : Ptr) (a0 : AccountView) (w0 sg0 : UInt8) :
    writeMetasList p [(a0, w0, sg0)] = CPI.writeMeta p a0 w0 sg0 := by
  funext s
  unfold writeMetasList
  change (CPI.writeMeta p a0 w0 sg0 >>= fun _ => SolanaM.pure ()) s = _
  cases h : CPI.writeMeta p a0 w0 sg0 s with
  | ok u st => cases u; simp [Bind.bind, SolanaM.bind, SolanaM.pure, h]
  | err c st => simp [Bind.bind, SolanaM.bind, h]

private theorem writeMetasList_2 (p : Ptr) (a0 a1 : AccountView) (w0 sg0 w1 sg1 : UInt8) :
    writeMetasList p [(a0, w0, sg0), (a1, w1, sg1)] =
      (do CPI.writeMeta p a0 w0 sg0; CPI.writeMeta (p + 16) a1 w1 sg1) := by
  unfold writeMetasList
  rw [show writeMetasList (p + 16) [(a1, w1, sg1)] = CPI.writeMeta (p + 16) a1 w1 sg1 from
    writeMetasList_1 (p + 16) a1 w1 sg1]

private theorem writeMetasList_3 (p : Ptr) (a0 a1 a2 : AccountView)
    (w0 sg0 w1 sg1 w2 sg2 : UInt8) :
    writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2)] =
      (do CPI.writeMeta p a0 w0 sg0
          CPI.writeMeta (p + 16) a1 w1 sg1
          CPI.writeMeta (p + 32) a2 w2 sg2) := by
  have h32 : p + 16 + 16 = p + 32 := by rw [u64_add_assoc]; rfl
  unfold writeMetasList
  rw [show writeMetasList (p + 16) [(a1, w1, sg1), (a2, w2, sg2)] =
      (do CPI.writeMeta (p + 16) a1 w1 sg1; CPI.writeMeta (p + 16 + 16) a2 w2 sg2) from
    writeMetasList_2 (p + 16) a1 a2 w1 sg1 w2 sg2, h32]

private theorem writeMetasList_4 (p : Ptr) (a0 a1 a2 a3 : AccountView)
    (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8) :
    writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] =
      (do CPI.writeMeta p a0 w0 sg0
          CPI.writeMeta (p + 16) a1 w1 sg1
          CPI.writeMeta (p + 32) a2 w2 sg2
          CPI.writeMeta (p + 48) a3 w3 sg3) := by
  have h32 : p + 16 + 16 = p + 32 := by rw [u64_add_assoc]; rfl
  have h48 : p + 16 + 32 = p + 48 := by rw [u64_add_assoc]; rfl
  unfold writeMetasList
  rw [show writeMetasList (p + 16) [(a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] =
      (do CPI.writeMeta (p + 16) a1 w1 sg1
          CPI.writeMeta (p + 16 + 16) a2 w2 sg2
          CPI.writeMeta (p + 16 + 32) a3 w3 sg3) from
    writeMetasList_3 (p + 16) a1 a2 a3 w1 sg1 w2 sg2 w3 sg3, h32, h48]

private theorem writeInfosList_1 (p : Ptr) (a0 : AccountView) :
    writeInfosList p [a0] = CPI.writeAccountInfo p a0 := by
  funext s
  unfold writeInfosList
  change (CPI.writeAccountInfo p a0 >>= fun _ => SolanaM.pure ()) s = _
  cases h : CPI.writeAccountInfo p a0 s with
  | ok u st => cases u; simp [Bind.bind, SolanaM.bind, SolanaM.pure, h]
  | err c st => simp [Bind.bind, SolanaM.bind, h]

private theorem writeInfosList_2 (p : Ptr) (a0 a1 : AccountView) :
    writeInfosList p [a0, a1] =
      (do CPI.writeAccountInfo p a0; CPI.writeAccountInfo (p + 56) a1) := by
  unfold writeInfosList
  rw [show writeInfosList (p + 56) [a1] = CPI.writeAccountInfo (p + 56) a1 from
    writeInfosList_1 (p + 56) a1]

private theorem writeInfosList_3 (p : Ptr) (a0 a1 a2 : AccountView) :
    writeInfosList p [a0, a1, a2] =
      (do CPI.writeAccountInfo p a0
          CPI.writeAccountInfo (p + 56) a1
          CPI.writeAccountInfo (p + 112) a2) := by
  have h112 : p + 56 + 56 = p + 112 := by rw [u64_add_assoc]; rfl
  unfold writeInfosList
  rw [show writeInfosList (p + 56) [a1, a2] =
      (do CPI.writeAccountInfo (p + 56) a1; CPI.writeAccountInfo (p + 56 + 56) a2) from
    writeInfosList_2 (p + 56) a1 a2, h112]

private theorem writeInfosList_4 (p : Ptr) (a0 a1 a2 a3 : AccountView) :
    writeInfosList p [a0, a1, a2, a3] =
      (do CPI.writeAccountInfo p a0
          CPI.writeAccountInfo (p + 56) a1
          CPI.writeAccountInfo (p + 112) a2
          CPI.writeAccountInfo (p + 168) a3) := by
  have h112 : p + 56 + 56 = p + 112 := by rw [u64_add_assoc]; rfl
  have h168 : p + 56 + 112 = p + 168 := by rw [u64_add_assoc]; rfl
  unfold writeInfosList
  rw [show writeInfosList (p + 56) [a1, a2, a3] =
      (do CPI.writeAccountInfo (p + 56) a1
          CPI.writeAccountInfo (p + 56 + 56) a2
          CPI.writeAccountInfo (p + 56 + 112) a3) from
    writeInfosList_3 (p + 56) a1 a2 a3, h112, h168]

/-- **1-Account CPI Call-Site Spec (`cpi_setup_and_invoke1_spec`)**. -/
theorem cpi_setup_and_invoke1_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 : AccountView) (w0 sg0 : UInt8) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 56 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 16 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 16 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeAccountInfo infosPtr a0
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 1 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 1 seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 1 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 16 x →
        ¬ inSpanNat infosPtr 56 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 1 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 1 = [expectedCpiMeta a0 w0 sg0] ∧
      inv.infos = [expectedCpiInfo s0 infosPtr a0] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have hL := cpi_setup_and_invoke_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    [(a0, w0, sg0)] s0 s' (by simp) hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    (by intro e he; simp only [List.mem_singleton] at he; subst he; exact hA0)
    (by rw [writeMetasList_1, List.map_cons, List.map_nil, writeInfosList_1]; exact hOk)
  simpa [expectedCpiMetasList, expectedCpiInfosList] using hL

/-- **1-Account CPI Call-Site Spec with `SolanaM.require (rc == 0)`**. -/
theorem cpi_setup_and_invoke1_require_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 : AccountView) (w0 sg0 : UInt8) (err : UInt64 → UInt64) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 56 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 16 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 16 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeAccountInfo infosPtr a0
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 1 dataPtr dataLen
      let rc ← sysInvokeSignedC ixPtr infosPtr 1 seedsPtr seedsLen
      SolanaM.require (rc == 0) (err rc)) s0 = .ok () s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 1 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 16 x →
        ¬ inSpanNat infosPtr 56 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 1 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 1 = [expectedCpiMeta a0 w0 sg0] ∧
      inv.infos = [expectedCpiInfo s0 infosPtr a0] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h0 : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeAccountInfo infosPtr a0
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 1 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 1 seedsPtr seedsLen) s0 = .ok 0 s' := by
    apply cpi_require_rc0_elim (err := err)
    simpa only [bind_assoc] using hOk
  exact cpi_setup_and_invoke1_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    a0 w0 sg0 s0 s' hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos hA0 h0

/-- **2-Account CPI Call-Site Spec (`cpi_setup_and_invoke2_spec`)**. -/
theorem cpi_setup_and_invoke2_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 : AccountView) (w0 sg0 w1 sg1 : UInt8) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 32 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 112 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 32 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 112 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 32 ≤ infosPtr.toNat ∨ infosPtr.toNat + 112 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 2 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 2 seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 2 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 32 x →
        ¬ inSpanNat infosPtr 112 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 2 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 2 = [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1] ∧
      inv.infos = [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have hL := cpi_setup_and_invoke_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    [(a0, w0, sg0), (a1, w1, sg1)] s0 s' (by simp) hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl; exact hA0; exact hA1)
    (by rw [writeMetasList_2, List.map_cons, List.map_cons, List.map_nil, writeInfosList_2]
        have h2 : UInt64.ofNat [(a0, w0, sg0), (a1, w1, sg1)].length = 2 := rfl
        rw [h2]; simpa only [bind_assoc] using hOk)
  simpa [expectedCpiMetasList, expectedCpiInfosList] using hL

/-- **2-Account CPI Call-Site Spec with `SolanaM.require (rc == 0)`**. -/
theorem cpi_setup_and_invoke2_require_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 : AccountView) (w0 sg0 w1 sg1 : UInt8) (err : UInt64 → UInt64) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 32 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 112 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 32 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 112 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 32 ≤ infosPtr.toNat ∨ infosPtr.toNat + 112 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 2 dataPtr dataLen
      let rc ← sysInvokeSignedC ixPtr infosPtr 2 seedsPtr seedsLen
      SolanaM.require (rc == 0) (err rc)) s0 = .ok () s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 2 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 32 x →
        ¬ inSpanNat infosPtr 112 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 2 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 2 = [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1] ∧
      inv.infos = [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h0 : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 2 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 2 seedsPtr seedsLen) s0 = .ok 0 s' := by
    apply cpi_require_rc0_elim (err := err)
    simpa only [bind_assoc] using hOk
  exact cpi_setup_and_invoke2_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    a0 a1 w0 sg0 w1 sg1 s0 s' hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos hA0 hA1 h0

/-- **3-Account CPI Call-Site Spec (`cpi_setup_and_invoke3_spec`)**. -/
theorem cpi_setup_and_invoke3_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 a2 : AccountView) (w0 sg0 w1 sg1 w2 sg2 : UInt8) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 48 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 168 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 48 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 168 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 48 ≤ infosPtr.toNat ∨ infosPtr.toNat + 168 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hA2 : ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 3 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 3 seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 3 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 48 x →
        ¬ inSpanNat infosPtr 168 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 3 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 3 =
        [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1, expectedCpiMeta a2 w2 sg2] ∧
      inv.infos =
        [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1,
         expectedCpiInfo s0 (infosPtr + 112) a2] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h112 : infosPtr + 56 + 56 = infosPtr + 112 := by rw [u64_add_assoc]; rfl
  have hL := cpi_setup_and_invoke_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2)] s0 s' (by simp)
    hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl; exact hA0; exact hA1; exact hA2)
    (by rw [writeMetasList_3, List.map_cons, List.map_cons, List.map_cons, List.map_nil, writeInfosList_3]
        have h3 : UInt64.ofNat [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2)].length = 3 := rfl
        rw [h3]; simpa only [bind_assoc] using hOk)
  simpa [expectedCpiMetasList, expectedCpiInfosList, h112] using hL

/-- **3-Account CPI Call-Site Spec with `SolanaM.require (rc == 0)`**. -/
theorem cpi_setup_and_invoke3_require_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 a2 : AccountView) (w0 sg0 w1 sg1 w2 sg2 : UInt8) (err : UInt64 → UInt64) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 48 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 168 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 48 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 168 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 48 ≤ infosPtr.toNat ∨ infosPtr.toNat + 168 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hA2 : ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 3 dataPtr dataLen
      let rc ← sysInvokeSignedC ixPtr infosPtr 3 seedsPtr seedsLen
      SolanaM.require (rc == 0) (err rc)) s0 = .ok () s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 3 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 48 x →
        ¬ inSpanNat infosPtr 168 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 3 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 3 =
        [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1, expectedCpiMeta a2 w2 sg2] ∧
      inv.infos =
        [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1,
         expectedCpiInfo s0 (infosPtr + 112) a2] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h0 : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 3 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 3 seedsPtr seedsLen) s0 = .ok 0 s' := by
    apply cpi_require_rc0_elim (err := err)
    simpa only [bind_assoc] using hOk
  exact cpi_setup_and_invoke3_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    a0 a1 a2 w0 sg0 w1 sg1 w2 sg2 s0 s' hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    hA0 hA1 hA2 h0

/-- **4-Account CPI Call-Site Spec (`cpi_setup_and_invoke4_spec`)**. -/
theorem cpi_setup_and_invoke4_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 a2 a3 : AccountView) (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 64 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 224 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 64 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 224 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 64 ≤ infosPtr.toNat ∨ infosPtr.toNat + 224 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hA2 : ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 ≤ 2 ^ 64)
    (hA3 : ACC_MEM_LO.toNat ≤ a3.toNat ∧ a3.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeMeta (metasPtr + 48) a3 w3 sg3
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeAccountInfo (infosPtr + 168) a3
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 4 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 4 seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 4 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 64 x →
        ¬ inSpanNat infosPtr 224 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 4 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 4 =
        [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1,
         expectedCpiMeta a2 w2 sg2, expectedCpiMeta a3 w3 sg3] ∧
      inv.infos =
        [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1,
         expectedCpiInfo s0 (infosPtr + 112) a2, expectedCpiInfo s0 (infosPtr + 168) a3] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h112 : infosPtr + 56 + 56 = infosPtr + 112 := by rw [u64_add_assoc]; rfl
  have h168 : infosPtr + 112 + 56 = infosPtr + 168 := by rw [u64_add_assoc]; rfl
  have hL := cpi_setup_and_invoke_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] s0 s' (by simp)
    hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl; exact hA0; exact hA1; exact hA2; exact hA3)
    (by rw [writeMetasList_4, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.map_nil, writeInfosList_4]
        have h4 : UInt64.ofNat [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)].length = 4 := rfl
        rw [h4]; simpa only [bind_assoc] using hOk)
  simpa [expectedCpiMetasList, expectedCpiInfosList, h112, h168] using hL

/-- **4-Account CPI Call-Site Spec with `SolanaM.require (rc == 0)`**. -/
theorem cpi_setup_and_invoke4_require_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 a2 a3 : AccountView) (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8) (err : UInt64 → UInt64) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 64 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 224 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 64 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 224 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 64 ≤ infosPtr.toNat ∨ infosPtr.toNat + 224 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hA2 : ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 ≤ 2 ^ 64)
    (hA3 : ACC_MEM_LO.toNat ≤ a3.toNat ∧ a3.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeMeta (metasPtr + 48) a3 w3 sg3
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeAccountInfo (infosPtr + 168) a3
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 4 dataPtr dataLen
      let rc ← sysInvokeSignedC ixPtr infosPtr 4 seedsPtr seedsLen
      SolanaM.require (rc == 0) (err rc)) s0 = .ok () s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 4 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 64 x →
        ¬ inSpanNat infosPtr 224 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 4 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 4 =
        [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1,
         expectedCpiMeta a2 w2 sg2, expectedCpiMeta a3 w3 sg3] ∧
      inv.infos =
        [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1,
         expectedCpiInfo s0 (infosPtr + 112) a2, expectedCpiInfo s0 (infosPtr + 168) a3] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h0 : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeMeta (metasPtr + 48) a3 w3 sg3
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeAccountInfo (infosPtr + 168) a3
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 4 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 4 seedsPtr seedsLen) s0 = .ok 0 s' := by
    apply cpi_require_rc0_elim (err := err)
    simpa only [bind_assoc] using hOk
  exact cpi_setup_and_invoke4_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    a0 a1 a2 a3 w0 sg0 w1 sg1 w2 sg2 w3 sg3 s0 s' hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos
    hDisjMetasInfos hA0 hA1 hA2 hA3 h0

/-! #### 4.2 Privilege Readout Helpers for `expectedCpiMeta` / `expectedCpiInfo` -/

/-- If `decodeCpiMetas` matches `metas` and `metas[idx]? = some (expectedCpiMeta acc w sg)` with
    `w ≠ 0` and caller-writable `acc`, then `cpiCalleeIsWritable` and `cpiMetaAllowsWrite` hold! -/
theorem cpiCalleeIsWritable_of_expected {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {s0 : SvmState} {infoPtr : Ptr} {acc : AccountView} {w sg : UInt8} {idx : Nat}
    (hMetasLen : inv.metasLen ≠ 0) (hMetasPtr : inv.metasPtr ≠ 0)
    (hCallerW : s0.mem (acc + ABI.accIsWritableOffset) ≠ 0)
    (hMetaAt : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? =
      some (expectedCpiMeta acc w sg))
    (hW : w ≠ 0) :
    cpiCalleeIsWritable mem inv idx (expectedCpiInfo s0 infoPtr acc) = true ∧
    cpiMetaAllowsWrite mem inv (expectedCpiInfo s0 infoPtr acc) = true := by
  have hInfoW : (expectedCpiInfo s0 infoPtr acc).isWritable = true := by
    simp [expectedCpiInfo, bne_iff_ne, hCallerW]
  have hCalleeW : cpiCalleeIsWritable mem inv idx (expectedCpiInfo s0 infoPtr acc) = true := by
    unfold cpiCalleeIsWritable
    have hBadF : (!(expectedCpiInfo s0 infoPtr acc).isWritable || inv.metasLen == 0 || inv.metasPtr == 0) = false := by
      simp [hInfoW, beq_false_of_ne hMetasLen, beq_false_of_ne hMetasPtr]
    rw [hBadF]
    simp only [Bool.false_eq_true, ↓reduceIte, hMetaAt, expectedCpiMeta, expectedCpiInfo]
    simp [bne_iff_ne, hW, memEq32_self]
  exact ⟨hCalleeW, cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv idx _ hCalleeW⟩

/-- If `decodeCpiMetas` matches `metas` and `metas[idx]? = some (expectedCpiMeta acc w sg)` with
    `sg ≠ 0` and caller-signed `acc` (or valid PDA seeds), then `cpiCalleeIsSigner` and
    `cpiMetaAllowsSign` hold! -/
theorem cpiCalleeIsSigner_of_expected {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {s0 : SvmState} {infoPtr : Ptr} {acc : AccountView} {w sg : UInt8} {idx : Nat}
    (hMetasLen : inv.metasLen ≠ 0) (hMetasPtr : inv.metasPtr ≠ 0)
    (hAuth : s0.mem (acc + ABI.accIsSignerOffset) ≠ 0 ∨
      cpiSignedBySeeds mem inv.callerProgramId (AccountView.keyPtr acc) inv.seedsPtr inv.seedsLen = true)
    (hMetaAt : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? =
      some (expectedCpiMeta acc w sg))
    (hSg : sg ≠ 0) :
    cpiCalleeIsSigner mem inv idx (expectedCpiInfo s0 infoPtr acc) = true ∧
    cpiMetaAllowsSign mem inv (expectedCpiInfo s0 infoPtr acc) = true := by
  have hCalleeS : cpiCalleeIsSigner mem inv idx (expectedCpiInfo s0 infoPtr acc) = true := by
    unfold cpiCalleeIsSigner
    have hBadF : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by
      simp [beq_false_of_ne hMetasLen, beq_false_of_ne hMetasPtr]
    simp only [hBadF, Bool.false_eq_true, ↓reduceIte, hMetaAt, expectedCpiMeta, expectedCpiInfo]
    rcases hAuth with hSig | hPda
    · simp [bne_iff_ne, hSg, hSig, memEq32_self]
    · simp [bne_iff_ne, hSg, hPda, memEq32_self]
  exact ⟨hCalleeS, cpiCalleeIsSigner_implies_cpiMetaAllowsSign mem inv idx _ hCalleeS⟩

end LeanSVM.Verify
