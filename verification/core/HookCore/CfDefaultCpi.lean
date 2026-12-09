/-
  HookCore.CfDefaultCpi
  lean-svm's built-in CPI callee `defaultCpiHandler`, for the three System requests the hook
  sends (Transfer, Allocate, Assign): what it does to memory when it accepts, and that
  `sol_invoke_signed_c` then commits exactly that.
-/
import HookCore.CpiSymHandlers
import HookCore.SysModelLean

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI

/-- What `sol_invoke_signed_c` commits when the callee proposes `pm`: the callee's bytes inside
the write windows of the callee-writable accounts, the old bytes elsewhere. -/
abbrev cfCommit (old pm : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 → UInt8 :=
  SysModel.writeback old pm inv

/-- A successful `sol_invoke_signed_c` followed by `require (rc == 0)`: the callee returned 0,
the transaction's data-growth counter plus the call's growth (`cpiTotalDataIncrease`) stays
within the 20 MiB budget without wrapping, and the state after the call is the old state with
the committed proposal, the counter raised by that growth, the call appended to the CPI trace and
new return data. -/
theorem cf_invoke_ok {ix infos n sig sl : UInt64} {s T : SvmState}
    (h : (sysInvokeSignedC ix infos n sig sl >>= fun rc => SolanaM.require (rc == 0) rc) s =
      .ok () T) :
    let inv := decodeCpiInvocation s.mem ix infos n sig sl s.callerProgramId s.txDataAllocated
    let g := cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv inv.infos
    (s.cpiHandler s.mem inv).1 = 0 ∧
      s.txDataAllocated.toNat + g.toNat ≤ MAX_TX_DATA_ALLOC.toNat ∧
      ∃ rd rp, T = { s with
        mem := cfCommit s.mem (s.cpiHandler s.mem inv).2 inv
        txDataAllocated := s.txDataAllocated + g
        returnData := rd
        returnDataProgramId := rp
        cpiTrace := s.cpiTrace ++ [inv] } := by
  dsimp only
  obtain ⟨rc, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hr, rfl⟩ := require_ok h2
  have hr0 : rc = 0 := by simpa using hr
  subst hr0
  unfold sysInvokeSignedC at h1
  split at h1
  · simp at h1
  dsimp only at h1
  split at h1
  · simp at h1
  have hp : ∃ rc' pm, s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sig sl
      s.callerProgramId s.txDataAllocated) = (rc', pm) := ⟨_, _, rfl⟩
  obtain ⟨rc', pm, hp⟩ := hp
  simp only [hp] at h1
  rw [hp]
  by_cases hrc : rc' = 0
  · subst hrc
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h1
    split at h1
    · simp at h1
    · rename_i hg
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
      obtain ⟨hw, hm⟩ := hg
      rw [SysModel.add_wraps_iff] at hw
      have hm' := hm
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at hm'
      simp only [SvmStep.ok.injEq, true_and] at h1
      subst h1
      exact ⟨rfl, by dsimp only; omega, _, _, rfl⟩
  · simp only [bne_iff_ne, ne_eq, hrc, not_false_eq_true, ite_true, SvmStep.ok.injEq] at h1
    exact h1.1.elim

theorem cf_isWritable_of_callee {mem : UInt64 → UInt8} {inv : CpiInvocation} {i : Nat}
    {info : CpiAccountInfo} (h : cpiCalleeIsWritable mem inv i info = true) :
    info.isWritable = true := by
  unfold cpiCalleeIsWritable at h
  cases hw : info.isWritable
  · simp [hw] at h
  · rfl

/-- Proposal of the System `Transfer` arm. -/
def cfTransferMem (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) (amt : UInt64) :
    UInt64 → UInt8 :=
  let m1 := memWriteU64 mem src.lamportsPtr (memReadU64 mem src.lamportsPtr - amt)
  memWriteU64 m1 dst.lamportsPtr (memReadU64 m1 dst.lamportsPtr + amt)

/-- The System program, as `defaultCpiHandler` recognises it: 32 zero bytes. -/
abbrev CfSysKey (mem : UInt64 → UInt8) (k : UInt64) : Prop :=
  memReadU64 mem k = 0 ∧ memReadU64 mem (k + 8) = 0 ∧ memReadU64 mem (k + 16) = 0 ∧
    memReadU64 mem (k + 24) = 0

theorem cf_isSystem {mem : UInt64 → UInt8} {k : UInt64} (h : CfSysKey mem k) :
    ((memReadU64 mem k ||| memReadU64 mem (k + 8) ||| memReadU64 mem (k + 16) |||
      memReadU64 mem (k + 24)) == 0) = true := by
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; rfl

/-- **`defaultCpiHandler`, System `Transfer`.** For a request to the System program whose data
is `u32 2 ‖ u64 amt` and whose first two infos are `src`, `dst` (disjoint lamport words): if the
callee returns 0 then both are writable, `src` held at least `amt`, `dst + amt` does not wrap,
the proposal is exactly the two lamport updates, and `sol_invoke_signed_c` commits all of it. -/
theorem cf_default_transfer {mem : UInt64 → UInt8} {inv : CpiInvocation} {src dst : CpiAccountInfo}
    {rest : List CpiAccountInfo}
    (hk : CfSysKey mem inv.progKeyPtr) (hl : inv.dataLen = 12) (hop : memReadU32 mem inv.dataPtr = 2)
    (hi : inv.infos = src :: dst :: rest)
    (hs : src.lamportsPtr.toNat + 8 < 2 ^ 64) (hd : dst.lamportsPtr.toNat + 8 < 2 ^ 64)
    (hdis : SysModel.Apart src.lamportsPtr 8 dst.lamportsPtr 8)
    (h0 : (defaultCpiHandler mem inv).1 = 0) :
    src.isWritable = true ∧ dst.isWritable = true ∧
      memReadU64 mem (inv.dataPtr + 4) ≤ memReadU64 mem src.lamportsPtr ∧
      (defaultCpiHandler mem inv).2 = cfTransferMem mem src dst (memReadU64 mem (inv.dataPtr + 4)) ∧
      ¬ (memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr +
          memReadU64 mem (inv.dataPtr + 4) <
        memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr) ∧
      cfCommit mem (defaultCpiHandler mem inv).2 inv = (defaultCpiHandler mem inv).2 := by
  have hlen : 12 ≤ inv.dataLen.toNat := by rw [hl]; decide
  obtain ⟨hiff, _, _⟩ := SysModel.lean_transfer mem inv src dst rest _ hi hk hlen hop rfl hs hd hdis
  have hc := SysModel.lean_transfer_commit mem inv src dst rest _ hi hk hlen hop rfl hs hd hdis h0
  obtain ⟨w, le, ov⟩ := hiff.mp h0
  have w' := w
  unfold SysModel.transferAuth at w'
  simp only [Bool.and_eq_true] at w'
  obtain ⟨⟨⟨⟨_, ws⟩, wd⟩, _⟩, _⟩ := w'
  have hD : memReadU64 (memWriteU64 mem src.lamportsPtr
      (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr =
      memReadU64 mem dst.lamportsPtr :=
    SysModel.memReadU64_congr _ _ _ (by omega) fun q h1 h2 =>
      SysModel.memWriteU64_off _ _ _ _ (by omega) (by unfold SysModel.Apart at hdis; omega)
  have nov : ¬ (memReadU64 mem dst.lamportsPtr + memReadU64 mem (inv.dataPtr + 4) <
      memReadU64 mem dst.lamportsPtr) := by
    rw [SysModel.add_wraps_iff]; omega
  have nlt : ¬ memReadU64 mem src.lamportsPtr < memReadU64 mem (inv.dataPtr + 4) := by
    rw [SysModel.lt_toNat]; omega
  have e : (defaultCpiHandler mem inv).2 =
      cfTransferMem mem src dst (memReadU64 mem (inv.dataPtr + 4)) := by
    obtain ⟨k0, k1, k2, k3⟩ := hk
    have l4 : ¬ inv.dataLen < 4 := by rw [hl]; decide
    have l12 : ¬ inv.dataLen < 12 := by rw [hl]; decide
    unfold defaultCpiHandler
    simp only [k0, k1, k2, k3, UInt64.zero_or, beq_self_eq_true, if_true, l4, l12, if_false, hop,
      hi, SysModel.transferAuth_guard, w, Bool.not_true, Bool.false_eq_true, nlt]
    rw [if_neg (by rw [hD]; exact nov)]
    rfl
  refine ⟨cf_isWritable_of_callee ws, cf_isWritable_of_callee wd, UInt64.le_iff_toNat_le.mpr le,
    e, by rw [hD]; exact nov, hc⟩

/-- Proposal of the System `Allocate` arm. -/
def cfAllocateMem (mem : UInt64 → UInt8) (acc : CpiAccountInfo) (space : UInt64) :
    UInt64 → UInt8 :=
  memZeroBytes (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) space) (acc.lamportsPtr + 8) space)
    acc.dataPtr space.toNat

/-- **`defaultCpiHandler`, System `Allocate`.** Data `u32 8 ‖ u64 space`, first info `acc`, the
two length words and the `space` data bytes apart: if the callee returns 0 then `acc` is
writable with data length 0 in its info, `space ≤ 10240`, the proposal writes the new length
into the info and the account record and zeroes `space` data bytes, and
`sol_invoke_signed_c` commits all of it. -/
theorem cf_default_allocate {mem : UInt64 → UInt8} {inv : CpiInvocation} {acc : CpiAccountInfo}
    {rest : List CpiAccountInfo}
    (hk : CfSysKey mem inv.progKeyPtr) (hl : inv.dataLen = 12) (hop : memReadU32 mem inv.dataPtr = 8)
    (hi : inv.infos = acc :: rest)
    (hI : (acc.infoPtr + 16).toNat + 8 < 2 ^ 64) (hL : (acc.lamportsPtr + 8).toNat + 8 < 2 ^ 64)
    (hD : acc.dataPtr.toNat + (memReadU64 mem (inv.dataPtr + 4)).toNat < 2 ^ 64)
    (d1 : SysModel.Apart (acc.infoPtr + 16) 8 (acc.lamportsPtr + 8) 8)
    (d2 : SysModel.Apart (acc.infoPtr + 16) 8 acc.dataPtr (memReadU64 mem (inv.dataPtr + 4)).toNat)
    (d3 : SysModel.Apart (acc.lamportsPtr + 8) 8 acc.dataPtr (memReadU64 mem (inv.dataPtr + 4)).toNat)
    (h0 : (defaultCpiHandler mem inv).1 = 0) :
    acc.isWritable = true ∧ acc.dataLen = 0 ∧ memReadU64 mem (inv.dataPtr + 4) ≤ 10240 ∧
      (defaultCpiHandler mem inv).2 = cfAllocateMem mem acc (memReadU64 mem (inv.dataPtr + 4)) ∧
      cfCommit mem (defaultCpiHandler mem inv).2 inv = (defaultCpiHandler mem inv).2 := by
  have hlen : 12 ≤ inv.dataLen.toNat := by rw [hl]; decide
  obtain ⟨hiff, _, _⟩ := SysModel.lean_allocate mem inv acc rest _ hi hk hlen hop rfl hI hL hD d1 d2 d3
  have hc := SysModel.lean_allocate_commit mem inv acc rest _ hi hk hlen hop rfl hI hL hD d1 d2 d3 h0
  obtain ⟨w, c3, c4⟩ := hiff.mp h0
  have w' := w
  unfold SysModel.allocateAuth at w'
  simp only [Bool.and_eq_true, beq_iff_eq] at w'
  obtain ⟨⟨⟨ws, ww⟩, z⟩, wz⟩ := w'
  have e : (defaultCpiHandler mem inv).2 =
      cfAllocateMem mem acc (memReadU64 mem (inv.dataPtr + 4)) := by
    obtain ⟨k0, k1, k2, k3⟩ := hk
    have l4 : ¬ inv.dataLen < 4 := by rw [hl]; decide
    have l12 : ¬ inv.dataLen < 12 := by rw [hl]; decide
    generalize hsp : memReadU64 mem (inv.dataPtr + 4) = space at c3 c4
    have g1 : ¬ space > MAX_PERMITTED_DATA_INCREASE := by
      show ¬ (10240 : UInt64) < space; rw [SysModel.lt_toNat]; simp; omega
    have g2 : ¬ inv.txDataAllocated + space < inv.txDataAllocated := by
      rw [SysModel.add_wraps_iff]; omega
    have g3 : ¬ inv.txDataAllocated + space > MAX_TX_DATA_ALLOC := by
      show ¬ (20971520 : UInt64) < _
      rw [SysModel.lt_toNat, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; simp; omega
    unfold defaultCpiHandler
    simp only [k0, k1, k2, k3, UInt64.zero_or, beq_self_eq_true, if_true, l4, l12, if_false, hop,
      hi, hsp]
    simp only [show ((8 : UInt32) == 2) = false from rfl, show ((8 : UInt32) == 8) = true from rfl,
      Bool.false_eq_true, if_false, if_true, SysModel.allocateAuth_guard, w, Bool.not_true,
      g1, g2, g3, decide_false, Bool.or_false]
    rw [if_neg (by simp [ws, ww, z, wz])]
    rfl
  refine ⟨cf_isWritable_of_callee ww, z, ?_, e, hc⟩
  rw [UInt64.le_iff_toNat_le]; simpa using c3

/-- **`defaultCpiHandler`, System `Assign`.** Data `u32 1 ‖ owner` (36 bytes), first info `acc`,
owner field and request bytes apart: if the callee returns 0 then either the owner already
equals the request (Agave's no-op path; nothing changes), or the owner differs, `acc` is
writable and the proposal copies the 32 owner bytes to `acc`'s owner. Either way
`sol_invoke_signed_c` commits all of it. -/
theorem cf_default_assign {mem : UInt64 → UInt8} {inv : CpiInvocation} {acc : CpiAccountInfo}
    {rest : List CpiAccountInfo}
    (hk : CfSysKey mem inv.progKeyPtr) (hl : inv.dataLen = 36) (hop : memReadU32 mem inv.dataPtr = 1)
    (hi : inv.infos = acc :: rest)
    (ho : acc.ownerPtr.toNat + 32 < 2 ^ 64) (hw : (inv.dataPtr + 4).toNat + 32 < 2 ^ 64)
    (d : SysModel.Apart acc.ownerPtr 32 (inv.dataPtr + 4) 32)
    (h0 : (defaultCpiHandler mem inv).1 = 0) :
    ((memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = true ∧ (defaultCpiHandler mem inv).2 = mem) ∨
      (acc.isWritable = true ∧
        (defaultCpiHandler mem inv).2 = memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32)) ∧
      cfCommit mem (defaultCpiHandler mem inv).2 inv = (defaultCpiHandler mem inv).2 := by
  have hlen : 36 ≤ inv.dataLen.toNat := by rw [hl]; decide
  have l4 : ¬ inv.dataLen < 4 := by rw [hl]; decide
  have l36 : ¬ inv.dataLen < 36 := by rw [hl]; decide
  have hr : defaultCpiHandler mem inv =
      if memEq32 mem acc.ownerPtr (inv.dataPtr + 4) then (0, mem)
      else if (!cpiCalleeIsSigner mem inv 0 acc || !cpiCalleeIsWritable mem inv 0 acc ||
          !memIsZero32 mem acc.ownerPtr || !memAllZero mem acc.dataPtr acc.dataLen.toNat) then
        (1, mem)
      else (0, memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32) := by
    obtain ⟨k0, k1, k2, k3⟩ := hk
    unfold defaultCpiHandler
    simp only [k0, k1, k2, k3, UInt64.zero_or, beq_self_eq_true, if_true, l4, l36, if_false, hop,
      hi]
    simp only [show ((1 : UInt32) == 2) = false from rfl, show ((1 : UInt32) == 8) = false from rfl,
      show ((1 : UInt32) == 1) = true from rfl, Bool.false_eq_true, if_false, if_true]
  by_cases hne : memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = true
  · have e : (defaultCpiHandler mem inv).2 = mem := by rw [hr, if_pos hne]
    refine ⟨Or.inl ⟨hne, e⟩, ?_⟩
    rw [e]
    exact SysModel.writeback_eq mem mem inv (fun q h => absurd rfl h)
  · have hne' : memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = false := by simpa using hne
    obtain ⟨hiff, _, _⟩ := SysModel.lean_assign mem inv acc rest hi hk hlen hop ho hw d hne'
    have hc := SysModel.lean_assign_commit mem inv acc rest hi hk hlen hop ho hw d hne' h0
    have w := hiff.mp h0
    unfold SysModel.assignAuth at w
    simp only [Bool.and_eq_true] at w
    obtain ⟨⟨⟨ws, ww⟩, wz⟩, wd⟩ := w
    have e : (defaultCpiHandler mem inv).2 = memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32 := by
      rw [hr, if_neg hne, if_neg (by simp [ws, ww, wz, wd])]
    exact ⟨Or.inr ⟨cf_isWritable_of_callee ww, e⟩, hc⟩

/-! ### Data growth of a call (`cpiTotalDataIncrease`) -/

/-- If no account's length word in the proposal is above its old length, the call adds nothing
to the counter. -/
theorem cpiTotalDataIncrease_zero (mem pm : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ l : List CpiAccountInfo, (∀ info ∈ l, memReadU64 pm (info.infoPtr + 16) ≤ info.dataLen) →
      cpiTotalDataIncrease mem pm inv l = 0
  | [], _ => rfl
  | info :: rest, h => by
    have h1 := h info (by simp)
    have ih := cpiTotalDataIncrease_zero mem pm inv rest (fun i hi => h i (by simp [hi]))
    have hng : ¬ memReadU64 pm (info.infoPtr + 16) > info.dataLen := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; rw [UInt64.le_iff_toNat_le] at h1; omega
    simp only [cpiTotalDataIncrease, hng, ih, decide_false, if_false]
    split <;> rfl

/-- One account, writable in the callee's view and owned by the callee, with data length 0
and new length word `space ≤ 10240`: the call adds exactly `space`. -/
theorem cpiTotalDataIncrease_alloc (mem pm : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (space : UInt64)
    (hw : cpiMetaAllowsWrite mem inv acc = true)
    (ho : memEq32 mem acc.ownerPtr inv.progKeyPtr = true) (hd : acc.dataLen = 0)
    (hn : memReadU64 pm (acc.infoPtr + 16) = space) (hs : space.toNat ≤ 10240) :
    cpiTotalDataIncrease mem pm inv [acc] = space := by
  have hg : (!cpiMetaAllowsWrite mem inv acc || !memEq32 mem acc.ownerPtr inv.progKeyPtr) =
      false := by simp [hw, ho]
  simp only [cpiTotalDataIncrease, hg, Bool.false_eq_true, if_false, hn, hd]
  have hle : space - 0 ≤ MAX_PERMITTED_DATA_INCREASE := by
    rw [UInt64.sub_zero]; show space ≤ (10240 : UInt64)
    rw [UInt64.le_iff_toNat_le]; simpa using hs
  by_cases h0 : space > 0
  · rw [if_pos h0, if_pos hle, UInt64.sub_zero, UInt64.add_zero]
  · have : space = 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h0
      exact UInt64.toNat_inj.mp (by simp at h0 ⊢; omega)
    subst this; rfl

end HookVerif
