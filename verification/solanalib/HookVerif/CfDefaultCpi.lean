/-
  HookVerif.CfDefaultCpi
  lean-svm's built-in CPI callee `defaultCpiHandler`, for the three System requests the hook
  sends (Transfer, Allocate, Assign): what it does to memory when it accepts, and what
  `sol_invoke_signed_c` then commits.
-/
import HookVerif.CpiSymHandlers

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI

/-- What `sol_invoke_signed_c` commits when the callee proposes `pm`. -/
def cfCommit (old pm : UInt64 → UInt8) (infos : List CpiAccountInfo) : UInt64 → UInt8 :=
  fun a => if cpiAddrWritable pm infos a then pm a else old a

/-- A successful `sol_invoke_signed_c` followed by `require (rc == 0)`: the callee returned 0
and memory is the committed proposal. -/
theorem cf_invoke_ok {ix infos n sig sl : UInt64} {s T : SvmState}
    (h : (sysInvokeSignedC ix infos n sig sl >>= fun rc => SolanaM.require (rc == 0) rc) s =
      .ok () T) :
    let inv := decodeCpiInvocation s.mem ix infos n sig sl
    (s.cpiHandler s.mem inv).1 = 0 ∧
      T = { s with mem := cfCommit s.mem (s.cpiHandler s.mem inv).2 inv.infos } := by
  dsimp only
  obtain ⟨rc, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hr, rfl⟩ := require_ok h2
  have hr0 : rc = 0 := by simpa using hr
  subst hr0
  unfold sysInvokeSignedC at h1
  have hp : ∃ rc' pm, s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sig sl) =
      (rc', pm) := ⟨_, _, rfl⟩
  obtain ⟨rc', pm, hp⟩ := hp
  by_cases hc : (ix == 0 || n != 0 && infos == 0 || decide (n > 255)) = true
  · rw [if_pos hc] at h1; simp at h1
  · rw [if_neg hc] at h1
    simp only [hp] at h1
    rw [hp]
    by_cases hrc : rc' = 0
    · subst hrc
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, SvmStep.ok.injEq, true_and] at h1
      subst h1
      exact ⟨rfl, rfl⟩
    · simp only [bne_iff_ne, ne_eq, hrc, not_false_eq_true, ite_true, SvmStep.ok.injEq] at h1
      exact h1.1.elim

/-- Proposal of the System `Transfer` arm. -/
def cfTransferMem (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) (amt : UInt64) :
    UInt64 → UInt8 :=
  let m1 := memWriteU64 mem src.lamportsPtr (memReadU64 mem src.lamportsPtr - amt)
  memWriteU64 m1 dst.lamportsPtr (memReadU64 m1 dst.lamportsPtr + amt)

/-- The System program, as `defaultCpiHandler` recognises it: 32 zero bytes. -/
def CfSysKey (mem : UInt64 → UInt8) (k : UInt64) : Prop :=
  memReadU64 mem k = 0 ∧ memReadU64 mem (k + 8) = 0 ∧ memReadU64 mem (k + 16) = 0 ∧
    memReadU64 mem (k + 24) = 0

theorem cf_isSystem {mem : UInt64 → UInt8} {k : UInt64} (h : CfSysKey mem k) :
    ((memReadU64 mem k ||| memReadU64 mem (k + 8) ||| memReadU64 mem (k + 16) |||
      memReadU64 mem (k + 24)) == 0) = true := by
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; rfl

/-- **`defaultCpiHandler`, System `Transfer`.** For a request to the System program whose data
is `u32 2 ‖ u64 amt` and whose first two infos are `src`, `dst`: if the callee returns 0 then
both are writable, `src` held at least `amt`, `dst + amt` does not wrap, and the proposal is
exactly the two lamport updates. -/
theorem cf_default_transfer {mem : UInt64 → UInt8} {inv : CpiInvocation} {src dst : CpiAccountInfo}
    {rest : List CpiAccountInfo}
    (hk : CfSysKey mem inv.progKeyPtr) (hl : inv.dataLen = 12) (hop : memReadU32 mem inv.dataPtr = 2)
    (hi : inv.infos = src :: dst :: rest)
    (h0 : (defaultCpiHandler mem inv).1 = 0) :
    src.isWritable = true ∧ dst.isWritable = true ∧
      memReadU64 mem (inv.dataPtr + 4) ≤ memReadU64 mem src.lamportsPtr ∧
      (defaultCpiHandler mem inv).2 = cfTransferMem mem src dst (memReadU64 mem (inv.dataPtr + 4)) ∧
      ¬ (memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr +
          memReadU64 mem (inv.dataPtr + 4) <
        memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr) := by
  unfold defaultCpiHandler at h0 ⊢
  simp only [cf_isSystem hk, ite_true, hl, hop, hi] at h0 ⊢
  simp only [show ¬ ((12 : UInt64) < 4) from by decide, show ¬ ((12 : UInt64) < 12) from by decide,
    ite_false, show ((2 : UInt32) == 2) = true from rfl, ite_true] at h0 ⊢
  by_cases w : (!src.isWritable || !dst.isWritable) = true
  · simp only [w, ite_true] at h0; cases h0
  simp only [w, Bool.false_eq_true, ite_false] at h0 ⊢
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at w
  by_cases c : memReadU64 mem src.lamportsPtr < memReadU64 mem (inv.dataPtr + 4)
  · simp only [c, ite_true] at h0; cases h0
  simp only [c, ite_false] at h0 ⊢
  split at h0
  · cases h0
  next c2 =>
  simp only [c2, ite_false]
  refine ⟨by simpa using w.1, by simpa using w.2, UInt64.not_lt.mp c, rfl, by simp⟩

/-- Proposal of the System `Allocate` arm. -/
def cfAllocateMem (mem : UInt64 → UInt8) (acc : CpiAccountInfo) (space : UInt64) :
    UInt64 → UInt8 :=
  memZeroBytes (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) space) (acc.lamportsPtr + 8) space)
    acc.dataPtr space.toNat

/-- **`defaultCpiHandler`, System `Allocate`.** Data `u32 8 ‖ u64 space`, first info `acc`: if
the callee returns 0 then `acc` is writable with data length 0 in its info, `space ≤ 10240`,
and the proposal writes the new length into the info and the account record and zeroes
`space` data bytes. -/
theorem cf_default_allocate {mem : UInt64 → UInt8} {inv : CpiInvocation} {acc : CpiAccountInfo}
    {rest : List CpiAccountInfo}
    (hk : CfSysKey mem inv.progKeyPtr) (hl : inv.dataLen = 12) (hop : memReadU32 mem inv.dataPtr = 8)
    (hi : inv.infos = acc :: rest)
    (h0 : (defaultCpiHandler mem inv).1 = 0) :
    acc.isWritable = true ∧ acc.dataLen = 0 ∧ memReadU64 mem (inv.dataPtr + 4) ≤ 10240 ∧
      (defaultCpiHandler mem inv).2 = cfAllocateMem mem acc (memReadU64 mem (inv.dataPtr + 4)) := by
  unfold defaultCpiHandler at h0 ⊢
  simp only [cf_isSystem hk, ite_true, hl, hop, hi] at h0 ⊢
  simp only [show ¬ ((12 : UInt64) < 4) from by decide, show ¬ ((12 : UInt64) < 12) from by decide,
    ite_false, show ((8 : UInt32) == 2) = false from rfl, show ((8 : UInt32) == 8) = true from rfl,
    Bool.false_eq_true, ite_true] at h0 ⊢
  split at h0
  · cases h0
  next w =>
  simp only [w, ite_false]
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, bne_iff_ne, ne_eq,
    Decidable.not_not, UInt64.not_lt] at w
  exact ⟨w.1.1, w.1.2, UInt64.not_lt.mp (by simpa using w.2), rfl⟩

/-- **`defaultCpiHandler`, System `Assign`.** Data `u32 1 ‖ owner` (36 bytes), first info `acc`:
if the callee returns 0 then `acc` is writable and the proposal copies the 32 owner bytes to
`acc`'s owner. -/
theorem cf_default_assign {mem : UInt64 → UInt8} {inv : CpiInvocation} {acc : CpiAccountInfo}
    {rest : List CpiAccountInfo}
    (hk : CfSysKey mem inv.progKeyPtr) (hl : inv.dataLen = 36) (hop : memReadU32 mem inv.dataPtr = 1)
    (hi : inv.infos = acc :: rest)
    (h0 : (defaultCpiHandler mem inv).1 = 0) :
    acc.isWritable = true ∧
      (defaultCpiHandler mem inv).2 = memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32 := by
  unfold defaultCpiHandler at h0 ⊢
  simp only [cf_isSystem hk, ite_true, hl, hop, hi] at h0 ⊢
  simp only [show ¬ ((36 : UInt64) < 4) from by decide, show ¬ ((36 : UInt64) < 36) from by decide,
    ite_false, show ((1 : UInt32) == 2) = false from rfl, show ((1 : UInt32) == 8) = false from rfl,
    show ((1 : UInt32) == 1) = true from rfl, Bool.false_eq_true, ite_true] at h0 ⊢
  split at h0
  · cases h0
  next w =>
  simp only [w, ite_false]
  exact ⟨by simpa using w, rfl⟩

end HookVerif
