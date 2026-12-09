/-
  HookCore.CfHelpers
  The three System CPI helpers (`systemTransfer`, `systemAllocateWithSeeds`,
  `systemAssignWithSeeds`) as the call `sol_invoke_signed_c` receives it: the fields lean-svm
  decodes from the stack buffer each helper builds.
-/
import HookCore.CfMem

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI

theorem cf_writeU32_bytes (s : SvmState) (p : UInt64) (v : UInt32) (hp : p.toNat + 4 ≤ 2 ^ 64) :
    (s.writeU32 p v).mem p = v.toUInt16.toUInt8 ∧
    (s.writeU32 p v).mem (p + 1) = (v.toUInt16 >>> 8).toUInt8 ∧
    (s.writeU32 p v).mem (p + 2) = (v >>> 16).toUInt16.toUInt8 ∧
    (s.writeU32 p v).mem (p + 3) = ((v >>> 16).toUInt16 >>> 8).toUInt8 := by
  have n1 : p + 1 ≠ p := by addr_ne
  have n2 : p + 2 ≠ p := by addr_ne
  have n21 : p + 2 ≠ p + 1 := by addr_ne
  have n3 : p + 3 ≠ p := by addr_ne
  have n31 : p + 3 ≠ p + 1 := by addr_ne
  have n32 : p + 3 ≠ p + 2 := by addr_ne
  have e3 : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [e3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [n1, n2, n21, n3, n31, n32, n1.symm, n2.symm, n21.symm, n3.symm, n31.symm, n32.symm]

/-- `memReadU32` from four bytes. -/
theorem cf_memReadU32_of (m : UInt64 → UInt8) (p : UInt64) (b0 b1 b2 b3 : UInt8)
    (h0 : m p = b0) (h1 : m (p + 1) = b1) (h2 : m (p + 2) = b2) (h3 : m (p + 3) = b3) :
    memReadU32 m p = b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24) := by
  unfold memReadU32; rw [h0, h1, h2, h3]

/-- Rewrite a decoded field read through a helper's write chain. -/
macro "cf_read" : tactic =>
  `(tactic| simp (disch := cpi_disch) only
      [memReadU64_eq, readU64_writeU64_self, readU64_writeU64_ne, readU64_writeU32_ne,
       readU64_writeU8_ne, UInt64.reduceToNat, readU8_eq_mem, mem_writeU8_self,
       mem_writeU8_off, mem_writeU64_off, mem_writeU32_off, UInt64.add_zero])

set_option maxHeartbeats 4000000 in
/-- **`systemAllocateWithSeeds`, the call.** It writes only its 128-byte buffer at
`b = sp - 128` and calls `sol_invoke_signed_c(b, b + 56, 1, signers, 1)`; in the buffer the
callee finds: program id pointer `sys + 8`, data length 12 at `b + 112` with tag bytes
`8, 0, 0, 0` and `space`, and one account info for `pda` (lamports `pda + 72`, data length as
at entry, data `pda + 88`, owner `pda + 40`, writable flag = `pda`'s). -/
theorem cf_alloc_shape (sys pda : AccountView) (space sig : UInt64) (S : SvmState)
    (hsp : STACK_LO + 128 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rp : OffStackRange pda 96) :
    ∃ s1 : SvmState,
      SameOutside (S.stackSp - 128).toNat ((S.stackSp - 128).toNat + 128) S s1 ∧
      s1.cpiHandler = S.cpiHandler ∧ s1.stackSp = S.stackSp - 128 ∧
      s1.rentLamportsPerByte = S.rentLamportsPerByte ∧
      s1.rentExemptionThreshold = S.rentExemptionThreshold ∧
      systemAllocateWithSeeds sys pda space sig S =
        (sysInvokeSignedC (S.stackSp - 128) (S.stackSp - 128 + 56) 1 sig 1 >>= fun rc =>
          SolanaM.require (rc == 0) rc) s1 ∧
      memReadU64 s1.mem (S.stackSp - 128) = sys + 8 ∧
      memReadU64 s1.mem (S.stackSp - 128 + 32) = 12 ∧
      memReadU64 s1.mem (S.stackSp - 128 + 24) = S.stackSp - 128 + 112 ∧
      s1.mem (S.stackSp - 128 + 112) = 8 ∧ s1.mem (S.stackSp - 128 + 112 + 1) = 0 ∧
      s1.mem (S.stackSp - 128 + 112 + 2) = 0 ∧ s1.mem (S.stackSp - 128 + 112 + 3) = 0 ∧
      memReadU64 s1.mem (S.stackSp - 128 + 112 + 4) = space ∧
      memReadU64 s1.mem (S.stackSp - 128 + 56 + 8) = pda + 72 ∧
      memReadU64 s1.mem (S.stackSp - 128 + 56 + 16) = S.readU64 (pda + 80) ∧
      memReadU64 s1.mem (S.stackSp - 128 + 56 + 24) = pda + 88 ∧
      memReadU64 s1.mem (S.stackSp - 128 + 56 + 32) = pda + 40 ∧
      s1.mem (S.stackSp - 128 + 56 + 49) = S.mem (pda + 2) ∧
      s1.txDataAllocated = S.txDataAllocated := by
  have hb := sp_sub S.stackSp 128 hsp
  unfold systemAllocateWithSeeds
  cpi_unfold
  refine ⟨?s1, ?ag, ?hd, ?sp, ?r1, ?r2, ?eq, ?f1, ?f2, ?f3, ?f4, ?f5, ?f6, ?f7, ?f8, ?f9, ?f10,
    ?f11, ?f12, ?f13, ?tx⟩
  case eq => rfl
  case hd => rfl
  case sp => rfl
  case r1 => rfl
  case r2 => rfl
  case tx => rfl
  all_goals generalize S.stackSp - 128 = b at hb ⊢
  all_goals simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rp
  case ag => cpi_frame
  all_goals simp only [ABI.accDataLenOffset, ABI.accIsWritableOffset, ABI.accKeyOffset]
  all_goals (try cf_read)
  case f4 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).1]; rfl
  case f5 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.1]; rfl
  case f6 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.2.1]; rfl
  case f7 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.2.2]; rfl
  all_goals rfl

end HookVerif
