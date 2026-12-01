/-
  HookVerif.CpiSymSystem
  The System-program CPIs the hook makes, for every input: the request built on the stack
  (program id, metas with flags, data, signer seeds) is Solanalib's constructor value.
-/
import HookVerif.CpiSymBase

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI
open Solanalib.Runtime (Bytes Pubkey CpiInstruction CpiMeta leBytes)
open Solanalib.Specs.Core (Instruction.systemTransfer Instruction.systemAllocate
  Instruction.systemAssign Instruction.systemProgramId)

theorem aligned200 : ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 := by decide
theorem aligned128 : ((128 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 128 := by decide
theorem aligned152 : ((152 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 152 := by decide

/-- Unfold a CPI helper's stores into one chain of word writes. -/
macro "cpi_unfold" : tactic =>
  `(tactic| simp only [Bind.bind, SolanaM.bind, stackAlloc, rawStackAlloc, aligned200, aligned128,
    aligned152, storeU32, rawStoreU32, storeU64, rawStoreU64, writeMeta, storeU8, rawStoreU8,
    writeInstruction, writeAccountInfo, AccountView.dataLen, rawLoadU64, rawLoadU8,
    AccountView.keyPtr, AccountView.dataPtr, AccountView.ownerPtr, pubkeyCopy])

/-- Discharge a no-wrap / disjointness side condition on `base + literal` addresses. -/
macro "cpi_disch" : tactic =>
  `(tactic| (simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega))

/-- Read a request back through the write chain. -/
macro "cpi_read" : tactic =>
  `(tactic| simp (disch := cpi_disch) only
      [readU64_writeU64_self, readU64_writeU64_ne, readU64_writeU32_ne, readU64_writeU8_ne,
       UInt64.reduceToNat, metaList, readU8_eq_mem, mem_writeU8_self,
       mem_writeU8_off, mem_writeU64_off, mem_writeU32_off, keyOf, readBytes_writeU64_ne,
       readBytes_writeU32_ne, readBytes_writeU8_ne])

/-- Bytes outside the helper's buffer are unchanged. -/
macro "cpi_frame" : tactic =>
  `(tactic| (intro a ha; simp (disch := cpi_disch) only
      [mem_writeU8_off, mem_writeU64_off, mem_writeU32_off]))

set_option maxHeartbeats 4000000 in
/-- **System `Transfer`, every input.** `systemTransfer sys from to lamports` writes only its
200-byte buffer `[b, b + 200)` (`b = sp - 200`) and then makes exactly one call
`sol_invoke_signed_c(b, b + 72, 2 infos, no signers)`, whose instruction is Solanalib's
`systemTransfer from to lamports` (metas `from` signer+writable, `to` writable; data
`u32le 2 ‖ u64le lamports`), with the program id read from `sys`'s key. Keys are read at entry. -/
theorem systemTransfer_req (sys f t : AccountView) (lam : UInt64) (s : SvmState)
    (hsp : STACK_LO + 200 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI)
    (Rs : OffStackRange (sys + 8) 32) (Rf : OffStackRange (f + 8) 32)
    (Rt : OffStackRange (t + 8) 32) :
    ∃ s1 : SvmState,
      SameOutside (s.stackSp - 200).toNat ((s.stackSp - 200).toNat + 200) s s1 ∧
      s1.cpiHandler = s.cpiHandler ∧ s1.stackSp = s.stackSp - 200 ∧
      systemTransfer sys f t lam s =
        (do let rc ← sysInvokeSignedC (s.stackSp - 200) (s.stackSp - 200 + 72) 2 0 0
            SolanaM.require (rc == 0) rc) s1 ∧
      reqOf s1 (s.stackSp - 200) =
        { Instruction.systemTransfer (keyOf s (f + 8)) (keyOf s (t + 8)) lam.toNat with
          programId := keyOf s (sys + 8) } := by
  have hb := sp_sub s.stackSp 200 hsp
  unfold systemTransfer
  cpi_unfold
  refine ⟨?s1, ?ag, ?hd, ?sp, ?eq, ?rq⟩
  case eq => rfl
  case hd => rfl
  case sp => rfl
  all_goals generalize s.stackSp - 200 = b at hb ⊢
  all_goals simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rs Rf Rt
  case ag => cpi_frame
  case rq =>
    simp only [reqOf, UInt64.add_zero, ABI.accKeyOffset]
    cpi_read
    rw [readBytes_u32_u64 _ _ _ _ (by cpi_disch)]
    rfl

set_option maxHeartbeats 4000000 in
/-- **System `Allocate`, every input.** `systemAllocateWithSeeds sys pda space signers` writes
only `[b, b + 128)` (`b = sp - 128`) and makes exactly one call
`sol_invoke_signed_c(b, b + 56, 1 info, signers, 1)`, whose instruction is Solanalib's
`systemAllocate pda space` (meta `pda` signer+writable; data `u32le 8 ‖ u64le space`). -/
theorem systemAllocate_req (sys pda : AccountView) (space sig : UInt64) (s : SvmState)
    (hsp : STACK_LO + 128 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI)
    (Rs : OffStackRange (sys + 8) 32) (Rp : OffStackRange (pda + 8) 32) :
    ∃ s1 : SvmState,
      SameOutside (s.stackSp - 128).toNat ((s.stackSp - 128).toNat + 128) s s1 ∧
      s1.cpiHandler = s.cpiHandler ∧ s1.stackSp = s.stackSp - 128 ∧
      systemAllocateWithSeeds sys pda space sig s =
        (do let rc ← sysInvokeSignedC (s.stackSp - 128) (s.stackSp - 128 + 56) 1 sig 1
            SolanaM.require (rc == 0) rc) s1 ∧
      reqOf s1 (s.stackSp - 128) =
        { Instruction.systemAllocate (keyOf s (pda + 8)) space.toNat with
          programId := keyOf s (sys + 8) } := by
  have hb := sp_sub s.stackSp 128 hsp
  unfold systemAllocateWithSeeds
  cpi_unfold
  refine ⟨?s1, ?ag, ?hd, ?sp, ?eq, ?rq⟩
  case eq => rfl
  case hd => rfl
  case sp => rfl
  all_goals generalize s.stackSp - 128 = b at hb ⊢
  all_goals simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rs Rp
  case ag => cpi_frame
  case rq =>
    simp only [reqOf, UInt64.add_zero, ABI.accKeyOffset]
    cpi_read
    rw [readBytes_u32_u64 _ _ _ _ (by cpi_disch)]
    rfl

set_option maxHeartbeats 4000000 in
/-- **System `Assign`, every input.** `systemAssignWithSeeds sys pda owner signers` writes only
`[b, b + 152)` (`b = sp - 152`) and makes exactly one call
`sol_invoke_signed_c(b, b + 56, 1 info, signers, 1)`, whose instruction is Solanalib's
`systemAssign pda owner` (meta `pda` signer+writable; data `u32le 1 ‖ owner`), the owner being
the 32 bytes at `owner` at entry. -/
theorem systemAssign_req (sys pda : AccountView) (owner sig : UInt64) (s : SvmState)
    (hsp : STACK_LO + 152 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI)
    (Rs : OffStackRange (sys + 8) 32) (Rp : OffStackRange (pda + 8) 32)
    (Ro : OffStackRange owner 32) :
    ∃ s1 : SvmState,
      SameOutside (s.stackSp - 152).toNat ((s.stackSp - 152).toNat + 152) s s1 ∧
      s1.cpiHandler = s.cpiHandler ∧ s1.stackSp = s.stackSp - 152 ∧
      systemAssignWithSeeds sys pda owner sig s =
        (do let rc ← sysInvokeSignedC (s.stackSp - 152) (s.stackSp - 152 + 56) 1 sig 1
            SolanaM.require (rc == 0) rc) s1 ∧
      reqOf s1 (s.stackSp - 152) =
        { Instruction.systemAssign (keyOf s (pda + 8)) (keyOf s owner) with
          programId := keyOf s (sys + 8) } := by
  have hb := sp_sub s.stackSp 152 hsp
  unfold systemAssignWithSeeds
  cpi_unfold
  refine ⟨?s1, ?ag, ?hd, ?sp, ?eq, ?rq⟩
  case eq => rfl
  case hd => rfl
  case sp => rfl
  all_goals generalize s.stackSp - 152 = b at hb ⊢
  all_goals simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rs Rp Ro
  case ag => cpi_frame
  case rq =>
    simp only [reqOf, UInt64.add_zero, ABI.accKeyOffset]
    cpi_read
    rw [readBytes_u32_4u64 _ _ _ _ _ _ _ (by cpi_disch), ← readBytes32_words]
    simp only [Instruction.systemAssign, Solanalib.Specs.Core.Instruction.make,
      Solanalib.Specs.Core.Instruction.accountMeta,
      ofBytes_bytes_of_len _ (readBytes_length' _ _ _)]
    rfl

end HookVerif
