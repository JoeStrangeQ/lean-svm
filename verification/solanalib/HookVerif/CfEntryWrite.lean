/-
  HookVerif.CfEntryWrite
  The last step of `SetWallet` on a new entry: the 88 data bytes it writes after creating the
  account (zero, then tag, bump, flags, mint, wallet).
-/
import HookVerif.CfCreatePda
import HookVerif.SetConfigFrame

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

theorem cf_zeroWords_succ (b o n : UInt64) (hn : n ≠ 0) :
    zeroWords b o n = (storeU64 b o 0 >>= fun _ => zeroWords b (o + 8) (n - 1)) := by
  rw [zeroWords.eq_def]; simp [hn]

theorem cf_zeroWords_zero (b o : UInt64) : zeroWords b o 0 = pure () := by
  rw [zeroWords.eq_def]; rfl

/-- The eleven zero words of an 88-byte entry. -/
def cfZero11 (S : SvmState) (d : UInt64) : SvmState :=
  (((((((((((S.writeU64 (d + 0) 0).writeU64 (d + 8) 0).writeU64 (d + 16) 0).writeU64 (d + 24) 0
    ).writeU64 (d + 32) 0).writeU64 (d + 40) 0).writeU64 (d + 48) 0).writeU64 (d + 56) 0
    ).writeU64 (d + 64) 0).writeU64 (d + 72) 0).writeU64 (d + 80) 0)

theorem cf_zeroWords_11 {β : Type} (d : UInt64) (f : Unit → SolanaM β) (S : SvmState) :
    (zeroWords d 0 (ENTRY_SIZE >>> 3) >>= f) S = f () (cfZero11 S d) := by
  have e : ENTRY_SIZE >>> 3 = 11 := by decide
  rw [e]
  simp only [cf_zeroWords_succ _ _ _ (by decide : (11 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (10 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (9 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (8 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (7 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (6 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (5 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (4 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (3 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (2 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (1 : UInt64) ≠ 0), UInt64.reduceSub, cf_zeroWords_zero,
    UInt64.reduceAdd]
  rfl

/-- Discharge `toNat` side conditions on `d + literal`. -/
macro "cf_b" : tactic => `(tactic| (simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega))

set_option maxHeartbeats 4000000 in
/-- **The entry data write.** Starting from `S`, the tail of `SetWallet`'s creation branch writes
only `[d, d + 88)` (`d = E + 88`), and leaves there: tag bytes `T H W E`, the flag byte `fl`, zero
bytes 6, 7 and 72..88, the 32-byte mint read at `mk` and the 32-byte wallet read at `wk`
(both read from `S`, as they lie outside `[d, d + 88)`). Byte 4 is the bump (not stated). -/
theorem cf_entryWrite (E mk wk key : UInt64) (fl : UInt8) (S t : SvmState)
    (hd : E.toNat + 176 < 2 ^ 64) (hmk : mk.toNat + 32 ≤ 2 ^ 64) (hwk : wk.toNat + 32 ≤ 2 ^ 64)
    (dmk : mk.toNat + 32 ≤ E.toNat + 88 ∨ E.toNat + 176 ≤ mk.toNat)
    (dwk : wk.toNat + 32 ≤ E.toNat + 88 ∨ E.toNat + 176 ≤ wk.toNat)
    (h : (do
      zeroWords (E + 88) 0 (ENTRY_SIZE >>> 3)
      storeU32 (E + 88) 0 ENTRY_MAGIC
      storeU8 (E + 88) 4 (← loadU8 key 32)
      storeU8 (E + 88) 5 fl
      pubkeyCopy (E + 88 + 8) mk
      pubkeyCopy (E + 88 + 40) wk : SolanaM Unit) S = .ok () t) :
    (∀ x : UInt64, (x.toNat < E.toNat + 88 ∨ E.toNat + 176 ≤ x.toNat) → t.mem x = S.mem x) ∧
      t.mem (E + 88) = 0x54 ∧ t.mem (E + 88 + 1) = 0x48 ∧ t.mem (E + 88 + 2) = 0x57 ∧
      t.mem (E + 88 + 3) = 0x45 ∧ t.mem (E + 88 + 5) = fl ∧ t.mem (E + 88 + 6) = 0 ∧
      t.mem (E + 88 + 7) = 0 ∧
      t.readU64 (E + 88 + 8) = S.readU64 mk ∧ t.readU64 (E + 88 + 8 + 8) = S.readU64 (mk + 8) ∧
      t.readU64 (E + 88 + 8 + 16) = S.readU64 (mk + 16) ∧
      t.readU64 (E + 88 + 8 + 24) = S.readU64 (mk + 24) ∧
      t.readU64 (E + 88 + 40) = S.readU64 wk ∧ t.readU64 (E + 88 + 40 + 8) = S.readU64 (wk + 8) ∧
      t.readU64 (E + 88 + 40 + 16) = S.readU64 (wk + 16) ∧
      t.readU64 (E + 88 + 40 + 24) = S.readU64 (wk + 24) ∧
      t.readU64 (E + 88 + 72) = 0 ∧ t.readU64 (E + 88 + 80) = 0 := by
  rw [cf_zeroWords_11] at h
  simp only [Bind.bind, SolanaM.bind, storeU32, rawStoreU32, storeU8, rawStoreU8, loadU8, rawLoadU8,
    pubkeyCopy, rawLoadU64, rawStoreU64] at h
  have ht := h
  injection ht with _ ht
  subst ht
  generalize hD : E + 88 = d
  have hdn : d.toNat = E.toNat + 88 := by rw [← hD]; cf_b
  clear hD
  unfold cfZero11
  have h3 : d + 3 = d + 2 + 1 := by rw [UInt64.add_assoc]; rfl
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := cf_b) only [mem_writeU64_off, mem_writeU8_off, mem_writeU32_off,
    readU64_writeU64_self, readU64_writeU64_ne, readU64_writeU8_ne, readU64_writeU32_ne,
    mem_writeU8_self, UInt64.add_zero]
  all_goals try rfl
  case refine_2 => rw [(cf_writeU32_bytes _ _ _ (by cf_b)).1]; rfl
  case refine_3 => rw [(cf_writeU32_bytes _ _ _ (by cf_b)).2.1]; rfl
  case refine_4 => rw [(cf_writeU32_bytes _ _ _ (by cf_b)).2.2.1]; rfl
  case refine_5 => rw [h3, ← h3, (cf_writeU32_bytes _ _ _ (by cf_b)).2.2.2]; rfl
  case refine_7 => rw [mem_writeU64_gen _ _ _ _ (by cf_b), if_pos (by cf_b)]; simp
  case refine_8 => rw [mem_writeU64_gen _ _ _ _ (by cf_b), if_pos (by cf_b)]; simp

end HookVerif
