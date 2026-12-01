/-
  HookVerif.FxiwWriteConfig
  `writeConfig d ...` (the last step of `Initialize`): it writes only `[d, d + 96)` and leaves
  the tag `T H C F` at `d` and the 32-byte mint read at `mk` at `d + 16`.
-/
import HookVerif.CfEntryWrite

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- The twelve zero words of a 96-byte config. -/
def fxiwZero12 (S : SvmState) (d : UInt64) : SvmState :=
  (cfZero11 S d).writeU64 (d + 88) 0

theorem fxiw_zeroWords_12 {β : Type} (d : UInt64) (f : Unit → SolanaM β) (S : SvmState) :
    (zeroWords d 0 (CONFIG_SIZE >>> 3) >>= f) S = f () (fxiwZero12 S d) := by
  have e : CONFIG_SIZE >>> 3 = 12 := by decide
  rw [e]
  simp only [cf_zeroWords_succ _ _ _ (by decide : (12 : UInt64) ≠ 0),
    cf_zeroWords_succ _ _ _ (by decide : (11 : UInt64) ≠ 0),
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

set_option maxHeartbeats 4000000 in
/-- **The config write.** `writeConfig d ...` from `S` writes only `[d, d + 96)` and leaves
there the tag bytes `T H C F` and, at `d + 16`, the 32-byte mint read at `mk` in `S` (which lies
outside `[d, d + 96)`). -/
theorem fxiw_writeConfig (d mk ak : UInt64) (cb lb sh pa : UInt8) (mx : UInt64) (S t : SvmState)
    (hd : d.toNat + 96 < 2 ^ 64) (hmk : mk.toNat + 32 ≤ 2 ^ 64)
    (dmk : mk.toNat + 32 ≤ d.toNat ∨ d.toNat + 96 ≤ mk.toNat)
    (h : writeConfig d cb lb sh pa mx mk ak S = .ok () t) :
    (∀ x : UInt64, (x.toNat < d.toNat ∨ d.toNat + 96 ≤ x.toNat) → t.mem x = S.mem x) ∧
      t.mem d = 0x54 ∧ t.mem (d + 1) = 0x48 ∧ t.mem (d + 2) = 0x43 ∧ t.mem (d + 3) = 0x46 ∧
      t.readU64 (d + 16) = S.readU64 mk ∧ t.readU64 (d + 16 + 8) = S.readU64 (mk + 8) ∧
      t.readU64 (d + 16 + 16) = S.readU64 (mk + 16) ∧
      t.readU64 (d + 16 + 24) = S.readU64 (mk + 24) := by
  have e : writeConfig d cb lb sh pa mx mk ak = (do
      zeroWords d 0 (CONFIG_SIZE >>> 3)
      storeU32 d 0 CONFIG_MAGIC
      storeU8 d 4 cb
      storeU8 d 5 pa
      storeU8 d 6 lb
      storeU8 d 7 sh
      pubkeyCopy (d + 16) mk
      pubkeyCopy (d + 48) ak
      storeU64 d 80 mx : SolanaM Unit) := rfl
  rw [e, fxiw_zeroWords_12] at h
  simp only [Bind.bind, SolanaM.bind, storeU32, rawStoreU32, storeU8, rawStoreU8, storeU64,
    rawStoreU64, pubkeyCopy, rawLoadU64] at h
  have ht := h
  injection ht with _ ht
  subst ht
  unfold fxiwZero12 cfZero11
  have h3 : d + 3 = d + 2 + 1 := by rw [UInt64.add_assoc]; rfl
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := cf_b) only [mem_writeU64_off, mem_writeU8_off, mem_writeU32_off,
    readU64_writeU64_self, readU64_writeU64_ne, readU64_writeU8_ne, readU64_writeU32_ne,
    mem_writeU8_self, UInt64.add_zero]
  all_goals try rfl
  case refine_2 => rw [(cf_writeU32_bytes _ _ _ (by cf_b)).1]; rfl
  case refine_3 => rw [(cf_writeU32_bytes _ _ _ (by cf_b)).2.1]; rfl
  case refine_4 => rw [(cf_writeU32_bytes _ _ _ (by cf_b)).2.2.1]; rfl
  case refine_5 => rw [h3, ← h3, (cf_writeU32_bytes _ _ _ (by cf_b)).2.2.2]; rfl

end HookVerif
