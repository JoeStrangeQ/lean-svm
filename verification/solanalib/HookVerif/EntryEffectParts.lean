/-
  HookVerif.EntryEffectParts
  `EntryEffect` split by instruction. A successful entrypoint run has at least 8 bytes of
  instruction data and a first word equal to one of the five discriminators (any other run
  fails), so `EntryEffect` follows from five per-instruction parts:
  `ExecuteEffect`, `SetConfigEffect` (proven in `EntryEffectNoCpi`), and `InitializeEffect`,
  `SetWalletEffect`, `UpdateListEffect` (open).
-/
import HookVerif.InvariantLink

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Frame TxState Profile serialize recordOffset instrDataOffset Pubkey
  CryptoPrimitives)

/-- An `EntryRun` whose instruction data has at least 8 bytes and starts with the word `d`. -/
def EntryRunWith (p : Profile) (ts : TxState) (f : Frame) (ts' : TxState) (d : UInt64) : Prop :=
  EntryRun p ts f ts' ∧ 8 ≤ f.data.length ∧ du64 f.data 0 = d

/-- Every run of the hook for discriminator `d`, read back, is a `HookEffect`. -/
def PartEffect (C : CryptoPrimitives) (P : Pubkey) (d : UInt64) : Prop :=
  ∀ (p : Profile) ts f ts', ts.key f.programIdx = P → EntryRunWith p ts f ts' d →
    HookEffect C P ts ts'

/-- `Execute` part (proven: `executeEffect_holds`). -/
def ExecuteEffect (C : CryptoPrimitives) (P : Pubkey) : Prop := PartEffect C P EXECUTE_DISC
/-- `SetConfig` part (proven: `setConfigEffect_holds`). -/
def SetConfigEffect (C : CryptoPrimitives) (P : Pubkey) : Prop := PartEffect C P SET_CONFIG_DISC
/-- `InitializeExtraAccountMetaList` part (open). -/
def InitializeEffect (C : CryptoPrimitives) (P : Pubkey) : Prop :=
  PartEffect C P INIT_EXTRA_METAS_DISC
/-- `SetWallet` part (open). -/
def SetWalletEffect (C : CryptoPrimitives) (P : Pubkey) : Prop := PartEffect C P SET_WALLET_DISC
/-- `UpdateExtraAccountMetaList` part (open). -/
def UpdateListEffect (C : CryptoPrimitives) (P : Pubkey) : Prop :=
  PartEffect C P UPDATE_EXTRA_METAS_DISC

section
variable {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}

/-- The handler call the entrypoint makes for each discriminator, on a serialized input. -/
def rb_dispatch (p : Profile) (ts : TxState) (f : Frame) (d : UInt64) : SolanaM Unit :=
  let n := UInt64.ofNat f.accounts.length
  let a0 := inAt (recordOffset .v1 p ts f 0)
  let pg := inAt (instrDataOffset .v1 p ts f + f.data.length)
  let ix : LeanSVM.ByteSlice := ⟨inAt (instrDataOffset .v1 p ts f), UInt64.ofNat f.data.length⟩
  if d == EXECUTE_DISC then handleExecute a0 n pg ix
  else if d == SET_WALLET_DISC then handleSetWallet a0 n pg ix.ptr ix.len
  else if d == SET_CONFIG_DISC then handleSetConfig a0 n pg ix.ptr ix.len
  else if d == INIT_EXTRA_METAS_DISC then handleInitialize a0 n pg ix.ptr ix.len
  else if d == UPDATE_EXTRA_METAS_DISC then handleUpdateList a0 n pg ix.ptr ix.len
  else SolanaM.fail Err.invalidInstructionData

/-- **The entrypoint on a serialized input with ≥ 8 data bytes is `rb_dispatch` on the first
data word.** -/
theorem rb_entrypoint_dispatch (hL : Loaded s (serialize .v1 p ts f))
    (hn : f.accounts.length ≤ 255) (h8 : 8 ≤ f.data.length) :
    entrypoint (inAt 0) s = rb_dispatch p ts f (du64 f.data 0) s := by
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  unfold entrypoint
  rw [bind_eq_of_ok (parseIxOnly_eq hL hn)]
  dsimp only
  have hdl : (UInt64.ofNat f.data.length).toNat = f.data.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hge : decide (UInt64.ofNat f.data.length ≥ 8) = true := by
    simp only [decide_eq_true_eq, ge_iff_le]
    exact UInt64.le_iff_toNat_le.mpr (by rw [hdl]; simpa using h8)
  rw [hge]
  show (SolanaM.require true _ >>= _) s = _
  rw [bind_eq_of_ok (require_true _ s), loadU64_bind]
  have hd : s.readU64 (inAt (instrDataOffset .v1 p ts f) + 0) = du64 f.data 0 := by
    rw [UInt64.add_zero]
    rw [readU64_inAt (by omega) (fun k => f.data.getD (0 + k) 0)
      (fun k hk => by rw [hL.ix_byte (by omega), Nat.zero_add])]
    rfl
  rw [hd]
  rfl

/-- With fewer than 8 data bytes the entrypoint fails. -/
theorem rb_entrypoint_short (hL : Loaded s (serialize .v1 p ts f))
    (hn : f.accounts.length ≤ 255) (h8 : f.data.length < 8) :
    ∃ c t, entrypoint (inAt 0) s = .err c t := by
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  unfold entrypoint
  rw [bind_eq_of_ok (parseIxOnly_eq hL hn)]
  dsimp only
  have hdl : (UInt64.ofNat f.data.length).toNat = f.data.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hge : decide (UInt64.ofNat f.data.length ≥ 8) = false := by
    simp only [decide_eq_false_iff_not, ge_iff_le]
    intro h; have := UInt64.le_iff_toNat_le.mp h; rw [hdl] at this; simp at this; omega
  rw [hge]
  exact ⟨_, _, require_bind_false _ s⟩

end

/-- A successful `EntryRun` has ≥ 8 data bytes and one of the five discriminators. -/
theorem rb_entryRun_disc {p : Profile} {ts : TxState} {f : Frame} {ts' : TxState}
    (h : EntryRun p ts f ts') :
    8 ≤ f.data.length ∧ (du64 f.data 0 = EXECUTE_DISC ∨ du64 f.data 0 = SET_WALLET_DISC ∨
      du64 f.data 0 = SET_CONFIG_DISC ∨ du64 f.data 0 = INIT_EXTRA_METAS_DISC ∨
      du64 f.data 0 = UPDATE_EXTRA_METAS_DISC) := by
  obtain ⟨s, s', hL, _, hn, _, hr, _⟩ := h
  by_cases h8 : 8 ≤ f.data.length
  · refine ⟨h8, ?_⟩
    rw [rb_entrypoint_dispatch hL hn h8] at hr
    unfold rb_dispatch at hr
    generalize du64 f.data 0 = d at hr ⊢
    by_cases e1 : d = EXECUTE_DISC; · exact Or.inl e1
    by_cases e2 : d = SET_WALLET_DISC; · exact Or.inr (Or.inl e2)
    by_cases e3 : d = SET_CONFIG_DISC; · exact Or.inr (Or.inr (Or.inl e3))
    by_cases e4 : d = INIT_EXTRA_METAS_DISC; · exact Or.inr (Or.inr (Or.inr (Or.inl e4)))
    by_cases e5 : d = UPDATE_EXTRA_METAS_DISC; · exact Or.inr (Or.inr (Or.inr (Or.inr e5)))
    exfalso
    simp only [beq_iff_eq, e1, e2, e3, e4, e5, ite_false] at hr
    cases hr
  · obtain ⟨c, t, he⟩ := rb_entrypoint_short hL hn (by omega)
    rw [he] at hr; cases hr

/-- **`EntryEffect` from the five parts.** -/
theorem entryEffect_of_parts {C : CryptoPrimitives} {P : Pubkey}
    (hx : ExecuteEffect C P) (hc : SetConfigEffect C P) (hi : InitializeEffect C P)
    (hw : SetWalletEffect C P) (hu : UpdateListEffect C P) : EntryEffect C P := by
  intro p ts f ts' hk hr
  obtain ⟨h8, hd⟩ := rb_entryRun_disc hr
  rcases hd with e | e | e | e | e
  · exact hx p ts f ts' hk ⟨hr, h8, e⟩
  · exact hw p ts f ts' hk ⟨hr, h8, e⟩
  · exact hc p ts f ts' hk ⟨hr, h8, e⟩
  · exact hi p ts f ts' hk ⟨hr, h8, e⟩
  · exact hu p ts f ts' hk ⟨hr, h8, e⟩

end HookVerif
