/-
  HookVerif.FxulPrefix
  `UpdateExtraAccountMetaList` on success is: checks that write only the stack, then the
  tail `fxul_tail` (top-up, resize, refund, list write, list-shape byte) run from a state
  that agrees with the entry state off the stack.
-/
import HookVerif.CpiSymHandlers

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- The tail of `handleUpdateList`, verbatim, after the rent minimum is known: validation `v`,
System program `sys`, payer `y`, config `c`, list shape `shape`, the list's data length at
entry `oldLen` and the rent minimum `rent` for the new size. -/
def fxul_tail (v sys y c : AccountView) (shape : UInt8) (oldLen rent : UInt64) :
    SolanaM Unit := do
  let newLen := listSize shape
  let cur ← AccountView.lamports v
  if cur < rent then
    systemTransfer sys y v (rent - cur)
  resizeAccount v newLen
  if newLen < oldLen then
    let cur2 ← AccountView.lamports v
    let excess := cur2 - rent
    let pl ← AccountView.lamports y
    AccountView.setLamports v rent
    AccountView.setLamports y (← checkedAdd64 pl excess)
  writeValidationList (AccountView.dataPtr v) shape
  AccountView.writeDataU8 c 7 shape

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`UpdateExtraAccountMetaList` = checks + `fxul_tail`.** On success, the list shape at entry
is 0 or 1, and the handler ran `fxul_tail` (with the entry shape, the entry data length of the
validation account and the live rent minimum for the new size) from a state `S2` that agrees
with the entry state off the stack, has the same callee and Rent sysvar, and `sp = top - 184`. -/
theorem fxul_prefix (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleUpdateList a0 n progId ixPtr ixLen s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (Rix : OffStackRange (ixPtr + 8) 1)
    (Rl : OffStackRange (a0 + 72) 16) :
    ∃ (S2 : SvmState) (rent : UInt64),
      rent = rentExemptMinimumOf s.rentLamportsPerByte ((s.rentExemptionThreshold >>> 52) - 1023)
        (listSize (s.readU8 (ixPtr + 8))) ∧
      s.readU8 (ixPtr + 8) ≤ 1 ∧
      Agree s S2 ∧ SameEnv s S2 ∧ S2.stackSp.toNat = STACK_HI - 184 ∧
      fxul_tail a0 (nxt s (nxt s (nxt s a0)))
        (if s.mem (nxt s (nxt s (nxt s (nxt s (nxt s a0))))) = ABI.nonDupMarker then
          nxt s (nxt s (nxt s (nxt s (nxt s a0)))) else nxt s (nxt s a0))
        (nxt s (nxt s (nxt s (nxt s a0)))) (s.readU8 (ixPtr + 8)) (s.readU64 (a0 + 80)) rent
        S2 = .ok () s' := by
  unfold handleUpdateList at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, h⟩ := require_bind_ok h
  simp only [nextCursor_bind] at h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := resolveDup_bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  cases (nw_checkSystemProg _).ok h1
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  cases (nw_checkConfigAuthority _ _ _).ok h2
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  cases (nw_checkMetaListCount _ _).ok h3
  have h3 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned24] at h3
  try dsimp only at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h3
  rw [writeValidationSeed_eq] at h4
  cases h4
  obtain ⟨b, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := require_bind_ok h
  have hsp0 : s.stackSp = 0x200001000 := UInt64.toNat_inj.mp (by rw [hsp]; rfl)
  rw [hsp0] at h5
  simp only [UInt64.reduceSub] at h5
  obtain ⟨ag5, sp5⟩ := pdaMatches3_ok h5
    (by change STACK_LO + 136 ≤ (8589938664 : UInt64).toNat; decide)
    (by change (8589938664 : UInt64).toNat ≤ STACK_HI; decide)
  have ag4 : Agree s ((({ s with stackSp := 0x200000FE8 } : SvmState).writeU64 (0x200000FE8 + 0)
      VALIDATION_SEED_W0).writeU64 (0x200000FE8 + 8) VALIDATION_SEED_W1 |>.writeU64
      (0x200000FE8 + 16) VALIDATION_SEED_W2) := by
    intro x hx
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    simp only [UInt64.reduceAdd]
    memsimp
  have ag := ag4.trans ag5
  change s5.stackSp.toNat = (8589938664 : UInt64).toNat - 136 at sp5
  simp only [UInt64.reduceToNat] at sp5
  rw [loadU8_bind] at h
  obtain ⟨hle, h⟩ := require_bind_ok h
  have hshape : s5.readU8 (ixPtr + 8) = s.readU8 (ixPtr + 8) := readU8_agree ag Rix
  have hold : s5.readU64 (a0 + 80) = s.readU64 (a0 + 80) :=
    readU64_agree ag (by
      have := Rl.sub 8 8 (by decide)
      rwa [UInt64.add_assoc] at this)
  have env5 : SameEnv s s5 := by
    have := (env_pdaMatches3 _ _ _ _ _ _).prop _ _ _ h5
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hle' : s.readU8 (ixPtr + 8) ≤ 1 := by rw [← hshape]; simpa using hle
  split at h
  all_goals try rw [bind_eq_of_ok (loadPolicyConfig_eq _ _)] at h
  all_goals try (obtain ⟨_, h⟩ := require_bind_ok h)
  all_goals
    rw [dataLen_bind] at h
    obtain ⟨rent, S2, hr, h⟩ := bind_ok h
    obtain ⟨hv, _, _, _, _, _, agr⟩ := getRentExemptMinimum_ok hr
      (by rw [sp5]; decide) (by rw [sp5]; decide)
    have env2 : SameEnv s S2 := env5.trans ((env_getRentExemptMinimum _).prop _ _ _ hr)
    simp only [env5.2.1, env5.2.2] at hv
    rw [hshape] at hv
    refine ⟨S2, rent, hv, hle', ag.trans agr, env2, ?_, ?_⟩
    · rw [getRentExemptMinimum_sp hr, sp_sub _ _ (by rw [sp5]; decide), sp5]; decide
    · rw [hshape, hold] at h
      exact h

end HookVerif
