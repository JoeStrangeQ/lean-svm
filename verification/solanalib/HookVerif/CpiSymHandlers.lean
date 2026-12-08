/-
  HookVerif.CpiSymHandlers
  The System CPIs at their call sites in the handlers: the lamports passed are the live rent
  minimum for the exact size (or the exact shortfall), and the request is Solanalib's
  constructor value (`CpiSymSystem`).
-/
import HookVerif.CpiSymSystem
import HookVerif.ChecksPdaExec
import HookVerif.Rent

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (RentParams)
open Solanalib.Specs.Core (Instruction.systemTransfer)

/-! ### The callee and the Rent sysvar do not change during a handler -/

/-- Same CPI callee and Rent sysvar. -/
def SameEnv (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.rentLamportsPerByte = s.rentLamportsPerByte ∧
    t.rentExemptionThreshold = s.rentExemptionThreshold

theorem SameEnv.trans {s t u : SvmState} (h1 : SameEnv s t) (h2 : SameEnv t u) : SameEnv s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

structure EnvKeep {α : Type} (m : SolanaM α) : Prop where
  prop : ∀ s a t, m s = .ok a t → SameEnv s t

theorem EnvKeep.of_noWrite {α : Type} {m : SolanaM α} (h : NoWrite m) : EnvKeep m :=
  ⟨fun _ _ _ hm => by cases h.ok hm; exact ⟨rfl, rfl, rfl⟩⟩

theorem EnvKeep.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : EnvKeep m)
    (hf : ∀ a, EnvKeep (f a)) : EnvKeep (m >>= f) :=
  ⟨fun s b t h => by
    obtain ⟨a, s1, h1, h2⟩ := bind_ok h
    exact (hm.prop _ _ _ h1).trans ((hf a).prop _ _ _ h2)⟩

theorem EnvKeep.ite {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} (h1 : EnvKeep m1)
    (h2 : EnvKeep m2) : EnvKeep (if c then m1 else m2) := by
  split <;> assumption

theorem EnvKeep.pure {α : Type} (a : α) : EnvKeep (Pure.pure a : SolanaM α) :=
  .of_noWrite (NoWrite.pure a)

theorem EnvKeep.require (c : Bool) (e : UInt64) : EnvKeep (SolanaM.require c e) :=
  .of_noWrite (NoWrite.require c e)

theorem EnvKeep.storeU64 (p o v : UInt64) : EnvKeep (storeU64 p o v) :=
  ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
theorem EnvKeep.storeU8 (p o : UInt64) (v : UInt8) : EnvKeep (storeU8 p o v) :=
  ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
theorem EnvKeep.storeU32 (p o : UInt64) (v : UInt32) : EnvKeep (storeU32 p o v) :=
  ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
theorem EnvKeep.stackAlloc (n : UInt64) : EnvKeep (stackAlloc n) :=
  ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩

theorem writeBytes_env (s : SvmState) : ∀ (a : UInt64) (bs : List UInt8),
    SameEnv s (s.writeBytes a bs)
  | _, [] => ⟨rfl, rfl, rfl⟩
  | a, b :: bs => by
    have := writeBytes_env (s.writeU8 a b) (a + 1) bs
    exact ⟨this.1, this.2.1, this.2.2⟩

theorem EnvKeep.sha256 (v l out : UInt64) : EnvKeep (sha256 v l out) :=
  ⟨fun s _ t h => by
    change sysSha256 v l out s = _ at h
    unfold sysSha256 at h
    split at h
    · cases h
    · cases h; exact writeBytes_env _ _ _⟩

theorem EnvKeep.getRent (p : UInt64) : EnvKeep (getRent p) :=
  ⟨fun s _ t h => by
    change sysGetRent p s = _ at h
    unfold sysGetRent at h
    by_cases c0 : (p == 0) = true
    · rw [if_pos c0] at h; cases h; exact ⟨rfl, rfl, rfl⟩
    rw [if_neg c0] at h
    by_cases c1 : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || p.toNat % 8 != 0) = true
    · rw [if_pos c1] at h; cases h
    · rw [if_neg c1] at h; cases h; exact writeBytes_env _ _ _⟩

macro "envkeep" : tactic =>
  `(tactic| repeat' (first
    | intro _
    | with_reducible apply EnvKeep.bind
    | with_reducible apply EnvKeep.ite
    | with_reducible apply EnvKeep.require
    | with_reducible apply EnvKeep.pure
    | with_reducible apply EnvKeep.storeU64
    | with_reducible apply EnvKeep.storeU32
    | with_reducible apply EnvKeep.storeU8
    | with_reducible apply EnvKeep.stackAlloc
    | with_reducible apply EnvKeep.sha256
    | with_reducible apply EnvKeep.getRent
    | exact EnvKeep.of_noWrite (NoWrite.loadU64 _ _)
    | exact EnvKeep.of_noWrite (NoWrite.loadU8 _ _)
    | exact EnvKeep.of_noWrite (nw_pubkeyEq _ _)))

theorem getRentExemptMinimum_sp {space : UInt64} {s t : SvmState} {v : UInt64}
    (h : getRentExemptMinimum space s = .ok v t) : t.stackSp.toNat = (s.stackSp - 24).toNat := by
  unfold getRentExemptMinimum at h
  obtain ⟨_, h⟩ := require_bind_ok h
  have h1 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned24] at h1
  obtain ⟨rc, s2, h2, h⟩ := bind_ok h1
  unfold getRent sysGetRent at h2
  by_cases c0 : (s.stackSp - 24 == 0) = true
  · rw [if_pos c0] at h2
    cases h2
    obtain ⟨hc, _⟩ := require_bind_ok h
    exact absurd hc (by decide)
  rw [if_neg c0] at h2
  by_cases c1 : (decide ((s.stackSp - 24).toNat ≥ ACC_MEM_LO.toNat) ||
      (s.stackSp - 24).toNat % 8 != 0) = true
  · rw [if_pos c1] at h2; cases h2
  · rw [if_neg c1] at h2
    cases h2
    obtain ⟨_, h⟩ := require_bind_ok h
    loads at h
    obtain ⟨_, h⟩ := require_bind_ok h
    obtain ⟨_, h⟩ := require_bind_ok h
    obtain ⟨_, h⟩ := require_bind_ok h
    cases h
    rw [writeBytes_stackSp]

theorem env_pdaMatches3 (e l n k b p : Ptr) : EnvKeep (pdaMatches3 e l n k b p) := by
  unfold pdaMatches3; envkeep

theorem env_getRentExemptMinimum (n : UInt64) : EnvKeep (getRentExemptMinimum n) := by
  unfold getRentExemptMinimum; envkeep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`UpdateExtraAccountMetaList` top-up.** On success, the handler computed
`rent = getRentExemptMinimum (listSize shape)` (51 or 121 bytes, `shape` read at entry) from the
live Rent sysvar, read the validation account's lamports `cur` (its entry value), and, exactly
when `cur < rent`, called `systemTransfer sysProg payer validation (rent - cur)` from a state
`S2` that agrees with the entry state off the stack. -/
theorem updateList_topup (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleUpdateList a0 n progId ixPtr ixLen s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (Rix : OffStackRange (ixPtr + 8) 1)
    (Rl : OffStackRange (a0 + 72) 8) :
    ∃ (S2 : SvmState) (rent : UInt64),
      rent = rentExemptMinimumOf s.rentLamportsPerByte ((s.rentExemptionThreshold >>> 52) - 1023)
        (listSize (s.readU8 (ixPtr + 8))) ∧
      s.rentLamportsPerByte < 0x100000000 ∧ (1023 : UInt64) ≤ s.rentExemptionThreshold >>> 52 ∧
      s.rentExemptionThreshold >>> 52 ≤ 1030 ∧ s.rentExemptionThreshold &&& 0x800FFFFFFFFFFFFF = 0 ∧
      Agree s S2 ∧ S2.cpiHandler = s.cpiHandler ∧ S2.stackSp.toNat = STACK_HI - 184 ∧
      S2.rentLamportsPerByte = s.rentLamportsPerByte ∧
      (s.readU64 (a0 + 72) < rent → ∃ S3, systemTransfer (nxt s (nxt s (nxt s a0)))
        (if s.mem (nxt s (nxt s (nxt s (nxt s (nxt s a0))))) = ABI.nonDupMarker then
          nxt s (nxt s (nxt s (nxt s (nxt s a0)))) else nxt s (nxt s a0))
        a0 (rent - s.readU64 (a0 + 72)) S2 = .ok () S3) := by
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
  obtain ⟨_, h⟩ := require_bind_ok h
  have hshape : s5.readU8 (ixPtr + 8) = s.readU8 (ixPtr + 8) := readU8_agree ag Rix
  have hcur : s5.readU64 (a0 + 72) = s.readU64 (a0 + 72) := readU64_agree ag Rl
  split at h
  all_goals try rw [bind_eq_of_ok (loadPolicyConfig_eq _ _)] at h
  all_goals try (obtain ⟨_, h⟩ := require_bind_ok h)
  all_goals
    rw [dataLen_bind] at h
    obtain ⟨rent, S2, hr, h⟩ := bind_ok h
    rw [lamports_bind] at h
    obtain ⟨hv, hlen, hL, hm, he1, he2, agr⟩ := getRentExemptMinimum_ok hr
      (by rw [sp5]; decide) (by rw [sp5]; decide)
    have hcur2 : S2.readU64 (a0 + 72) = s.readU64 (a0 + 72) := (readU64_agree agr Rl).trans hcur
    have env5 : SameEnv s s5 := by
      have := (env_pdaMatches3 _ _ _ _ _ _).prop _ _ _ h5
      exact ⟨this.1, this.2.1, this.2.2⟩
    have env2 : SameEnv s S2 := env5.trans ((env_getRentExemptMinimum _).prop _ _ _ hr)
    simp only [env5.2.1, env5.2.2] at hv hL hm he1 he2
    rw [hshape] at hv
    refine ⟨S2, rent, hv, hL, he1, he2, hm, ag.trans agr, ?_, ?_, ?_, ?_⟩
    · exact env2.1
    · rw [getRentExemptMinimum_sp hr, sp_sub _ _ (by rw [sp5]; decide), sp5]; decide
    · exact env2.2.1
    · intro hlt
      split at h
      · obtain ⟨_, S3, ht, _⟩ := bind_ok h
        rw [hcur2] at ht
        exact ⟨S3, ht⟩
      · next hn => rw [hcur2] at hn; exact absurd hlt hn

/-! ### `createPdaAccount`: the sequence of System requests -/

/-- **`createPdaAccount`, every input.** It reads the account's lamports `cur`; when
`cur < rent` it first calls `systemTransfer sys payer pda (rent - cur)` (the exact shortfall),
then `systemAllocateWithSeeds sys pda space signers` and `systemAssignWithSeeds sys pda owner
signers`. With `systemTransfer_req`, `systemAllocate_req` and `systemAssign_req` (each for every
state) this fixes every request it makes: Solanalib's `systemTransfer payer pda (rent - cur)`,
`systemAllocate pda space`, `systemAssign pda owner`, the last two signed by the one
`SolSignerSeedsC` at `signers`. -/
theorem createPdaAccount_steps (sys payer pda : AccountView) (space rent owner sig : UInt64)
    (s : SvmState) :
    createPdaAccount sys payer pda space rent owner sig s =
      if s.readU64 (pda + 72) < rent then
        (systemTransfer sys payer pda (rent - s.readU64 (pda + 72)) >>= fun _ =>
          systemAllocateWithSeeds sys pda space sig >>= fun _ =>
          systemAssignWithSeeds sys pda owner sig) s
      else
        (systemAllocateWithSeeds sys pda space sig >>= fun _ =>
          systemAssignWithSeeds sys pda owner sig) s := by
  unfold createPdaAccount
  simp only [Bind.bind, SolanaM.bind, AccountView.lamports, rawLoadU64, ABI.accLamportsOffset]
  split <;> rfl

/-- The sizes the hook creates: config 96 bytes, wallet entry 88, list 51 or 121. -/
theorem created_sizes : CONFIG_SIZE = 96 ∧ ENTRY_SIZE = 88 ∧ listSize 0 = 51 ∧ listSize 1 = 121 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Those rent minima under Solanalib's mainnet profile (5,080 lamports/byte, threshold 1). -/
theorem created_rent_mainnet :
    Solanalib.Runtime.mainnetRent.minBalance 96 = 1137920 ∧
    Solanalib.Runtime.mainnetRent.minBalance 88 = 1097280 ∧
    Solanalib.Runtime.mainnetRent.minBalance 51 = 909320 ∧
    Solanalib.Runtime.mainnetRent.minBalance 121 = 1264920 := by decide

end HookVerif
