/-
  HookCore.ChecksPda
  Item 2, address part: the accounts `InitializeExtraAccountMetaList`, `SetWallet`,
  `UpdateExtraAccountMetaList` and `Execute` accept are at the derived addresses, stated with
  Solanalib's `findProgramAddressBytes` / SHA-256 over the ENTRY bytes.
-/
import HookCore.PdaRead
import HookCore.Checks

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
theorem bind_assoc' {α β γ : Type} (m : SolanaM α) (g : α → SolanaM β) (f : β → SolanaM γ) :
    (m >>= g) >>= f = m >>= (fun x => g x >>= f) := by
  funext s
  simp only [Bind.bind, SolanaM.bind]
  cases m s <;> rfl

theorem findPda_bind_ok {β : Type} {arr n prog out bump : UInt64} {f : Unit → SolanaM β}
    {s t : SvmState} {b : β} (h : (findPda arr n prog out bump >>= f) s = .ok b t)
    (hnw : out.toNat + 32 ≤ 2 ^ 64) :
    n ≤ 15 ∧ s.seedLensOk arr n.toNat = true ∧ ∃ hh bb, s.findBump arr n prog 255 = some (hh, bb) ∧
      f () ((s.writeBytes out hh).writeU8 bump bb) = .ok b t := by
  unfold findPda at h
  rw [bind_assoc'] at h
  simp only [Bind.bind, SolanaM.bind, tryFindProgramAddress] at h
  generalize hr : sysTryFindProgramAddress arr n prog out bump s = r at h
  cases r with
  | err c s1 => cases h
  | ok rc s1 =>
    by_cases hrc : rc = 0
    · subst hrc
      obtain ⟨hn, hok, hh, bb, hf, rfl⟩ := sysTry_ok0 hnw hr
      exact ⟨hn, hok, hh, bb, hf, by simpa [SolanaM.require, SolanaM.pure] using h⟩
    · simp [hrc, SolanaM.require, SolanaM.fail] at h

/-- A bump-search digest is 32 bytes. -/
theorem findBump_len {S : SvmState} {arr n prog : UInt64} :
    ∀ k hh bb, S.findBump arr n prog k = some (hh, bb) → hh.length = 32
  | 0, _, _, e => by simp [SvmState.findBump] at e
  | k + 1, hh, bb, e => by
    simp only [SvmState.findBump] at e
    split at e
    · exact findBump_len k _ _ e
    · cases e; exact Sha256.hash_length _

theorem writeBytes_isOnCurve (S : SvmState) (p : UInt64) (bs : List UInt8) :
    (S.writeBytes p bs).isOnCurve = S.isOnCurve := SvmState.isOnCurve_indep _ _

/-- After `findPda` wrote `hh` at `out` and the bump at `out + 32`, the 32 bytes at `out`. -/
theorem readBytes_after_find (S : SvmState) (out : UInt64) (hh : List UInt8) (bb : UInt8)
    (hl : hh.length = 32) (ho : out.toNat + 33 ≤ 2 ^ 64) :
    ((S.writeBytes out hh).writeU8 (out + 32) bb).readBytes out 32 = hh := by
  rw [readBytes_congr (s := S.writeBytes out hh) (by omega) (fun x h1 h2 => by
    rw [mem_writeU8_gen, ite_f]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; simp; omega)]
  have := SvmState.readBytes_writeBytes_same S out hh (by omega)
  rwa [hl] at this

/-- `findPda`'s writes stay in `[out, out + 33)`. -/
theorem mem_after_find (S : SvmState) (out x : UInt64) (hh : List UInt8) (bb : UInt8)
    (hl : hh.length = 32) (ho : out.toNat + 33 ≤ 2 ^ 64)
    (hx : x.toNat < out.toNat ∨ out.toNat + 33 ≤ x.toNat) :
    ((S.writeBytes out hh).writeU8 (out + 32) bb).mem x = S.mem x := by
  have h32 : (out + 32).toNat = out.toNat + 32 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; simp
  rw [mem_writeU8_gen, ite_f (by rw [h32]; omega)]
  exact SvmState.writeBytes_mem_outside S out hh x (by rw [hl]; omega) (by rw [hl]; omega)

theorem agree_after_find (S : SvmState) (out : UInt64) (hh : List UInt8) (bb : UInt8)
    (hl : hh.length = 32) (hin : STACK_LO ≤ out.toNat ∧ out.toNat + 33 ≤ STACK_HI) :
    Agree S ((S.writeBytes out hh).writeU8 (out + 32) bb) :=
  fun x hx => mem_after_find S out x hh bb hl (by somega) (by somega)

theorem stackAlloc_bind_eq {β : Type} (n : UInt64) (f : Ptr → SolanaM β) (s : SvmState) :
    (stackAlloc n >>= f) s = f (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8))
      { s with stackSp := s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) } := rfl

theorem writeValidationSeed_bind {β : Type} (p : Ptr) (f : Unit → SolanaM β) (s : SvmState) :
    (writeValidationSeed p >>= f) s = f () (((s.writeU64 (p + 0) VALIDATION_SEED_W0).writeU64
      (p + 8) VALIDATION_SEED_W1).writeU64 (p + 16) VALIDATION_SEED_W2) := rfl

theorem seedDesc_bind {β : Type} (arr i ptr len : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (seedDesc arr i ptr len >>= f) s =
      f () ((s.writeU64 (arr + i * 16) ptr).writeU64 (arr + (i * 16 + 8)) len) := rfl

theorem aligned320 : ((320 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 320 := by decide

/-- The stack after `handleInitialize` built its two seed arrays (buffer at `0x200000EC0`). -/
def initSeeds (S : SvmState) (mk : UInt64) : SvmState :=
  (((((((((((((((S.writeU64 0x200000EC0 VALIDATION_SEED_W0).writeU64 0x200000EC8
    VALIDATION_SEED_W1).writeU64 0x200000ED0 VALIDATION_SEED_W2).writeU64 0x200000ED8
    0x200000EC0).writeU64 0x200000EE0 VALIDATION_SEED_LEN).writeU64 0x200000EE8 mk).writeU64
    0x200000EF0 32).writeU64 0x200000EF8 0x200000F60).writeU64 0x200000F00 1).writeU64
    0x200000F08 CONFIG_SEED_W).writeU64 0x200000F10 0x200000F08).writeU64 0x200000F18 6).writeU64
    0x200000F20 mk).writeU64 0x200000F28 32).writeU64 0x200000F30 0x200000F88).writeU64
    0x200000F38 1

theorem initSeeds_agree (S : SvmState) (mk : UInt64) : Agree S (initSeeds S mk) := by
  intro x hx
  simp only [OffStack, STACK_LO, STACK_HI] at hx
  unfold initSeeds
  memsimp

theorem initSeeds_curve (S : SvmState) (mk : UInt64) :
    (initSeeds S mk).isOnCurve = S.isOnCurve := SvmState.isOnCurve_indep _ _

/-- Read one descriptor word of `initSeeds`. -/
macro "seedword" : tactic =>
  `(tactic| (apply readU64_of_bytes _ _ _ (by decide); intro q h1 h2
             simp only [UInt64.reduceToNat] at h1 h2; unfold initSeeds; memsimp; try rfl))

theorem initSeeds_words (S : SvmState) (mk : UInt64) :
    (initSeeds S mk).readU64 0x200000ED8 = 0x200000EC0 ∧
    (initSeeds S mk).readU64 0x200000EE0 = 19 ∧ (initSeeds S mk).readU64 0x200000EE8 = mk ∧
    (initSeeds S mk).readU64 0x200000EF0 = 32 ∧
    (initSeeds S mk).readU64 0x200000F10 = 0x200000F08 ∧
    (initSeeds S mk).readU64 0x200000F18 = 6 ∧ (initSeeds S mk).readU64 0x200000F20 = mk ∧
    (initSeeds S mk).readU64 0x200000F28 = 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> seedword

theorem initSeeds_lits (S : SvmState) (mk : UInt64) :
    (initSeeds S mk).readBytes 0x200000EC0 19 = ascii "extra-account-metas" ∧
    (initSeeds S mk).readBytes 0x200000F08 6 = ascii "config" := by
  constructor <;>
  · simp only [readBytes_succ, readBytes_zero, SvmState.readU8, UInt64.reduceAdd]
    unfold initSeeds
    memsimp
    decide

/-! ### Rewriting steps (kernel-friendly: no unification against the whole handler) -/

theorem bind_run {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    (m >>= f) s = SolanaM.bind m f s := rfl

theorem init_stores {β : Type} (S : SvmState) (mk : UInt64) (f : Unit → SolanaM β) :
    (writeValidationSeed 0x200000EC0 >>= fun _ =>
      seedDesc 0x200000ED8 0 0x200000EC0 VALIDATION_SEED_LEN >>= fun _ =>
      seedDesc 0x200000ED8 1 mk 32 >>= fun _ =>
      seedDesc 0x200000ED8 2 0x200000F60 1 >>= fun _ =>
      storeU64 0x200000F08 0 CONFIG_SEED_W >>= fun _ =>
      seedDesc 0x200000F10 0 0x200000F08 6 >>= fun _ =>
      seedDesc 0x200000F10 1 mk 32 >>= fun _ =>
      seedDesc 0x200000F10 2 0x200000F88 1 >>= f) S = f () (initSeeds S mk) := rfl

/-- `findPda` then a continuation, as a case split on the bump search. Upstream's syscall also
rejects null pointers, a null seed array and a bump byte inside the address. -/
theorem findPda_bind_run {β : Type} (arr n prog out bump : UInt64) (f : Unit → SolanaM β)
    (S : SvmState) (hn : n ≤ 15) (hok : S.seedLensOk arr n.toNat = true)
    (hout : out ≠ 0) (hbump : bump ≠ 0) (hprog : prog ≠ 0) (harr : n ≠ 0 → arr ≠ 0)
    (hov : ¬ (out.toNat ≤ bump.toNat ∧ bump.toNat < out.toNat + 32))
    (hnw : out.toNat + 32 ≤ 2 ^ 64) :
    (findPda arr n prog out bump >>= f) S =
      match S.findBump arr n prog 255 with
      | none => .err Err.invalidSeeds S
      | some (hh, bb) => f () ((S.writeBytes out hh).writeU8 bump bb) := by
  have c1 : decide (n > 15) = false := by simp [UInt64.not_lt.mpr hn]
  simp only [findPda, Bind.bind, SolanaM.bind, tryFindProgramAddress]
  rw [sysTry_eq arr n prog out bump S hout hbump hprog harr hov hnw]
  simp only [c1, hok, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  generalize S.findBump arr n prog 255 = r
  cases r with
  | none => rfl
  | some x => obtain ⟨hh, bb⟩ := x; rfl

/-- `pubkeyEq` then `require`, as a test of `keyEq`. -/
theorem pubkeyEq_require_run {β : Type} (p q : Ptr) (e : UInt64) (f : Unit → SolanaM β)
    (S : SvmState) :
    (pubkeyEq p q >>= fun b => SolanaM.require b e >>= f) S =
      if keyEq S p q = true then f () S else .err e S := by
  rw [bind_run, SolanaM.bind, pubkeyEq_eq]
  by_cases h : keyEq S p q = true
  · simp only [h, ite_true]; rfl
  · simp only [h, Bool.false_eq_true, ite_false]
    simp [Bool.eq_false_iff.mpr h, SolanaM.require, SolanaM.fail, Bind.bind, SolanaM.bind]

theorem initSeeds_lensV (S : SvmState) (mk : UInt64) (hmk : mk ≠ 0) :
    (initSeeds S mk).seedLensOk 0x200000ED8 (UInt64.toNat 2) = true := by
  obtain ⟨w0, w1, w2, w3, _⟩ := initSeeds_words S mk
  simp only [UInt64.reduceToNat, SvmState.seedLensOk, UInt64.reduceAdd, w0, w1, w2, w3]
  simp [hmk]

theorem initSeeds_lensC (S : SvmState) (mk : UInt64) (hh : List UInt8) (b : UInt8)
    (hl : hh.length = 32) (hmk : mk ≠ 0) :
    (((initSeeds S mk).writeBytes 0x200000F40 hh).writeU8 0x200000F60 b).seedLensOk 0x200000F10
      (UInt64.toNat 2) = true := by
  obtain ⟨_, _, _, _, w4, w5, w6, w7⟩ := initSeeds_words S mk
  have r : ∀ p : UInt64, p.toNat + 8 ≤ 0x200000F40 →
      (((initSeeds S mk).writeBytes 0x200000F40 hh).writeU8 0x200000F60 b).readU64 p =
        (initSeeds S mk).readU64 p :=
    fun p hp => readU64_congr (by omega) (fun x _ h2 =>
      mem_after_find _ _ _ _ _ hl (by decide) (Or.inl (by simp only [UInt64.reduceToNat]; omega)))
  have a := r 0x200000F18 (by decide)
  have b' := r 0x200000F28 (by decide)
  have a0 := r 0x200000F10 (by decide)
  have b0 := r 0x200000F20 (by decide)
  simp only [UInt64.reduceToNat, SvmState.seedLensOk, UInt64.reduceAdd, a, b', a0, b0, w4, w5, w6,
    w7]
  simp [hmk]

/-- `findPda` succeeded and the bump search found `(hh, bb)`: the continuation ran on the state
with the address and bump written. -/
theorem findPda_bind_some {β : Type} {arr n prog out bump : UInt64} {f : Unit → SolanaM β}
    {S T : SvmState} {b : β} {hh : List UInt8} {bb : UInt8}
    (hf : S.findBump arr n prog 255 = some (hh, bb))
    (h : (findPda arr n prog out bump >>= f) S = .ok b T) (hnw : out.toNat + 32 ≤ 2 ^ 64) :
    f () ((S.writeBytes out hh).writeU8 bump bb) = .ok b T := by
  obtain ⟨-, -, hh', bb', hf', e⟩ := findPda_bind_ok h hnw
  rw [hf] at hf'; cases hf'; exact e

theorem findPda_bind_none {β : Type} {arr n prog out bump : UInt64} {f : Unit → SolanaM β}
    {S : SvmState} (_hn : n ≤ 15) (hok : S.seedLensOk arr n.toNat = true)
    (hf : S.findBump arr n prog 255 = none) :
    (findPda arr n prog out bump >>= f) S = .err Err.invalidSeeds S := by
  simp only [findPda, Bind.bind, SolanaM.bind, tryFindProgramAddress, sysTry_none hok hf]
  rfl

theorem pubkeyEq_require_true {β : Type} {p q : Ptr} {e : UInt64} {f : Unit → SolanaM β}
    {S : SvmState} (hk : keyEq S p q = true) :
    (pubkeyEq p q >>= fun b => SolanaM.require b e >>= f) S = f () S := by
  rw [pubkeyEq_require_run, if_pos hk]

theorem pubkeyEq_require_false {β : Type} {p q : Ptr} {e : UInt64} {f : Unit → SolanaM β}
    {S : SvmState} (hk : ¬ keyEq S p q = true) :
    (pubkeyEq p q >>= fun b => SolanaM.require b e >>= f) S = .err e S := by
  rw [pubkeyEq_require_run, if_neg hk]

theorem err_ne_ok {α : Type} {e : UInt64} {S T : SvmState} {a : α} :
    (SvmStep.err e S : SvmStep α) ≠ SvmStep.ok a T := by intro h; cases h

/-! ### SetWallet: the `["wallet", mint, wallet]` seed array at `0x200000F80` -/

/-- The stack after `handleSetWallet` (creation branch) built its seed array. -/
def walletBuf (S : SvmState) (mk wk : UInt64) : SvmState :=
  ((((((((S.writeU64 0x200000FC0 WALLET_SEED_W).writeU64 0x200000F80 0x200000FC0).writeU64
    0x200000F88 6).writeU64 0x200000F90 mk).writeU64 0x200000F98 32).writeU64 0x200000FA0
    wk).writeU64 0x200000FA8 32).writeU64 0x200000FB0 0x200000FE8).writeU64 0x200000FB8 1

theorem wallet_stores {β : Type} (S : SvmState) (mk wk : UInt64) (f : Unit → SolanaM β) :
    (walletSeeds 0x200000F80 0x200000FC0 mk wk 0x200000FE8 >>= f) S = f () (walletBuf S mk wk) :=
  rfl

theorem walletBuf_agree (S : SvmState) (mk wk : UInt64) : Agree S (walletBuf S mk wk) := by
  intro x hx
  simp only [OffStack, STACK_LO, STACK_HI] at hx
  unfold walletBuf
  memsimp

/-- Read one descriptor word of `walletBuf`. -/
macro "walletword" : tactic =>
  `(tactic| (apply readU64_of_bytes _ _ _ (by decide); intro q h1 h2
             simp only [UInt64.reduceToNat] at h1 h2; unfold walletBuf; memsimp; try rfl))

theorem walletBuf_words (S : SvmState) (mk wk : UInt64) :
    (walletBuf S mk wk).readU64 0x200000F80 = 0x200000FC0 ∧
    (walletBuf S mk wk).readU64 0x200000F88 = 6 ∧ (walletBuf S mk wk).readU64 0x200000F90 = mk ∧
    (walletBuf S mk wk).readU64 0x200000F98 = 32 ∧ (walletBuf S mk wk).readU64 0x200000FA0 = wk ∧
    (walletBuf S mk wk).readU64 0x200000FA8 = 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> walletword

theorem walletBuf_lit (S : SvmState) (mk wk : UInt64) :
    (walletBuf S mk wk).readBytes 0x200000FC0 6 = ascii "wallet" := by
  simp only [readBytes_succ, readBytes_zero, SvmState.readU8, UInt64.reduceAdd]
  unfold walletBuf
  memsimp
  decide

theorem walletBuf_lens (S : SvmState) (mk wk : UInt64) (hmk : mk ≠ 0) (hwk : wk ≠ 0) :
    (walletBuf S mk wk).seedLensOk 0x200000F80 (UInt64.toNat 3) = true := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := walletBuf_words S mk wk
  simp only [UInt64.reduceToNat, SvmState.seedLensOk, UInt64.reduceAdd, w0, w1, w2, w3, w4, w5]
  simp [hmk, hwk]

end HookVerif
