/-
  HookVerif.ChecksPda
  Item 2, address part: the accounts `InitializeExtraAccountMetaList`, `SetWallet`,
  `UpdateExtraAccountMetaList` and `Execute` accept are at the derived addresses, stated with
  Solanalib's `findProgramAddressBytes` / SHA-256 over the ENTRY bytes.
-/
import HookVerif.PdaRead
import HookVerif.Checks

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (findProgramAddressBytes)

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

/-- Two seeds `(lit, len)`, `(k, 32)` at `arr`: the bump search is Solanalib's
`findProgramAddressBytes` on those two byte strings. -/
theorem findBump_two {S : SvmState} {arr prog lit len k : UInt64} {hh : List UInt8} {bb : UInt8}
    (d0 : S.readU64 arr = lit) (d1 : S.readU64 (arr + 8) = len) (d2 : S.readU64 (arr + 16) = k)
    (d3 : S.readU64 (arr + 24) = 32) (hok : S.seedLensOk arr (UInt64.toNat 2) = true)
    (h : S.findBump arr 2 prog 255 = some (hh, bb)) :
    ∃ bn, findProgramAddressBytes (primsOf S) [S.readBytes lit len.toNat, S.readBytes k 32]
      (S.readBytes prog 32) = some (hh, bn) ∧ UInt8.ofNat bn = bb := by
  rw [tryFind_eq S arr 2 prog 0 0 (by decide) hok] at h
  simp only [UInt64.reduceToNat, seedList, UInt64.add_assoc, UInt64.reduceAdd, d0, d1, d2, d3] at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨x1, x2⟩, hx, rfl, rfl⟩ := h
  exact ⟨x2, hx, rfl⟩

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

/-- The address part of `InitializeExtraAccountMetaList`, for any state `S1` holding the two
seed arrays the handler builds (validation seeds at `0x200000ED8`, config seeds at
`0x200000F10`). -/
theorem init_core {s S1 S2 S3 : SvmState} {mk prog v c : UInt64} {hh1 hh2 : List UInt8}
    {b1 b2 : UInt8}
    (ag : Agree s S1) (curve : S1.isOnCurve = s.isOnCurve)
    (d0 : S1.readU64 0x200000ED8 = 0x200000EC0) (d1 : S1.readU64 0x200000EE0 = 19)
    (d2 : S1.readU64 0x200000EE8 = mk) (d3 : S1.readU64 0x200000EF0 = 32)
    (d4 : S1.readU64 0x200000F10 = 0x200000F08) (d5 : S1.readU64 0x200000F18 = 6)
    (d6 : S1.readU64 0x200000F20 = mk) (d7 : S1.readU64 0x200000F28 = 32)
    (lv : S1.readBytes 0x200000EC0 19 = ascii "extra-account-metas")
    (lc : S1.readBytes 0x200000F08 6 = ascii "config")
    (ok1 : S1.seedLensOk 0x200000ED8 (UInt64.toNat 2) = true)
    (f1 : S1.findBump 0x200000ED8 2 prog 255 = some (hh1, b1))
    (e2 : S2 = (S1.writeBytes 0x200000F40 hh1).writeU8 0x200000F60 b1)
    (ok2 : S2.seedLensOk 0x200000F10 (UInt64.toNat 2) = true)
    (f2 : S2.findBump 0x200000F10 2 prog 255 = some (hh2, b2))
    (e3 : S3 = (S2.writeBytes 0x200000F68 hh2).writeU8 0x200000F88 b2)
    (kv : keyEq S3 0x200000F40 v = true) (kc : keyEq S3 0x200000F68 c = true)
    (Rmk : OffStackRange mk 32) (Rprog : OffStackRange prog 32) (Rv : OffStackRange v 32)
    (Rc : OffStackRange c 32) :
    (∃ bv, findProgramAddressBytes (primsOf s) [ascii "extra-account-metas", s.readBytes mk 32]
        (s.readBytes prog 32) = some (s.readBytes v 32, bv)) ∧
    (∃ bc, findProgramAddressBytes (primsOf s) [ascii "config", s.readBytes mk 32]
        (s.readBytes prog 32) = some (s.readBytes c 32, bc)) := by
  have l1 := findBump_len 255 _ _ f1
  have l2 := findBump_len 255 _ _ f2
  have ag2 : Agree S1 S2 := by rw [e2]; exact agree_after_find _ _ _ _ l1 (by decide)
  have ag3 : Agree S2 S3 := by rw [e3]; exact agree_after_find _ _ _ _ l2 (by decide)
  have p1 : primsOf S1 = primsOf s := by unfold primsOf; rw [curve]
  have c2 : S2.isOnCurve = S1.isOnCurve := by
    exact SvmState.isOnCurve_indep _ _
  have p2 : primsOf S2 = primsOf s := by unfold primsOf; rw [c2, curve]
  -- the validation address
  obtain ⟨bv, hv, -⟩ := findBump_two d0 d1 d2 d3 ok1 f1
  rw [p1, show UInt64.toNat 19 = 19 from rfl, lv, readBytes_agree ag Rmk, readBytes_agree ag Rprog] at hv
  -- the config address: S2 still holds the config seeds
  have s2 : ∀ x : UInt64, (x.toNat < 0x200000F40 ∨ 0x200000F61 ≤ x.toNat) → S2.mem x = S1.mem x :=
    fun x hx => by rw [e2]; exact mem_after_find _ _ _ _ _ l1 (by decide) (by simpa using hx)
  have r64 : ∀ p : UInt64, p.toNat + 8 ≤ 0x200000F40 → S2.readU64 p = S1.readU64 p :=
    fun p hp => readU64_congr (by omega) (fun x _ h2 => s2 x (Or.inl (by omega)))
  obtain ⟨bc, hc, -⟩ := findBump_two (S := S2) (lit := 0x200000F08) (len := 6) (k := mk) (by rw [r64 _ (by decide)]; exact d4)
    (by rw [r64 _ (by decide)]; exact d5) (by rw [r64 _ (by decide)]; exact d6)
    (by rw [r64 _ (by decide)]; exact d7) ok2 f2
  rw [p2, show UInt64.toNat 6 = 6 from rfl, readBytes_congr (by decide) (fun x _ h2 => s2 x (Or.inl (by simp at h2; omega))), lc,
    readBytes_agree (ag.trans ag2) Rmk, readBytes_agree (ag.trans ag2) Rprog] at hc
  -- the two passed accounts hold those addresses
  have kv' := keyEq_bytes kv
  have kc' := keyEq_bytes kc
  rw [readBytes_agree ((ag.trans ag2).trans ag3) Rv] at kv'
  rw [readBytes_agree ((ag.trans ag2).trans ag3) Rc] at kc'
  have o1 : S3.readBytes 0x200000F40 32 = hh1 := by
    rw [readBytes_congr (s := S2) (by decide) (fun x h1 h2 => by
      rw [e3]; exact mem_after_find _ _ _ _ _ l2 (by decide)
        (Or.inl (by simp only [UInt64.reduceToNat] at h2 ⊢; omega)))]
    rw [e2]; exact readBytes_after_find _ _ _ _ l1 (by decide)
  have o2 : S3.readBytes 0x200000F68 32 = hh2 := by
    rw [e3]; exact readBytes_after_find _ _ _ _ l2 (by decide)
  rw [o1] at kv'
  rw [o2] at kc'
  exact ⟨⟨bv, by rw [hv, kv']⟩, ⟨bc, by rw [hc, kc']⟩⟩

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

/-- Three seeds `(lit, len)`, `(k1, 32)`, `(k2, 32)` at `arr`. -/
theorem findBump_three {S : SvmState} {arr prog lit len k1 k2 : UInt64} {hh : List UInt8}
    {bb : UInt8} (d0 : S.readU64 arr = lit) (d1 : S.readU64 (arr + 8) = len)
    (d2 : S.readU64 (arr + 16) = k1) (d3 : S.readU64 (arr + 24) = 32)
    (d4 : S.readU64 (arr + 32) = k2) (d5 : S.readU64 (arr + 40) = 32)
    (hok : S.seedLensOk arr (UInt64.toNat 3) = true)
    (h : S.findBump arr 3 prog 255 = some (hh, bb)) :
    ∃ bn, findProgramAddressBytes (primsOf S)
      [S.readBytes lit len.toNat, S.readBytes k1 32, S.readBytes k2 32]
      (S.readBytes prog 32) = some (hh, bn) := by
  rw [tryFind_eq S arr 3 prog 0 0 (by decide) hok] at h
  simp only [UInt64.reduceToNat, seedList, UInt64.add_assoc, UInt64.reduceAdd, d0, d1, d2, d3, d4,
    d5] at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨x1, x2⟩, hx, rfl, -⟩ := h
  exact ⟨x2, hx⟩

/-- The address part of `SetWallet`'s creation branch, for the seed buffer `walletBuf`. -/
theorem wallet_core {s S0 S2 : SvmState} {mk wk prog e : UInt64} {hh : List UInt8} {bb : UInt8}
    (ag : Agree s S0) (curve : S0.isOnCurve = s.isOnCurve)
    (f : (walletBuf S0 mk wk).findBump 0x200000F80 3 prog 255 = some (hh, bb))
    (hok : (walletBuf S0 mk wk).seedLensOk 0x200000F80 (UInt64.toNat 3) = true)
    (e2 : S2 = ((walletBuf S0 mk wk).writeBytes 0x200000FC8 hh).writeU8 0x200000FE8 bb)
    (ke : keyEq S2 0x200000FC8 e = true)
    (Rmk : OffStackRange mk 32) (Rwk : OffStackRange wk 32) (Rprog : OffStackRange prog 32)
    (Re : OffStackRange e 32) :
    ∃ bn, findProgramAddressBytes (primsOf s)
      [ascii "wallet", s.readBytes mk 32, s.readBytes wk 32] (s.readBytes prog 32) =
        some (s.readBytes e 32, bn) := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := walletBuf_words S0 mk wk
  obtain ⟨bn, hb⟩ := findBump_three w0 w1 w2 w3 w4 w5 hok f
  have ag1 := ag.trans (walletBuf_agree S0 mk wk)
  have p1 : primsOf (walletBuf S0 mk wk) = primsOf s := by
    unfold primsOf; rw [SvmState.isOnCurve_indep (walletBuf S0 mk wk) S0, curve]
  rw [p1, show UInt64.toNat 6 = 6 from rfl, walletBuf_lit, readBytes_agree ag1 Rmk,
    readBytes_agree ag1 Rwk, readBytes_agree ag1 Rprog] at hb
  have l := findBump_len 255 _ _ f
  have ag2 : Agree (walletBuf S0 mk wk) S2 := by
    rw [e2]; exact agree_after_find _ _ _ _ l (by decide)
  have ke' := keyEq_bytes ke
  rw [readBytes_agree (ag1.trans ag2) Re] at ke'
  have o : S2.readBytes 0x200000FC8 32 = hh := by
    rw [e2]; exact readBytes_after_find _ _ _ _ l (by decide)
  rw [o] at ke'
  exact ⟨bn, by rw [hb, ke']⟩

end HookVerif
