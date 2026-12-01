/-
  HookVerif.Steps
  Per-helper facts for the hook's `Execute` path: which helpers never write (`NoWrite`), what
  value each read returns as a pure function of memory, and the stack-only writes of
  `stackAlloc` / `writeValidationSeed` / `pdaMatches3` / `readEntry`.
-/
import HookVerif.Frame
import Examples.TransferHook

namespace HookVerif

open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- Prove `NoWrite` of a read-only `do` block by structural decomposition. -/
macro "nowrite" : tactic =>
  `(tactic| repeat' (first
    | intro _
    | apply NoWrite.bind
    | apply NoWrite.ite
    | apply NoWrite.dite
    | apply NoWrite.require
    | apply NoWrite.pure
    | apply NoWrite.fail
    | apply NoWrite.rawLoadU8
    | apply NoWrite.rawLoadU16
    | apply NoWrite.rawLoadU32
    | apply NoWrite.rawLoadU64
    | apply NoWrite.loadU8
    | apply NoWrite.loadU16
    | apply NoWrite.loadU32
    | apply NoWrite.loadU64
    | (split)))

theorem nw_pubkeyEq (p1 p2 : Ptr) : NoWrite (pubkeyEq p1 p2) := by
  unfold pubkeyEq; nowrite

theorem nw_isToken2022 (k : Ptr) : NoWrite (isToken2022 k) := by
  unfold isToken2022; nowrite

theorem nw_nextCursor (a : AccountView) : NoWrite (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor; nowrite

theorem nw_requireNonDup (a : AccountView) (e : UInt64) :
    NoWrite (AccountView.requireNonDup a e) := by
  unfold AccountView.requireNonDup; nowrite

theorem nw_resolveDup (a : AccountView) (i : UInt8) (p : AccountView) (e : UInt64) :
    NoWrite (AccountView.resolveDup a i p e) := by
  unfold AccountView.resolveDup; nowrite

theorem nw_findExtLoop (data dlen : UInt64) (t : UInt16) (minLen : UInt64) :
    ∀ (fuel off : UInt64), NoWrite (findExtLoop data off dlen t minLen fuel) := by
  suffices H : ∀ n : Nat, ∀ fuel off : UInt64, fuel.toNat ≤ n →
      NoWrite (findExtLoop data off dlen t minLen fuel) from
    fun fuel off => H fuel.toNat fuel off (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro fuel off hf
    have : fuel = 0 := UInt64.toNat_inj.mp (by simp; omega)
    subst this
    rw [findExtLoop]
    exact NoWrite.pure _
  | succ k ih =>
    intro fuel off hf
    rw [findExtLoop]
    apply NoWrite.dite
    · intro _; exact NoWrite.pure _
    · intro hne
      nowrite
      apply ih
      have hz : fuel ≠ 0 := by intro e; exact hne (by simp [e])
      have : fuel.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (by rw [e]; rfl))
      rw [toNat_sub_of_le' _ _ (by simp; omega)]
      simp; omega

theorem nw_findExtension (acc : AccountView) (t : UInt16) (k : UInt8) (minLen : UInt64) :
    NoWrite (findExtension acc t k minLen) := by
  unfold findExtension
  nowrite
  exact nw_findExtLoop _ _ _ _ _ _

theorem nw_requireTransferring (a : AccountView) : NoWrite (requireTransferring a) := by
  unfold requireTransferring
  apply NoWrite.bind (nw_findExtension _ _ _ _)
  nowrite

theorem nw_requireTokenAccountOfMint (a : AccountView) (m : Ptr) :
    NoWrite (requireTokenAccountOfMint a m) := by
  unfold requireTokenAccountOfMint
  apply NoWrite.bind (nw_isToken2022 _); nowrite

theorem nw_checkConfig (c : AccountView) (p : Ptr) : NoWrite (checkConfig c p) := by
  unfold checkConfig
  apply NoWrite.bind (nw_pubkeyEq _ _); nowrite

theorem nw_checkMetaListCount (l : AccountView) (p : Ptr) : NoWrite (checkMetaListCount l p) := by
  unfold checkMetaListCount
  apply NoWrite.bind (nw_pubkeyEq _ _); nowrite

theorem nw_parseExecuteAmount (ix : LeanSVM.ByteSlice) : NoWrite (parseExecuteAmount ix) := by
  unfold parseExecuteAmount; nowrite

end HookVerif

namespace HookVerif

open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- Decompose a `do` block into `WritesIn` obligations; address side conditions are left. -/
macro "writesin" : tactic =>
  `(tactic| repeat' (first
    | intro _
    | with_reducible apply WritesIn.bind
    | with_reducible apply WritesIn.ite
    | with_reducible apply WritesIn.require
    | with_reducible apply WritesIn.pure
    | with_reducible apply WritesIn.loadU8
    | with_reducible apply WritesIn.loadU64
    | with_reducible apply WritesIn.storeU64
    | with_reducible apply WritesIn.storeU32
    | with_reducible apply WritesIn.storeU16
    | with_reducible apply WritesIn.storeU8
    | with_reducible apply WritesIn.sha256
    | exact WritesIn.of_noWrite (nw_pubkeyEq _ _)))

/-- Address side conditions: `toNat` of sums of a base and literals, then `omega`. -/
macro "addr_bounds" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.reduceToNat, UInt64.reduceMul,
    UInt64.reduceAdd, Nat.reducePow, STACK_LO, STACK_HI] at *) <;> omega))

theorem aligned136 : ((136 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 136 := by decide
theorem aligned24 : ((24 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 24 := by decide
theorem aligned80 : ((80 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 80 := by decide
theorem aligned40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide

/-- Lowering `sp` by `n` keeps it in the window. -/
theorem sp_sub (sp n : UInt64) (h : STACK_LO + n.toNat ≤ sp.toNat) :
    (sp - n).toNat = sp.toNat - n.toNat :=
  toNat_sub_of_le' _ _ (by somega)

/-- `pdaMatches3`: on `ok` it changed only its own 136-byte stack buffer. -/
theorem pdaMatches3_ok {e lit len key bump prog : Ptr} {s t : SvmState} {b : Bool}
    (h : pdaMatches3 e lit len key bump prog s = .ok b t)
    (hsp : STACK_LO + 136 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI) :
    Agree s t ∧ t.stackSp.toNat = s.stackSp.toNat - 136 := by
  unfold pdaMatches3 at h
  have h1 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned136] at h1
  have hb : (s.stackSp - 136).toNat = s.stackSp.toNat - 136 := sp_sub s.stackSp 136 hsp
  have hw : WritesIn (s.stackSp - 136).toNat ((s.stackSp - 136).toNat + 136)
      (do
        storeU64 (s.stackSp - 136 + 80) 0 PDA_MARKER_W0
        storeU64 (s.stackSp - 136 + 80) 8 PDA_MARKER_W1
        storeU64 (s.stackSp - 136 + 80) 16 PDA_MARKER_W2
        storeU64 (s.stackSp - 136) 0 lit
        storeU64 (s.stackSp - 136) 8 len
        storeU64 (s.stackSp - 136) 16 key
        storeU64 (s.stackSp - 136) 24 32
        storeU64 (s.stackSp - 136) 32 bump
        storeU64 (s.stackSp - 136) 40 1
        storeU64 (s.stackSp - 136) 48 prog
        storeU64 (s.stackSp - 136) 56 32
        storeU64 (s.stackSp - 136) 64 (s.stackSp - 136 + 80)
        storeU64 (s.stackSp - 136) 72 PDA_MARKER_LEN
        let rc ← LeanSVM.sha256 (s.stackSp - 136) 5 (s.stackSp - 136 + 104)
        SolanaM.require (rc == 0) Err.invalidSeeds
        pubkeyEq (s.stackSp - 136 + 104) e : SolanaM Bool) := by
    writesin <;> addr_bounds
  obtain ⟨e1, p1⟩ := hw.prop _ _ _ h1
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [e1 x (by rw [hb]; unfold OffStack at hx; somega)]
  · rw [p1]; exact hb

end HookVerif

namespace HookVerif

open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-! ### Values of the reads, as pure functions of memory -/

/-! Loads followed by a continuation: the value is the current memory. -/
theorem rawLoadU8_bind {β : Type} (p : Ptr) (f : UInt8 → SolanaM β) (s : SvmState) :
    (rawLoadU8 p >>= f) s = f (s.readU8 p) s := rfl
theorem rawLoadU16_bind {β : Type} (p : Ptr) (f : UInt16 → SolanaM β) (s : SvmState) :
    (rawLoadU16 p >>= f) s = f (s.readU16 p) s := rfl
theorem rawLoadU32_bind {β : Type} (p : Ptr) (f : UInt32 → SolanaM β) (s : SvmState) :
    (rawLoadU32 p >>= f) s = f (s.readU32 p) s := rfl
theorem rawLoadU64_bind {β : Type} (p : Ptr) (f : UInt64 → SolanaM β) (s : SvmState) :
    (rawLoadU64 p >>= f) s = f (s.readU64 p) s := rfl
theorem loadU8_bind {β : Type} (p o : Ptr) (f : UInt8 → SolanaM β) (s : SvmState) :
    (loadU8 p o >>= f) s = f (s.readU8 (p + o)) s := rfl
theorem loadU16_bind {β : Type} (p o : Ptr) (f : UInt16 → SolanaM β) (s : SvmState) :
    (loadU16 p o >>= f) s = f (s.readU16 (p + o)) s := rfl
theorem loadU32_bind {β : Type} (p o : Ptr) (f : UInt32 → SolanaM β) (s : SvmState) :
    (loadU32 p o >>= f) s = f (s.readU32 (p + o)) s := rfl
theorem loadU64_bind {β : Type} (p o : Ptr) (f : UInt64 → SolanaM β) (s : SvmState) :
    (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl
theorem readDataU8_bind {β : Type} (a o : Ptr) (f : UInt8 → SolanaM β) (s : SvmState) :
    (AccountView.readDataU8 a o >>= f) s = f (s.readU8 (a + (88 + o))) s := rfl
theorem readDataU32_bind {β : Type} (a o : Ptr) (f : UInt32 → SolanaM β) (s : SvmState) :
    (AccountView.readDataU32 a o >>= f) s = f (s.readU32 (a + (88 + o))) s := rfl
theorem readDataU64_bind {β : Type} (a o : Ptr) (f : UInt64 → SolanaM β) (s : SvmState) :
    (AccountView.readDataU64 a o >>= f) s = f (s.readU64 (a + (88 + o))) s := rfl
theorem dataLen_bind {β : Type} (a : Ptr) (f : UInt64 → SolanaM β) (s : SvmState) :
    (AccountView.dataLen a >>= f) s = f (s.readU64 (a + 80)) s := rfl
theorem lamports_bind {β : Type} (a : Ptr) (f : UInt64 → SolanaM β) (s : SvmState) :
    (AccountView.lamports a >>= f) s = f (s.readU64 (a + 72)) s := rfl
theorem isSigner_bind {β : Type} (a : Ptr) (f : Bool → SolanaM β) (s : SvmState) :
    (AccountView.isSigner a >>= f) s = f (s.readU8 (a + 1) != 0) s := rfl
theorem isWritable_bind {β : Type} (a : Ptr) (f : Bool → SolanaM β) (s : SvmState) :
    (AccountView.isWritable a >>= f) s = f (s.readU8 (a + 2) != 0) s := rfl
theorem pure_bind' {α β : Type} (a : α) (f : α → SolanaM β) (s : SvmState) :
    ((Pure.pure a : SolanaM α) >>= f) s = f a s := rfl

/-- All the load-then-continue rewrites. -/
macro "loads" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [rawLoadU8_bind, rawLoadU16_bind, rawLoadU32_bind, rawLoadU64_bind,
    loadU8_bind, loadU16_bind, loadU32_bind, loadU64_bind, readDataU8_bind, readDataU32_bind,
    readDataU64_bind, dataLen_bind, lamports_bind, isSigner_bind, isWritable_bind,
    pure_bind'] $(loc)?)

/-- `pubkeyEq` as a pure function of memory (same short-circuit order). -/
def keyEq (s : SvmState) (p1 p2 : Ptr) : Bool :=
  s.readU64 p1 == s.readU64 p2 && s.readU64 (p1 + 8) == s.readU64 (p2 + 8) &&
    s.readU64 (p1 + 16) == s.readU64 (p2 + 16) && s.readU64 (p1 + 24) == s.readU64 (p2 + 24)

theorem pubkeyEq_eq (p1 p2 : Ptr) (s : SvmState) : pubkeyEq p1 p2 s = .ok (keyEq s p1 p2) s := by
  unfold pubkeyEq keyEq
  loads
  by_cases h0 : s.readU64 p1 = s.readU64 p2 <;>
  by_cases h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8) <;>
  by_cases h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16) <;> simp [h0, h1, h2, Pure.pure,
      SolanaM.pure, rawLoadU64_bind]

/-- A 32-byte key at `p` as the policy's `Key`. -/
def keyAt (s : SvmState) (p : Ptr) : Key :=
  { w0 := s.readU64 (p + 0), w1 := s.readU64 (p + 8), w2 := s.readU64 (p + 16),
    w3 := s.readU64 (p + 24) }

theorem loadKey_eq (p : Ptr) (s : SvmState) : loadKey p s = .ok (keyAt s p) s := rfl

/-- The policy view of the config account at `c`, read from memory (data at `c + 88`). -/
def cfgOf (s : SvmState) (c : AccountView) : PolicyConfig :=
  { paused       := s.readU8 (c + (88 + 5)) != 0,
    maxAmount    := s.readU64 (c + (88 + 80)),
    senderMode   := s.readU8 (c + (88 + 8)),
    receiverMode := s.readU8 (c + (88 + 9)),
    limitOn      := s.readU8 (c + (88 + 10)) != 0,
    walletCap    := s.readU64 (c + (88 + 88)) }

theorem loadPolicyConfig_eq (c : AccountView) (s : SvmState) :
    loadPolicyConfig c s = .ok (cfgOf s c) s := rfl

theorem parseExecuteAmount_ok {ix : LeanSVM.ByteSlice} {s t : SvmState} {a : UInt64}
    (h : parseExecuteAmount ix s = .ok a t) :
    t = s ∧ a = s.readU64 (ix.ptr + 8) ∧ 16 ≤ ix.len ∧ s.readU64 (ix.ptr + 0) = EXECUTE_DISC := by
  have ht := (nw_parseExecuteAmount ix).ok h
  subst ht
  unfold parseExecuteAmount at h
  obtain ⟨hl, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hd, h⟩ := require_bind_ok h
  cases h
  exact ⟨rfl, rfl, by simpa using hl, by simpa using hd⟩

theorem checkMetaListCount_ok {l : AccountView} {p : Ptr} {s t : SvmState} {c : UInt64}
    (h : checkMetaListCount l p s = .ok c t) :
    t = s ∧ c = (s.readU32 (l + (88 + 12))).toUInt64 ∧ c ≤ 64 := by
  have ht := (nw_checkMetaListCount l p).ok h
  subst ht
  unfold checkMetaListCount at h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨hc, h⟩ := require_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, h⟩ := require_bind_ok h
  cases h
  exact ⟨rfl, rfl, by simpa using hc⟩

/-- `writeValidationSeed` writes three words at `p`. -/
theorem writeValidationSeed_eq (p : Ptr) (s : SvmState) :
    writeValidationSeed p s = .ok ()
      (((s.writeU64 (p + 0) VALIDATION_SEED_W0).writeU64 (p + 8) VALIDATION_SEED_W1).writeU64
        (p + 16) VALIDATION_SEED_W2) := rfl

end HookVerif

namespace HookVerif

open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

theorem writeBytes_stackSp (s : SvmState) (p : UInt64) (bs : List UInt8) :
    (s.writeBytes p bs).stackSp = s.stackSp := by
  induction bs generalizing s p with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes]; rw [ih]; rfl

theorem ownerPtr_eq (a : AccountView) : AccountView.ownerPtr a = a + 40 := rfl
theorem keyPtr_eq (a : AccountView) : AccountView.keyPtr a = a + 8 := rfl
theorem dataPtr_eq (a : AccountView) : AccountView.dataPtr a = a + 88 := rfl

theorem WritesIn.tryFind {lo hi : Nat} (arr n prog out bump : UInt64)
    (h : lo ≤ out.toNat ∧ out.toNat + 32 ≤ hi) (hb : lo ≤ bump.toNat ∧ bump.toNat + 1 ≤ hi)
    (hhi : hi ≤ 2 ^ 64) : WritesIn lo hi (tryFindProgramAddress arr n prog out bump) := by
  constructor
  intro s a t hm
  unfold tryFindProgramAddress sysTryFindProgramAddress at hm
  split at hm
  · cases hm; exact ⟨SameOutside.refl _ _ _, rfl⟩
  · split at hm
    · cases hm; exact ⟨SameOutside.refl _ _ _, rfl⟩
    · next hh bmp hfb =>
      cases hm
      refine ⟨fun x hx => ?_, by
        show ((s.writeBytes out hh).writeU8 bump bmp).stackSp = s.stackSp
        simp only [SvmState.writeU8]; exact writeBytes_stackSp _ _ _⟩
      rw [mem_writeU8_off _ _ _ _ (by omega)]
      have hl : (s.findBump arr n prog 255) = some (hh, bmp) := hfb
      -- the digest written is a SHA-256 output: 32 bytes
      have hlen : hh.length = 32 := by
        have key : ∀ k, ∀ hh' bmp', s.findBump arr n prog k = some (hh', bmp') →
            hh'.length = 32 := by
          intro k
          induction k with
          | zero => intro _ _ e; simp [SvmState.findBump] at e
          | succ k ih =>
            intro hh' bmp' e
            simp only [SvmState.findBump] at e
            split at e
            · exact ih _ _ e
            · cases e; exact Sha256.hash_length _
        exact key _ _ _ hl
      exact SvmState.writeBytes_mem_outside s out hh x (by omega) (by omega)

theorem WritesIn.findPda' {lo hi : Nat} (arr n prog out bump : UInt64)
    (h : lo ≤ out.toNat ∧ out.toNat + 32 ≤ hi) (hb : lo ≤ bump.toNat ∧ bump.toNat + 1 ≤ hi)
    (hhi : hi ≤ 2 ^ 64) : WritesIn lo hi (LeanSVM.PdaCPI.findPda arr n prog out bump) := by
  unfold LeanSVM.PdaCPI.findPda
  exact WritesIn.bind (WritesIn.tryFind arr n prog out bump h hb hhi)
    (fun _ => WritesIn.require _ _)

/-- `isCanonicalPda`: on `ok` it changed only its own 40-byte stack buffer. -/
theorem isCanonicalPda_ok {e arr n prog : Ptr} {s t : SvmState} {b : Bool}
    (h : isCanonicalPda e arr n prog s = .ok b t)
    (hsp : STACK_LO + 40 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI) :
    Agree s t ∧ t.stackSp.toNat = s.stackSp.toNat - 40 := by
  unfold isCanonicalPda at h
  have h1 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned40] at h1
  have hb : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := sp_sub s.stackSp 40 hsp
  have hw : WritesIn (s.stackSp - 40).toNat ((s.stackSp - 40).toNat + 40)
      (do findPda arr n prog (s.stackSp - 40) (s.stackSp - 40 + 32)
          pubkeyEq (s.stackSp - 40) e : SolanaM Bool) := by
    apply WritesIn.bind
    · apply WritesIn.findPda' <;> addr_bounds
    · intro _; exact WritesIn.of_noWrite (nw_pubkeyEq _ _)
  obtain ⟨e1, p1⟩ := hw.prop _ _ _ h1
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [e1 x (by rw [hb]; unfold OffStack at hx; somega)]
  · rw [p1]; exact hb

/-- Status of a wallet entry as `readEntry` reports it on success: `0x100 ||| flags` for a
program-owned entry, `0` otherwise. -/
def entryStatus (s : SvmState) (entry : AccountView) (progId : Ptr) : UInt64 :=
  if keyEq s (entry + 40) progId then 0x100 ||| (s.readU8 (entry + (88 + 5))).toUInt64 else 0

/-- `readEntry` on `ok`: only stack bytes changed, at most 120 bytes of stack were used, and
the result is `entryStatus` of the entry read from the ENTRY state. When the entry is
program-owned it is exactly the 88-byte `"THWE"` entry for (`mintKey`, `walletKey`). -/
theorem readEntry_ok {entry mintKey walletKey progId : Ptr} {np : Bool} {s t : SvmState}
    {r : UInt64} (h : readEntry entry mintKey walletKey progId np s = .ok r t)
    (hsp : STACK_LO + 120 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI) :
    Agree s t ∧ s.stackSp.toNat - 120 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
      r = entryStatus s entry progId ∧
      (keyEq s (entry + 40) progId = true →
        s.readU64 (entry + 80) = ENTRY_SIZE ∧ s.readU32 (entry + (88 + 0)) = ENTRY_MAGIC ∧
        keyEq s (entry + 88 + 8) mintKey = true ∧ keyEq s (entry + 88 + 40) walletKey = true) := by
  unfold readEntry at h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _), ownerPtr_eq] at h
  unfold entryStatus
  by_cases ho : keyEq s (entry + 40) progId = true
  · simp only [ho, ite_true] at h ⊢
    loads at h
    obtain ⟨h1, h⟩ := require_bind_ok h
    loads at h
    obtain ⟨h2, h⟩ := require_bind_ok h
    rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
    obtain ⟨h3, h⟩ := require_bind_ok h
    rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
    obtain ⟨h4, h⟩ := require_bind_ok h
    loads at h
    cases h
    refine ⟨Agree.refl _, by omega, Nat.le_refl _, rfl, fun _ => ⟨?_, ?_, h3, h4⟩⟩
    · simpa using h1
    · simpa using h2
  · simp only [ho, Bool.false_eq_true, ite_false] at h ⊢
    cases np
    · simp only [Bool.false_eq_true, ite_false] at h
      cases h
      exact ⟨Agree.refl _, by omega, Nat.le_refl _, rfl, fun h => h.elim⟩
    · simp only [ite_true] at h
      have h2 := stackAlloc_bind_ok _ _ _ _ _ h
      rw [aligned80] at h2
      have hb : (s.stackSp - 80).toNat = s.stackSp.toNat - 80 := sp_sub s.stackSp 80 (by somega)
      obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
      obtain ⟨_, h6⟩ := require_bind_ok h6
      cases h6
      -- seeds: nine word stores inside the fresh 80-byte buffer
      have hw : WritesIn (s.stackSp - 80).toNat ((s.stackSp - 80).toNat + 80)
          (walletSeeds (s.stackSp - 80) (s.stackSp - 80 + 64) mintKey walletKey
            (s.stackSp - 80 + 72)) := by
        unfold walletSeeds seedDesc
        writesin <;> addr_bounds
      obtain ⟨e1, p1⟩ := hw.prop _ _ _ h3
      have hsp3 : s2.stackSp.toNat = s.stackSp.toNat - 80 := by rw [p1]; exact hb
      obtain ⟨e2, p2⟩ := isCanonicalPda_ok h5 (by rw [hsp3]; somega) (by rw [hsp3]; somega)
      refine ⟨?_, by omega, by omega, rfl, fun h => h.elim⟩
      intro x hx
      rw [e2 x hx, e1 x (by rw [hb]; unfold OffStack at hx; somega)]

end HookVerif
