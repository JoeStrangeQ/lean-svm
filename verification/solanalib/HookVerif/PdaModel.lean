/-
  HookVerif.PdaModel
  Proof-side names for lean-svm's PDA syscall models. Upstream `sysTryFindProgramAddress` /
  `sysCreateProgramAddress` decode seeds with `decodeSignerSeedGroup`, test the digest with the
  real Ed25519 decoder `Ed25519.isOffCurveBytes`, and write the bump before the address. The
  definitions here restate that as pointer-level functions (`seedLensOk`, `pdaHash`, `findBump`,
  `isOnCurve`) and prove they agree with the model, so later modules can reason per pointer.
-/
import HookVerif.Frame
import Examples.TransferHook

namespace LeanSVM

/-- Rent sysvar fields under their old proof-side names. Upstream keeps them in `s.rent`
(`RentSysvar`), and `sysGetRent` writes `s.rent.toBytes`. -/
abbrev SvmState.rentLamportsPerByte (s : SvmState) : UInt64 := s.rent.lamportsPerByteYear
abbrev SvmState.rentExemptionThreshold (s : SvmState) : UInt64 := s.rent.exemptionThresholdBits
abbrev SvmState.rentBurnPercent (s : SvmState) : UInt8 := s.rent.burnPercent

/-- The curve test the model uses: on curve iff not `Ed25519.isOffCurveBytes`. It does not depend
on the state; the state argument only keeps the `s.isOnCurve h` notation. -/
@[irreducible] def SvmState.isOnCurve (_ : SvmState) (h : List UInt8) : Bool :=
  !Ed25519.isOffCurveBytes h

/-- Irreducible so that no tactic or kernel check tries to evaluate the curve decoder. -/
theorem SvmState.isOnCurve_eq (s : SvmState) (h : List UInt8) :
    s.isOnCurve h = !Ed25519.isOffCurveBytes h := by unfold SvmState.isOnCurve; rfl

/-- Every `(ptr, len)` seed descriptor at `p` is accepted by `decodeSignerSeedGroup`:
`len ≤ 32` and a non-empty seed has a non-null pointer. -/
def SvmState.seedLensOk (s : SvmState) (p : UInt64) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (s.readU64 (p + 8) ≤ 32 && (s.readU64 (p + 8) == 0 || s.readU64 p != 0)) &&
      s.seedLensOk (p + 16) k

/-- Candidate PDA digest `sha256(seeds ‖ extra ‖ program_id ‖ "ProgramDerivedAddress")`. -/
def SvmState.pdaHash (s : SvmState) (seedsPtr seedsLen progIdPtr : UInt64) (extra : List UInt8) :
    List UInt8 :=
  Sha256.hash (s.readSliceVec seedsPtr seedsLen.toNat ++ extra ++ s.readBytes progIdPtr 32 ++
    pdaMarkerBytes)

/-- Bump search: tries `k`, `k - 1`, ..., `1`. -/
def SvmState.findBump (s : SvmState) (seedsPtr seedsLen progIdPtr : UInt64) :
    Nat → Option (List UInt8 × UInt8)
  | 0 => none
  | k + 1 =>
    let bump : UInt8 := (k + 1).toUInt8
    let h := s.pdaHash seedsPtr seedsLen progIdPtr [bump]
    if s.isOnCurve h then s.findBump seedsPtr seedsLen progIdPtr k else some (h, bump)

theorem memReadU64_eq (s : SvmState) (p : UInt64) : memReadU64 s.mem p = s.readU64 p := rfl

theorem memReadBytes_eq (s : SvmState) (p : UInt64) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => simp only [memReadBytes, SvmState.readBytes, ih]; rfl

theorem decode_eq (s : SvmState) (p : UInt64) (n : Nat) :
    decodeSignerSeedGroup s.mem p n =
      if s.seedLensOk p n then some (s.readSliceVec p n) else none := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [decodeSignerSeedGroup, SvmState.seedLensOk, SvmState.readSliceVec, memReadU64_eq,
      memReadBytes_eq, ih]
    by_cases h1 : s.readU64 (p + 8) > MAX_PDA_SEED_LEN
    · have : ¬ s.readU64 (p + 8) ≤ 32 := UInt64.not_le.mpr h1
      simp [h1, this]
    · have : s.readU64 (p + 8) ≤ 32 := UInt64.not_lt.mp h1
      by_cases h2 : s.readU64 (p + 8) = 0
      · by_cases h3 : s.seedLensOk (p + 16) k = true <;> simp [h1, this, h2, h3]
      · by_cases h4 : s.readU64 p = 0
        · simp [h1, h2, h4]
        · by_cases h3 : s.seedLensOk (p + 16) k = true <;> simp [h1, this, h2, h3, h4]

theorem findBump_eq_loop (s : SvmState) (p n prog : UInt64) (k : Nat) :
    s.findBump p n prog k = tryFindPdaLoop (s.readSliceVec p n.toNat) (s.readBytes prog 32) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.findBump, tryFindPdaLoop, SvmState.pdaHash, SvmState.isOnCurve_eq, ih]
    have hb : (k + 1).toUInt8 = UInt8.ofNat (k + 1) := rfl
    rw [hb]
    cases Ed25519.isOffCurveBytes (Sha256.hash (s.readSliceVec p n.toNat ++ [UInt8.ofNat (k + 1)] ++
      s.readBytes prog 32 ++ pdaMarkerBytes)) <;> rfl

/-- Writing the bump byte outside the address commutes with writing the address. -/
theorem writeU8_writeBytes_comm (s : SvmState) (out b : UInt64) (v : UInt8) (hh : List UInt8)
    (hb : ∀ i, i < hh.length → b ≠ out + UInt64.ofNat i) :
    (s.writeU8 b v).writeBytes out hh = (s.writeBytes out hh).writeU8 b v := by
  induction hh generalizing s out with
  | nil => rfl
  | cons x xs ih =>
    simp only [SvmState.writeBytes]
    have h0 : b ≠ out := by have := hb 0 (by simp); simpa using this
    have e : (s.writeU8 b v).writeU8 out x = (s.writeU8 out x).writeU8 b v := by
      simp only [SvmState.writeU8, SvmState.mk.injEq]
      cases s; simp only [SvmState.mk.injEq, and_true]
      funext a
      by_cases ha : a = out
      · subst ha; simp [Ne.symm h0]
      · simp [ha]
    rw [e]
    apply ih
    intro i hi
    have := hb (i + 1) (by simp; omega)
    intro hc; apply this; rw [hc, UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_ofNat]; omega

/-- `sol_try_find_program_address` in the shape later proofs use: when the pointers are
non-null and the bump byte is not inside the address, it fails with `1` exactly when there are
more than 15 seeds, a bad seed descriptor, or no off-curve bump, and otherwise writes the
address and bump. -/
theorem sysTry_eq (arr n prog out bump : UInt64) (s : SvmState)
    (hout : out ≠ 0) (hbump : bump ≠ 0) (hprog : prog ≠ 0) (harr : n ≠ 0 → arr ≠ 0)
    (hov : ¬ (out.toNat ≤ bump.toNat ∧ bump.toNat < out.toNat + 32))
    (hnw : out.toNat + 32 ≤ 2 ^ 64) :
    sysTryFindProgramAddress arr n prog out bump s =
      if n > 15 || !(s.seedLensOk arr n.toNat) then .ok 1 s
      else match s.findBump arr n prog 255 with
        | none => .ok 1 s
        | some (h, bb) => .ok 0 ((s.writeBytes out h).writeU8 bump bb) := by
  have a1 : (out == 0) = false := beq_false_of_ne hout
  have a2 : (bump == 0) = false := beq_false_of_ne hbump
  have a3 : (prog == 0) = false := beq_false_of_ne hprog
  have a4 : (n != 0 && arr == 0) = false := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [beq_false_of_ne (harr hn)]
  have a5 : (decide (out.toNat ≤ bump.toNat) && decide (bump.toNat < out.toNat + 32)) = false := by
    simpa using hov
  have e15 : (n > 15) ↔ (n ≥ MAX_PDA_SEEDS) := by
    simp only [MAX_PDA_SEEDS, GT.gt, GE.ge, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      UInt64.reduceToNat]
    omega
  unfold sysTryFindProgramAddress
  by_cases hn : n ≥ MAX_PDA_SEEDS
  · have hn' : n > 15 := e15.mpr hn
    simp [hn, hn']
  · have hn' : ¬ n > 15 := fun h => hn (e15.mp h)
    rw [ite_cond_eq_false _ _ (by simp [a1, a2, a3, a4, a5, hn])]
    simp only [hn', decide_false, Bool.false_or]
    unfold tryFindPdaDecoded
    rw [decode_eq]
    by_cases hk : s.seedLensOk arr n.toNat = true
    · simp only [hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      unfold tryFindPda
      rw [← findBump_eq_loop]
      generalize hf : s.findBump arr n prog 255 = r
      cases r with
      | none => rfl
      | some x =>
        obtain ⟨h, bb⟩ := x
        have hl : h.length = 32 := by
          rw [findBump_eq_loop] at hf; exact (tryFindPdaLoop_some_spec _ _ 255 (by omega) hf).2.2.2.1
        show SvmStep.ok 0 _ = SvmStep.ok 0 _
        rw [writeU8_writeBytes_comm]
        intro i hi hc
        apply hov
        rw [hl] at hi
        have : bump.toNat = out.toNat + i := by
          have hi' : (UInt64.ofNat i).toNat = i := by
            show i % 2 ^ 64 = i
            omega
          rw [hc, UInt64.toNat_add, hi', Nat.mod_eq_of_lt (by omega)]
        omega
    · simp [hk]

/-- The curve test does not depend on the state. -/
theorem SvmState.isOnCurve_indep (s t : SvmState) : s.isOnCurve = t.isOnCurve := by
  funext h; rw [SvmState.isOnCurve_eq, SvmState.isOnCurve_eq]

/-- A successful (`0`) `sol_try_find_program_address`, in the old shape: at most 15 seeds, every
seed descriptor accepted, an off-curve bump found, and the address then the bump written. -/
theorem sysTry_ok0 {arr n prog out bump : UInt64} {s t : SvmState}
    (hnw : out.toNat + 32 ≤ 2 ^ 64)
    (h : sysTryFindProgramAddress arr n prog out bump s = .ok 0 t) :
    n ≤ 15 ∧ s.seedLensOk arr n.toNat = true ∧ ∃ hh bb, s.findBump arr n prog 255 = some (hh, bb) ∧
      t = (s.writeBytes out hh).writeU8 bump bb := by
  by_cases hout : out = 0
  · subst hout; unfold sysTryFindProgramAddress at h; simp at h
  by_cases hbump : bump = 0
  · subst hbump; unfold sysTryFindProgramAddress at h; simp at h
  by_cases hprog : prog = 0
  · subst hprog; unfold sysTryFindProgramAddress at h; simp at h
  by_cases harr : n ≠ 0 ∧ arr = 0
  · unfold sysTryFindProgramAddress at h; simp [harr.1, harr.2] at h
  by_cases hov : out.toNat ≤ bump.toNat ∧ bump.toNat < out.toNat + 32
  · unfold sysTryFindProgramAddress at h; simp [hov] at h
  rw [sysTry_eq arr n prog out bump s hout hbump hprog (fun hn ha => harr ⟨hn, ha⟩) hov hnw] at h
  by_cases c : n > 15
  · simp [c] at h
  by_cases c2 : s.seedLensOk arr n.toNat = true
  · simp only [c, c2, decide_false, Bool.not_true, Bool.or_false, Bool.false_eq_true,
      ite_false] at h
    refine ⟨UInt64.not_lt.mp c, c2, ?_⟩
    generalize hf : s.findBump arr n prog 255 = r at h
    cases r with
    | none => simp at h
    | some x =>
      obtain ⟨hh, bb⟩ := x
      simp only [SvmStep.ok.injEq] at h
      exact ⟨hh, bb, rfl, h.2.symm⟩
  · simp [c2] at h

/-- Any non-`0` outcome of `sol_try_find_program_address` leaves the state unchanged; when the
seeds are accepted and no bump is off curve, the outcome is `1`. -/
theorem sysTry_none {arr n prog out bump : UInt64} {s : SvmState}
    (hok : s.seedLensOk arr n.toNat = true) (hf : s.findBump arr n prog 255 = none) :
    sysTryFindProgramAddress arr n prog out bump s = .ok 1 s := by
  unfold sysTryFindProgramAddress
  split
  · rfl
  · rw [decode_eq, if_pos hok]
    simp only [tryFindPdaDecoded, tryFindPda]
    rw [← findBump_eq_loop, hf]
    rfl

end LeanSVM
