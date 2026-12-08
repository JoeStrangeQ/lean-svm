/-
  HookVerif.PdaRead
  What the hook's address checks compute, read back from the stack buffers they build.
-/
import HookVerif.ReadBack
import HookVerif.Pda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

theorem storeU64_bind {β : Type} (p o v : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (storeU64 p o v >>= f) s = f () (s.writeU64 (p + o) v) := rfl

theorem sha256_bind {β : Type} (vp vl rp : UInt64) (f : UInt64 → SolanaM β) (s : SvmState)
    (hr : rp ≠ 0) (hv : vp ≠ 0) (ha : vp.toNat % 8 = 0) (hl : vl ≤ 20000) :
    (LeanSVM.sha256 vp vl rp >>= f) s =
      f 0 (s.writeBytes rp (Sha256.hash (s.readSliceVec vp vl.toNat))) := by
  have c : (rp == 0 || (vl != 0 && (vp == 0 || vp.toNat % 8 != 0)) || decide (vl > 20000)) =
      false := by
    simp [hr, hv, ha, UInt64.not_lt.mpr hl]
  simp only [LeanSVM.sha256, sysSha256, c, Bind.bind, SolanaM.bind]
  rfl

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- `[p, p + n)` misses the stack range `[lo, hi)` and does not wrap. -/
def Misses (lo hi : Nat) (p : UInt64) (n : Nat) : Prop :=
  p.toNat + n ≤ 2 ^ 64 ∧ (p.toNat + n ≤ lo ∨ hi ≤ p.toNat)

theorem readBytes_succ (s : SvmState) (a : UInt64) (n : Nat) :
    s.readBytes a (n + 1) = s.readU8 a :: s.readBytes (a + 1) n := rfl
theorem readBytes_zero (s : SvmState) (a : UInt64) : s.readBytes a 0 = [] := rfl

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]
theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-- Rewrite bytes read after word writes at literal addresses (bounds on the read address
must already be in the context as `Nat` facts). -/
macro "memsimp" : tactic =>
  `(tactic| simp (disch := first | omega | (simp only [UInt64.reduceToNat]; omega))
    only [mem_writeU64_gen, mem_writeU8_gen, UInt64.reduceToNat, HookVerif.ite_f, HookVerif.ite_t])

/-- The 136-byte buffer of `pdaMatches3` when called with `stackSp = 0x200000FE8`. -/
abbrev PM_LO : Nat := 0x200000F60
abbrev PM_HI : Nat := 0x200000FE8

theorem misses_mem {lo hi : Nat} {p : UInt64} {n : Nat} (h : Misses lo hi p n) {s t : SvmState}
    (hm : ∀ x : UInt64, (x.toNat < lo ∨ hi ≤ x.toNat) → t.mem x = s.mem x) :
    t.readBytes p n = s.readBytes p n :=
  readBytes_congr h.1 (fun x h1 h2 => hm x (by unfold Misses at h; omega))

/-- The hashing step of `pdaMatches3`, for any state `S` holding its descriptors. -/
theorem pm_core {s S X : SvmState} {e lit len key bump prog : UInt64}
    (hk : keyEq X 0x200000FC8 e = true)
    (hX : X = S.writeBytes 0x200000FC8 (Sha256.hash (S.readSliceVec 0x200000F60 (UInt64.toNat 5))))
    (hmem : ∀ x : UInt64, (x.toNat < 0x200000F60 ∨ 0x200000FE8 ≤ x.toNat) → S.mem x = s.mem x)
    (d0 : S.readU64 0x200000F60 = lit) (d1 : S.readU64 0x200000F68 = len)
    (d2 : S.readU64 0x200000F70 = key) (d3 : S.readU64 0x200000F78 = 32)
    (d4 : S.readU64 0x200000F80 = bump) (d5 : S.readU64 0x200000F88 = 1)
    (d6 : S.readU64 0x200000F90 = prog) (d7 : S.readU64 0x200000F98 = 32)
    (d8 : S.readU64 0x200000FA0 = 0x200000FB0) (d9 : S.readU64 0x200000FA8 = 21)
    (hm : S.readBytes 0x200000FB0 21 = pdaMarkerBytes)
    (hlit : Misses PM_LO PM_HI lit len.toNat) (hkey : Misses PM_LO PM_HI key 32)
    (hbump : Misses PM_LO PM_HI bump 1) (hprog : Misses PM_LO PM_HI prog 32)
    (he : Misses PM_LO PM_HI e 32) :
    s.readBytes e 32 = Sha256.hash (s.readBytes lit len.toNat ++ s.readBytes key 32 ++
      s.readBytes bump 1 ++ s.readBytes prog 32 ++ pdaMarkerBytes) := by
  subst hX
  have hb := keyEq_bytes hk
  have hl := Sha256.hash_length (S.readSliceVec 0x200000F60 (UInt64.toNat 5))
  have w := SvmState.readBytes_writeBytes_same S 0x200000FC8 _ (by rw [hl]; decide)
  rw [hl] at w
  rw [w] at hb
  have hout : ∀ x : UInt64, (x.toNat < 0x200000F60 ∨ 0x200000FE8 ≤ x.toNat) →
      (S.writeBytes 0x200000FC8 (Sha256.hash (S.readSliceVec 0x200000F60 (UInt64.toNat 5)))).mem x = s.mem x := by
    intro x hx
    rw [SvmState.writeBytes_mem_outside _ _ _ _ (by rw [hl]; decide)
      (by rw [hl]; simp only [UInt64.reduceToNat] at hx ⊢; omega)]
    exact hmem x hx
  rw [misses_mem he hout] at hb
  rw [← hb]
  congr 1
  simp only [SvmState.readSliceVec, UInt64.reduceAdd, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9,
    UInt64.reduceToNat, List.append_nil, List.append_assoc]
  rw [misses_mem hlit hmem, misses_mem hkey hmem, misses_mem hbump hmem, misses_mem hprog hmem, hm]

set_option maxHeartbeats 4000000 in
/-- **`pdaMatches3` hashes exactly `lit ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress"`.**
Called with the stack pointer the hook has at that point (`0x200000FE8`, both in `Execute` and
in `UpdateExtraAccountMetaList`), if it returns `true` then the 32 bytes at `e` are lean-svm's
SHA-256 of those five slices, all read from the state at the call. -/
theorem pdaMatches3_spec {e lit len key bump prog : Ptr} {s t : SvmState}
    (h : pdaMatches3 e lit len key bump prog s = .ok true t) (hsp : s.stackSp = 0x200000FE8)
    (hlit : Misses PM_LO PM_HI lit len.toNat) (hkey : Misses PM_LO PM_HI key 32)
    (hbump : Misses PM_LO PM_HI bump 1) (hprog : Misses PM_LO PM_HI prog 32)
    (he : Misses PM_LO PM_HI e 32) :
    s.readBytes e 32 = Sha256.hash (s.readBytes lit len.toNat ++ s.readBytes key 32 ++
      s.readBytes bump 1 ++ s.readBytes prog 32 ++ pdaMarkerBytes) := by
  unfold pdaMatches3 at h
  have h1 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned136, hsp] at h1
  simp only [storeU64_bind, UInt64.reduceSub, UInt64.reduceAdd] at h1
  rw [sha256_bind _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at h1
  obtain ⟨_, h1⟩ := require_bind_ok h1
  rw [pubkeyEq_eq] at h1
  injection h1 with hk ht
  refine pm_core hk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlit hkey hbump hprog he
  all_goals clear h h1 hk ht hlit hkey hbump hprog he
  · intro x hx; memsimp
  all_goals try (apply readU64_of_bytes _ _ _ (by decide); intro q h1 h2
                 simp only [UInt64.reduceToNat] at h1 h2; memsimp; try rfl)
  simp only [readBytes_succ, readBytes_zero, SvmState.readU8, UInt64.reduceAdd]
  memsimp
  decide

end HookVerif
