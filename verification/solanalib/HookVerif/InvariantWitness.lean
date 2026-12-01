/-
  HookVerif.InvariantWitness
  Witness (the invariant and the hypotheses of `entry_unique` are satisfiable by a state that
  holds a real tagged entry) and negative control (an entry created without the address check
  breaks the invariant).
-/
import HookVerif.InvariantHook

namespace HookVerif
open Solanalib.Runtime
open LeanSVM.TransferHook (ascii)

/-- Toy crypto: every hash is `7…7`, nothing is on the curve. -/
def wC : CryptoPrimitives := ⟨fun _ => List.replicate 32 7, fun _ => false⟩
/-- Toy crypto: every point is on the curve, so no address is derivable. -/
def wCurve : CryptoPrimitives := ⟨fun _ => List.replicate 32 7, fun _ => true⟩

def wP : Pubkey := ⟨List.replicate 32 1, by simp⟩
def wK : Pubkey := ⟨List.replicate 32 7, by simp⟩

/-- An 88-byte entry: tag, bump 255, flags 1, mint `2…2`, wallet `3…3`, sent 0. -/
def wEntry : Bytes :=
  entTag ++ [255, 1, 0, 0] ++ List.replicate 32 2 ++ List.replicate 32 3 ++ List.replicate 16 0

def wAcct : Account := { lamports := 1, data := wEntry, owner := wP, executable := false, rentEpoch := 0 }

def wAccts : Accounts := fun k => if k = wK then some wAcct else none

theorem wEntry_isEntry : IsEntry wEntry := ⟨by decide, by decide⟩
theorem wEntry_mint : entMint wEntry = List.replicate 32 2 := by decide
theorem wEntry_wallet : entWallet wEntry = List.replicate 32 3 := by decide

theorem wFind_entry :
    findProgramAddressBytes wC [ascii "wallet", entMint wEntry, entWallet wEntry] wP.bytes =
      some (wK.bytes, 255) := by decide

/-- **Witness**: a state holding a hook-owned, tagged entry satisfies the invariant. -/
theorem wInv : Inv wC wP wAccts := by
  intro k a h
  unfold wAccts at h
  split at h
  · rename_i hk
    subst hk
    cases h
    intro _
    refine ⟨fun hc => absurd hc (ent_not_config wEntry_isEntry.2), fun _ => ⟨255, ?_⟩,
      fun hl => absurd hl (ent_not_list wEntry_isEntry.2)⟩
    exact wFind_entry
  · cases h

/-- **Witness for `entry_unique`**: its hypotheses hold (with `k = k'`). -/
theorem entry_unique_witness :
    Inv wC wP wAccts ∧ wAccts wK = some wAcct ∧ wAcct.owner = wP ∧ IsEntry wAcct.data ∧
      entMint wAcct.data = List.replicate 32 2 ∧ entWallet wAcct.data = List.replicate 32 3 :=
  ⟨wInv, by simp [wAccts], rfl, wEntry_isEntry, wEntry_mint, wEntry_wallet⟩

/-- Witness for `invTs_of_hookEffect`: an `Execute`-style update of the `sent` bytes 72..80 is a
`HookAcctStep`. -/
def wSent : Bytes :=
  entTag ++ [255, 1, 0, 0] ++ List.replicate 32 2 ++ List.replicate 32 3 ++ List.replicate 8 9 ++
    List.replicate 8 0

theorem wSent_step : HookAcctStep wC wP wK wAcct { wAcct with data := wSent } := by
  refine .entUpdate (fun j => 72 ≤ j ∧ j < 80) wEntry_isEntry rfl ⟨by decide, ?_⟩ ?_
  · intro j hj
    have hb : ∀ j, j < 88 → (j < 72 ∨ 80 ≤ j) → wSent[j]? = wEntry[j]? := by decide
    by_cases hl : j < 88
    · exact hb j hl (by omega)
    · have l1 : wSent.length = 88 := by decide
      have l2 : wEntry.length = 88 := by decide
      show wSent[j]? = wEntry[j]?
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · intro j hj ⟨h1, h2⟩; omega

theorem wCurve_cpa (sd : List Bytes) (p : Bytes) (k : Bytes) :
    createProgramAddressBytes wCurve sd p ≠ .ok k := by
  intro h
  unfold createProgramAddressBytes at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp [wCurve] at h

/-- No address is derivable with `wCurve`. -/
theorem wCurve_none (seeds : List Bytes) (prog : Bytes) :
    findProgramAddressBytes wCurve seeds prog = none := by
  unfold findProgramAddressBytes
  generalize 255 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [findProgramAddressBytes.go]
    split
    · rename_i k hk; exact absurd hk (wCurve_cpa _ _ k)
    · exact ih

/-- **Negative control**: a `SetWallet` variant that creates the entry WITHOUT the address
check (an entry appears at `wK`, from an empty state) breaks the invariant when `wK` is not the
derived address. The empty state satisfies it, the result does not. -/
theorem control_noAddressCheck_breaks :
    Inv wCurve wP (fun _ => none) ∧ ¬ Inv wCurve wP wAccts := by
  refine ⟨(fun _ _ h => nomatch h), fun h => ?_⟩
  have := (h wK wAcct (by simp [wAccts]) rfl).2.1 wEntry_isEntry
  obtain ⟨b, hb⟩ := this
  rw [wCurve_none] at hb
  cases hb

end HookVerif
