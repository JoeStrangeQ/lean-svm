/-
  HookVerif.FxiwWitnessSetWallet
  Witnesses and negative controls for `fxiw_setWalletEffect`.
  * `fxiw_entryRunC_of_run`: the crypto link excludes no run (every `EntryRun` is a
    `fxiw_EntryRunC` for `C = primsOf s`).
  * `fxiw_setWallet_entNew_witness`: the case the new-entry path ends in (`entNew`) fires on a
    concrete 88-byte entry at its derived address.
  * `fxiw_control_unlinked`: the link is needed. The same entry, under crypto whose curve oracle
    says every point is on the curve (so no address is derivable), is no `HookAcctStep`: a
    `SetWalletEffect C P` for arbitrary `C` would be false for such a run.
-/
import HookVerif.FxiwSetWallet
import HookVerif.WitnessEntryEffect

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes Frame TxState Profile Account Pubkey CryptoPrimitives serialize
  findProgramAddressBytes)
open LeanSVM.TransferHook (ascii)

/-- **The crypto link excludes no run.** -/
theorem fxiw_entryRunC_of_run {p : Profile} {ts : TxState} {f : Frame} {ts' : TxState}
    (h : EntryRun p ts f ts') : ∃ C, fxiw_EntryRunC C p ts f ts' := by
  obtain ⟨s, s', a, b, c, d, e, g⟩ := h
  exact ⟨primsOf s, s, s', a, b, c, d, rfl, e, g⟩

/-- **Witness**: a new 88-byte entry at the derived address of its stored mint and wallet is an
`entNew` step (from an empty System-owned account). -/
theorem fxiw_setWallet_entNew_witness : HookAcctStep rbC wP wK wPlain (rbAcct rbEnt) :=
  .entNew 255 rb_ent_isEntry rb_find_ent

/-- Crypto with the same hash as `rbC` whose curve oracle puts every point on the curve. -/
def fxiwCurveAll : CryptoPrimitives := ⟨rbC.sha256, fun _ => true⟩

theorem fxiw_find_none :
    findProgramAddressBytes fxiwCurveAll [ascii "wallet", entMint rbEnt, entWallet rbEnt]
      wP.bytes = none := by decide +kernel

/-- **Control**: without the crypto link the new-entry step is not a `HookAcctStep`. -/
theorem fxiw_control_unlinked : ¬ HookAcctStep fxiwCurveAll wP wK wPlain (rbAcct rbEnt) := by
  intro hs
  have hne : ¬ IsList rbEnt := fun h => by have := h.2; revert this; decide
  have hnc : ¬ IsConfig rbEnt := fun h => by have := h.2; revert this; decide
  cases hs with
  | same ho _ => exact absurd ho (by decide)
  | notOwned hn => exact hn rfl
  | zeroed hz => exact absurd hz (by decide)
  | cfgUpdate _ hc _ _ _ => exact absurd hc.1 (by decide)
  | entUpdate _ he _ _ _ => exact absurd he.1 (by decide)
  | listKeep hl _ _ => exact absurd hl.1 (by decide)
  | cfgNew _ hc _ => exact hnc hc
  | entNew _ _ hf =>
    rw [show (rbAcct rbEnt).data = rbEnt from rfl, fxiw_find_none] at hf
    cases hf
  | listNew _ _ hl _ _ => exact hne hl

end HookVerif
