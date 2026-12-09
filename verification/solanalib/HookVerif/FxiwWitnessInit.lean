/-
  HookVerif.FxiwWitnessInit
  Witnesses and a negative control for `fxiw_initializeEffect`.
  * `fxiw_init_cfgNew_witness`: the config step `Initialize` ends in (`cfgNew`) fires on a
    concrete 96-byte config at its derived address.
  * `fxiw_init_listNew_witness`: the list step (`listNew`) fires on the shape-0 list at the
    derived address of a concrete mint.
  * `fxiw_init_control_unlinked`: the crypto link is needed. The same config, under crypto whose
    curve oracle puts every point on the curve (no address is derivable), is no `HookAcctStep`.
-/
import HookVerif.FxiwInitialize
import HookVerif.FxiwWitnessSetWallet

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes Frame TxState Profile Account Pubkey CryptoPrimitives serialize
  findProgramAddressBytes)
open LeanSVM.TransferHook (ascii)
open Examples.TransferHook (shapeBytes)

/-- **Witness**: a new config at the derived address of its stored mint is a `cfgNew` step (from
an empty System-owned account). -/
theorem fxiw_init_cfgNew_witness : HookAcctStep rbC wP wK wPlain (rbAcct rbCfg) :=
  .cfgNew 255 rb_cfg_isConfig rb_find_cfg

/-- The mint `0xAA…` used by the witnesses. -/
def fxiwMintAA : Bytes := List.replicate 32 0xAA

theorem fxiw_find_list :
    findProgramAddressBytes rbC [ascii "extra-account-metas", fxiwMintAA] wP.bytes =
      some (wK.bytes, 255) := by decide +kernel

/-- **Witness**: the shape-0 list at the derived address of mint `0xAA…` is a `listNew` step. -/
theorem fxiw_init_listNew_witness : HookAcctStep rbC wP wK wPlain (rbAcct (shapeBytes 0)) :=
  .listNew fxiwMintAA 255 (fxiw_shape_isList (Or.inl rfl)) (by decide) fxiw_find_list

theorem fxiw_find_cfg_none :
    findProgramAddressBytes fxiwCurveAll [ascii "config", cfgMint rbCfg] wP.bytes = none := by
  decide +kernel

/-- **Control**: without the crypto link the new-config step is not a `HookAcctStep`. -/
theorem fxiw_init_control_unlinked : ¬ HookAcctStep fxiwCurveAll wP wK wPlain (rbAcct rbCfg) := by
  intro hs
  have hne : ¬ IsList rbCfg := fun h => by have := h.2; revert this; decide
  have hnE : ¬ IsEntry rbCfg := fun h => by have := h.2; revert this; decide
  cases hs with
  | same ho _ => exact absurd ho (by decide)
  | notOwned hn => exact hn rfl
  | zeroed hz => exact absurd hz (by decide)
  | cfgUpdate _ hc _ _ _ => exact absurd hc.1 (by decide)
  | entUpdate _ he _ _ _ => exact absurd he.1 (by decide)
  | listKeep hl _ _ => exact absurd hl.1 (by decide)
  | cfgNew _ _ hf =>
    rw [show (rbAcct rbCfg).data = rbCfg from rfl, fxiw_find_cfg_none] at hf
    cases hf
  | entNew _ he _ => exact hnE he
  | listNew _ _ hl _ _ => exact hne hl

end HookVerif
