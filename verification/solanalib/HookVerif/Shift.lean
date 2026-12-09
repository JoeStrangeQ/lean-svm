/-
  HookVerif.Shift
  The parts of `HookCore.Shift` stated over Solanalib.
-/
import HookCore.Shift
import HookVerif.Interface
import HookVerif.ChecksPda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Specs.Core.Token.Hook (decodeValidation)

/-- The same, read by Solanalib: the bytes at `d` decode (spl-tlv-account-resolution admission,
Execute lookup) to the config meta, or to config + writable sender entry + receiver entry. -/
theorem writeValidationList_any_decodes (d : UInt64) (s : SvmState) :
    (∃ t, writeValidationList d 0 s = .ok () t ∧
      decodeValidation (t.readBytes d 51) = .ok [cfgMeta]) ∧
    (∃ t, writeValidationList d 1 s = .ok () t ∧
      decodeValidation (t.readBytes d 121) = .ok [cfgMeta, walletMeta 0 true, walletMeta 2 false]) := by
  obtain ⟨t0, h0, r0⟩ := writeValidationList_any d 0 (Or.inl rfl) s
  obtain ⟨t1, h1, r1⟩ := writeValidationList_any d 1 (Or.inr rfl) s
  exact ⟨⟨t0, h0, by rw [show (51 : Nat) = (listSize 0).toNat from rfl, r0]; exact shape0_decodes⟩,
    ⟨t1, h1, by rw [show (121 : Nat) = (listSize 1).toNat from rfl, r1]; exact shape1_decodes⟩⟩

end HookVerif
