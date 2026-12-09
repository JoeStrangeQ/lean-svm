/-
  HookVerif.Conformance
  Interface conformance against Solanalib's transfer-hook interface model
  (`Solanalib.Specs.Core.Token.Hook`):
  * the `Execute` discriminator and the validation seed are Solanalib's constants;
  * the instruction Solanalib's Token-2022 sends (`executeInstruction`: discriminator ‖ u64 LE
    amount; accounts source, mint, destination, authority) is decoded by the hook as exactly
    that discriminator and amount;
  * the five discriminators the entrypoint dispatches on are SHA-256 name hashes and distinct
    (lean-svm's `execute_disc_spec`, `init_disc_spec`, `update_disc_spec`,
    `program_discs_spec`).
-/
import HookCore.ReadBack
import HookVerif.Interface
import HookCore.Witness
import HookVerif.Bridge

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Specs.Core.Token.Hook (executeDiscriminator extraAccountMetasSeed executeInstruction)

/-- The hook's `EXECUTE_DISC` (little-endian) is Solanalib's `executeDiscriminator`. -/
theorem execute_disc_solanalib : u64b EXECUTE_DISC.toNat = executeDiscriminator := by decide

/-- The validation seed the hook hashes is Solanalib's `extraAccountMetasSeed`. -/
theorem validation_seed_solanalib : ascii "extra-account-metas" = extraAccountMetasSeed := by
  decide

/-- Solanalib's `Execute` request: data = discriminator ‖ u64 LE amount, four read-only
non-signer accounts in the order source, mint, destination, authority. -/
theorem executeInstruction_shape (prog src mint dst auth : Solanalib.Runtime.Pubkey) (amount : Nat) :
    (executeInstruction prog src mint dst auth amount).data =
      executeDiscriminator ++ Solanalib.Runtime.u64le amount ∧
    ((executeInstruction prog src mint dst auth amount).metas.map (·.key)) =
      [src, mint, dst, auth] := by
  simp [executeInstruction, Solanalib.Specs.Core.Instruction.make,
    Solanalib.Specs.Core.Instruction.accountMeta]

/-- **The hook reads Solanalib's `Execute` request correctly.** If the 16 instruction bytes at
`p` are `executeDiscriminator ‖ u64le amount` (as Token-2022 sends them), the hook's two loads
give `EXECUTE_DISC` and `amount mod 2^64`. -/
theorem execute_data_decoded (s : SvmState) (p : UInt64) (amount : Nat)
    (h : s.readBytes p 16 = executeDiscriminator ++ Solanalib.Runtime.u64le amount) :
    s.readU64 p = EXECUTE_DISC ∧ s.readU64 (p + 8) = UInt64.ofNat amount := by
  have h8 := readBytes_append s p 8 8
  rw [show (8 + 8 : Nat) = 16 from rfl, h] at h8
  obtain ⟨e1, e2⟩ := List.append_inj h8.symm (by rw [readBytes_length']; rfl)
  have u : ∀ q : UInt64, (s.readU64 q).toNat = Solanalib.Runtime.leNat (s.readBytes q 8) := by
    intro q; rw [readU64_leNat, readBytes8]
  refine ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩
  · rw [u, e1]; decide
  · rw [u, show p + 8 = p + UInt64.ofNat 8 from rfl, e2, UInt64.toNat_ofNat']
    exact Solanalib.Runtime.leNat_leBytes 8 amount

end HookVerif
