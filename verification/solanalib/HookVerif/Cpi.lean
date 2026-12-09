/-
  HookVerif.Cpi
  The parts of `HookCore.Cpi` stated over Solanalib.
-/
import HookCore.Cpi
import HookCore.Witness
import Solanalib.Specs.Core.TokenInstructionConstructors
import Solanalib.Specs.Core.Token

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.TransferHook
open Solanalib.Runtime (Bytes Pubkey CpiInstruction CpiMeta)
open Solanalib.Specs.Core.Token (token2022ProgramId)
open Solanalib.Specs.Core.Token.Instruction (transferCheckedInstruction transferChecked
  TransferCheckedArgs)

/-- lean-svm's Token-2022 program id words are Solanalib's `token2022ProgramId`. -/
theorem t22_id_agrees : Pubkey.ofBytes wT22 = token2022ProgramId := by decide +kernel

/-- The CPI request lean-svm passes to `sol_invoke_signed_c`, as Solanalib's `CpiInstruction`:
the 32-byte program id, each 16-byte `SolAccountMeta` (`pubkey*`, `is_writable`, `is_signer`)
and the data bytes. -/
def decodeReq (m : UInt64 → UInt8) (inv : CpiInvocation) : CpiInstruction :=
  { programId := Pubkey.ofBytes (memBytes m inv.progKeyPtr 32),
    metas := (List.range inv.metasLen.toNat).map fun i =>
      let mp := inv.metasPtr + UInt64.ofNat (16 * i)
      { key := Pubkey.ofBytes (memBytes m (memReadU64 m mp) 32),
        signerByte := (m (mp + 9)).toNat, writableByte := (m (mp + 8)).toNat },
    data := memBytes m inv.dataPtr inv.dataLen.toNat }

/-- Oracle callee: succeeds (and changes nothing) iff the request equals `expected`. -/
def oracle (expected : CpiInstruction) (m : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × (UInt64 → UInt8) :=
  if decodeReq m inv = expected then (0, m) else (1, m)

def xExpected (dec : Nat) : CpiInstruction :=
  { transferCheckedInstruction
      { programId := token2022ProgramId, source := .ofBytes (xKey 0),
          destination := .ofBytes (xKey 2),
        authority := .ofBytes (xKey 3), signers := [], amount := 1234, mint := .ofBytes (xKey 1),
        decimals := dec } with
    metas := (transferCheckedInstruction
      { programId := token2022ProgramId, source := .ofBytes (xKey 0),
          destination := .ofBytes (xKey 2),
        authority := .ofBytes (xKey 3), signers := [], amount := 1234, mint := .ofBytes (xKey 1),
        decimals := dec }).metas ++
      [⟨.ofBytes (xKey 5), 0, 0⟩, ⟨.ofBytes (xKey 6), 0, 0⟩, ⟨.ofBytes (xKey 7), 0, 1⟩] }

def xState (dec : Nat) : SvmState :=
  { mem := segMem (xSegs XACCS), cpiHandler := oracle (xExpected dec) }

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **The request equals Solanalib's `TransferChecked` value plus the forwarded extras**: with
the oracle callee expecting exactly `transferCheckedInstruction` (source W, mint R, destination
W, authority S, data `12 ‖ u64le amount ‖ decimals`) followed by the three extras with the
caller's flags, the hook's CPI succeeds. -/
theorem cpi_request_matches : okB (xCall 6 (xState 6)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Control: if the oracle expects different decimals, the same call fails — the oracle really
compares the request. -/
theorem cpi_request_control : okB (xCall 6 (xState 9)) = false := by decide +kernel

/-- Solanalib's constructor admits the Token-2022 program and returns that value. -/
theorem transferChecked_admits (dec : Nat) :
    transferChecked .either
      { programId := token2022ProgramId, source := .ofBytes (xKey 0),
          destination := .ofBytes (xKey 2),
        authority := .ofBytes (xKey 3), signers := [], amount := 1234, mint := .ofBytes (xKey 1),
        decimals := dec } =
    .ok (transferCheckedInstruction
      { programId := token2022ProgramId, source := .ofBytes (xKey 0),
          destination := .ofBytes (xKey 2),
        authority := .ofBytes (xKey 3), signers := [], amount := 1234, mint := .ofBytes (xKey 1),
        decimals := dec }) := by
  rfl

end HookVerif
