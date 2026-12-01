/-
  HookVerif.Cpi
  Item 6 (partly): the `TransferChecked` CPI that `tokenTransferCheckedWithExtras` issues,
  compared with Solanalib's `spl-token-2022-interface` constructor value
  (`Token.Instruction.transferChecked`, `transferCheckedInstruction`), by kernel evaluation on a
  concrete call. The comparison is done INSIDE the CPI: the state's `cpiHandler` is an oracle
  that decodes the request lean-svm hands to `sol_invoke_signed_c` (program id, account metas
  with their signer / writable bytes, instruction data) into a Solanalib `CpiInstruction` and
  succeeds only if it equals the expected value.
-/
import HookVerif.Witness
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

/-- Read `n` bytes of a raw memory. -/
def memBytes (m : UInt64 → UInt8) (a : UInt64) : Nat → Bytes
  | 0 => []
  | k + 1 => m a :: memBytes m (a + 1) k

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

/-! ### A concrete hooked transfer: 4 base accounts + 3 forwarded extras -/

def xKey (t : Nat) : Bytes := wkey (40 + t)
/-- Account records: source(W), mint, destination(W), authority(S), token program, and three
extras (hook program, validation PDA, config) with assorted caller flags. -/
def xSpecs : List (Bytes × Bool × Bool) :=
  [(xKey 0, false, true), (xKey 1, false, false), (xKey 2, false, true), (xKey 3, true, false),
   (wT22, false, false), (xKey 5, false, false), (xKey 6, false, false), (xKey 7, false, true)]
def xAddr (i : Nat) : Nat := WBASE + 8 + i * 10336
def xSegs (accsArr : Nat) : List (Nat × List UInt8) :=
  (xSpecs.zipIdx.map fun ((k, sg, wr), i) => (xAddr i, wRec sg wr k (List.replicate 32 0) 1 [])) ++
    [(accsArr, (List.range 8).flatMap fun i => if i < 4 then u64b (xAddr i) else u64b (xAddr (i +
        1)))]
abbrev XACCS : Nat := 0x200000100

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

def xCall (decArg : UInt8) (s : SvmState) : SvmStep Unit :=
  tokenTransferCheckedWithExtras (UInt64.ofNat (xAddr 4)) (UInt64.ofNat XACCS) 3 1234 decArg 0 s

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
