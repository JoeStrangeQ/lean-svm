/-
  HookCore.Cpi
  Item 6 (partly): the `TransferChecked` CPI that `tokenTransferCheckedWithExtras` issues,
  compared with Solanalib's `spl-token-2022-interface` constructor value
  (`Token.Instruction.transferChecked`, `transferCheckedInstruction`), by kernel evaluation on a
  concrete call. The comparison is done INSIDE the CPI: the state's `cpiHandler` is an oracle
  that decodes the request lean-svm hands to `sol_invoke_signed_c` (program id, account metas
  with their signer / writable bytes, instruction data) into a Solanalib `CpiInstruction` and
  succeeds only if it equals the expected value.
-/
import HookCore.Witness

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.TransferHook
/-- Read `n` bytes of a raw memory. -/
def memBytes (m : UInt64 → UInt8) (a : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => m a :: memBytes m (a + 1) k

/-! ### A concrete hooked transfer: 4 base accounts + 3 forwarded extras -/

def xKey (t : Nat) : List UInt8 := wkey (40 + t)
/-- Account records: source(W), mint, destination(W), authority(S), token program, and three
extras (hook program, validation PDA, config) with assorted caller flags. -/
def xSpecs : List (List UInt8 × Bool × Bool) :=
  [(xKey 0, false, true), (xKey 1, false, false), (xKey 2, false, true), (xKey 3, true, false),
   (wT22, false, false), (xKey 5, false, false), (xKey 6, false, false), (xKey 7, false, true)]
def xAddr (i : Nat) : Nat := WBASE + 8 + i * 10336
def xSegs (accsArr : Nat) : List (Nat × List UInt8) :=
  (xSpecs.zipIdx.map fun ((k, sg, wr), i) => (xAddr i, wRec sg wr k (List.replicate 32 0) 1 [])) ++
    [(accsArr, (List.range 8).flatMap fun i => if i < 4 then u64b (xAddr i) else u64b (xAddr (i +
        1)))]
abbrev XACCS : Nat := 0x200000100

def xCall (decArg : UInt8) (s : SvmState) : SvmStep Unit :=
  tokenTransferCheckedWithExtras (UInt64.ofNat (xAddr 4)) (UInt64.ofNat XACCS) 3 1234 decArg 0 s

end HookVerif
