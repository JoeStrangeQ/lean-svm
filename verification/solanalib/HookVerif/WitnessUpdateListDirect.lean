/-
  HookVerif.WitnessUpdateListDirect
  `UpdateExtraAccountMetaList` can fail AFTER its own direct writes, with NO CPI made: shrinking
  the list from 3 metas to 1 (the account already holds enough rent, so no top-up transfer),
  it resizes the account and sets the validation lamports to the rent minimum, and only then
  adds the excess to the payer with `checkedAdd64`, which fails when the payer's balance would
  pass 2^64 - 1. The callee here changes nothing (`okCpi`) and is never called.
  Not reachable on a real cluster (total supply is far below 2^64 lamports), and Agave discards
  a failed instruction's writes (`procTx_frame`); but it shows the memory-level frame of this
  instruction must allow the hook's own writes, not only CPI effects.
-/
import HookVerif.WitnessInit

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

def x0 : Nat := 8
def x1 : Nat := x0 + recLen (shapeBytes 1).length
def x2 : Nat := x1 + recLen 0
def x3 : Nat := x2 + recLen 0
def x4 : Nat := x3 + recLen 0
def x5 : Nat := x4 + recLen 96
def x6 : Nat := x5 + recLen 0

/-- Validation holds the 3-meta list (121 bytes) with that size's rent; the payer holds
2^64 - 1 lamports; the request asks for shape 0. -/
def uldSegs : List (Nat × List UInt8) :=
  [(WBASE, u64b 6),
   (WBASE + x0, wRec false true wValKey wProg 1733040 (shapeBytes 1)),
   (WBASE + x1, wRec false false wMint wT22 1461600 []),
   (WBASE + x2, wRec true false wAuth zeros32 1000000000 []),
   (WBASE + x3, wRec false false zeros32 zeros32 1 []),
   (WBASE + x4, wRec false true wCfgKey wProg 1559040 (wCfgData 0)),
   (WBASE + x5, wRec true true (wkey 30) zeros32 (2 ^ 64 - 1) []),
   (WBASE + x6, u64b 9 ++ u64b 0xaef15566922a699d ++ [0] ++ wProg)]

def uldState : SvmState := { mem := segMem uldSegs, cpiHandler := okCpi }
def xA0 : UInt64 := UInt64.ofNat (WBASE + x0)
def xIx : UInt64 := UInt64.ofNat (WBASE + x6 + 8)
def xProg : UInt64 := xIx + 9

/-- Error code, and whether the validation lamports (8 bytes at record + 72) changed. -/
def errWithLamportsChange (r : SvmStep Unit) : Option UInt64 :=
  match r with
  | .err c t => if t.readU64 (xA0 + 72) != uldState.readU64 (xA0 + 72) then some c else none
  | .ok _ _ => none

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **UpdateList fails with arithmetic overflow after writing the validation lamports, with no
CPI.** -/
theorem updateList_fail_after_direct_write :
    errWithLamportsChange (handleUpdateList xA0 6 xProg xIx 9 uldState) =
      some Err.arithmeticOverflow := by
  decide +kernel

end HookVerif
