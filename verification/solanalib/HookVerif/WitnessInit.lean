/-
  HookVerif.WitnessInit
  Non-vacuity of the address theorems of `InitializeExtraAccountMetaList`, `SetWallet` (creation)
  and `UpdateExtraAccountMetaList`: the real handlers accept concrete inputs (kernel evaluation),
  and those inputs satisfy every hypothesis. The CPI callee of the witness states accepts every
  call and changes nothing (`cpiHandler := okCpi`); the theorems hold for every callee.
-/
import HookVerif.Witness
import HookVerif.ChecksPdaInit
import HookVerif.ChecksPdaWallet
import HookVerif.ChecksPdaExec

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- A CPI callee that accepts every call and changes nothing. -/
def okCpi (mem : UInt64 → UInt8) (_ : CpiInvocation) : UInt64 × (UInt64 → UInt8) := (0, mem)

def zeros32 : List UInt8 := List.replicate 32 0
def pdaMarkerB : List UInt8 := pdaMarkerBytes

/-! The seed strings as byte lists. `ascii` (through `String.toList`) is very slow to evaluate in
the kernel, so the witness keys spell the bytes out; they are the ASCII codes of the strings. -/
def seedValidationB : List UInt8 :=
  [101, 120, 116, 114, 97, 45, 97, 99, 99, 111, 117, 110, 116, 45, 109, 101, 116, 97, 115]
def seedConfigB : List UInt8 := [99, 111, 110, 102, 105, 103]
def seedWalletB : List UInt8 := [119, 97, 108, 108, 101, 116]

/-- A Token-2022 mint: authority `wAuth`, initialized, `TransferHook` extension naming `wProg`. -/
def iMintData : List UInt8 :=
  u32b 1 ++ wAuth ++ u64b 0 ++ [6, 1] ++ List.replicate (165 - 46) 0 ++ [1] ++ u16b 14 ++ u16b 64 ++
    wAuth ++ wProg

/-- The derived addresses at their canonical bumps under lean-svm's Ed25519 test: 251 for the
validation account (bumps 255..252 give on-curve digests), 255 for the config account. -/
def iValKey : List UInt8 :=
  Sha256.hash (seedValidationB ++ wMint ++ [251] ++ wProg ++ pdaMarkerB)
def iCfgKey : List UInt8 := Sha256.hash (seedConfigB ++ wMint ++ [255] ++ wProg ++ pdaMarkerB)

def i0 : Nat := 8
def i1 : Nat := i0 + recLen 0
def i2 : Nat := i1 + recLen iMintData.length
def i3 : Nat := i2 + recLen 0
def i4 : Nat := i3 + recLen 0
def i5 : Nat := i4 + recLen 0
def i6 : Nat := i5 + recLen 0

def iSegs : List (Nat × List UInt8) :=
  [(WBASE, u64b 6),
   (WBASE + i0, wRec false true iValKey zeros32 0 []),
   (WBASE + i1, wRec false false wMint wT22 1461600 iMintData),
   (WBASE + i2, wRec true false wAuth zeros32 1000000000 []),
   (WBASE + i3, wRec false false zeros32 zeros32 1 []),
   (WBASE + i4, wRec false true iCfgKey zeros32 0 []),
   (WBASE + i5, wRec true true (wkey 30) zeros32 1000000000 []),
   (WBASE + i6, u64b 50 ++ u64b 0xebeb58a7310d222b ++ [0, 0] ++ u64b 1000 ++ wAuth ++ wProg)]

def iState : SvmState := { mem := segMem iSegs, cpiHandler := okCpi, callerProgramId := wProg }
def iA0 : UInt64 := UInt64.ofNat (WBASE + i0)
def iIx : UInt64 := UInt64.ofNat (WBASE + i6 + 8)
def iProg : UInt64 := iIx + 50

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The real `handleInitialize` accepts the witness input. -/
theorem init_witness_ok : okB (handleInitialize iA0 6 iProg iIx 50 iState) = true := by
  decide +kernel

/-- The witness satisfies every hypothesis of `initialize_ok_pda`. -/
theorem init_witness_hypotheses :
    (∃ t, handleInitialize iA0 6 iProg iIx 50 iState = .ok () t) ∧
      iState.stackSp = 0x200001000 ∧ OffStackRange (iA0 + 8) 32 ∧
      OffStackRange (nxt iState iA0 + 8) 32 ∧
      OffStackRange (nxt iState (nxt iState (nxt iState (nxt iState iA0))) + 8) 32 ∧
      OffStackRange iProg 32 := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · have h := init_witness_ok
    revert h
    cases handleInitialize iA0 6 iProg iIx 50 iState with
    | ok u t => intro _; exact ⟨t, rfl⟩
    | err c t => intro h; cases h
  all_goals (unfold OffStackRange; decide +kernel)

/-! ### SetWallet, creation branch -/

def swWallet : List UInt8 := wkey 31
def swEntryKey : List UInt8 :=
  Sha256.hash (seedWalletB ++ wMint ++ swWallet ++ [252] ++ wProg ++ pdaMarkerB)

def j0 : Nat := 8
def j1 : Nat := j0 + recLen 96
def j2 : Nat := j1 + recLen 0
def j3 : Nat := j2 + recLen 0
def j4 : Nat := j3 + recLen 0
def j5 : Nat := j4 + recLen 0

def swSegs : List (Nat × List UInt8) :=
  [(WBASE, u64b 5),
   (WBASE + j0, wRec false false wCfgKey wProg 1559040 (wCfgData 0)),
   (WBASE + j1, wRec false true swEntryKey zeros32 0 []),
   (WBASE + j2, wRec true false wAuth zeros32 1000000000 []),
   (WBASE + j3, wRec false false zeros32 zeros32 1 []),
   (WBASE + j4, wRec true true (wkey 30) zeros32 1000000000 []),
   (WBASE + j5, u64b 41 ++ u64b 0xc6d5debe540a487f ++ swWallet ++ [1] ++ wProg)]

def swState : SvmState := { mem := segMem swSegs, cpiHandler := okCpi, callerProgramId := wProg }
def swA0 : UInt64 := UInt64.ofNat (WBASE + j0)
def swIx : UInt64 := UInt64.ofNat (WBASE + j5 + 8)
def swProg : UInt64 := swIx + 41

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The real `handleSetWallet` accepts the witness input (creation branch). -/
theorem setWallet_witness_ok : okB (handleSetWallet swA0 5 swProg swIx 41 swState) = true := by
  decide +kernel

/-- The witness satisfies every hypothesis of `setWallet_ok_pda`. -/
theorem setWallet_witness_hypotheses :
    (∃ t, handleSetWallet swA0 5 swProg swIx 41 swState = .ok () t) ∧
      swState.stackSp = 0x200001000 ∧ keyEq swState (nxt swState swA0 + 40) swProg = false ∧
      OffStackRange (swA0 + 88 + 16) 32 ∧ OffStackRange (swIx + 8) 32 ∧ OffStackRange swProg 32 ∧
      OffStackRange (nxt swState swA0 + 8) 32 := by
  refine ⟨?_, rfl, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · have h := setWallet_witness_ok
    revert h
    cases handleSetWallet swA0 5 swProg swIx 41 swState with
    | ok u t => intro _; exact ⟨t, rfl⟩
    | err c t => intro h; cases h
  all_goals (unfold OffStackRange; decide +kernel)

/-! ### UpdateExtraAccountMetaList -/

def u0 : Nat := 8
def u1 : Nat := u0 + recLen (shapeBytes 0).length
def u2 : Nat := u1 + recLen 0
def u3 : Nat := u2 + recLen 0
def u4 : Nat := u3 + recLen 0
def u5 : Nat := u4 + recLen 96
def u6 : Nat := u5 + recLen 0

def ulSegs : List (Nat × List UInt8) :=
  [(WBASE, u64b 6),
   (WBASE + u0, wRec false true wValKey wProg 1246800 (shapeBytes 0)),
   (WBASE + u1, wRec false false wMint wT22 1461600 []),
   (WBASE + u2, wRec true false wAuth zeros32 1000000000 []),
   (WBASE + u3, wRec false false zeros32 zeros32 1 []),
   (WBASE + u4, wRec false true wCfgKey wProg 1559040 (wCfgData 0)),
   (WBASE + u5, wRec true true (wkey 30) zeros32 1000000000 []),
   (WBASE + u6, u64b 9 ++ u64b 0xaef15566922a699d ++ [0] ++ wProg)]

def ulState : SvmState := { mem := segMem ulSegs, cpiHandler := okCpi }
def ulA0 : UInt64 := UInt64.ofNat (WBASE + u0)
def ulIx : UInt64 := UInt64.ofNat (WBASE + u6 + 8)
def ulProg : UInt64 := ulIx + 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The real `handleUpdateList` accepts the witness input. -/
theorem updateList_witness_ok : okB (handleUpdateList ulA0 6 ulProg ulIx 9 ulState) = true := by
  decide +kernel

/-- The witness satisfies every hypothesis of `updateList_ok_validation`. -/
theorem updateList_witness_hypotheses :
    (∃ t, handleUpdateList ulA0 6 ulProg ulIx 9 ulState = .ok () t) ∧
      ulState.stackSp.toNat = STACK_HI ∧ OffStackRange (ulA0 + 8) 32 ∧
      OffStackRange (nxt ulState ulA0 + 8) 32 ∧
      OffStackRange (nxt ulState (nxt ulState (nxt ulState (nxt ulState ulA0)))) 96 ∧
      OffStackRange ulProg 32 := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · have h := updateList_witness_ok
    revert h
    cases handleUpdateList ulA0 6 ulProg ulIx 9 ulState with
    | ok u t => intro _; exact ⟨t, rfl⟩
    | err c t => intro h; cases h
  all_goals (unfold OffStackRange; decide +kernel)

end HookVerif
