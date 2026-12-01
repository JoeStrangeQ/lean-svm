import Solanalib.SBPF
import HookSbpf.Divergence

/-!
# An SBPF v3 layer over Solanalib's interpreter

Solanalib's `step` is used unchanged for every instruction except the three that SBPF v3
defines differently (solana-sbpf 0.23 `interpreter.rs`, `SBPFVersion::V3`):

* `call imm`, src = 1: internal call to `pc + 1 + imm` (relative), fixed frames
  (`r10 += 4096`, no gaps), at most 64 frames;
* `call imm`, src = 0: static syscall, looked up by its murmur3 hash;
* `exit`: return to the saved frame, or end the program at depth 0.

Frames are kept as a plain list (push on call, pop on return). This avoids Solanalib's
frame defect (`evalExit` drops the last list element while `pushFrame` writes at index
`callDepth`, see `HookSbpf.Divergence.seqCalls_70_faults`).
-/

namespace HookSbpf

open Solanalib.SBPF

/-- A saved v3 call frame. -/
structure Frame3 where
  saved : List U64
  fp : U64
  ret : Nat

/-- A syscall: registers and memory in, `r0` and memory out, or a fault message. -/
abbrev Syscalls := U32 → Option (RegMap → Mem → Except String (U64 × Mem))

/-- Result of a run. -/
inductive Res3
  | done (r0 : U64) (m : Mem) (steps : Nat)
  | fault (msg : String) (pc : Nat) (steps : Nat)

def setRegs (rs : RegMap) (l : List (BpfIReg × U64)) : RegMap :=
  l.foldl (fun r (k, v) => setReg r k v) rs

/-- Run at most `fuel` instructions from `pc` (v3 semantics for call / exit). -/
def run3 (sys : Syscalls) (prog : BpfBin) : Nat → Nat → RegMap → Mem → List Frame3 → Nat → Res3
  | 0, pc, _, _, _, n => .fault "fuel" pc n
  | fuel + 1, pc, rs, m, fr, n =>
    match findInstr pc prog with
    | none => .fault "no instruction" pc n
    | some ins =>
      match ins with
      | .callImm src imm =>
        if src = .br0 then
          match sys imm with
          | none => .fault s!"unknown syscall {imm.toNat}" pc n
          | some f =>
            match f rs m with
            | .error e => .fault e pc n
            | .ok (r0, m') => run3 sys prog fuel (pc + 1) (setReg rs .br0 r0) m' fr (n + 1)
        else if src = .br1 then
          if fr.length + 1 = 64 then .fault "call depth" pc n
          else
            let tgt : Int := (pc : Int) + 1 + (imm.signExtend 64).toInt
            if tgt < 0 then .fault "call target" pc n
            else
              let f : Frame3 := ⟨[rs .br6, rs .br7, rs .br8, rs .br9], rs .br10, pc + 1⟩
              run3 sys prog fuel tgt.toNat (setReg rs .br10 (rs .br10 + 4096)) m (f :: fr) (n + 1)
        else .fault "call src" pc n
      | .exit =>
        match fr with
        | [] => .done (rs .br0) m (n + 1)
        | f :: fr' =>
          let rs' := setRegs rs [(.br6, f.saved.getD 0 0), (.br7, f.saved.getD 1 0),
            (.br8, f.saved.getD 2 0), (.br9, f.saved.getD 3 0), (.br10, f.fp)]
          run3 sys prog fuel f.ret rs' m fr' (n + 1)
      | .callReg .. => .fault "callx" pc n
      | _ =>
        match step (BitVec.ofNat 64 pc) ins rs m initStackState .v1 initFuncMap false
            0x100000000 0 (BitVec.ofNat 64 (fuel + 1)) with
        | .ok pc' rs' m' _ _ _ _ _ => run3 sys prog fuel pc'.toNat rs' m' fr (n + 1)
        | .eflag => .fault "eflag" pc n
        | .err => .fault "err" pc n
        | .success _ => .fault "success from step" pc n

/-- Start like the v3 VM: `r1` = input start, `r10` = stack start + one 4 KiB frame. -/
def start3 (sys : Syscalls) (prog : BpfBin) (fuel : Nat) (m : Mem) : Res3 :=
  run3 sys prog fuel 0 (setRegs initRegMap [(.br1, 0x400000000), (.br10, 0x200001000)]) m [] 0

def noSyscalls : Syscalls := fun _ => none

def result (r : Res3) : Option U64 :=
  match r with
  | .done r0 _ _ => some r0
  | .fault .. => none

end HookSbpf

namespace HookSbpf
open Solanalib.SBPF

/-- `seqCalls` with the relative target the v3 encoding uses (`pc1 + 1 + 3 = 5`). -/
def seqCallsRel (n : Nat) : BpfBin := bytes
  [0xb7, 0x06, 0, 0, 0, 0, 0, 0,
   0x85, 0x10, 0, 0, 3, 0, 0, 0,
   0x07, 0x06, 0, 0, 1, 0, 0, 0,
   0x55, 0x06, 0xfd, 0xff, n % 256, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0,
   0xb7, 0, 0, 0, 7, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

/-- The relative call of `relCallProg` returns 42 under the v3 layer. -/
theorem relCall_v3 : result (start3 noSyscalls relCallProg 20 initMem) = some 42 := by decide

set_option maxRecDepth 1000000 in
/-- 70 sequential calls return 7 under the v3 layer (Solanalib alone faults). -/
theorem seqCalls_70_v3 : result (start3 noSyscalls (seqCallsRel 70) 1000 initMem) = some 7 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem seqCalls_200_v3 : result (start3 noSyscalls (seqCallsRel 200) 2000 initMem) = some 7 := by
  decide +kernel

/-- `pc0: call +(-1)` (calls itself): recursion without end. The 64th nested call faults with
"call depth", as `CallDepthExceeded` in solana-sbpf (`max_call_depth = 64`). -/
def selfCall : BpfBin := bytes [0x85, 0x10, 0, 0, 0xff, 0xff, 0xff, 0xff]

set_option maxRecDepth 1000000 in
theorem selfCall_depth : (match start3 noSyscalls selfCall 1000 initMem with
    | .fault msg pc n => some (msg, pc, n) | _ => none) = some ("call depth", 0, 63) := by
  decide +kernel

end HookSbpf
