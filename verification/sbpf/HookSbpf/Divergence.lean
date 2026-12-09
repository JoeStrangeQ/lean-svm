import Solanalib.SBPF

/-!
# Where Solanalib's sBPF model diverges from SBPF v3

Small hand-written byte programs, run through `Solanalib.SBPF.bpfInterp`,
compared with what SBPF v3 would do.
-/

namespace HookSbpf

open Solanalib.SBPF

/-- Program bytes from naturals. -/
def bytes (l : List Nat) : BpfBin := l.map (BitVec.ofNat 8)

/-- Run like `sbpf-oracle` (zero registers, empty memory, gaps, vaddr 0x100000000). -/
def run (sv : SBPFV) (fuel : Nat) (prog : BpfBin) : Option U64 :=
  let st0 : BpfState :=
    .ok 0 initRegMap initMem initStackState sv initFuncMap 0 (BitVec.ofNat 64 fuel)
  match bpfInterp fuel prog st0 true 0x100000000 with
  | .success r => some r
  | _ => none

/-- `pc0: call +1 (src=1, relative)`, `pc1: exit`, `pc2: mov64 r0, 42`, `pc3: exit`.
In SBPF v3 the call goes to pc 0 + 1 + 1 = 2, so the program returns 42. -/
def relCallProg : BpfBin := bytes
  [0x85, 0x10, 0, 0, 1, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0,
   0xb7, 0, 0, 0, 42, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

/-- Solanalib reads `imm = 1` as the absolute pc 1, so it returns 0, not 42. -/
theorem relCall_v1 : run .v1 20 relCallProg = some 0 := by decide
theorem relCall_v2 : run .v2 20 relCallProg = some 0 := by decide

/-- The SBPF v3 answer is 42; Solanalib does not produce it. -/
theorem relCall_not_v3 : run .v2 20 relCallProg ≠ some 42 := by decide

/-- Same program with the absolute target `imm = 2`: now Solanalib returns 42.
So the only difference is relative vs absolute call targets. -/
def absCallProg : BpfBin := bytes
  [0x85, 0x10, 0, 0, 2, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0,
   0xb7, 0, 0, 0, 42, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

theorem absCall_v2 : run .v2 20 absCallProg = some 42 := by decide

/-- A static syscall as in the hook: `call` with src=0, imm = murmur3 hash
(here 0x207559bd = `sol_log_`'s hash, any value behaves the same).
Solanalib looks the hash up in the (empty) function registry and faults. -/
def syscallProg : BpfBin := bytes
  [0x85, 0x00, 0, 0, 0xbd, 0x59, 0x75, 0x20,
   0x95, 0, 0, 0, 0, 0, 0, 0]

theorem syscall_faults_v1 : run .v1 20 syscallProg = none := by decide
theorem syscall_faults_v2 : run .v2 20 syscallProg = none := by decide

/-- Every key of the default registry is unmapped: no syscall has a model. -/
theorem no_syscalls (k : U32) : getFunctionRegistry k initFuncMap = none := rfl

/-- Loop that makes `n` sequential (non-nested) calls, then returns 7:
`pc0 mov64 r6,0; pc1 call abs 5; pc2 add64 r6,1; pc3 jne r6,n,-3;
pc4 exit; pc5 mov64 r0,7; pc6 exit`. A real VM returns 7 for any `n`. -/
def seqCalls (n : Nat) : BpfBin := bytes
  [0xb7, 0x06, 0, 0, 0, 0, 0, 0,
   0x85, 0x10, 0, 0, 5, 0, 0, 0,
   0x07, 0x06, 0, 0, 1, 0, 0, 0,
   0x55, 0x06, 0xfd, 0xff, n % 256, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0,
   0xb7, 0, 0, 0, 7, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 1000000 in
/-- 10 sequential calls: returns 7 as expected. -/
theorem seqCalls_10 : run .v2 200 (seqCalls 10) = some 7 := by decide +kernel

set_option maxRecDepth 1000000 in
/-- 70 sequential calls: Solanalib faults, even with ample fuel.
Cause: `evalExit` drops the last list element of `callFrames` on every return,
while `pushFrame` writes with `List.set` at index `callDepth`. After 64 returns
the list is empty, `set` is a no-op, and the next return pops `emptyFrame`
(pc 0, r6–r10 := 0), so the program restarts from pc 0 forever. -/
theorem seqCalls_70_faults : run .v2 5000 (seqCalls 70) = none := by decide +kernel

end HookSbpf
