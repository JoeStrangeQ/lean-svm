import Solanalib.SBPF

/-!
`hook-sbpf-check <path.so>`: decode and verify every instruction slot of the
hook's `.text` with Solanalib's sBPF model, then run `bpfInterp` from the
ELF entry point. Runtime output is evidence, not proof.
-/

open Solanalib.SBPF

def u16At (b : ByteArray) (i : Nat) : Nat := b[i]!.toNat ||| (b[i+1]!.toNat <<< 8)
def u32At (b : ByteArray) (i : Nat) : Nat := u16At b i ||| (u16At b (i+2) <<< 16)
def u64At (b : ByteArray) (i : Nat) : Nat := u32At b i ||| (u32At b (i+4) <<< 32)

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Short name of an instruction form, for grouping. -/
def form : BpfInstruction → String
  | .ldImm .. => "ldImm (lddw)" | .ldx .. => "ldx" | .st .. => "st"
  | .addStk .. => "addStk" | .alu op .. => s!"alu32 {(reprStr op).splitOn "." |>.getLast!}"
  | .neg32Reg .. => "neg32" | .le .. => "le" | .be .. => "be"
  | .alu64 op .. => s!"alu64 {(reprStr op).splitOn "." |>.getLast!}" | .neg64Reg .. => "neg64"
  | .hor64Imm .. => "hor64" | .pqr op .. => s!"pqr32 {repr op}"
  | .pqr64 op .. => s!"pqr64 {repr op}" | .pqr2 op .. => s!"pqr2 {repr op}"
  | .ja .. => "ja" | .jump .. => "jcc" | .callReg .. => "callx"
  | .callImm src _ => if src = .br0 then "call src=0 (syscall)" else s!"call src=r{src.toU4.toNat}"
  | .exit => "exit"

def bump (m : List (String × Nat)) (k : String) : List (String × Nat) :=
  if m.any (·.1 == k) then m.map fun (a, n) => if a == k then (a, n + 1) else (a, n)
  else m ++ [(k, 1)]

def showMap (m : List (String × Nat)) : String :=
  ", ".intercalate (m.map fun (k, n) => s!"{k}={n}")

def stateName : BpfState → String
  | .ok pc .. => s!"ok pc={pc.toNat}" | .success v => s!"success {v.toNat}"
  | .eflag => "eflag (fault)" | .err => "err"

/-- Step from `st` until it leaves `ok`, a syscall is reached, or fuel runs out. -/
partial def trace (prog : BpfBin) (st : BpfState) (n fuel : Nat) : IO Unit := do
  match st with
  | .ok pc rs m ss sv fm cu rem =>
    if n ≥ fuel then
      IO.println s!"  stopped after {n} steps (fuel bound), pc={pc.toNat}"
      return
    match findInstr pc.toNat prog with
    | none => IO.println s!"  step {n}: pc={pc.toNat} does not decode -> eflag"
    | some ins =>
      let st' := step pc ins rs m ss sv fm true 0x100000000 cu rem
      match ins with
      | .callImm src imm =>
        let k := if src = .br0 then "static syscall (src=0)" else "relative call (src=1)"
        let v3 := if src = .br0 then "v3: syscall by hash"
          else s!"v3 target pc={pc.toInt + (imm.signExtend 64).toInt + 1}"
        IO.println s!"  step {n}: pc={pc.toNat} {k} imm={hex imm.toNat}; {v3}; Solanalib: {stateName st'}"
      | _ => pure ()
      match st' with
      | .ok .. => trace prog st' (n + 1) fuel
      | s => IO.println s!"  step {n}: pc={pc.toNat} {form ins} -> {stateName s}"
  | s => IO.println s!"  final: {stateName s}"

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | IO.eprintln "usage: hook-sbpf-check <file.so>"; return 2
  let b ← IO.FS.readBinFile path
  let entry := u64At b 24
  let phoff := u64At b 32
  let phnum := u16At b 56
  IO.println s!"file={path} size={b.size} e_flags={u32At b 48} e_entry={hex entry} phnum={phnum}"
  -- First PT_LOAD with the execute flag holds .text.
  let some ph := (List.range phnum).map (phoff + 56 * ·) |>.find? fun p =>
      u32At b p == 1 && (u32At b (p + 4) &&& 1) == 1
    | IO.eprintln "no executable PT_LOAD"; return 1
  let off := u64At b (ph + 8)
  let vaddr := u64At b (ph + 16)
  let sz := u64At b (ph + 32)
  IO.println s!"PT_LOAD offset={hex off} vaddr={hex vaddr} filesz={sz} slots={sz / 8}"
  let prog : BpfBin := (b.extract off (off + sz)).toList.map (BitVec.ofNat 8 ·.toNat)
  -- Decode every instruction (lddw takes two slots).
  let mut pc := 0
  let mut insns := 0
  let mut slots := 0
  let mut bad : List (String × Nat) := []
  let mut forms : List (String × Nat) := []
  let mut rej1 : List (String × Nat) := []
  let mut rej2 : List (String × Nat) := []
  while pc < sz / 8 do
    match findInstr pc prog with
    | none =>
      bad := bump bad (hex (prog.getD (pc * 8) 0).toNat)
      pc := pc + 1
      slots := slots + 1
    | some ins =>
      insns := insns + 1
      forms := bump forms (form ins)
      if !verifyInstr ins .v1 then rej1 := bump rej1 (form ins)
      if !verifyInstr ins .v2 then rej2 := bump rej2 (form ins)
      let w := match ins with | .ldImm .. => 2 | _ => 1
      pc := pc + w
      slots := slots + w
  IO.println s!"slots walked={slots} decoded instructions={insns} undecodable slots={bad.foldl (· + ·.2) 0} [{showMap bad}]"
  IO.println s!"forms: {showMap forms}"
  IO.println s!"verifyInstr .v1 rejects {rej1.foldl (· + ·.2) 0}: [{showMap rej1}]"
  IO.println s!"verifyInstr .v2 rejects {rej2.foldl (· + ·.2) 0}: [{showMap rej2}]"
  -- Static: compare v3 relative-call targets with Solanalib's absolute reading.
  let mut same := 0
  let mut diff := 0
  let mut samples : List String := []
  let mut q := 0
  while q < sz / 8 do
    match findInstr q prog with
    | some (.callImm src imm) =>
      if src != .br0 then
        let v3 : Int := q + (imm.signExtend 64).toInt + 1
        let lean := imm.toNat
        if v3 == lean then same := same + 1 else
          diff := diff + 1
          if samples.length < 3 then
            samples := samples ++ [s!"pc={q} imm={(imm.signExtend 64).toInt} v3->{v3} solanalib->{lean}"]
      q := q + 1
    | some (.ldImm ..) => q := q + 2
    | _ => q := q + 1
  IO.println s!"relative calls: Solanalib target == v3 target: {same}; differ: {diff}; e.g. {samples}"
  let entryPc := (entry - vaddr) / 8
  for sv in [SBPFV.v1, .v2] do
    let st0 : BpfState := .ok (BitVec.ofNat 64 entryPc) initRegMap initMem initStackState sv
      initFuncMap 0 1000000
    let r := bpfInterp 1000 prog st0 true (BitVec.ofNat 64 vaddr)
    IO.println s!"bpfInterp {repr sv} from entry pc={entryPc}, oracle-style init (r1=0, empty mem): {stateName r}"
    IO.println s!"trace {repr sv}, oracle-style init:"
    trace prog st0 0 1000
    -- Artificial: r1 = input region start, every memory byte reads as 0.
    let rs : RegMap := fun r => if r = BpfIReg.br1 then mmInputStart else
      if r = .br10 then mmStackStart + stackFrameSize * maxCallDepth else 0
    let st1 : BpfState := .ok (BitVec.ofNat 64 entryPc) rs (fun _ => some 0) initStackState sv
      initFuncMap 0 1000000
    IO.println s!"trace {repr sv}, artificial init (r1={hex mmInputStart.toNat}, all memory reads 0):"
    trace prog st1 0 100000
  return 0
