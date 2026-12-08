import HookSbpf.V3
import HookVerif.WitnessChecks
import HookVerif.WitnessSol
import HookVerif.WitnessInit

/-!
`hook-sbpf-diff <path.so>`: run the compiled hook (`build/transfer_hook.so`) in Solanalib's sBPF
model, extended with the SBPF v3 call / exit / syscall layer of `HookSbpf.V3`, on concrete
inputs, and compare with the Lean source (`Examples.TransferHook.entrypoint`) run by lean-svm's
semantics on the same bytes. Runtime output is evidence, not proof.

Compared for each input: the exit code (`r0`; Lean: `0` on ok, the error code otherwise) and
every byte of the input region after the run.

Syscalls modelled (same meaning as lean-svm's intrinsics): `sol_sha256`, `sol_memset_`,
`sol_get_rent_sysvar` (6960 lamports per byte, threshold 1.0, burn 50: lean-svm's defaults),
`sol_try_find_program_address` (lean-svm's `tryFindPda`: bumps 255 down to 1, real Ed25519
off-curve test). `sol_invoke_signed_c`: lean-svm's privilege check (`cpiPrivilegesValid`, PDA
signers checked against the program id, the last 32 input bytes), then a callee that accepts
every call and changes nothing, on both sides (Lean: `cpiHandler := HookVerif.okCpi`). So CPI
effects are not compared, only the hook's own code and the privileges it asks for.
-/

open Solanalib.SBPF HookSbpf

def u16At (b : ByteArray) (i : Nat) : Nat := b[i]!.toNat ||| (b[i+1]!.toNat <<< 8)
def u32At (b : ByteArray) (i : Nat) : Nat := u16At b i ||| (u16At b (i+2) <<< 16)
def u64At (b : ByteArray) (i : Nat) : Nat := u32At b i ||| (u32At b (i+4) <<< 32)
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-! ### Memory helpers on Solanalib's `Mem` -/

def rdByte (m : Mem) (a : Nat) : Except String UInt8 :=
  match m (BitVec.ofNat 64 a) with
  | some b => .ok (UInt8.ofNat b.toNat)
  | none => .error s!"unmapped read {hex a}"

def rdBytes (m : Mem) (a n : Nat) : Except String (List UInt8) :=
  (List.range n).mapM fun i => rdByte m (a + i)

def rdU64 (m : Mem) (a : Nat) : Except String Nat := do
  let bs ← rdBytes m a 8
  return (List.range 8).foldl (fun acc i => acc + (bs.getD i 0).toNat * 256 ^ i) 0

/-- Write bytes; every written byte must already be mapped (as in the VM). -/
def wrBytes (m : Mem) (a : Nat) (bs : List UInt8) : Except String Mem := do
  for i in List.range bs.length do
    if (m (BitVec.ofNat 64 (a + i))).isNone then throw s!"unmapped write {hex (a + i)}"
  let lo := a
  let hi := a + bs.length
  return fun x => if lo ≤ x.toNat ∧ x.toNat < hi then
      some (BitVec.ofNat 8 (bs.getD (x.toNat - lo) 0).toNat) else m x

def regN (rs : RegMap) (r : BpfIReg) : Nat := (rs r).toNat

/-- `(ptr, len)` slice descriptors, concatenated. -/
def slices (m : Mem) (p n : Nat) : Except String (List UInt8) := do
  let mut out : List UInt8 := []
  for i in List.range n do
    let ptr ← rdU64 m (p + 16 * i)
    let len ← rdU64 m (p + 16 * i + 8)
    out := out ++ (← rdBytes m ptr len)
  return out

def pdaMarkerBytes : List UInt8 := LeanSVM.pdaMarkerBytes

/-- Solanalib's memory as lean-svm's byte map (unmapped bytes read as 0). -/
def memFn (m : Mem) (a : UInt64) : UInt8 :=
  match m (BitVec.ofNat 64 a.toNat) with
  | some b => UInt8.ofNat b.toNat
  | none => 0

/-- The program id: the last 32 bytes of the serialized input. -/
def progIdOf (inp : List UInt8) : List UInt8 := inp.drop (inp.length - 32)

def sysImpl (callerProg : List UInt8) : Syscalls := fun h =>
  if h = 0x11f49d86 then -- sol_sha256(vals, len, out)
    some fun rs m => do
      let msg ← slices m (regN rs .br1) (regN rs .br2)
      let m' ← wrBytes m (regN rs .br3) (LeanSVM.Sha256.hash msg)
      return (0, m')
  else if h = 0x3770fb22 then -- sol_memset_(dst, c, n)
    some fun rs m => do
      let m' ← wrBytes m (regN rs .br1) (List.replicate (regN rs .br3) (UInt8.ofNat (regN rs .br2)))
      return (0, m')
  else if h = 0xbf7188f6 then -- sol_get_rent_sysvar(out)
    some fun rs m => do
      let le (v n : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)
      let m' ← wrBytes m (regN rs .br1) (le 6960 8 ++ le 0x3FF0000000000000 8 ++ [50])
      return (0, m')
  else if h = 0x48504a38 then -- sol_try_find_program_address(seeds, n, prog, out, bump)
    some fun rs m => do
      let sp := regN rs .br1; let n := regN rs .br2; let pp := regN rs .br3
      let out := regN rs .br4; let bp := regN rs .br5
      if out == 0 || bp == 0 || pp == 0 || n ≥ 16 || (n != 0 && sp == 0) ||
          (out ≤ bp && bp < out + 32) then return (1, m)
      match LeanSVM.decodeSignerSeedGroup (memFn m) (UInt64.ofNat sp) n with
      | none => return (1, m)
      | some seeds =>
        let prog ← rdBytes m pp 32
        match LeanSVM.tryFindPda seeds prog with
        | none => return (1, m)
        | some (hsh, bump) =>
          let m1 ← wrBytes m bp [bump]
          let m2 ← wrBytes m1 out hsh
          return (0, m2)
  else if h = 0xa22b9c85 then -- sol_invoke_signed_c(ix, infos, n, seeds, seedsLen)
    some fun rs m => do
      let ix := regN rs .br1; let ip := regN rs .br2; let il := regN rs .br3
      if ix == 0 || (il != 0 && ip == 0) || il > 255 then return (1, m)
      let inv := LeanSVM.decodeCpiInvocation (memFn m) (UInt64.ofNat ix) (UInt64.ofNat ip)
        (UInt64.ofNat il) (UInt64.ofNat (regN rs .br4)) (UInt64.ofNat (regN rs .br5)) callerProg
      -- privilege check, then a callee that accepts and changes nothing
      return (if LeanSVM.cpiPrivilegesValid (memFn m) inv then 0 else 1, m)
  else none

/-! ### Inputs and the Lean side -/

/-- Input region: the segments, zero in the gaps, up to the end of the last segment. -/
def inputBytes (segs : List (Nat × List UInt8)) : List UInt8 :=
  let hi := segs.foldl (fun a (b, bs) => max a (b + bs.length)) 0x400000000
  (List.range (hi - 0x400000000)).map fun i =>
    HookVerif.segMem segs (UInt64.ofNat (0x400000000 + i))

def memOfInput (inp : List UInt8) : Mem := fun x =>
  let a := x.toNat
  if 0x400000000 ≤ a ∧ a < 0x400000000 + inp.length then
    some (BitVec.ofNat 8 (inp.getD (a - 0x400000000) 0).toNat)
  else if 0x200000000 ≤ a ∧ a < 0x200040000 then some 0
  else none

structure Case where
  name : String
  input : List UInt8
  okCpi : Bool
  deriving Inhabited

def cases : List Case :=
  [⟨"Execute shape 0, allowed (Witness.wState 0)", inputBytes (HookVerif.wSegs 0), false⟩,
   ⟨"Execute shape 0, paused (Witness.wState 1)", inputBytes (HookVerif.wSegs 1), false⟩,
   ⟨"Execute shape 1, allowed, limit on (Witness.wState1 500)", inputBytes (HookVerif.wSegs1 500), false⟩,
   ⟨"Execute shape 1, over cap (Witness.wState1 99)", inputBytes (HookVerif.wSegs1 99), false⟩,
   ⟨"SetConfig, signed (WitnessChecks.cState true)", inputBytes (HookVerif.cSegs true), false⟩,
   ⟨"SetConfig, not signed (WitnessChecks.cState false)", inputBytes (HookVerif.cSegs false), false⟩,
   ⟨"Execute, Solanalib serialize (WitnessSol.sBytes)", HookVerif.sBytes, false⟩,
   ⟨"Initialize, shape 0 (WitnessInit.iState)", inputBytes HookVerif.iSegs, true⟩,
   ⟨"SetWallet, creates the entry (WitnessInit.swState)", inputBytes HookVerif.swSegs, true⟩,
   ⟨"UpdateExtraAccountMetaList, shape 0 (WitnessInit.ulState)", inputBytes HookVerif.ulSegs, true⟩]

def inputMem (inp : Array UInt8) (a : UInt64) : UInt8 :=
  if 0x400000000 ≤ a.toNat ∧ a.toNat < 0x400000000 + inp.size then
    inp.getD (a.toNat - 0x400000000) 0
  else 0

def leanRun (inp : List UInt8) (cpi : Bool) : Nat × (Nat → UInt8) :=
  let s : LeanSVM.SvmState := if cpi then
      { mem := inputMem inp.toArray, cpiHandler := HookVerif.okCpi, callerProgramId := progIdOf inp }
    else { mem := inputMem inp.toArray, callerProgramId := progIdOf inp }
  match Examples.TransferHook.entrypoint 0x400000000 s with
  | .ok _ t => (0, fun i => t.mem (UInt64.ofNat (0x400000000 + i)))
  | .err c t => (c.toNat, fun i => t.mem (UInt64.ofNat (0x400000000 + i)))

/-- xorshift64 -/
def xs (x : Nat) : Nat :=
  let x := (x ^^^ (x <<< 13)) % 2 ^ 64
  let x := x ^^^ (x >>> 7)
  (x ^^^ (x <<< 17)) % 2 ^ 64

/-- Mutate `k` bytes of an input (positions and values from the seed). Byte 0..8 (account
count) is kept. -/
def mutate (inp : Array UInt8) (seed k : Nat) : Array UInt8 := Id.run do
  let mut a := inp
  let mut r := seed
  for _ in List.range k do
    r := xs r
    let pos := 8 + r % (a.size - 8)
    r := xs r
    a := a.set! pos (UInt8.ofNat (if r % 3 == 0 then 0 else if r % 3 == 1 then 1 else r / 3))
  return a

/-- `hook-sbpf-diff corpus <dir> <count> <seed>`: write mutated inputs with the Lean result. -/
def corpus (dir : String) (count seed : Nat) : IO Unit := do
  let mut r := seed
  let mut okN := 0
  for i in List.range count do
    r := xs r
    let c := cases.toArray[r % cases.length]!
    r := xs r
    let inp := (mutate c.input.toArray r (1 + r % 4)).toList
    let (lc, lmem) := leanRun inp c.okCpi
    if lc == 0 then okN := okN + 1
    IO.FS.writeBinFile s!"{dir}/g{i}.bin" (ByteArray.mk inp.toArray)
    IO.FS.writeBinFile s!"{dir}/g{i}.out" (ByteArray.mk ((List.range inp.length).map lmem).toArray)
    IO.FS.writeFile s!"{dir}/g{i}.r0" s!"{lc}"
  IO.println s!"corpus: {count} inputs, {okN} succeed in Lean, {count - okN} fail"

/-- `hook-sbpf-diff model <so> <dir> <n>`: run g0..g(n-1) in Solanalib's model + v3 layer and
compare with the stored Lean results. -/
def modelCheck (so dir : String) (n : Nat) : IO UInt32 := do
  let b ← IO.FS.readBinFile so
  let phoff := u64At b 32
  let off := u64At b (phoff + 8)
  let sz := u64At b (phoff + 32)
  let prog : BpfBin := (b.extract off (off + sz)).toList.map (BitVec.ofNat 8 ·.toNat)
  let mut bad := 0
  for i in List.range n do
    let inp := (← IO.FS.readBinFile s!"{dir}/g{i}.bin").toList
    let want := (← IO.FS.readBinFile s!"{dir}/g{i}.out").toList
    let lc := (← IO.FS.readFile s!"{dir}/g{i}.r0").toNat!
    match start3 (sysImpl (progIdOf inp)) prog 200000 (memOfInput inp) with
    | .fault msg pc _ => IO.println s!"g{i}: model fault {msg} at pc={pc}"; bad := bad + 1
    | .done r0 m _ =>
      let same := r0.toNat == lc && (List.range inp.length).all fun j =>
        (m (BitVec.ofNat 64 (0x400000000 + j))).map (·.toNat) == some (want.getD j 0).toNat
      if !same then IO.println s!"g{i}: DIFF r0={hex r0.toNat} lean={hex lc}"; bad := bad + 1
  IO.println s!"model: {n} inputs, differing={bad}"
  return (if bad == 0 then 0 else 1)

def main (args : List String) : IO UInt32 := do
  if args.head? == some "model" then
    return ← modelCheck args[1]! args[2]! args[3]!.toNat!
  if args.head? == some "corpus" then
    corpus args[1]! args[2]!.toNat! args[3]!.toNat!
    return 0
  let some path := args.head? | IO.eprintln "usage: hook-sbpf-diff <file.so>"; return 2
  let b ← IO.FS.readBinFile path
  let phoff := u64At b 32
  let off := u64At b (phoff + 8)
  let sz := u64At b (phoff + 32)
  let prog : BpfBin := (b.extract off (off + sz)).toList.map (BitVec.ofNat 8 ·.toNat)
  IO.println s!"file={path} size={b.size} text={sz} bytes"
  let dump := args.drop 1 |>.head?
  let mut bad := 0
  let mut idx := 0
  for c in cases do
    let (lc, lmem) := leanRun c.input c.okCpi
    if let some dir := dump then
      IO.FS.writeBinFile s!"{dir}/case{idx}.bin" (ByteArray.mk c.input.toArray)
      IO.FS.writeBinFile s!"{dir}/case{idx}.out"
        (ByteArray.mk ((List.range c.input.length).map lmem).toArray)
      IO.FS.writeFile s!"{dir}/case{idx}.r0" s!"{lc}"
      IO.FS.writeFile s!"{dir}/case{idx}.cpi" s!"{c.okCpi}"
    idx := idx + 1
    match start3 (sysImpl (progIdOf c.input)) prog 200000 (memOfInput c.input) with
    | .fault msg pc n =>
      IO.println s!"[model fault] {c.name}: {msg} at pc={pc} after {n} steps; Lean exit {hex lc}"
      bad := bad + 1
    | .done r0 m n =>
      let mut diff := 0
      let mut first : Option Nat := none
      for i in List.range c.input.length do
        let mb := (m (BitVec.ofNat 64 (0x400000000 + i))).map (·.toNat)
        if mb != some (lmem i).toNat then
          diff := diff + 1
          if first.isNone then first := some i
      let same := r0.toNat == lc && diff == 0
      if !same then bad := bad + 1
      IO.println s!"[{if same then "same" else "DIFF"}] case{idx - 1} {c.name}: sBPF r0={hex r0.toNat} ({n} insns), Lean exit={hex lc}, input bytes={c.input.length}, differing bytes={diff}{match first with | some i => s!" (first at +{i})" | none => ""}"
  IO.println s!"cases={cases.length} differing={bad}"
  return (if bad == 0 then 0 else 1)
