/-
  Examples.ErrExit
  Error exits whose code is only known at run time, 0 included.

  `SolanaM.fail 0` must never exit 0 (Solana SUCCESS): the compiler maps a 0 code to
  `Err.customBase`. This program takes `[a:u64, b:u64]` and reaches three kinds of exit:

    * `a == 0`           : `fail a` right after a branch proved `a == 0`
    * `b == 5`           : `inner` fails with code `a - 1`; `outer` passes the error on
    * `b == 9`           : `fail (a - 4)`, a computed code no branch has tested
    * otherwise          : return data `(b + 1) * 2 + a`
-/
import LeanSVM

open LeanSVM

namespace Examples.ErrExit

@[noinline] def inner (code v : UInt64) : SolanaM UInt64 := fun s =>
  if v == 5 then .err code s else .ok (v + 1) s

/-- Passes a failed `inner` on unchanged. -/
@[noinline] def outer (code v : UInt64) : SolanaM UInt64 := do
  let x ← inner code v
  return x * 2

def process (a b : UInt64) : SolanaM UInt64 := do
  if a == 0 then SolanaM.fail a
  let x ← outer (a - 1) b
  if b == 9 then SolanaM.fail (a - 4)
  return x + a

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  let a ← loadU64 ix.ptr 0
  let b ← loadU64 ix.ptr 8
  let v ← process a b
  let buf ← stackAlloc 8
  storeU64 buf 0 v
  setReturnData buf 8

end Examples.ErrExit
