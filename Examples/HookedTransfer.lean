/-
  Examples.HookedTransfer
  Moves a Token-2022 token whose mint has a transfer hook, from inside a Lean program.

  A hooked `TransferChecked` needs more than the 4 base accounts: Token-2022 must also see the
  hook program, its validation PDA, and every account that list resolves to. This program
  forwards all trailing accounts through `LeanSVM.TransferHook.tokenTransferCheckedWithExtras`.

  Instruction data: `[amount:u64, decimals:u8]` (9 bytes)
  Accounts (5 + N, N ≤ 8):
    [authority(S), source(W), mint, destination(W), tokenProgram, extras..]
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI
open LeanSVM.TransferHook

namespace Examples.HookedTransfer

/-- Store the `AccountView`s of `remaining` accounts from `cursor` into `accs[i..]`. -/
def collectAccounts (accs cursor i remaining : UInt64) : SolanaM Unit := do
  if h : remaining = 0 then return ()
  else
    storeU64 accs (i * 8) cursor
    let next ← AccountView.nextCursor cursor
    collectAccounts accs next (i + 1) (remaining - 1)
termination_by remaining.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < remaining.toNat := by
    have hne : remaining.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (remaining - 1).toNat < remaining.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let nExtras := n - 5
  SolanaM.require (nExtras <= MAX_EXTRA_ACCOUNTS) Err.notEnoughAccountKeys
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  let authority := a0
  let source  ← AccountView.nextCursor authority
  let mint    ← AccountView.nextCursor source
  let dest    ← AccountView.nextCursor mint
  let tokProg ← AccountView.nextCursor dest
  let first   ← AccountView.nextCursor tokProg
  AccountView.requireNonDup authority
  AccountView.requireNonDup source
  AccountView.requireNonDup mint
  AccountView.requireNonDup dest
  AccountView.requireNonDup tokProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← isToken2022 (AccountView.keyPtr tokProg)) Err.incorrectProgramId
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr source) (AccountView.keyPtr dest))) Err.invalidArgument
  let amount   ← loadU64 ix.ptr 0
  let decimals ← loadU8 ix.ptr 8
  -- [source, mint, dest, authority, extras..] (12 × 8 bytes)
  let accs ← stackAlloc 96
  storeU64 accs 0  source
  storeU64 accs 8  mint
  storeU64 accs 16 dest
  storeU64 accs 24 authority
  collectAccounts accs first 4 nExtras
  tokenTransferCheckedWithExtras tokProg accs nExtras amount decimals 0

end Examples.HookedTransfer
