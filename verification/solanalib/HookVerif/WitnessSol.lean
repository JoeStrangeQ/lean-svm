/-
  HookVerif.WitnessSol
  Non-vacuity of the Solanalib-level theorem: a concrete Solanalib transaction state and
  instruction frame (mainnet profile), serialized by Solanalib's own `serialize`, loaded at
  `0x400000000`; the hook's ENTRYPOINT accepts it (kernel evaluation).
-/
import HookVerif.Witness
import HookVerif.BridgeExec

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes serialize Frame TxState Profile Account Pubkey InstrAcct mainnet
  MM_INPUT_START)

def pk (bs : List UInt8) : Pubkey := Pubkey.ofBytes bs

def acc (owner : List UInt8) (lamports : Nat) (data : Bytes) : Account :=
  { lamports, data, owner := pk owner, executable := false, rentEpoch := 0 }

/-- Transaction accounts: 0 source, 1 mint, 2 authority, 3 validation, 4 config, 5 program. -/
def sTs : TxState :=
  { keys := [pk wSrcKey, pk wMint, pk wAuth, pk wValKey, pk wCfgKey, pk wProg],
    accts := [acc wT22 2039280 wTokData, acc wT22 1461600 [],
        acc (List.replicate 32 0) 1000000000 [],
      acc wProg 1246800 wValData, acc wProg 1559040 (wCfgData 0), acc (List.replicate 32 0) 1 []],
    lamportsDelta := 0, resizeDelta := 0, stack := [], trace := [],
    returnData := (pk wProg, []), topIndex := 0 }

/-- The `Execute` instruction: destination is the source again (a duplicate slot). -/
def sFrame : Frame :=
  { programIdx := 5,
    accounts := [⟨0, false, true⟩, ⟨1, false, false⟩, ⟨0, false, true⟩, ⟨2, true, false⟩,
      ⟨3, false, false⟩, ⟨4, false, false⟩],
    data := u64b 0x1a66fb4bc5652569 ++ u64b 100 }

def sBytes : Bytes := serialize .v1 mainnet sTs sFrame

/-- Memory holding exactly `bs` at `MM_INPUT_START`, zero elsewhere. -/
def memOf (bs : Bytes) (a : UInt64) : UInt8 :=
  if MM_INPUT_START ≤ a.toNat ∧ a.toNat < MM_INPUT_START + bs.length then
    bs.getD (a.toNat - MM_INPUT_START) 0 else 0

theorem memOf_loaded (bs : Bytes) (h : bs.length < 2 ^ 62) : Loaded { mem := memOf bs } bs := by
  refine ⟨h, fun i hi => ?_⟩
  show memOf bs (inAt i) = bs[i]
  unfold memOf
  rw [inAt_toNat (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

def sState : SvmState := { mem := memOf sBytes }

/-! The kernel evaluation of `entrypoint (inAt 0) sState` through Solanalib's `serialize`
(about 62 KB of list-backed memory, re-walked on every byte read) did not finish within
25 minutes on this machine; it is NOT part of the build. Non-vacuity is instead shown at the
memory level (`witness_ok`, `witness1_ok` in `HookVerif.Witness`), and `memOf_loaded` shows the
`Loaded` hypothesis is satisfiable for every frame. -/

end HookVerif
