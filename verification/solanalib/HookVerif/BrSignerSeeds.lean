/-
  HookVerif.BrSignerSeeds
  Signer seeds: the seeds + bump the hook derives each account with give back that account's
  key under Solanalib's `createProgramAddressBytes`, and the seed array the hook builds on the
  stack for `Initialize` holds exactly those seeds + bump.
-/
import HookVerif.ChecksPdaInit
import HookVerif.ChecksPdaWallet

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes CryptoPrimitives findProgramAddressBytes createProgramAddressBytes)

/-- The bump search's result is a `createProgramAddressBytes` of the seeds + its bump. -/
theorem br_find_go_create (P : CryptoPrimitives) (seeds : List Bytes) (prog : Bytes) :
    ∀ (n : Nat) (k : Bytes) (bn : Nat),
      findProgramAddressBytes.go P seeds prog n = some (k, bn) →
      createProgramAddressBytes P (seeds ++ [[UInt8.ofNat bn]]) prog = .ok k
  | 0, _, _, h => by simp [findProgramAddressBytes.go] at h
  | n + 1, k, bn, h => by
    simp only [findProgramAddressBytes.go] at h
    split at h
    · next k' e =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact e
    · exact br_find_go_create P seeds prog n k bn h

theorem br_find_create (P : CryptoPrimitives) (seeds : List Bytes) (prog k : Bytes) (bn : Nat)
    (h : findProgramAddressBytes P seeds prog = some (k, bn)) :
    createProgramAddressBytes P (seeds ++ [[UInt8.ofNat bn]]) prog = .ok k :=
  br_find_go_create P seeds prog 255 k bn h

/-- **Initialize: seeds + bump give the account keys.** On success, the validation account's
key and the config account's key are `createProgramAddressBytes` of their seeds and a bump. -/
theorem br_initialize_create (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleInitialize a0 n progId ixPtr ixLen s = .ok () s')
    (hsp : s.stackSp = 0x200001000)
    (Rv : OffStackRange (a0 + 8) 32) (Rmk : OffStackRange (nxt s a0 + 8) 32)
    (Rc : OffStackRange (nxt s (nxt s (nxt s (nxt s a0))) + 8) 32)
    (Rprog : OffStackRange progId 32) :
    (∃ bv : UInt8, createProgramAddressBytes (primsOf s)
        [ascii "extra-account-metas", s.readBytes (nxt s a0 + 8) 32, [bv]] (s.readBytes progId 32) =
      .ok (s.readBytes (a0 + 8) 32)) ∧
    (∃ bc : UInt8, createProgramAddressBytes (primsOf s)
        [ascii "config", s.readBytes (nxt s a0 + 8) 32, [bc]] (s.readBytes progId 32) =
      .ok (s.readBytes (nxt s (nxt s (nxt s (nxt s a0))) + 8) 32)) := by
  obtain ⟨⟨bv, hv⟩, ⟨bc, hc⟩⟩ := initialize_ok_pda a0 n progId ixPtr ixLen s s' h hsp Rv Rmk Rc Rprog
  exact ⟨⟨_, br_find_create _ _ _ _ _ hv⟩, ⟨_, br_find_create _ _ _ _ _ hc⟩⟩

/-- **SetWallet (new entry): seeds + bump give the entry key.** -/
theorem br_setWallet_create (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : handleSetWallet a0 n progId ixPtr ixLen s = .ok () s')
    (hsp : s.stackSp = 0x200001000) (hown : keyEq s (nxt s a0 + 40) progId = false)
    (Rmk : OffStackRange (a0 + 88 + 16) 32) (Rwk : OffStackRange (ixPtr + 8) 32)
    (Rprog : OffStackRange progId 32) (Re : OffStackRange (nxt s a0 + 8) 32) :
    ∃ be : UInt8, createProgramAddressBytes (primsOf s)
      [ascii "wallet", s.readBytes (a0 + 88 + 16) 32, s.readBytes (ixPtr + 8) 32, [be]]
      (s.readBytes progId 32) = .ok (s.readBytes (nxt s a0 + 8) 32) := by
  obtain ⟨bn, hb⟩ := setWallet_ok_pda a0 n progId ixPtr ixLen s s' h hsp hown Rmk Rwk Rprog Re
  exact ⟨_, br_find_create _ _ _ _ _ hb⟩

end HookVerif
