/-
  HookVerif.CpiSymBase
  The parts of `HookCore.CpiSymBase` stated over Solanalib.
-/
import HookCore.CpiSymBase
import HookVerif.Cpi
import HookCore.ReadBack
import HookVerif.Pda
import Solanalib.Specs.Core.Instruction
import HookVerif.Bridge

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes Pubkey CpiInstruction CpiMeta leBytes leNat)

/-- The 32-byte key at `p`, as a Solanalib `Pubkey`. -/
def keyOf (s : SvmState) (p : UInt64) : Pubkey := .ofBytes (s.readBytes p 32)

/-- `n` 16-byte `SolAccountMeta`s at `p`: key pointer, `is_writable` byte (offset 8),
`is_signer` byte (offset 9). -/
def metaList (s : SvmState) (p : UInt64) : Nat → List CpiMeta
  | 0 => []
  | k + 1 => ⟨keyOf s (s.readU64 p), (s.readU8 (p + 9)).toNat, (s.readU8 (p + 8)).toNat⟩ ::
      metaList s (p + 16) k

/-- The 40-byte `SolInstruction` at `ix` (program id pointer, metas pointer and count, data
pointer and length), as Solanalib's `CpiInstruction`. -/
def reqOf (s : SvmState) (ix : UInt64) : CpiInstruction :=
  { programId := keyOf s (s.readU64 ix)
    metas := metaList s (s.readU64 (ix + 8)) (s.readU64 (ix + 16)).toNat
    data := s.readBytes (s.readU64 (ix + 24)) (s.readU64 (ix + 32)).toNat }

theorem metaList_range (s : SvmState) : ∀ (p : UInt64) (n : Nat),
    (List.range n).map (fun i =>
      ({ key := Pubkey.ofBytes (s.readBytes (s.readU64 (p + UInt64.ofNat (16 * i))) 32),
         signerByte := (s.mem (p + UInt64.ofNat (16 * i) + 9)).toNat,
         writableByte := (s.mem (p + UInt64.ofNat (16 * i) + 8)).toNat } : CpiMeta))
      = metaList s p n
  | _, 0 => rfl
  | p, n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [metaList, Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
      keyOf, SvmState.readU8]
    congr 1
    rw [← metaList_range s (p + 16) n]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.mul_succ]
    have : p + UInt64.ofNat (16 * i + 16) = p + 16 + UInt64.ofNat (16 * i) := by
      rw [UInt64.add_assoc, UInt64.add_comm 16]
      congr 1
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
      omega
    rw [this]

theorem decodeReq_eq (s : SvmState) (ix infos n sp sl : UInt64) :
    decodeReq s.mem (decodeCpiInvocation s.mem ix infos n sp sl) = reqOf s ix := by
  simp only [decodeReq, decodeCpiInvocation, reqOf, keyOf, memBytes_eq, memReadU64_eq]
  rw [metaList_range]

theorem readBytes_writeU64_self (s : SvmState) (p v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readBytes p 8 = leBytes 8 v.toNat := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := mem_writeU64_self s p v hp
  rw [readBytes8, b0, b1, b2, b3, b4, b5, b6, b7]
  simp only [leBytes, Nat.div_div_eq_div_mul]

/-- A `u64` copied from `q` reads back as the 8 bytes at `q`. -/
theorem leBytes_readU64 (s : SvmState) (q : UInt64) :
    leBytes 8 (s.readU64 q).toNat = s.readBytes q 8 := by
  rw [readU64_leNat, readBytes8]
  generalize s.mem q = a0
  generalize s.mem (q + 1) = a1
  generalize s.mem (q + 2) = a2
  generalize s.mem (q + 2 + 1) = a3
  generalize s.mem (q + 4) = a4
  generalize s.mem (q + 4 + 1) = a5
  generalize s.mem (q + 4 + 2) = a6
  generalize s.mem (q + 4 + 3) = a7
  have h0 := a0.toNat_lt; have h1 := a1.toNat_lt; have h2 := a2.toNat_lt; have h3 := a3.toNat_lt
  have h4 := a4.toNat_lt; have h5 := a5.toNat_lt; have h6 := a6.toNat_lt; have h7 := a7.toNat_lt
  simp only [leNat, leBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt8.toNat_ofNat'] <;> omega

/-- System data `u32 tag ‖ u64 value` written as two words, read back as 12 bytes. -/
theorem readBytes_u32_u64 (s : SvmState) (p w : UInt64) (v : UInt32)
    (hp : p.toNat + 16 ≤ 2 ^ 64) :
    ((s.writeU32 p v).writeU64 (p + 4) w).readBytes p 12 =
      [v.toUInt16.toUInt8, (v.toUInt16 >>> 8).toUInt8, (v >>> 16).toUInt16.toUInt8,
        ((v >>> 16).toUInt16 >>> 8).toUInt8] ++ leBytes 8 w.toNat := by
  have h4 : (p + 4).toNat = p.toNat + 4 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  rw [show (12 : Nat) = 4 + 8 from rfl, readBytes_append,
    show p + UInt64.ofNat 4 = p + 4 from rfl,
    readBytes_writeU64_ne _ _ _ _ _ (by omega) (by omega) (by omega),
    readBytes_writeU32_self, readBytes_writeU64_self _ _ _ (by omega)]

/-- System `Assign` data `u32 tag ‖ 32-byte owner` written as a word and four `u64`s. -/
theorem readBytes_u32_4u64 (s : SvmState) (p w0 w1 w2 w3 : UInt64) (v : UInt32)
    (hp : p.toNat + 40 ≤ 2 ^ 64) :
    (((((s.writeU32 p v).writeU64 (p + 4) w0).writeU64 (p + 4 + 8) w1).writeU64 (p + 4 + 16)
      w2).writeU64 (p + 4 + 24) w3).readBytes p 36 =
      [v.toUInt16.toUInt8, (v.toUInt16 >>> 8).toUInt8, (v >>> 16).toUInt16.toUInt8,
        ((v >>> 16).toUInt16 >>> 8).toUInt8] ++
      (leBytes 8 w0.toNat ++ leBytes 8 w1.toNat ++ leBytes 8 w2.toNat ++ leBytes 8 w3.toNat) := by
  have e : ∀ k : Nat, k ≤ 32 → (p + UInt64.ofNat k).toNat = p.toNat + k := by
    intro k hk
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (a := k) (by omega)]; omega
  have e4 : (p + 4).toNat = p.toNat + 4 := e 4 (by omega)
  have a1 : p + 4 + 8 = p + UInt64.ofNat 12 := by rw [UInt64.add_assoc]; rfl
  have a2 : p + 4 + 16 = p + UInt64.ofNat 20 := by rw [UInt64.add_assoc]; rfl
  have a3 : p + 4 + 24 = p + UInt64.ofNat 28 := by rw [UInt64.add_assoc]; rfl
  have b0 : p + 4 = p + UInt64.ofNat 4 := rfl
  have h4 := e 4 (by omega); have h12 := e 12 (by omega); have h20 := e 20 (by omega); have h28 := e 28 (by omega)
  rw [a1, a2, a3, b0]
  rw [show (36 : Nat) = 4 + 8 + 8 + 8 + 8 from rfl, readBytes_append, readBytes_append,
    readBytes_append, readBytes_append]
  simp only [Nat.reduceAdd]
  simp (disch := omega) only [readBytes_writeU64_ne, readBytes_writeU64_self, readBytes_writeU32_self]
  simp only [List.append_assoc]

theorem ofBytes_bytes_of_len (bs : Bytes) (h : bs.length = 32) : (Pubkey.ofBytes bs).bytes = bs := by
  simp only [Pubkey.ofBytes]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- The 32 key bytes at `q` as four little-endian words. -/
theorem readBytes32_words (s : SvmState) (q : UInt64) :
    s.readBytes q 32 = leBytes 8 (s.readU64 q).toNat ++ leBytes 8 (s.readU64 (q + 8)).toNat ++
      leBytes 8 (s.readU64 (q + 16)).toNat ++ leBytes 8 (s.readU64 (q + 24)).toNat := by
  rw [leBytes_readU64, leBytes_readU64, leBytes_readU64, leBytes_readU64]
  rw [show (32 : Nat) = 8 + 8 + 8 + 8 from rfl, readBytes_append, readBytes_append,
    readBytes_append]
  simp only [List.append_assoc, UInt64.add_assoc]
  rfl

end HookVerif
