/-
  HookVerif.ChecksPda
  The parts of `HookCore.ChecksPda` stated over Solanalib.
-/
import HookCore.ChecksPda
import HookCore.PdaRead
import HookCore.Checks
import HookVerif.Pda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (findProgramAddressBytes)

/-- Two seeds `(lit, len)`, `(k, 32)` at `arr`: the bump search is Solanalib's
`findProgramAddressBytes` on those two byte strings. -/
theorem findBump_two {S : SvmState} {arr prog lit len k : UInt64} {hh : List UInt8} {bb : UInt8}
    (d0 : S.readU64 arr = lit) (d1 : S.readU64 (arr + 8) = len) (d2 : S.readU64 (arr + 16) = k)
    (d3 : S.readU64 (arr + 24) = 32) (hok : S.seedLensOk arr (UInt64.toNat 2) = true)
    (h : S.findBump arr 2 prog 255 = some (hh, bb)) :
    ∃ bn, findProgramAddressBytes (primsOf S) [S.readBytes lit len.toNat, S.readBytes k 32]
      (S.readBytes prog 32) = some (hh, bn) ∧ UInt8.ofNat bn = bb := by
  rw [tryFind_eq S arr 2 prog 0 0 (by decide) hok] at h
  simp only [UInt64.reduceToNat, seedList, UInt64.add_assoc, UInt64.reduceAdd, d0, d1, d2, d3] at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨x1, x2⟩, hx, rfl, rfl⟩ := h
  exact ⟨x2, hx, rfl⟩

/-- The address part of `InitializeExtraAccountMetaList`, for any state `S1` holding the two
seed arrays the handler builds (validation seeds at `0x200000ED8`, config seeds at
`0x200000F10`). -/
theorem init_core {s S1 S2 S3 : SvmState} {mk prog v c : UInt64} {hh1 hh2 : List UInt8}
    {b1 b2 : UInt8}
    (ag : Agree s S1) (curve : S1.isOnCurve = s.isOnCurve)
    (d0 : S1.readU64 0x200000ED8 = 0x200000EC0) (d1 : S1.readU64 0x200000EE0 = 19)
    (d2 : S1.readU64 0x200000EE8 = mk) (d3 : S1.readU64 0x200000EF0 = 32)
    (d4 : S1.readU64 0x200000F10 = 0x200000F08) (d5 : S1.readU64 0x200000F18 = 6)
    (d6 : S1.readU64 0x200000F20 = mk) (d7 : S1.readU64 0x200000F28 = 32)
    (lv : S1.readBytes 0x200000EC0 19 = ascii "extra-account-metas")
    (lc : S1.readBytes 0x200000F08 6 = ascii "config")
    (ok1 : S1.seedLensOk 0x200000ED8 (UInt64.toNat 2) = true)
    (f1 : S1.findBump 0x200000ED8 2 prog 255 = some (hh1, b1))
    (e2 : S2 = (S1.writeBytes 0x200000F40 hh1).writeU8 0x200000F60 b1)
    (ok2 : S2.seedLensOk 0x200000F10 (UInt64.toNat 2) = true)
    (f2 : S2.findBump 0x200000F10 2 prog 255 = some (hh2, b2))
    (e3 : S3 = (S2.writeBytes 0x200000F68 hh2).writeU8 0x200000F88 b2)
    (kv : keyEq S3 0x200000F40 v = true) (kc : keyEq S3 0x200000F68 c = true)
    (Rmk : OffStackRange mk 32) (Rprog : OffStackRange prog 32) (Rv : OffStackRange v 32)
    (Rc : OffStackRange c 32) :
    (∃ bv, findProgramAddressBytes (primsOf s) [ascii "extra-account-metas", s.readBytes mk 32]
        (s.readBytes prog 32) = some (s.readBytes v 32, bv)) ∧
    (∃ bc, findProgramAddressBytes (primsOf s) [ascii "config", s.readBytes mk 32]
        (s.readBytes prog 32) = some (s.readBytes c 32, bc)) := by
  have l1 := findBump_len 255 _ _ f1
  have l2 := findBump_len 255 _ _ f2
  have ag2 : Agree S1 S2 := by rw [e2]; exact agree_after_find _ _ _ _ l1 (by decide)
  have ag3 : Agree S2 S3 := by rw [e3]; exact agree_after_find _ _ _ _ l2 (by decide)
  have p1 : primsOf S1 = primsOf s := by unfold primsOf; rw [curve]
  have c2 : S2.isOnCurve = S1.isOnCurve := by
    exact SvmState.isOnCurve_indep _ _
  have p2 : primsOf S2 = primsOf s := by unfold primsOf; rw [c2, curve]
  -- the validation address
  obtain ⟨bv, hv, -⟩ := findBump_two d0 d1 d2 d3 ok1 f1
  rw [p1, show UInt64.toNat 19 = 19 from rfl, lv, readBytes_agree ag Rmk, readBytes_agree ag Rprog] at hv
  -- the config address: S2 still holds the config seeds
  have s2 : ∀ x : UInt64, (x.toNat < 0x200000F40 ∨ 0x200000F61 ≤ x.toNat) → S2.mem x = S1.mem x :=
    fun x hx => by rw [e2]; exact mem_after_find _ _ _ _ _ l1 (by decide) (by simpa using hx)
  have r64 : ∀ p : UInt64, p.toNat + 8 ≤ 0x200000F40 → S2.readU64 p = S1.readU64 p :=
    fun p hp => readU64_congr (by omega) (fun x _ h2 => s2 x (Or.inl (by omega)))
  obtain ⟨bc, hc, -⟩ := findBump_two (S := S2) (lit := 0x200000F08) (len := 6) (k := mk) (by rw [r64 _ (by decide)]; exact d4)
    (by rw [r64 _ (by decide)]; exact d5) (by rw [r64 _ (by decide)]; exact d6)
    (by rw [r64 _ (by decide)]; exact d7) ok2 f2
  rw [p2, show UInt64.toNat 6 = 6 from rfl, readBytes_congr (by decide) (fun x _ h2 => s2 x (Or.inl (by simp at h2; omega))), lc,
    readBytes_agree (ag.trans ag2) Rmk, readBytes_agree (ag.trans ag2) Rprog] at hc
  -- the two passed accounts hold those addresses
  have kv' := keyEq_bytes kv
  have kc' := keyEq_bytes kc
  rw [readBytes_agree ((ag.trans ag2).trans ag3) Rv] at kv'
  rw [readBytes_agree ((ag.trans ag2).trans ag3) Rc] at kc'
  have o1 : S3.readBytes 0x200000F40 32 = hh1 := by
    rw [readBytes_congr (s := S2) (by decide) (fun x h1 h2 => by
      rw [e3]; exact mem_after_find _ _ _ _ _ l2 (by decide)
        (Or.inl (by simp only [UInt64.reduceToNat] at h2 ⊢; omega)))]
    rw [e2]; exact readBytes_after_find _ _ _ _ l1 (by decide)
  have o2 : S3.readBytes 0x200000F68 32 = hh2 := by
    rw [e3]; exact readBytes_after_find _ _ _ _ l2 (by decide)
  rw [o1] at kv'
  rw [o2] at kc'
  exact ⟨⟨bv, by rw [hv, kv']⟩, ⟨bc, by rw [hc, kc']⟩⟩

/-- Three seeds `(lit, len)`, `(k1, 32)`, `(k2, 32)` at `arr`. -/
theorem findBump_three {S : SvmState} {arr prog lit len k1 k2 : UInt64} {hh : List UInt8}
    {bb : UInt8} (d0 : S.readU64 arr = lit) (d1 : S.readU64 (arr + 8) = len)
    (d2 : S.readU64 (arr + 16) = k1) (d3 : S.readU64 (arr + 24) = 32)
    (d4 : S.readU64 (arr + 32) = k2) (d5 : S.readU64 (arr + 40) = 32)
    (hok : S.seedLensOk arr (UInt64.toNat 3) = true)
    (h : S.findBump arr 3 prog 255 = some (hh, bb)) :
    ∃ bn, findProgramAddressBytes (primsOf S)
      [S.readBytes lit len.toNat, S.readBytes k1 32, S.readBytes k2 32]
      (S.readBytes prog 32) = some (hh, bn) := by
  rw [tryFind_eq S arr 3 prog 0 0 (by decide) hok] at h
  simp only [UInt64.reduceToNat, seedList, UInt64.add_assoc, UInt64.reduceAdd, d0, d1, d2, d3, d4,
    d5] at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨x1, x2⟩, hx, rfl, -⟩ := h
  exact ⟨x2, hx⟩

/-- The address part of `SetWallet`'s creation branch, for the seed buffer `walletBuf`. -/
theorem wallet_core {s S0 S2 : SvmState} {mk wk prog e : UInt64} {hh : List UInt8} {bb : UInt8}
    (ag : Agree s S0) (curve : S0.isOnCurve = s.isOnCurve)
    (f : (walletBuf S0 mk wk).findBump 0x200000F80 3 prog 255 = some (hh, bb))
    (hok : (walletBuf S0 mk wk).seedLensOk 0x200000F80 (UInt64.toNat 3) = true)
    (e2 : S2 = ((walletBuf S0 mk wk).writeBytes 0x200000FC8 hh).writeU8 0x200000FE8 bb)
    (ke : keyEq S2 0x200000FC8 e = true)
    (Rmk : OffStackRange mk 32) (Rwk : OffStackRange wk 32) (Rprog : OffStackRange prog 32)
    (Re : OffStackRange e 32) :
    ∃ bn, findProgramAddressBytes (primsOf s)
      [ascii "wallet", s.readBytes mk 32, s.readBytes wk 32] (s.readBytes prog 32) =
        some (s.readBytes e 32, bn) := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := walletBuf_words S0 mk wk
  obtain ⟨bn, hb⟩ := findBump_three w0 w1 w2 w3 w4 w5 hok f
  have ag1 := ag.trans (walletBuf_agree S0 mk wk)
  have p1 : primsOf (walletBuf S0 mk wk) = primsOf s := by
    unfold primsOf; rw [SvmState.isOnCurve_indep (walletBuf S0 mk wk) S0, curve]
  rw [p1, show UInt64.toNat 6 = 6 from rfl, walletBuf_lit, readBytes_agree ag1 Rmk,
    readBytes_agree ag1 Rwk, readBytes_agree ag1 Rprog] at hb
  have l := findBump_len 255 _ _ f
  have ag2 : Agree (walletBuf S0 mk wk) S2 := by
    rw [e2]; exact agree_after_find _ _ _ _ l (by decide)
  have ke' := keyEq_bytes ke
  rw [readBytes_agree (ag1.trans ag2) Re] at ke'
  have o : S2.readBytes 0x200000FC8 32 = hh := by
    rw [e2]; exact readBytes_after_find _ _ _ _ l (by decide)
  rw [o] at ke'
  exact ⟨bn, by rw [hb, ke']⟩

end HookVerif
