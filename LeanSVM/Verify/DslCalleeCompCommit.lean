import LeanSVM.Verify.DslCalleeCompStrictTest
import LeanSVM.Verify.InputCpiSpecs

/-!
# LeanSVM.Verify.DslCalleeCompCommit

Byte/word bridging lemmas and the `.committed` writeback frame of a single linked matcher
account, used by `DslCalleeCompRouterElim`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompRejectTest
open LeanSVM.Verify.DslCalleeCompInvTest LeanSVM.Verify.DslCalleeCompSpecTest
open LeanSVM.Verify.DslCalleeCompJointTest

/-! ### 1. Byte equality from word equality -/

theorem mem_eq_of_readU64 {s1 s2 : SvmState} {p q : Ptr} (h : s1.readU64 p = s2.readU64 q)
    {k : Nat} (hk : k < 8) : s1.mem (p + UInt64.ofNat k) = s2.mem (q + UInt64.ofNat k) := by
  rw [← MemBytes.readU64_mem_byte s1 p hk, ← MemBytes.readU64_mem_byte s2 q hk, h]

theorem mem_eq_of_words {s1 s2 : SvmState} {p q : Ptr} {n : Nat}
    (hp : p.toNat + 8 * n ≤ 2 ^ 64) (hq : q.toNat + 8 * n ≤ 2 ^ 64)
    (h : ∀ w < n, s1.readU64 (p + UInt64.ofNat (8 * w)) = s2.readU64 (q + UInt64.ofNat (8 * w)))
    {i : Nat} (hi : i < 8 * n) :
    s1.mem (p + UInt64.ofNat i) = s2.mem (q + UInt64.ofNat i) := by
  have hAdd : ∀ r : Ptr, r.toNat + 8 * n ≤ 2 ^ 64 →
      r + UInt64.ofNat (8 * (i / 8)) + UInt64.ofNat (i % 8) = r + UInt64.ofNat i := by
    intro r hr
    have h1 : (r + UInt64.ofNat (8 * (i / 8))).toNat = r.toNat + 8 * (i / 8) :=
      u64_add_ofNat_toNat_noWrap (by omega)
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by
        rw [h1]
        omega), h1,
      u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rw [← hAdd p hp, ← hAdd q hq]
  exact mem_eq_of_readU64 (h (i / 8) (by omega)) (Nat.mod_lt _ (by decide))

theorem mem_eq_of_readPubkey {s1 s2 : SvmState} {p q : Ptr}
    (hp : p.toNat + 32 ≤ 2 ^ 64) (hq : q.toNat + 32 ≤ 2 ^ 64)
    (h : readPubkey s1 p = readPubkey s2 q) {i : Nat} (hi : i < 32) :
    s1.mem (p + UInt64.ofNat i) = s2.mem (q + UInt64.ofNat i) := by
  unfold readPubkey at h
  simp only [Pubkey.mk.injEq] at h
  refine mem_eq_of_words (n := 4) hp hq (fun w hw => ?_) hi
  have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases hw4 with rfl | rfl | rfl | rfl
  · rw [show (UInt64.ofNat (8 * 0) : UInt64) = 0 from rfl, u64_add_0, u64_add_0]
    exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem readU64_of_bytes {s1 s2 : SvmState} {p q : Ptr}
    (h : ∀ k < 8, s1.mem (p + UInt64.ofNat k) = s2.mem (q + UInt64.ofNat k)) :
    s1.readU64 p = s2.readU64 q := by
  have h0 : s1.mem p = s2.mem q := by simpa [u64_add_0] using h 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (q + 1) := h 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (q + 2) := h 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (q + 3) := h 3 (by decide)
  have h4 : s1.mem (p + 4) = s2.mem (q + 4) := h 4 (by decide)
  have h5 : s1.mem (p + 4 + 1) = s2.mem (q + 4 + 1) := by
    simpa [UInt64.add_assoc] using h 5 (by decide)
  have h6 : s1.mem (p + 4 + 2) = s2.mem (q + 4 + 2) := by
    simpa [UInt64.add_assoc] using h 6 (by decide)
  have h7 : s1.mem (p + 4 + 3) = s2.mem (q + 4 + 3) := by
    simpa [UInt64.add_assoc] using h 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem lt_add_one_toNat {a : UInt64} (h : a < a + 1) : a.toNat + 1 < 2 ^ 64 := by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := a.toNat_lt
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl] at h1
  refine Classical.byContradiction fun hge => ?_
  have h3 : a.toNat + 1 = 2 ^ 64 := by omega
  rw [h3, Nat.mod_self] at h1
  omega

theorem le_add_toNat {a b : UInt64} (h : a ≤ a + b) : a.toNat + b.toNat < 2 ^ 64 := by
  have h1 := UInt64.le_iff_toNat_le.mp h
  have h2 := a.toNat_lt
  have h3 := b.toNat_lt
  rw [UInt64.toNat_add] at h1
  refine Classical.byContradiction fun hge => ?_
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-! ### 2. Single-account writeback frame -/

theorem matcherEntry_cpi_writable {cs cs' : SvmState} {spec : SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO [spec] ixLen)
    (hRun : matcherEntry ACC_MEM_LO cs = .ok () cs') :
    cs.readU8 (accPtr ACC_MEM_LO [spec] 0 + ABI.accIsWritableOffset) ≠ 0 := by
  unfold matcherEntry at hRun
  obtain ⟨parsed, hParse, h1⟩ := SvmPeel.bind_pureM_ok hRun
  rcases parsed with ⟨acc, ixS, pid⟩
  obtain ⟨_, _, rfl, rfl, rfl⟩ := hv.parse1_ok hParse
  obtain ⟨_, hWrt, _⟩ := SvmPeel.bind_pureM_ok h1
  exact (DoStep.do_requireWritable_ok hWrt).1

/-- `.committed` writeback of a single matcher account whose callee run only rewrote its first
    16 data bytes leaves every other byte above `ACC_MEM_LO` as the caller had it. -/
theorem commit_one_frame {orig : UInt64 → UInt8} {inv : CpiInvocation} {cs cs' : SvmState}
    {info : CpiAccountInfo} {q qc : Ptr}
    (hRes : resolveCpiInfos orig inv = some [info])
    (hSpecs : cpiCalleeAccSpecsOf orig inv [info] = [cpiCalleeAccSpec orig inv info])
    (hqc : qc = accPtr ACC_MEM_LO [cpiCalleeAccSpec orig inv info] 0)
    (hWrt : cpiMetaAllowsWrite orig inv info = true)
    (hqNW : q.toNat + 88 + info.dataLen.toNat + 10240 < 2 ^ 64)
    (hqcNW : qc.toNat + 88 + info.dataLen.toNat + 10240 < 2 ^ 64)
    (h16 : 16 ≤ info.dataLen.toNat)
    (hOwnP : info.ownerPtr = q + 40) (hLamP : info.lamportsPtr = q + 72)
    (hDataP : info.dataPtr = q + 88) (hInfoP : info.infoPtr.toNat + 56 ≤ ACC_MEM_LO.toNat)
    (hOwner : readPubkey cs (qc + 40) = memReadPubkey orig (q + 40))
    (hLam : cs.readU64 (qc + 72) = memReadU64 orig (q + 72))
    (hLen : cs.readU64 (qc + 80) = info.dataLen)
    (hLenO : memReadU64 orig (q + 80) = info.dataLen)
    (hData : ∀ i : Nat, i < info.dataLen.toNat →
      cs.mem (qc + 88 + UInt64.ofNat i) = orig (q + 88 + UInt64.ofNat i))
    (hFrame : ∀ y : Ptr, ¬ inSpanNat (qc + 88) 16 y → cs'.mem y = cs.mem y)
    (y : Ptr) (hy : ACC_MEM_LO.toNat ≤ y.toNat) :
    commitCpiCalleeWritable orig inv cs' y =
      if (q + 88).toNat ≤ y.toNat ∧ y.toNat < (q + 88).toNat + 16 then
        cs'.mem (qc + 88 + UInt64.ofNat (y.toNat - (q.toNat + 88)))
      else orig y := by
  have hAdd : ∀ (r : Ptr) (k : Nat), r.toNat + k < 2 ^ 64 →
      (r + UInt64.ofNat k).toNat = r.toNat + k := fun r k h => u64_add_ofNat_toNat_noWrap h
  have hq40 : (q + 40).toNat = q.toNat + 40 := hAdd q 40 (by omega)
  have hq72 : (q + 72).toNat = q.toNat + 72 := hAdd q 72 (by omega)
  have hq80 : (q + 80).toNat = q.toNat + 80 := hAdd q 80 (by omega)
  have hq88 : (q + 88).toNat = q.toNat + 88 := hAdd q 88 (by omega)
  have hc40 : (qc + 40).toNat = qc.toNat + 40 := hAdd qc 40 (by omega)
  have hc72 : (qc + 72).toNat = qc.toNat + 72 := hAdd qc 72 (by omega)
  have hc80 : (qc + 80).toNat = qc.toNat + 80 := hAdd qc 80 (by omega)
  have hc88 : (qc + 88).toNat = qc.toNat + 88 := hAdd qc 88 (by omega)
  have hAt : ∀ r : Ptr, r.toNat ≤ y.toNat → r + UInt64.ofNat (y.toNat - r.toNat) = y := by
    intro r hr
    have hyl := y.toNat_lt
    apply UInt64.toNat_inj.mp
    rw [hAdd r _ (by omega)]
    omega
  have hcsLt : ∀ z : Ptr, z.toNat < qc.toNat + 88 → cs'.mem z = cs.mem z := by
    intro z hz
    exact hFrame z (by
        unfold inSpanNat
        rw [hc88]
        omega)
  have hW64 : cs'.readU64 (qc + 72) = cs.readU64 (qc + 72) := by
    have h8n : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by
        rw [hc72]
        omega) fun x ⟨_, h2⟩ =>
      hcsLt x (by
          rw [hc72] at h2
          omega)
  have hq72' : info.lamportsPtr.toNat = q.toNat + 72 := by rw [hLamP, hq72]
  have h8n : (8 : UInt64).toNat = 8 := rfl
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  rw [hSpecs]
  have hNd : (cpiCalleeAccSpec orig inv info).isDup = false := rfl
  simp only [commitCpiCalleeWritableGo, hNd, Bool.false_eq_true, ↓reduceIte]
  rw [← hqc]
  unfold commitOneCpiAccount
  simp only [hWrt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hNW8 : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 := by omega
  rw [ite_eq_left (decide_eq_true hNW8)]
  have hQ72 : qc + ABI.accLamportsOffset = qc + 72 := rfl
  have hQ40 : qc + ABI.accOwnerOffset = qc + 40 := rfl
  have hQ80 : qc + ABI.accDataLenOffset = qc + 80 := rfl
  have hQ88 : AccountView.dataPtr qc = qc + 88 := rfl
  rw [hQ72, hQ40, hQ80, hQ88, hW64, hLam]
  have hInfo16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
    hAdd info.infoPtr 16 (by
        have := ACC_MEM_LO.toNat_lt
        omega)
  have hLp8 : info.lamportsPtr + 8 = q + 80 := by
    rw [hLamP, UInt64.add_assoc]
    rfl
  by_cases hLamIn : q.toNat + 72 ≤ y.toNat ∧ y.toNat < q.toNat + 80
  · rw [ite_eq_right (show ¬ ((q + 88).toNat ≤ y.toNat ∧ y.toNat < (q + 88).toNat + 16) by
      rw [hq88]
      omega)]
    have hk : y.toNat - (q.toNat + 72) < 8 := by omega
    have hyq : info.lamportsPtr + UInt64.ofNat (y.toNat - (q.toNat + 72)) = y := by
      rw [hLamP, ← hq72]
      exact hAt (q + 72) (by omega)
    have hByte : ∀ m : UInt64 → UInt8, memWriteU64 m info.lamportsPtr (memReadU64 orig (q + 72))
        (info.lamportsPtr + UInt64.ofNat (y.toNat - (q.toNat + 72))) =
        orig (info.lamportsPtr + UInt64.ofNat (y.toNat - (q.toNat + 72))) := by
      intro m
      refine (congrFun (memWriteU64_eq_writeU64_fun ({ cs with mem := m } : SvmState) _ _) _).trans ?_
      have e : memReadU64 orig info.lamportsPtr =
          ({ cs with mem := orig } : SvmState).readU64 info.lamportsPtr :=
        memReadU64_eq_readU64 ({ cs with mem := orig } : SvmState) _
      rw [MemBytes.writeU64_mem_byte _ _ _ hk, ← hLamP, e]
      exact MemBytes.readU64_mem_byte ({ cs with mem := orig } : SvmState) _ hk
    conv =>
      rhs
      rw [← hyq]
    conv =>
      lhs
      arg 4
      rw [← hyq]
    exact hByte _
  · have hLamOut : ∀ m : UInt64 → UInt8, ∀ v, memWriteU64 m info.lamportsPtr v y = m y := by
      intro m v
      refine (congrFun (memWriteU64_eq_writeU64_fun ({ cs with mem := m } : SvmState) _ _) _).trans ?_
      exact mem_writeU64_outside_span _ info.lamportsPtr y v (by omega)
        (by
            unfold inSpan
            omega)
    rw [hLamOut]
    by_cases hDataIn : q.toNat + 88 ≤ y.toNat ∧ y.toNat < q.toNat + 88 + info.dataLen.toNat
    · have hk : y.toNat - (q.toNat + 88) < info.dataLen.toNat := by omega
      have hPatch : ∀ base : UInt64 → UInt8,
          memPatchRange base cs'.mem info.dataPtr (qc + 88) info.dataLen.toNat y =
            cs'.mem (qc + 88 + UInt64.ofNat (y.toNat - (q.toNat + 88))) := by
        intro base
        unfold memPatchRange
        rw [hDataP, hq88, ite_eq_left hDataIn]
      rw [hPatch]
      by_cases h16y : y.toNat < q.toNat + 104
      · rw [ite_eq_left (show (q + 88).toNat ≤ y.toNat ∧ y.toNat < (q + 88).toNat + 16 by
          rw [hq88]
          omega)]
      · rw [ite_eq_right (show ¬ ((q + 88).toNat ≤ y.toNat ∧ y.toNat < (q + 88).toNat + 16) by
          rw [hq88]
          omega)]
        have hz : (qc + 88 + UInt64.ofNat (y.toNat - (q.toNat + 88))).toNat =
            qc.toNat + 88 + (y.toNat - (q.toNat + 88)) := by
          rw [hAdd (qc + 88) _ (by
              rw [hc88]
              omega), hc88]
        rw [hFrame _ (by
            unfold inSpanNat
            rw [hc88, hz]
            omega), hData _ hk]
        rw [← hq88, hAt (q + 88) (by
            rw [hq88]
            omega)]
    · rw [ite_eq_right (show ¬ ((q + 88).toNat ≤ y.toNat ∧ y.toNat < (q + 88).toNat + 16) by
          rw [hq88]
          omega)]
      rw [memPatchRange_outside _ _ _ _ _ _ (by
        unfold inSpanNat
        rw [hDataP, hq88]
        exact hDataIn)]
      by_cases hLenIn : q.toNat + 80 ≤ y.toNat ∧ y.toNat < q.toNat + 88
      · have hk : y.toNat - (q.toNat + 80) < 8 := by omega
        unfold memPatchRange
        rw [hLp8, hq80, ite_eq_left hLenIn]
        have hz : (qc + 80 + UInt64.ofNat (y.toNat - (q.toNat + 80))).toNat < qc.toNat + 88 := by
          rw [hAdd (qc + 80) _ (by
              rw [hc80]
              omega), hc80]
          omega
        rw [hcsLt _ hz]
        have h := mem_eq_of_readU64 (s1 := cs) (s2 := { cs with mem := orig }) (p := qc + 80)
          (q := q + 80) (by
            rw [hLen, ← memReadU64_eq_readU64]
            exact hLenO.symm) hk
        rw [h]
        rw [← hq80, hAt (q + 80) (by
            rw [hq80]
            omega)]
      · rw [memPatchRange_outside _ _ _ _ _ _ (by
          unfold inSpanNat
          rw [hLp8, hq80]
          exact hLenIn)]
        rw [memPatchRange_outside _ _ _ _ _ _ (by
          unfold inSpanNat
          rw [hInfo16]
          omega)]
        by_cases hOwnIn : q.toNat + 40 ≤ y.toNat ∧ y.toNat < q.toNat + 72
        · have hk : y.toNat - (q.toNat + 40) < 32 := by omega
          unfold memPatchRange
          rw [hOwnP, hq40, ite_eq_left hOwnIn]
          have hz : (qc + 40 + UInt64.ofNat (y.toNat - (q.toNat + 40))).toNat < qc.toNat + 88 := by
            rw [hAdd (qc + 40) _ (by
                rw [hc40]
                omega), hc40]
            omega
          rw [hcsLt _ hz]
          have h := mem_eq_of_readPubkey (s1 := cs) (s2 := { cs with mem := orig }) (p := qc + 40)
            (q := q + 40) (by
                rw [hc40]
                omega) (by
                rw [hq40]
                omega) (by
              rw [hOwner, memReadPubkey_eq_readPubkey ({ cs with mem := orig } : SvmState)]) hk
          rw [h]
          rw [← hq40, hAt (q + 40) (by
              rw [hq40]
              omega)]
        · rw [memPatchRange_outside _ _ _ _ _ _ (by
            unfold inSpanNat
            rw [hOwnP, hq40]
            exact hOwnIn)]

end LeanSVM.Verify.DslCalleeCompCommit

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompCommit."
