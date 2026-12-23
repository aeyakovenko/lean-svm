import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.DslStageRunKit
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPostStageTest
End-to-end tests for `lean-svm#128` Blockers `#37` (`DslPostStage`) and `#38` (`DslStageRunKit`):
- `VerifiedPostStage` two-stage handler: `unroll_post_stage` (`Eq.refl`), forward `.ok`,
  `stage_frame_dirty`, `commitTx` readback (prefix/stage/untouched slots), and prefix/post errors.
- `DslStageRunKit` mid-pipeline lifting for silent `VerifiedHandlerEv` and `VerifiedHandlerNEv 2`
  at post-CPI `sMid` directly to `commitTx` readback with zero manual `svm_symexec`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPostStageTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslStageRunKit
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

section Helpers
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
private structure WrtLiveSlot (b : TxSlotBundle c ms sg ix pid ms.length)
    (q : Fin ms.length) (minSz : Nat) : Prop where
  wrt : metaIsWritable ms (b.key q) = true
  live : (b.acct q).lamports ≠ 0
  sz : minSz ≤ (b.acct q).data.size
private structure ProgSlot (b : TxSlotBundle c ms sg ix pid ms.length)
    (q : Fin ms.length) (minSz : Nat) : Prop extends WrtLiveSlot b q minSz where
  own : (b.acct q).owner = pid
private theorem readU64_of_mem_eq {s₁ s₂ : SvmState} (h : s₁.mem = s₂.mem) (p : Ptr) :
    s₁.readU64 p = s₂.readU64 p := by
  simp only [SvmState.readU64, SvmState.readU32, h]
private theorem mid_sat_minSize {ι : Type} {b : TxSlotBundle c ms sg ix pid ms.length}
    {index : ι → Fin ms.length} {sMid : SvmState} {i : ι} {sz : UInt64}
    (hNd : b.nonDup (index i) = true) (hSz : sz.toNat ≤ (b.acct (index i)).data.size) :
    AccountSpec.Sat (midInputs b index sMid) i { minSize := sz } := by
  have hInfo := (b.slot_info hNd).2.1
  have hEq : ((midInputs b index sMid).acct i).data.size = (b.acct (index i)).data.size :=
    midAcct_data_size b sMid (index i)
  refine {
      writable := (fun h => Bool.noConfusion h), signer := (fun h => Bool.noConfusion h), owner := trivial
      minSize := fun _ => ?_, magic := (fun _ _ h => nomatch h), tag := (fun _ _ h => nomatch h)
      lamports := (fun h => nomatch h) }
  rw [UInt64.le_iff_toNat_le, hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact hSz
private theorem mid_sat_wrtProg {ι : Type} {b : TxSlotBundle c ms sg ix pid ms.length}
    {index : ι → Fin ms.length} {sMid : SvmState} {i : ι} {sz : UInt64}
    (hNd : b.nonDup (index i) = true) (hSlot : ProgSlot b (index i) sz.toNat) :
    AccountSpec.Sat (midInputs b index sMid) i { writable := true, owner := .program, minSize := sz } := by
  have hInfo := (b.slot_info hNd).2.1
  have hEq : ((midInputs b index sMid).acct i).data.size = (b.acct (index i)).data.size :=
    midAcct_data_size b sMid (index i)
  refine {
      writable := (fun _ => hSlot.wrt), signer := (fun h => Bool.noConfusion h), owner := hSlot.own
      minSize := fun _ => ?_, magic := (fun _ _ h => nomatch h), tag := (fun _ _ h => nomatch h)
      lamports := fun _ => hSlot.live }
  rw [UInt64.le_iff_toNat_le, hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact hSlot.sz

private theorem fits_word_of_spec {ι : Type} {x : Query.Inputs ι} {i : ι} {sp : AccountSpec ι}
    (hPos : sp.minSize > 0) (hGe8 : 8 ≤ sp.minSize.toNat) (hSat : sp.Sat x i) : Query.Fits x i 0 8 := by
  have hLe := UInt64.le_iff_toNat_le.mp (hSat.minSize hPos)
  unfold Query.Fits AccountRegion.fits
  change 0 + 8 ≤ _
  omega
private theorem midAcct_word0_of_writeU64 {b : TxSlotBundle c ms sg ix pid ms.length} {q : Fin ms.length}
    (hNd : b.nonDup q = true) (hSz : 8 ≤ (b.acct q).data.size) (v : UInt64) :
    byteArrayReadU64 (midAcct b (b.sPre.writeU64 (b.dataPtr q) v) q).data 0 = v := by
  have hInfo := (b.slot_info hNd).2.1
  have hSz' : (0 : UInt64).toNat + 8 ≤ (UInt64.ofNat (b.acct q).data.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hSz
  have hMem : ∀ k, k < (UInt64.ofNat (b.acct q).data.size).toNat →
      byteArrayRead (readByteArray (b.sPre.writeU64 (b.dataPtr q) v) (b.dataPtr q) (b.acct q).data.size) k =
        (b.sPre.writeU64 (b.dataPtr q) v).mem (b.dataPtr q + UInt64.ofNat k) := fun k hk => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hk
    exact byteArrayRead_readByteArray _ _ _ _ hk
  have hRd := rb_u64_of_mem hMem (b.slot_spanValid hNd).1 hSz'
  rw [u64_add_0] at hRd
  exact hRd.trans (readU64_writeU64_same' b.sPre (b.dataPtr q) v)
private theorem prefixIndex_ne {n : Nat} (hLen : n ≤ ms.length) {a b : Fin n} (hNe : a.val ≠ b.val) :
    prefixIndex n hLen a ≠ prefixIndex n hLen b :=
  fun h => hNe (by simpa [prefixIndex] using congrArg Fin.val h)
private theorem fits_single_word (off v : UInt64) (sz : Nat) (hFit : off.toNat + 8 ≤ sz) :
    Contract.Fits sz (LeanSVM.Writes.nil.put off v).words := fun _ hf => by
  simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  exact hFit
private theorem not_mem_pair {α : Type} {x a b : α} (h1 : x ≠ a) (h2 : x ≠ b) : x ∉ [a, b] := by
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm.elim h1 h2
private theorem readU64_post_write {b : TxSlotBundle c ms sg ix pid ms.length} {sPost sBase : SvmState}
    {q : Fin ms.length} {off v : UInt64} (hRb : SlotReadback b sPost q)
    (hFit : off.toNat + 8 ≤ (b.acct q).data.size)
    (hMem : sPost.mem = (sBase.writeU64 (b.dataPtr q + off) v).mem) :
    byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key q)).data off.toNat = v :=
  (commitTx_readU64_of_slotReadback hRb off hFit).trans
    ((readU64_of_mem_eq hMem _).trans (readU64_writeU64_same' sBase (b.dataPtr q + off) v))
end Helpers

/-! ### 1. Two-Stage `VerifiedPostStage` Handler (Blocker `#37`) -/

private def errPreLow : UInt64 := Err.custom 0x1001
private def errPostGuard : UInt64 := Err.custom 0x1002
@[inline] def testPrefix (p : Query.Cursor (Fin 3)) : SolanaM UInt64 := do
  let v0 ← loadU64 (AccountView.dataPtr (p.slot 0)) 0
  SolanaM.require (v0 >= 10) errPreLow
  let g := v0 + 5
  storeU64 (AccountView.dataPtr (p.slot 0)) 0 g
  return g
private def slot0Spec : AccountSpec (Fin 3) := { minSize := 8 }
private def slot1Spec : AccountSpec (Fin 3) := { writable := true, owner := .program, minSize := 16 }

/-- Two-stage handler: `testPrefix` updates slot 0 and returns `g`, followed by a declarative
    `VerifiedPostStage` reading post-prefix slot 0, slot 1, and ix word `amt`, checking
    `a0 == g` and `a1 + amt ≤ g`, and writing `(a1 + amt, g)` to slot 1. -/
def twoStageHandler : VerifiedPostStage (Fin 3) 8 UInt64 (UInt64 × UInt64 × UInt64) UInt64 :=
  VerifiedPostStageN.mk1 (prefixStage := testPrefix) (target := 1)
    (specs := fun _ => [(0, slot0Spec), (1, slot1Spec)]) (distinct := fun _ => [(0, 1)])
    (read := fun _ => do
      let a0 ← Query.word 0 0
      let a1 ← Query.word 1 0
      let amt ← Query.arg 0 (by decide)
      return (a0, a1, amt))
    (compute := fun g triple _slot => do
      let (a0, a1, amt) := triple
      Query.Scalar.require (a0 == g) errPostGuard
      let next ← DslArith.checkedAdd a1 amt errPostGuard
      Query.Scalar.require (next <= g) errPostGuard
      return next)
    (fields := fun g _ _ next => LeanSVM.Writes.nil.put 0 next |>.put 8 g)
    (event := fun g _ _ next => DeclEvent.of 77 g next 0 0)
def twoStageUnrolled (cur : Query.Cursor (Fin 3)) : SolanaM Unit :=
  unroll_post_stage [twoStageHandler, testPrefix, slot0Spec, slot1Spec] (twoStageHandler.run noClock cur)
theorem twoStageUnrolled_eq (cur : Query.Cursor (Fin 3)) :
    twoStageUnrolled cur = twoStageHandler.run noClock cur := verifiedBody_eq _ _
theorem twoStage_bounded (g : UInt64) : twoStageHandler.Bounded g :=
  twoStageHandler.bounded_of g (fun p hp => by
    simp only [twoStageHandler, VerifiedPostStageN.mk1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [slot0Spec, AccountSpec.WellFormed]
    · simp [slot1Spec, AccountSpec.WellFormed])
    (fun _ _ hSat _ =>
      ⟨fits_word_of_spec (by decide) (by decide)
          (hSat (0, slot0Spec) (by simp [twoStageHandler, VerifiedPostStageN.mk1])),
        fun _ _ => ⟨fits_word_of_spec (by decide) (by decide)
          (hSat (1, slot1Spec) (by simp [twoStageHandler, VerifiedPostStageN.mk1])),
        fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

section TwoStageTests
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
private theorem testPrefix_exec (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 3 ≤ ms.length)
    (hNd0 : b.nonDup (prefixIndex 3 hLen 0) = true) (hSz0 : 8 ≤ (b.acct (prefixIndex 3 hLen 0)).data.size)
    (hVal : 10 ≤ (b.sPre.readU64 (b.dataPtr (prefixIndex 3 hLen 0))).toNat) :
    let idx := prefixIndex 3 hLen
    let v0 := b.sPre.readU64 (b.dataPtr (idx 0))
    let sMid := b.sPre.writeU64 (b.dataPtr (idx 0)) (v0 + 5)
    testPrefix (slotCursor b idx) b.sPre = .ok (v0 + 5) sMid ∧
    MemStackOr b.sPre sMid (dirtyData b [idx 0]) := by
  intro idx v0 sMid
  have hGe : decide (v0 >= 10) = true := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    exact hVal
  have hRun : testPrefix (slotCursor b idx) b.sPre = .ok (v0 + 5) sMid := by
    unfold testPrefix
    have hD0 : AccountView.dataPtr (b.slotPtr (idx 0)) = b.dataPtr (idx 0) := rfl
    simp only [slotCursor, hD0, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      loadU64, rawLoadU64, storeU64, rawStoreU64, u64_add_0, SolanaM.require]
    rw [show b.sPre.readU64 (b.dataPtr (idx 0)) = v0 from rfl, hGe]
    rfl
  have hW := writeWords_memStackOr (b := b) (i := idx 0) (fs := [(0, v0 + 5)]) b.sPre hNd0
    (fits_single_word 0 (v0 + 5) _ hSz0)
  exact ⟨hRun, by simpa [Contract.writeWords, u64_add_0] using hW⟩
/-- Error test 1: prefix fails when `val0 < 10`, propagating exact `errPreLow`. -/
theorem twoStage_rejects_prefix_low (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 3 ≤ ms.length)
    (hLow : (b.sPre.readU64 (b.dataPtr (prefixIndex 3 hLen 0))).toNat < 10) :
    twoStageHandler.run noClock (slotCursor b (prefixIndex 3 hLen)) b.sPre = .err errPreLow b.sPre := by
  let idx := prefixIndex 3 hLen
  let v0 := b.sPre.readU64 (b.dataPtr (idx 0))
  have hNotGe : decide (v0 >= 10) = false := by
    rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le]
    have hLt : v0.toNat < 10 := hLow
    change ¬ (10 ≤ v0.toNat)
    omega
  have hPreErr : testPrefix (slotCursor b idx) b.sPre = .err errPreLow b.sPre := by
    unfold testPrefix
    have hD0 : AccountView.dataPtr (b.slotPtr (idx 0)) = b.dataPtr (idx 0) := rfl
    simp only [slotCursor, hD0, Bind.bind, SolanaM.bind, loadU64, rawLoadU64, u64_add_0, SolanaM.require]
    rw [show b.sPre.readU64 (b.dataPtr (idx 0)) = v0 from rfl, hNotGe]
    rfl
  exact twoStageHandler.run_prefix_error hPreErr
private theorem twoStage_read_specs {b : TxSlotBundle c ms sg ix pid ms.length} {hLen : 3 ≤ ms.length}
    (hFull : ∀ j : Fin 3, b.nonDup (prefixIndex 3 hLen j) = true)
    (hSz0 : 8 ≤ (b.acct (prefixIndex 3 hLen 0)).data.size) (hSlot1 : ProgSlot b (prefixIndex 3 hLen 1) 16)
    (hKey01 : b.key (prefixIndex 3 hLen 0) ≠ b.key (prefixIndex 3 hLen 1)) (g : UInt64)
    (hPreFrame : MemStackOr b.sPre (b.sPre.writeU64 (b.dataPtr (prefixIndex 3 hLen 0)) g)
      (dirtyData b [prefixIndex 3 hLen 0])) :
    let idx := prefixIndex 3 hLen
    let xMid := midInputs b idx (b.sPre.writeU64 (b.dataPtr (idx 0)) g)
    (∀ p ∈ twoStageHandler.specs g, p.2.Sat xMid p.1) ∧
    (∀ p ∈ twoStageHandler.distinct g, xMid.key p.1 ≠ xMid.key p.2) ∧
    (twoStageHandler.read g).eval xMid =
      .ok (g, byteArrayReadU64 (b.acct (idx 1)).data 0, byteArrayReadU64 ix 0) := by
  intro idx xMid
  have hA0 := midAcct_word0_of_writeU64 (hFull 0) hSz0 g
  have hA1 : midAcct b (b.sPre.writeU64 (b.dataPtr (idx 0)) g) (idx 1) = b.acct (idx 1) :=
    midAcct_unchanged_of_not_mem b hPreFrame (hFull 1) fun hm =>
      hKey01 (congrArg b.key (List.mem_singleton.mp hm).symm)
  refine ⟨fun p hp => by
    simp only [twoStageHandler, VerifiedPostStageN.mk1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact mid_sat_minSize (hFull 0) hSz0
    · exact mid_sat_wrtProg (hFull 1) hSlot1,
    fun p hp => by
      simp only [twoStageHandler, VerifiedPostStageN.mk1, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact hKey01,
    by
      change Except.ok (byteArrayReadU64 (midAcct b _ (idx 0)).data 0,
        byteArrayReadU64 (midAcct b _ (idx 1)).data 0, byteArrayReadU64 ix 0) = _
      rw [hA0, hA1]⟩

/-- Error test 2: prefix succeeds (`v0 ≥ 10`), post-stage guard fails (`a1 + amt > g`),
    propagating exact `errPostGuard` via `run_post_error`. -/
theorem twoStage_rejects_post_guard (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 3 ≤ ms.length)
    (hFull : ∀ j : Fin 3, b.nonDup (prefixIndex 3 hLen j) = true) (hIx : 8 ≤ ix.size)
    (hSz0 : 8 ≤ (b.acct (prefixIndex 3 hLen 0)).data.size) (hSlot1 : ProgSlot b (prefixIndex 3 hLen 1) 16)
    (hKey01 : b.key (prefixIndex 3 hLen 0) ≠ b.key (prefixIndex 3 hLen 1))
    (hVal : 10 ≤ (b.sPre.readU64 (b.dataPtr (prefixIndex 3 hLen 0))).toNat)
    (hGt : let idx := prefixIndex 3 hLen
      let g := b.sPre.readU64 (b.dataPtr (idx 0)) + 5
      let a1 := byteArrayReadU64 (b.acct (idx 1)).data 0
      let amt := byteArrayReadU64 ix 0
      a1.toNat + amt.toNat < 2 ^ 64 ∧ g.toNat < (a1 + amt).toNat) :
    ∃ t, twoStageHandler.run noClock (slotCursor b (prefixIndex 3 hLen)) b.sPre = .err errPostGuard t := by
  let idx := prefixIndex 3 hLen
  let g := b.sPre.readU64 (b.dataPtr (idx 0)) + 5
  let sMid := b.sPre.writeU64 (b.dataPtr (idx 0)) g
  let xMid := midInputs b idx sMid
  obtain ⟨hPre, hPreFrame⟩ := testPrefix_exec b hLen (hFull 0) hSz0 hVal
  obtain ⟨hSpecs, hDist, hReadOk⟩ := twoStage_read_specs hFull hSz0 hSlot1 hKey01 g hPreFrame
  have hAdd := (DslArith.checkedAdd_eval_ok_iff (byteArrayReadU64 (b.acct (idx 1)).data 0)
    (byteArrayReadU64 ix 0) errPostGuard _).mpr ⟨hGt.1, rfl, u64_add_toNat_noWrap hGt.1⟩
  have hNotLe : decide ((byteArrayReadU64 (b.acct (idx 1)).data 0 + byteArrayReadU64 ix 0) <= g) = false := by
    rw [decide_eq_false_iff_not, UInt64.le_iff_toNat_le]
    exact Nat.not_le.mpr hGt.2
  have hCompErr : (twoStageHandler.compute g
      (g, byteArrayReadU64 (b.acct (idx 1)).data 0, byteArrayReadU64 ix 0) 0).eval =
      .error errPostGuard := by
    dsimp only [twoStageHandler, VerifiedPostStageN.mk1]
    simp only [Query.Scalar.bind, Query.Scalar.require, Bind.bind, Except.bind,
      beq_self_eq_true, ↓reduceIte, hAdd, hNotLe, Bool.false_eq_true]
  have hFullEval := (guardedRead_eval_ok_iff (twoStageHandler.specs g) twoStageHandler.errAlias
    (twoStageHandler.distinct g) (twoStageHandler.read g) xMid _).mpr ⟨hSpecs, hDist, hReadOk⟩
  have hEvalErr : twoStageHandler.evalPost g xMid 0 = .error errPostGuard := by
    unfold VerifiedPostStageN.evalPost VerifiedPostStageN.postHandler UpdateNEv.eval
    have hNotLt : ¬ xMid.ix.size < (8 : UInt64).toNat := by
      change ¬ ix.size < 8
      omega
    simp only [hNotLt, ↓reduceIte, VerifiedHandlerNEv.toUpdateNEv, Bind.bind, Except.bind, hFullEval]
    rw [show prefixIndex 3 hLen 1 = idx 1 from rfl, hCompErr]
  exact twoStageHandler.run_post_error (clock := noClock) (xMid := xMid) (twoStage_bounded g) hPre
    b.ixSlice_len_toNat (fun hLe => decodeSlots_dirty b idx hFull hPreFrame hLe) rfl hEvalErr

/-- Forward `.ok` + `stage_frame_dirty` + `commitTx` readback on slot 0 (prefix), slot 1 (stage),
    and slot 2 (untouched). -/
theorem twoStage_ok_and_commit_frame (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 3 ≤ ms.length)
    (hFull : ∀ j : Fin 3, b.nonDup (prefixIndex 3 hLen j) = true) (hIx : 8 ≤ ix.size)
    (hSlot0 : WrtLiveSlot b (prefixIndex 3 hLen 0) 8) (hSlot1 : ProgSlot b (prefixIndex 3 hLen 1) 16)
    (hSlot2 : WrtLiveSlot b (prefixIndex 3 hLen 2) 0)
    (hKey01 : b.key (prefixIndex 3 hLen 0) ≠ b.key (prefixIndex 3 hLen 1))
    (hVal : 10 ≤ (b.sPre.readU64 (b.dataPtr (prefixIndex 3 hLen 0))).toNat)
    (hGuard : let idx := prefixIndex 3 hLen
      let g := b.sPre.readU64 (b.dataPtr (idx 0)) + 5
      let a1 := byteArrayReadU64 (b.acct (idx 1)).data 0
      let amt := byteArrayReadU64 ix 0
      a1.toNat + amt.toNat < 2 ^ 64 ∧ (a1 + amt).toNat ≤ g.toNat) :
    let idx := prefixIndex 3 hLen
    let g := b.sPre.readU64 (b.dataPtr (idx 0)) + 5
    let next := byteArrayReadU64 (b.acct (idx 1)).data 0 + byteArrayReadU64 ix 0
    let sMid := b.sPre.writeU64 (b.dataPtr (idx 0)) g
    let sPost := twoStageHandler.postState (slotCursor b idx) sMid g
      (g, byteArrayReadU64 (b.acct (idx 1)).data 0, byteArrayReadU64 ix 0) 0 next
    twoStageHandler.run noClock (slotCursor b idx) b.sPre = .ok () sPost ∧
    MemStackOr b.sPre sPost (dirtyData b [idx 0, idx 1]) ∧
    ((commitTx c ms sg sPost).acctOrEmpty (b.key (idx 0))).data =
      readByteArray sMid (b.dataPtr (idx 0)) (b.acct (idx 0)).data.size ∧
    byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key (idx 1))).data 0 = next ∧
    ((commitTx c ms sg sPost).acctOrEmpty (b.key (idx 2))).data = (b.acct (idx 2)).data := by
  intro idx g next sMid sPost
  obtain ⟨hPre, hPreFrame⟩ := testPrefix_exec b hLen (hFull 0) hSlot0.sz hVal
  let xMid := midInputs b idx sMid
  obtain ⟨hSpecs, hDist, hReadOk⟩ := twoStage_read_specs hFull hSlot0.sz hSlot1 hKey01 g hPreFrame
  have hPostOk : twoStageHandler.PostOk g xMid 0
      (g, byteArrayReadU64 (b.acct (idx 1)).data 0, byteArrayReadU64 ix 0) next := by
    refine ⟨hIx, hSpecs, hDist, hReadOk, ?_⟩
    have hAdd := (DslArith.checkedAdd_eval_ok_iff (byteArrayReadU64 (b.acct (idx 1)).data 0)
      (byteArrayReadU64 ix 0) errPostGuard next).mpr ⟨hGuard.1, rfl, u64_add_toNat_noWrap hGuard.1⟩
    have hLeG : decide (next <= g) = true := by
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le]
      exact hGuard.2
    dsimp only [twoStageHandler, VerifiedPostStageN.mk1]
    simp only [Query.Scalar.bind, Query.Scalar.require, Bind.bind, Except.bind,
      beq_self_eq_true, ↓reduceIte, hAdd]
    rw [hLeG]
    rfl
  have hRun := twoStageHandler.run_ok_of_postOk (clock := noClock) (xMid := xMid)
    (twoStage_bounded g) hPre b.ixSlice_len_toNat
    (fun hLe => decodeSlots_dirty b idx hFull hPreFrame hLe) rfl hPostOk
  have hSz1 := hSlot1.sz
  have hFit1 : ∀ a bVal, twoStageHandler.PostOk g xMid 0 a bVal →
      ∀ i : Fin 1, Contract.Fits (b.acct (idx (twoStageHandler.targets i))).data.size
        (twoStageHandler.fields i g a 0 bVal).words := fun _ _ _ _ f hf => by
    dsimp only [twoStageHandler, VerifiedPostStageN.mk1, idx] at hf ⊢
    simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · change 8 + 8 ≤ _
      omega
    · change 0 + 8 ≤ _
      omega
  have hFrameAll := twoStageHandler.stage_frame_dirty (clock := noClock) (xMid := xMid)
    (twoStage_bounded g) hPre hPreFrame (MemStackOr.refl sMid _) b.ixSlice_len_toNat
    (fun hLe => decodeSlots_dirty b idx hFull hPreFrame hLe) rfl (fun _ => hFull 1) hFit1 hRun
  have hStageFrame : MemStackOr sMid sPost (dirtyData b [idx 1]) :=
    writeWordsN_memStackOr (b := b) (fun _ : Fin 1 => idx 1)
      (fun _ => (twoStageHandler.fields 0 g (g, byteArrayReadU64 (b.acct (idx 1)).data 0,
        byteArrayReadU64 ix 0) 0 next).words) sMid (fun _ => hFull 1) (hFit1 _ next hPostOk)
  have hPrePres := commitTx_prefix_slot_preserved hPreFrame hStageFrame ⟨hFull 0, hSlot0.wrt⟩ hSlot0.live
    fun hm => hKey01 (congrArg b.key (List.mem_singleton.mp hm))
  obtain ⟨hRb1, _⟩ := commitTx_slotReadback_composed hPreFrame hStageFrame ⟨hFull 1, hSlot1.wrt⟩ hSlot1.live
  have hWord1 := readU64_post_write (off := 0) (v := next) hRb1
    (by change 0 + 8 ≤ _
        omega)
    (show sPost.mem = ((sMid.writeU64 (b.dataPtr (idx 1) + 8) g).writeU64
      (b.dataPtr (idx 1) + 0) next).mem from rfl)
  have hUnt2 := (commitTx_untouched_slot_composed hPreFrame hStageFrame ⟨hFull 2, hSlot2.wrt⟩ hSlot2.live
    (fun hm => prefixIndex_ne hLen (a := 2) (b := 0) (by decide) (List.mem_singleton.mp hm))
    (fun hm => prefixIndex_ne hLen (a := 2) (b := 1) (by decide) (List.mem_singleton.mp hm))).1
  exact ⟨hRun, hFrameAll, hPrePres, hWord1, hUnt2⟩
end TwoStageTests

/-! ### 2. `DslStageRunKit` Mid-Pipeline Tests (`VerifiedHandlerEv` + `VerifiedHandlerNEv 2`) -/

private def midSpec : AccountSpec (Fin 4) := { writable := true, owner := .program, minSize := 16 }
def midEvStage : VerifiedHandlerEv (Fin 4) 0 UInt64 UInt64 where
  target := 1
  specs := [(0, { minSize := 8 }), (1, midSpec)]
  read := Query.word 0 0
  compute := fun v0 _ => DslArith.checkedAdd v0 1 (Err.custom 0x2001)
  fields := fun _ _ v1 => LeanSVM.Writes.nil.put 0 v1
theorem midEvStage_bounded : midEvStage.toUpdateEv.Bounded :=
  midEvStage.bounded (fun p hp => by
    simp only [midEvStage, midSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [AccountSpec.WellFormed]
    · simp [AccountSpec.WellFormed])
    (fun _ _ hSat _ => fits_word_of_spec (by decide) (by decide)
      (hSat (0, { minSize := 8 }) (by simp [midEvStage])))
def midNEv2Stage : VerifiedHandlerNEv 2 (Fin 4) 0 UInt64 UInt64 :=
  VerifiedHandlerNEv.mk2 1 2
    (specs := [(0, { minSize := 8 }), (1, midSpec), (2, midSpec)]) (distinct := [(1, 2)])
    (read := Query.word 0 0) (compute := fun v0 _ => DslArith.checkedAdd v0 2 (Err.custom 0x2002))
    (f₁ := fun _ _ v => LeanSVM.Writes.nil.put 0 v) (f₂ := fun _ _ v => LeanSVM.Writes.nil.put 8 v)
    (event := fun v0 _ v => DeclEvent.of 88 v0 v 0 0)
theorem midNEv2Stage_bounded : midNEv2Stage.toUpdateNEv.Bounded :=
  midNEv2Stage.bounded (fun p hp => by
    simp only [midNEv2Stage, VerifiedHandlerNEv.mk2, midSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp [AccountSpec.WellFormed]
    · simp [AccountSpec.WellFormed]
    · simp [AccountSpec.WellFormed])
    (fun _ _ hSat _ => fits_word_of_spec (by decide) (by decide)
      (hSat (0, { minSize := 8 }) (by simp [midNEv2Stage, VerifiedHandlerNEv.mk2])))

section MidStageTests
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Mid-pipeline `VerifiedHandlerEv` at post-CPI `sMid`: forward execution, backward `StageMetaEq`,
    and `commitTx` readback on prefix-written slot 0 and stage-written slot 1, zero `svm_symexec`. -/
theorem midEvStage_post_cpi_bridge (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 4 ≤ ms.length)
    (hFull : ∀ j : Fin 4, b.nonDup (prefixIndex 4 hLen j) = true)
    {sMid : SvmState} (hPre : MemStackOr b.sPre sMid (dirtyData b [prefixIndex 4 hLen 0]))
    (hSlot0 : WrtLiveSlot b (prefixIndex 4 hLen 0) 8) (hSlot1 : ProgSlot b (prefixIndex 4 hLen 1) 16)
    (hNoOv : (byteArrayReadU64 (midAcct b sMid (prefixIndex 4 hLen 0)).data 0).toNat + 1 < 2 ^ 64) :
    let idx := prefixIndex 4 hLen
    let v0 := byteArrayReadU64 (midAcct b sMid (idx 0)).data 0
    ∃ sPost, midEvStage.run noClock (slotCursor b idx) sMid = .ok () sPost ∧
      StageMetaEq sMid sPost ∧ sPost.logs = sMid.logs ∧
      ((commitTx c ms sg sPost).acctOrEmpty (b.key (idx 0))).data =
        readByteArray sMid (b.dataPtr (idx 0)) (b.acct (idx 0)).data.size ∧
      byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key (idx 1))).data 0 = v0 + 1 := by
  intro idx v0
  let xMid := midInputs b idx sMid
  have hSpecs : ∀ q ∈ midEvStage.specs, q.2.Sat xMid q.1 := fun q hq => by
    simp only [midEvStage, midSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact mid_sat_minSize (hFull 0) hSlot0.sz
    · exact mid_sat_wrtProg (hFull 1) hSlot1
  have hComp : (midEvStage.compute v0 0).eval = .ok (v0 + 1) :=
    (DslArith.checkedAdd_eval_ok_iff v0 1 (Err.custom 0x2001) (v0 + 1)).mpr
      ⟨hNoOv, rfl, u64_add_toNat_noWrap hNoOv⟩
  let sPost := (midEvStage.event v0 0 (v0 + 1)).nextState
    (Contract.writeWords (AccountView.dataPtr ((slotCursor b idx).slot midEvStage.target)) sMid
      (midEvStage.fields v0 0 (v0 + 1)).words)
  have hRun : midEvStage.run noClock (slotCursor b idx) sMid = .ok () sPost :=
    vhev_run_of_eval_ok (clock := noClock) (x := xMid) midEvStage midEvStage_bounded b.ixSlice_len_toNat
      (fun _ => decodeSlots_dirty b idx hFull hPre (Nat.zero_le _)) rfl (Nat.zero_le _)
      hSpecs (fun _ hm => nomatch hm) rfl hComp
  obtain ⟨_, _, res⟩ := vhev_run_ok_elim (clock := noClock) (x := xMid) midEvStage midEvStage_bounded
    b.ixSlice_len_toNat (fun _ => decodeSlots_dirty b idx hFull hPre (Nat.zero_le _)) rfl hRun
  have hSz1 := hSlot1.sz
  have hStageMem : MemStackOr sMid sPost (dirtyData b [idx 1]) :=
    vhev_memStackOr res (MemStackOr.refl sMid _) (hFull 1) (fits_single_word 0 _ _ (by
      dsimp only [midEvStage, idx]
      change 0 + 8 ≤ _
      omega))
  have hPrePres := commitTx_prefix_slot_preserved hPre hStageMem ⟨hFull 0, hSlot0.wrt⟩ hSlot0.live
    (fun hm => prefixIndex_ne hLen (a := 0) (b := 1) (by decide) (List.mem_singleton.mp hm))
  obtain ⟨hRb1, _⟩ := commitTx_slotReadback_composed hPre hStageMem ⟨hFull 1, hSlot1.wrt⟩ hSlot1.live
  have hW1 := readU64_post_write (off := 0) (v := v0 + 1) hRb1 (by change 0 + 8 ≤ _
                                                                   omega)
    (show sPost.mem = (sMid.writeU64 (b.dataPtr (idx 1) + 0) (v0 + 1)).mem from rfl)
  exact ⟨sPost, hRun, res.metaEq, res.logs, hPrePres, hW1⟩
/-- Mid-pipeline `VerifiedHandlerNEv 2` at post-CPI `sMid`: forward execution, backward `StageMetaEq`,
    exact event log, and `commitTx` readback on slot 0 (preserved), slot 2 (written), slot 3 (untouched). -/
theorem midNEv2Stage_post_cpi_bridge (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 4 ≤ ms.length)
    (hFull : ∀ j : Fin 4, b.nonDup (prefixIndex 4 hLen j) = true)
    {sMid : SvmState} (hPre : MemStackOr b.sPre sMid (dirtyData b [prefixIndex 4 hLen 0]))
    (hSlot0 : WrtLiveSlot b (prefixIndex 4 hLen 0) 8) (hSlot1 : ProgSlot b (prefixIndex 4 hLen 1) 16)
    (hSlot2 : ProgSlot b (prefixIndex 4 hLen 2) 16) (hSlot3 : WrtLiveSlot b (prefixIndex 4 hLen 3) 0)
    (hKey12 : b.key (prefixIndex 4 hLen 1) ≠ b.key (prefixIndex 4 hLen 2))
    (hNoOv : (byteArrayReadU64 (midAcct b sMid (prefixIndex 4 hLen 0)).data 0).toNat + 2 < 2 ^ 64) :
    let idx := prefixIndex 4 hLen
    let v0 := byteArrayReadU64 (midAcct b sMid (idx 0)).data 0
    ∃ sPost, midNEv2Stage.run noClock (slotCursor b idx) sMid = .ok () sPost ∧
      StageMetaEq sMid sPost ∧ sPost.logs = sMid.logs ++ [DeclEvent.logEntry ⟨88, v0, v0 + 2, 0, 0⟩] ∧
      ((commitTx c ms sg sPost).acctOrEmpty (b.key (idx 0))).data =
        readByteArray sMid (b.dataPtr (idx 0)) (b.acct (idx 0)).data.size ∧
      byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key (idx 2))).data 8 = v0 + 2 ∧
      ((commitTx c ms sg sPost).acctOrEmpty (b.key (idx 3))).data = (b.acct (idx 3)).data := by
  intro idx v0
  let xMid := midInputs b idx sMid
  have hSpecs : ∀ q ∈ midNEv2Stage.specs, q.2.Sat xMid q.1 := fun q hq => by
    simp only [midNEv2Stage, VerifiedHandlerNEv.mk2, midSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact mid_sat_minSize (hFull 0) hSlot0.sz
    · exact mid_sat_wrtProg (hFull 1) hSlot1
    · exact mid_sat_wrtProg (hFull 2) hSlot2
  have hDist : ∀ q ∈ midNEv2Stage.distinct, xMid.key q.1 ≠ xMid.key q.2 := fun q hq => by
    simp only [midNEv2Stage, VerifiedHandlerNEv.mk2, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact hKey12
  have hComp : (midNEv2Stage.compute v0 0).eval = .ok (v0 + 2) :=
    (DslArith.checkedAdd_eval_ok_iff v0 2 (Err.custom 0x2002) (v0 + 2)).mpr
      ⟨hNoOv, rfl, u64_add_toNat_noWrap hNoOv⟩
  let sPost := (midNEv2Stage.event v0 0 (v0 + 2)).nextState
    (writeWordsN 2 (fun i => AccountView.dataPtr ((slotCursor b idx).slot (midNEv2Stage.targets i)))
      (fun i => (midNEv2Stage.fields i v0 0 (v0 + 2)).words) sMid)
  have hRun : midNEv2Stage.run noClock (slotCursor b idx) sMid = .ok () sPost :=
    vhnev_run_of_eval_ok (clock := noClock) (x := xMid) midNEv2Stage midNEv2Stage_bounded b.ixSlice_len_toNat
      (fun _ => decodeSlots_dirty b idx hFull hPre (Nat.zero_le _)) rfl (Nat.zero_le _) hSpecs hDist rfl hComp
  obtain ⟨a, bVal, res⟩ := vhnev_run_ok_elim (clock := noClock) (x := xMid) midNEv2Stage
    midNEv2Stage_bounded b.ixSlice_len_toNat
    (fun _ => decodeSlots_dirty b idx hFull hPre (Nat.zero_le _)) rfl hRun
  have hAEq : a = v0 := Except.ok.inj res.readOk.symm
  have hBEq : bVal = v0 + 2 := Except.ok.inj ((hAEq ▸ res.compOk).symm.trans hComp)
  have hSz1 := hSlot1.sz
  have hSz2 := hSlot2.sz
  have hStageMem : MemStackOr sMid sPost (dirtyData b [idx 1, idx 2]) :=
    vhnev_memStackOr res (MemStackOr.refl sMid _)
      (fun i => match i with | ⟨0, _⟩ => hFull 1 | ⟨1, _⟩ => hFull 2)
      (fun i => match i with
        | ⟨0, _⟩ => fits_single_word 0 bVal _ (by dsimp only [midNEv2Stage, VerifiedHandlerNEv.mk2, idx]
                                                  change 0 + 8 ≤ (b.acct (prefixIndex 4 hLen 1)).data.size
                                                  omega)
        | ⟨1, _⟩ => fits_single_word 8 bVal _ (by dsimp only [midNEv2Stage, VerifiedHandlerNEv.mk2, idx]
                                                  change 8 + 8 ≤ (b.acct (prefixIndex 4 hLen 2)).data.size
                                                  omega))
  have hPrePres := commitTx_prefix_slot_preserved hPre hStageMem ⟨hFull 0, hSlot0.wrt⟩ hSlot0.live
    (not_mem_pair (prefixIndex_ne hLen (a := 0) (b := 1) (by decide))
      (prefixIndex_ne hLen (a := 0) (b := 2) (by decide)))
  obtain ⟨hRb2, _⟩ := commitTx_slotReadback_composed hPre hStageMem ⟨hFull 2, hSlot2.wrt⟩ hSlot2.live
  have hW2 := readU64_post_write (off := 8) (v := v0 + 2) hRb2 (by change 8 + 8 ≤ _
                                                                   omega)
    (show sPost.mem = ((sMid.writeU64 (b.dataPtr (idx 1) + 0) (v0 + 2)).writeU64
      (b.dataPtr (idx 2) + 8) (v0 + 2)).mem from rfl)
  have hUnt3 := (commitTx_untouched_slot_composed hPre hStageMem ⟨hFull 3, hSlot3.wrt⟩ hSlot3.live
    (fun hm => prefixIndex_ne hLen (a := 3) (b := 0) (by decide) (List.mem_singleton.mp hm))
    (not_mem_pair (prefixIndex_ne hLen (a := 3) (b := 1) (by decide))
      (prefixIndex_ne hLen (a := 3) (b := 2) (by decide)))).1
  have hLogs : sPost.logs = sMid.logs ++ [DeclEvent.logEntry ⟨88, v0, v0 + 2, 0, 0⟩] := by
    simpa [midNEv2Stage, VerifiedHandlerNEv.mk2, hAEq, hBEq, DeclEvent.of, DeclEvent.applyLogs] using res.logs
  exact ⟨sPost, hRun, res.metaEq, hLogs, hPrePres, hW2, hUnt3⟩
end MidStageTests
end LeanSVM.Verify.DslPostStageTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPostStageTest."
