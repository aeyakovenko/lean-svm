import LeanSVM.Verify.DslPdaQueryCore

/-!
# LeanSVM.Verify.DslPdaQuery

Declarative `Query`-level and `VerifiedHandler`-compatible PDA check combinator (`lean-svm#128` `#19`):
- `VerifiedPdaCheck` with exact `ok_iff`, `err_iff`, and `ok_frame` (`MemStackOr` + metadata preservation).
- `slotCursor_keyPtr_above` & `VerifiedPdaCheck.ptrsAbove_slotCursor`: automatic pointer discharge on `TxSlotBundle`.
- `runUpdateWithPda`, `modelWithPda`, and `verifySlots_withPda`: direct `Query.Update` / `VerifiedHandler` composition.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaQuery

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler

/-! ### 1. `VerifiedPdaCheck` Combinator & Exact `iff` Soundness -/

structure VerifiedPdaCheck (ι : Type) where
  spec     : PdaSeedSpec ι
  expected : Query.Key ι
  err      : UInt64 := Err.invalidSeeds

namespace VerifiedPdaCheck
variable {ι : Type}

def matchesPda (chk : VerifiedPdaCheck ι) (x : Query.Inputs ι) : Bool :=
  pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x)

def eval (chk : VerifiedPdaCheck ι) (x : Query.Inputs ι) : Except UInt64 Unit :=
  if chk.matchesPda x then .ok () else .error chk.err

def bounded (chk : VerifiedPdaCheck ι) (x : Query.Inputs ι) : Prop :=
  chk.spec.fits x ∧ chk.expected.fits x

def ptrsAbove (chk : VerifiedPdaCheck ι) (p : Query.Cursor ι) (sp : UInt64) : Prop :=
  chk.spec.ptrsAbove p sp ∧ sp.toNat ≤ (chk.expected.ptr p).toNat ∧ (chk.expected.ptr p).toNat + 32 ≤ 2 ^ 64

@[inline] def run (chk : VerifiedPdaCheck ι) (p : Query.Cursor ι) : SolanaM Unit :=
  requirePdaMatches chk.spec chk.expected p chk.err

theorem ok_iff {l : Nat} (chk : VerifiedPdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 112 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .ok () s') ↔ chk.matchesPda x = true := by
  obtain ⟨s', hRun, _, _, _, _⟩ :=
    requirePdaMatches_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change (∃ t, requirePdaMatches chk.spec chk.expected p chk.err s = .ok () t) ↔ _
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

theorem err_iff {l : Nat} (chk : VerifiedPdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 112 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .err chk.err s') ↔ chk.matchesPda x = false := by
  obtain ⟨s', hRun, _, _, _, _⟩ :=
    requirePdaMatches_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change (∃ t, requirePdaMatches chk.spec chk.expected p chk.err s = .err chk.err t) ↔ _
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

theorem ok_frame {l : Nat} (chk : VerifiedPdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s s' : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 112 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hOk : chk.run p s = .ok () s') :
    chk.matchesPda x = true ∧ MemStackOr s s' (fun _ => False) ∧
    SameMeta s s' ∧ s'.stackSp = s.stackSp - 112 := by
  obtain ⟨t, hRun, hFrame, hMeta, hSp, _⟩ :=
    requirePdaMatches_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change requirePdaMatches chk.spec chk.expected p chk.err s = .ok () s' at hOk
  rw [hRun] at hOk
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    rw [hM'] at hOk
    cases hOk
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    rw [hM'] at hOk
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hOk
    exact ⟨rfl, hFrame, hMeta, hSp⟩

end VerifiedPdaCheck

/-! ### 2. `TxSlotBundle` Cursor Bridge & `VerifiedHandler` Composition -/

theorem slotCursor_keyPtr_above {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    (k : Query.Key ι) (hFit : k.fits (Query.inputs c ms sg ix pid index)) :
    STACK_MEM_HI.toNat ≤ (k.ptr (Query.slotCursor b index)).toNat ∧
    (k.ptr (Query.slotCursor b index)).toNat + 32 ≤ 2 ^ 64 := by
  have hStackAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  cases k with
  | program =>
    have hBound := b.validInput.noWrap
    have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
      b.validInput.accPtr_toNat (Nat.le_refl _)
    have hIxLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
    have hIxPtr : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
      change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
      rw [u64_add_toNat_noWrap (by omega), h8]
    have hProg : b.progIdPtr.toNat = b.ixSlice.ptr.toNat + ix.size := by
      change (b.ixSlice.ptr + UInt64.ofNat ix.size).toNat = _
      rw [u64_add_toNat_noWrap (by omega), hIxLen]
    change STACK_MEM_HI.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 ≤ 2 ^ 64
    omega
  | account i =>
    have hf := slotFacts b (index i).isLt (full i)
    have hFits := hf.fits
    have hAbove := hf.above
    have hKp : (AccountView.keyPtr (b.slotPtr (index i))).toNat = (b.slotPtr (index i)).toNat + 8 := by
      change (b.slotPtr (index i) + 8).toNat = _
      rw [u64_add_toNat_noWrap (by omega), h8]
    change STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (b.slotPtr (index i))).toNat ∧
      (AccountView.keyPtr (b.slotPtr (index i))).toNat + 32 ≤ 2 ^ 64
    omega
  | owner i =>
    have hf := slotFacts b (index i).isLt (full i)
    have hFits := hf.fits
    have hAbove := hf.above
    have hOp : (AccountView.ownerPtr (b.slotPtr (index i))).toNat = (b.slotPtr (index i)).toNat + 40 := by
      change (b.slotPtr (index i) + 40).toNat = _
      rw [u64_add_toNat_noWrap (by omega), h40]
    change STACK_MEM_HI.toNat ≤ (AccountView.ownerPtr (b.slotPtr (index i))).toNat ∧
      (AccountView.ownerPtr (b.slotPtr (index i))).toNat + 32 ≤ 2 ^ 64
    omega
  | field i off =>
    have hf := slotFacts b (index i).isLt (full i)
    have hA1 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i))).toNat := hf.dataSpan.1
    have hA2 : (AccountView.dataPtr (b.slotPtr (index i))).toNat +
        (UInt64.ofNat (b.acct (index i)).data.size).toNat < 2 ^ 64 := hf.dataSpan.2
    have hFit' : off.toNat + 32 ≤ (UInt64.ofNat (b.acct (index i)).data.size).toNat := hFit
    have hFp : (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat =
        (AccountView.dataPtr (b.slotPtr (index i))).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    change STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat ∧
      (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat + 32 ≤ 2 ^ 64
    omega

theorem VerifiedPdaCheck.ptrsAbove_slotCursor {ι : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (chk : VerifiedPdaCheck ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {sp : UInt64} (hSpHi : sp.toNat ≤ STACK_MEM_HI.toNat)
    (hBnd : chk.bounded (Query.inputs c ms sg ix pid index)) :
    chk.ptrsAbove (Query.slotCursor b index) sp := by
  dsimp only [VerifiedPdaCheck.bounded, PdaSeedSpec.fits] at hBnd
  have lift : ∀ (k : Query.Key ι), k.fits (Query.inputs c ms sg ix pid index) →
      sp.toNat ≤ (k.ptr (Query.slotCursor b index)).toNat ∧
      (k.ptr (Query.slotCursor b index)).toNat + 32 ≤ 2 ^ 64 := fun k hk => by
    obtain ⟨h1, h2⟩ := slotCursor_keyPtr_above b index full k hk
    exact ⟨Nat.le_trans hSpHi h1, h2⟩
  refine ⟨⟨lift chk.spec.prog hBnd.1.1, ?_, ?_⟩, lift chk.expected hBnd.2⟩
  · cases h1 : chk.spec.seed1 with
    | none => trivial
    | some k => exact lift k (by simpa [h1] using hBnd.1.2.1)
  · cases h2 : chk.spec.seed2 with
    | none => trivial
    | some k => exact lift k (by simpa [h2] using hBnd.1.2.2)

@[inline] def runUpdateWithPda {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheck ι) (u : Query.Update ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit := do
  chk.run p
  u.run clock p

def modelWithPda {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheck ι) (u : Query.Update ι len α β)
    (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  guardContract (chk.matchesPda x) (u.model x slot)

open Contract in
theorem verifySlots_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheck ι) (u : Query.Update ι len α β)
    (safe : u.Safe) (bound : u.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 112 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0)
    {clock : SolanaM UInt64} {prog : SolanaM Unit}
    (time : ∀ s1, MemStackOr b.sPre s1 (fun _ => False) → s1.stackSp = sp - 112 →
      SameMeta b.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = runUpdateWithPda chk u clock (Query.slotCursor b index) st) :
    let i := index u.target
    let x := Query.inputs c ms sg ix pid index
    Verified (modelWithPda chk u x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { b.sPre with stackSp := sp } prog (dirtyData b [i])
      (fun t => chk.matchesPda x = true ∧ u.Written x slot (b.dataPtr i) b.sPre t) := by
  let i := index u.target
  let x := Query.inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor b index) st :=
    Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs : chk.ptrsAbove (Query.slotCursor b index) st.stackSp :=
    chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd
  obtain ⟨s1, hPdaRun, hFrame1, hMeta1, hSp1, _⟩ :=
    requirePdaMatches_exec chk.spec chk.expected chk.err hDec0 hPdaBnd hRoom hAlign hPtrs
  have hRunEq : prog st = (chk.run (Query.slotCursor b index) >>= fun _ =>
      u.run clock (Query.slotCursor b index)) st := route
  cases hM : chk.matchesPda x with
  | false =>
    have hDis : ¬ (modelWithPda chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      simp [modelWithPda, guardContract, Contract.Enabled, hM]
    refine ⟨?_, fun h => False.elim (hDis h)⟩
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    have hErr : prog st = .err chk.err s1 := by
      rw [hRunEq]
      simp only [Bind.bind, SolanaM.bind, VerifiedPdaCheck.run, hPdaRun, hM']
      rfl
    rw [hErr]
    exact .err hDis
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    have hOk1 : chk.run (Query.slotCursor b index) st = .ok () s1 := by
      change requirePdaMatches chk.spec chk.expected (Query.slotCursor b index) chk.err st = .ok () s1
      rw [hPdaRun, hM']
      rfl
    have hProgStep : prog st = u.run clock (Query.slotCursor b index) s1 := by
      rw [hRunEq]
      simp only [Bind.bind, SolanaM.bind, hOk1]
    obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
    have hSpLe : s1.stackSp.toNat ≤ st.stackSp.toNat := by
      rw [hSp1]
      have h112 : 112 ≤ sp.toNat := Nat.le_trans (Nat.le_add_left 112 STACK_MEM_LO.toNat) hRoom.1
      rw [UInt64.toNat_sub_of_le sp 112 (UInt64.le_iff_toNat_le.mpr h112)]
      change sp.toNat - 112 ≤ sp.toNat
      omega
    have hTimePre : TxExecState (fun _ => False) (chk.run (Query.slotCursor b index) >>= fun _ => clock)
        st slot w :=
      { run := by simp only [Bind.bind, SolanaM.bind, hOk1, hTime.run]
        mem := fun a ha => (hTime.mem a ha).trans (hFrame1 a ha)
        spGe := Nat.le_trans hTime.spGe hSpLe
        slotEq := hTime.slotEq.trans hMeta1.1
        clockUnixTs := hTime.clockUnixTs.trans hMeta1.2.1
        clockEpoch := hTime.clockEpoch.trans hMeta1.2.2.1 }
    have hPerf : Query.Update.Performs (prog st) w (b.dataPtr i) (u.eval x slot) := by
      rw [hProgStep]
      exact u.performs bound (p := Query.slotCursor b index) (x := x) b.ixSlice_len_toNat
        (Query.decodeSlots b index full hFrame1) hTime.run
    have hModEq : (modelWithPda chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
        (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      simp [modelWithPda, guardContract, Contract.Enabled, Contract.apply, hM]
    have hAppEq : (modelWithPda chk u x slot).apply c.acctOrEmpty =
        (u.model x slot).apply c.acctOrEmpty := by
      simp [modelWithPda, guardContract, Contract.apply]
    cases hEv : u.eval x slot with
    | error e =>
      rw [hEv] at hPerf
      obtain ⟨t, hErr⟩ := hPerf
      have hDisU : ¬ (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
        simp [Query.Update.model, Query.Update.contract, hEv, Contract.Enabled]
      have hDis : ¬ (modelWithPda chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
        fun h => hDisU (hModEq.mp h)
      refine ⟨?_, fun h => False.elim (hDis h)⟩
      rw [hErr]
      exact .err hDis
    | ok fs =>
      rw [hEv] at hPerf
      obtain ⟨ev, ok⟩ := hPerf
      obtain ⟨wr, own, fit⟩ := safe x slot fs hEv
      have run := run_words (b := b) (i := i) (fields := fun _ => fs) (finish := fun _ => ev.emit)
        (full _) fit hTimePre (fwd_log64 ..)
      have done := CheckedDispatch.bind_ok (f := fun _ => wordStores (b.dataPtr i) fs ev.emit) hTimePre.run
      have exec : TxExecState (dirtyData b [i]) prog st () _ :=
        { run with run := ok.trans (done.symm.trans run.run) }
      have bytes := encode_words (s := ⟨pid, ms, sg⟩) (b := b) (i := i) (fields := fs)
        (full _) fit hTimePre.mem exec.mem rfl
      have hEn : (modelWithPda chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
        hModEq.mpr (by
          rw [Query.Update.model, hEv]
          exact words_enabled wr own fit)
      refine ⟨?_, fun _ => ⟨(), _, exec, hM, fs, w, hEv, hTimePre.mem, rfl⟩⟩
      rw [show prog _ = _ from exec.run]
      exact .ok hEn (by rwa [hAppEq, Query.Update.model, hEv])

end LeanSVM.Verify.DslPdaQuery

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaQuery."
