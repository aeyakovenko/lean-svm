import LeanSVM.Verify.DslPdaExtCore
import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaExt

PDA check prefix combinators in front of ANY `SolanaM`, Update, Close, Silent Close, Create,
and CPI handler (`aeyakovenko/lean-svm#137`):
1. **Generic `runWithPda` prefix combinator**:
   - `runWithPda_exec`, `runWithPda_ok_elim`, `runWithPda_reject_before_mutation`, `runWithPda_validates`.
2. **First-class handler combinators**:
   - `runUpdateWithPdaExt` / `verifySlots_withPdaExt` (`Query.Update`)
   - `runCloseWithPda` / `verify_close_withPda` (`VerifiedCloseHandler`)
   - `runCloseSilentWithPda` / `verify_close_silent_withPda` (`VerifiedCloseHandlerSilent`)
   - `runCreateWithPda` / `backward_ok_create_withPda` / `create_withPda_rejects_mismatch` (`VerifiedCreateHandler`)
   - `runCpiWithPda` / `verify_cpi_local_withPda` / `verify_cpi_withPda` (`VerifiedCpiHandler2`)
   - `runCpiEffectWithPda` / `backward_ok_cpiEffect_withPda` / `verify_cpiEffect_none_withPda`
     (`VerifiedCpiEffectHandler`)
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslCloseSilent
open LeanSVM.Verify.DslLifecycle LeanSVM.Verify.DslCpiEffect

private theorem wordStores_eq_local (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit) (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons f rest ih => exact ih (w.writeU64 (p + f.1) f.2)

private theorem slotCursor_ixPtr_above {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (off : UInt64) (w : Nat) (hFit : off.toNat + w ≤ ix.size) :
    STACK_MEM_HI.toNat ≤ (b.ixSlice.ptr + off).toNat ∧ (b.ixSlice.ptr + off).toNat + w ≤ 2 ^ 64 := by
  have hStackAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hBound := b.validInput.noWrap
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl _)
  have hIxLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIxPtr : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
    change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), h8]
  have hOff : (b.ixSlice.ptr + off).toNat = b.ixSlice.ptr.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  omega

private theorem slotCursor_fieldPtr_above {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    (i : ι) (off : UInt64) (w : Nat) (hFit : Query.Fits (Query.inputs c ms sg ix pid index) i off w) :
    STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat ∧
    (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat + w ≤ 2 ^ 64 := by
  have hf := slotFacts b (index i).isLt (full i)
  have hA1 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i))).toNat := hf.dataSpan.1
  have hA2 : (AccountView.dataPtr (b.slotPtr (index i))).toNat +
      (UInt64.ofNat (b.acct (index i)).data.size).toNat < 2 ^ 64 := hf.dataSpan.2
  have hFit' : off.toNat + w ≤ (UInt64.ofNat (b.acct (index i)).data.size).toNat := hFit
  have hFp : (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat =
      (AccountView.dataPtr (b.slotPtr (index i))).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  omega

theorem VerifiedPdaCheckExt.ptrsAbove_slotCursor {ι : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (chk : VerifiedPdaCheckExt ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {sp : UInt64} (hSpHi : sp.toNat ≤ STACK_MEM_HI.toNat)
    (hBnd : chk.bounded (Query.inputs c ms sg ix pid index)) :
    chk.ptrsAbove (Query.slotCursor b index) sp := by
  dsimp only [VerifiedPdaCheckExt.bounded, PdaSeedSpecExt.fits] at hBnd
  have liftKey : ∀ (k : Query.Key ι), k.fits (Query.inputs c ms sg ix pid index) →
      sp.toNat ≤ (k.ptr (Query.slotCursor b index)).toNat ∧
      (k.ptr (Query.slotCursor b index)).toNat + 32 ≤ 2 ^ 64 := fun k hk => by
    obtain ⟨h1, h2⟩ := slotCursor_keyPtr_above b index full k hk
    exact ⟨Nat.le_trans hSpHi h1, h2⟩
  have liftItem : ∀ (it : PdaSeedItem ι), it.fits (Query.inputs c ms sg ix pid index) →
      it.ptrAbove (Query.slotCursor b index) sp := fun it hit => by
    cases it with
    | none => trivial
    | key k => exact liftKey k hit
    | u64Ix off =>
      obtain ⟨h1, h2⟩ := slotCursor_ixPtr_above b off 8 (b.ixSlice_len_toNat ▸ hit)
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
    | u64Field i off =>
      obtain ⟨h1, h2⟩ := slotCursor_fieldPtr_above b index full i off 8 hit
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
    | u64Const _ => trivial
  have liftBump : chk.spec.bump.ptrAbove (Query.slotCursor b index) sp := by
    cases hBm : chk.spec.bump with
    | const _ => trivial
    | ix off =>
      have hFit : off.toNat + 1 ≤ ix.size := by
        have h0 : off.toNat + 1 ≤ (UInt64.ofNat ix.size).toNat := by
          simpa [hBm, PdaBump.fits, Query.inputs] using hBnd.1.2.2.2.2
        exact b.ixSlice_len_toNat ▸ h0
      obtain ⟨h1, h2⟩ := slotCursor_ixPtr_above b off 1 hFit
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
    | field i off =>
      obtain ⟨h1, h2⟩ := slotCursor_fieldPtr_above b index full i off 1
        (by simpa [hBm, PdaBump.fits] using hBnd.1.2.2.2.2)
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
  exact ⟨⟨liftKey chk.spec.prog hBnd.1.1, liftItem chk.spec.seed1 hBnd.1.2.1,
    liftItem chk.spec.seed2 hBnd.1.2.2.1, liftItem chk.spec.seed3 hBnd.1.2.2.2.1, liftBump⟩,
    liftKey chk.expected hBnd.2⟩

/-! ### 1. Generic `runWithPda` Prefix Combinator -/

/-- Generic PDA-prefix combinator: verifies `chk` BEFORE executing ANY continuation `body`. -/
@[inline] def runWithPda {ι α : Type} (chk : VerifiedPdaCheckExt ι)
    (body : Query.Cursor ι → SolanaM α) (p : Query.Cursor ι) : SolanaM α := do
  chk.run p
  body p

/-- Exact execution reduction for `runWithPda` before ANY `SolanaM` body:
    rejects before invoking `body` on mismatch, or steps to `body p s1` with `MemStackOr` + `SameMeta`. -/
theorem runWithPda_exec {ι α : Type} {l : Nat} (chk : VerifiedPdaCheckExt ι)
    (body : Query.Cursor ι → SolanaM α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    ∃ s1 : SvmState,
      runWithPda chk body p s = (if chk.matchesPda x then body p s1 else .err chk.err s1) ∧
      MemStackOr s s1 (fun _ => False) ∧ SameMeta s s1 ∧ s1.stackSp = s.stackSp - 144 ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s1.mem a = s.mem a := by
  obtain ⟨s1, hRun, hFrame, hMeta, hSp, hAbove⟩ :=
    requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  refine ⟨s1, ?_, hFrame, hMeta, hSp, hAbove⟩
  unfold runWithPda VerifiedPdaCheckExt.run
  simp only [Bind.bind, SolanaM.bind, hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

/-- Backward extraction: if `runWithPda chk body p s = .ok a post`, then the PDA matched AND
    `body p` succeeded from an account-unchanged post-check state `s1`. -/
theorem runWithPda_ok_elim {ι α : Type} {l : Nat} (chk : VerifiedPdaCheckExt ι)
    (body : Query.Cursor ι → SolanaM α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s post : SvmState} {a : α}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hOk : runWithPda chk body p s = .ok a post) :
    chk.matchesPda x = true ∧
    ∃ s1 : SvmState, body p s1 = .ok a post ∧ MemStackOr s s1 (fun _ => False) ∧
      SameMeta s s1 ∧ s1.stackSp = s.stackSp - 144 := by
  obtain ⟨s1, hRun, hFrame, hMeta, hSp, _⟩ := runWithPda_exec chk body hDec hBnd hRoom hAlign hPtrs
  rw [hRun] at hOk
  cases hM : chk.matchesPda x with
  | false =>
    rw [hM] at hOk
    cases hOk
  | true =>
    rw [hM] at hOk
    exact ⟨rfl, s1, hOk, hFrame, hMeta, hSp⟩

/-- Out-of-bounds rejection for `runWithPda`: if any ix/field seed, bump, or key is out of bounds,
    `runWithPda` rejects immediately with `chk.err` at the unchanged state `s` (before `body`). -/
theorem runWithPda_oob_rejects {ι α : Type} {l : Nat} (chk : VerifiedPdaCheckExt ι)
    (body : Query.Cursor ι → SolanaM α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hOob : ¬ chk.bounded x) :
    runWithPda chk body p s = .err chk.err s := by
  unfold runWithPda
  simp only [Bind.bind, SolanaM.bind, chk.oob_rejects hDec hOob]

/-- Reject-before-mutation theorem: on PDA mismatch, `runWithPda` rejects with `chk.err`, leaves
    all non-stack memory & metadata untouched, and commits zero chain changes. -/
theorem runWithPda_reject_before_mutation {ι : Type} {l : Nat} (chk : VerifiedPdaCheckExt ι)
    (body : Query.Cursor ι → SolanaM Unit) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (c : Chain) (sc : Scope)
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hMismatch : chk.matchesPda x = false) :
    ∃ s1 : SvmState,
      runWithPda chk body p s = .err chk.err s1 ∧
      MemStackOr s s1 (fun _ => False) ∧ SameMeta s s1 ∧
      commitStep c sc (runWithPda chk body p s) = c := by
  obtain ⟨s1, hRun, hFrame, hMeta, _, _⟩ := runWithPda_exec chk body hDec hBnd hRoom hAlign hPtrs
  rw [hMismatch] at hRun
  exact ⟨s1, hRun, hFrame, hMeta, by simp [commitStep, hRun]⟩

/-- Generic `Contract.Validates` lifter: composes ANY validated body behind `chk` to validate
    `guardContract (chk.matchesPda x) a` with zero boilerplate. -/
theorem runWithPda_validates {ι : Type} {l : Nat} (chk : VerifiedPdaCheckExt ι)
    (body : Query.Cursor ι → SolanaM Unit) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    {a : Contract} {pda : Pubkey → Pubkey → Prop} {sc : Scope} {c : Chain}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hBody : ∀ s1, chk.matchesPda x = true → MemStackOr s s1 (fun _ => False) → SameMeta s s1 →
      s1.stackSp = s.stackSp - 144 → a.Validates pda sc c (body p s1)) :
    (guardContract (chk.matchesPda x) a).Validates pda sc c (runWithPda chk body p s) := by
  obtain ⟨s1, hRun, hFrame, hMeta, hSp, _⟩ := runWithPda_exec chk body hDec hBnd hRoom hAlign hPtrs
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .err fun hEn => by simp [guardContract, Contract.Enabled] at hEn
  | true =>
    simp only [↓reduceIte]
    have hV := hBody s1 hM hFrame hMeta hSp
    generalize hBRun : body p s1 = r at hV ⊢
    cases hV with
    | err hDis =>
      exact .err fun hEn => hDis hEn.2
    | ok hEn hEnc =>
      refine .ok ⟨rfl, hEn⟩ ?_
      simpa [guardContract, Contract.apply] using hEnc

/-! ### 2. First-Class Combinators: Update, Close, Silent Close, Create & CPI -/

/-- Execute a `Query.Update` behind an extended PDA check (`runWithPda`). -/
@[inline] def runUpdateWithPdaExt {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheckExt ι) (u : Query.Update ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (u.run clock) p

def modelWithPdaExt {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheckExt ι) (u : Query.Update ι len α β)
    (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  guardContract (chk.matchesPda x) (u.model x slot)

open Contract in
theorem verifySlots_withPdaExt {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (u : Query.Update ι len α β)
    (safe : u.Safe) (bound : u.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0)
    {clock : SolanaM UInt64} {prog : SolanaM Unit}
    (time : ∀ s1, MemStackOr b.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta b.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = runUpdateWithPdaExt chk u clock (Query.slotCursor b index) st) :
    let i := index u.target
    let x := Query.inputs c ms sg ix pid index
    Verified (modelWithPdaExt chk u x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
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
    requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec0 hPdaBnd hRoom hAlign hPtrs
  have hRunEq : prog st = (chk.run (Query.slotCursor b index) >>= fun _ =>
      u.run clock (Query.slotCursor b index)) st := route
  cases hM : chk.matchesPda x with
  | false =>
    have hDis : ¬ (modelWithPdaExt chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      simp [modelWithPdaExt, guardContract, Contract.Enabled, hM]
    refine ⟨?_, fun h => False.elim (hDis h)⟩
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    have hErr : prog st = .err chk.err s1 := by
      rw [hRunEq]
      simp only [Bind.bind, SolanaM.bind, VerifiedPdaCheckExt.run, hPdaRun, hM']
      rfl
    rw [hErr]
    exact .err hDis
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    have hOk1 : chk.run (Query.slotCursor b index) st = .ok () s1 := by
      change requirePdaMatchesExt chk.spec chk.expected (Query.slotCursor b index) chk.err st = .ok () s1
      rw [hPdaRun, hM']
      rfl
    have hProgStep : prog st = u.run clock (Query.slotCursor b index) s1 := by
      rw [hRunEq]
      simp only [Bind.bind, SolanaM.bind, hOk1]
    obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have hSpLe : s1.stackSp.toNat ≤ st.stackSp.toNat := by
      rw [hSp1]
      have hLo : (144 : UInt64).toNat ≤ sp.toNat :=
        h144 ▸ Nat.le_trans (Nat.le_add_left 144 STACK_MEM_LO.toNat) hRoom.1
      rw [UInt64.toNat_sub_of_le sp 144 (UInt64.le_iff_toNat_le.mpr hLo), h144]
      change sp.toNat - 144 ≤ sp.toNat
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
    have hModEq : (modelWithPdaExt chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
        (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      simp [modelWithPdaExt, guardContract, Contract.Enabled, Contract.apply, hM]
    have hAppEq : (modelWithPdaExt chk u x slot).apply c.acctOrEmpty =
        (u.model x slot).apply c.acctOrEmpty := by
      simp [modelWithPdaExt, guardContract, Contract.apply]
    cases hEv : u.eval x slot with
    | error e =>
      rw [hEv] at hPerf
      obtain ⟨t, hErr⟩ := hPerf
      have hDisU : ¬ (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
        simp [Query.Update.model, Query.Update.contract, hEv, Contract.Enabled]
      have hDis : ¬ (modelWithPdaExt chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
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
      have hEn : (modelWithPdaExt chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
        hModEq.mpr (by
          rw [Query.Update.model, hEv]
          exact words_enabled wr own fit)
      refine ⟨?_, fun _ => ⟨(), _, exec, hM, fs, w, hEv, hTimePre.mem, rfl⟩⟩
      rw [show prog _ = _ from exec.run]
      exact .ok hEn (by rwa [hAppEq, Query.Update.model, hEv])

/-! #### 2a. Close Handlers (`VerifiedCloseHandler` & `VerifiedCloseHandlerSilent`) with PDA Prefix -/

/-- Execute a `VerifiedCloseHandler` behind an extended PDA check. -/
@[inline] def runCloseWithPda {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCloseHandler ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (h.run clock) p

/-- Execute a `VerifiedCloseHandlerSilent` (zero log syscalls) behind an extended PDA check. -/
@[inline] def runCloseSilentWithPda {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCloseHandlerSilent ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (h.run clock) p

private theorem readLam_of_frame {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    {w : SvmState} (hWMem : MemStackOr b.sPre w (fun _ => False)) (k : ι) :
    AccountView.lamports (b.slotPtr (index k)) w =
      .ok ((Query.inputs c ms sg ix pid index).acct k).lamports w := by
  have info := b.slot_info (full k)
  have hdr : SpanValid (b.slotPtr (index k)) 88 := ⟨Nat.le_trans (by decide) info.1, by
    change _ + 88 < _
    omega⟩
  have eq := hWMem.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (fun _ _ => id)
  exact (fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v w) (eq.trans info.2.2.2.2.2.1))

/-- End-to-end `Contract.Validates` theorem for `VerifiedCloseHandlerSilent` behind `chk`:
    rejects before any mutation on PDA mismatch and validates `guardContract (chk.matchesPda x) (h.model x slot)`. -/
theorem verify_close_silent_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCloseHandlerSilent ι len α β)
    (safe : h.Safe) (bound : h.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0)
    {clock : SolanaM UInt64}
    (time : ∀ s1, MemStackOr b.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta b.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w) :
    let x := Query.inputs c ms sg ix pid index
    (guardContract (chk.matchesPda x) (h.model x slot)).Validates (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (runCloseSilentWithPda chk h clock (Query.slotCursor b index) { b.sPre with stackSp := sp }) := by
  let x := Query.inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor b index) st :=
    Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd
  refine runWithPda_validates chk (h.run clock) hDec0 hPdaBnd hRoom hAlign hPtrs fun s1 _ hFrame1 hMeta1 hSp1 => ?_
  obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
  have hWMem : MemStackOr b.sPre w (fun _ => False) := fun a ha => (hTime.mem a ha).trans (hFrame1 a ha)
  have hPerf := h.performs_silent bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b index full hFrame1 hIx)
    hTime.run (readLam_of_frame b index full hWMem h.target) (readLam_of_frame b index full hWMem h.dest)
  cases hEv : h.eval x slot with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨t, hErr⟩ := hPerf
    rw [hErr]
    exact .err fun hEn => by
      obtain ⟨fs, hFs⟩ := (h.toCloseModel.enabled safe index slot).mp hEn
      have hEv' : h.toCloseModel.eval x slot = .error e := hEv
      rw [hEv'] at hFs
      cases hFs
  | ok fs =>
    rw [hEv] at hPerf
    dsimp only [VerifiedCloseHandlerSilent.PerformsSilent] at hPerf
    rw [hPerf, wordStores_eq_local]
    have hOk := (h.toCloseModel.enabled safe index slot).mpr ⟨fs, hEv⟩
    obtain ⟨hNeKey, _, _, _, hFit⟩ := safe x slot fs hEv
    let t1 := Contract.writeWords (b.dataPtr (index h.target)) w fs
    have run1 := Contract.run_stores (b := b) (i := index h.target) (fields := fs) (st := w)
      (full h.target) hFit (fwd_pure t1 ())
    have enc1 := Contract.encode_words (s := ⟨pid, ms, sg⟩) (b := b) (i := index h.target) (fields := fs)
      (full h.target) hFit hWMem (MemStackOr.stack_then hWMem run1.mem) rfl
    have hEncode := Contract.encode_close (s := ⟨pid, ms, sg⟩) (b := b) (full h.target) (full h.dest)
      hNeKey enc1 (MemStackOr.stack_then hWMem run1.mem) rfl
    refine .ok hOk ?_
    change Contract.Encodes c ⟨pid, ms, sg⟩ ((h.toCloseModel.model x slot).apply c.acctOrEmpty) _
    unfold Query.Close.model
    have hEv' : h.toCloseModel.eval x slot = .ok fs := hEv
    rw [hEv']
    exact hEncode

/-- End-to-end `Contract.Validates` theorem for `VerifiedCloseHandler` (with event) behind `chk`. -/
theorem verify_close_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCloseHandler ι len α β)
    (safe : h.toClose.Safe) (bound : h.toClose.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0)
    {clock : SolanaM UInt64}
    (time : ∀ s1, MemStackOr b.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta b.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w) :
    let x := Query.inputs c ms sg ix pid index
    (guardContract (chk.matchesPda x) (h.model x slot)).Validates (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (runCloseWithPda chk h clock (Query.slotCursor b index) { b.sPre with stackSp := sp }) := by
  let x := Query.inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor b index) st :=
    Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd
  refine runWithPda_validates chk (h.run clock) hDec0 hPdaBnd hRoom hAlign hPtrs fun s1 _ hFrame1 hMeta1 hSp1 => ?_
  obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
  have hWMem : MemStackOr b.sPre w (fun _ => False) := fun a ha => (hTime.mem a ha).trans (hFrame1 a ha)
  have hPerf := h.toClose.performs bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b index full hFrame1 hIx)
    hTime.run (readLam_of_frame b index full hWMem h.target) (readLam_of_frame b index full hWMem h.dest)
  cases hEv : h.toClose.eval x slot with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨t, hErr⟩ := hPerf
    change (h.toClose.model x slot).Validates _ _ _ (h.toClose.run clock (Query.slotCursor b index) s1)
    rw [hErr]
    exact .err fun hEn => by
      obtain ⟨fs, hFs⟩ := (h.toClose.enabled safe index slot).mp hEn
      rw [hEv] at hFs
      cases hFs
  | ok fs =>
    rw [hEv] at hPerf
    obtain ⟨ev, hRun⟩ := hPerf
    change (h.toClose.model x slot).Validates _ _ _ (h.toClose.run clock (Query.slotCursor b index) s1)
    rw [hRun, wordStores_eq_local]
    have hOk := (h.toClose.enabled safe index slot).mpr ⟨fs, hEv⟩
    obtain ⟨hNeKey, _, _, _, hFit⟩ := safe x slot fs hEv
    let t1 := Contract.writeWords (b.dataPtr (index h.target)) w fs
    let t2 := (t1.writeU64 (b.slotPtr (index h.dest) + ABI.accLamportsOffset)
      ((x.acct h.dest).lamports + (x.acct h.target).lamports)).writeU64
      (b.slotPtr (index h.target) + ABI.accLamportsOffset) 0
    cases ev with
    | mk v0 v1 v2 v3 v4 =>
      change (h.toClose.model x slot).Validates _ _ _ (LeanSVM.log64 v0 v1 v2 v3 v4 t2)
      dsimp only [LeanSVM.log64]
      have run1 := Contract.run_stores (b := b) (i := index h.target) (fields := fs) (st := w)
        (full h.target) hFit (fwd_pure t1 ())
      have enc1 := Contract.encode_words (s := ⟨pid, ms, sg⟩) (b := b) (i := index h.target) (fields := fs)
        (full h.target) hFit hWMem (MemStackOr.stack_then hWMem run1.mem) rfl
      have hEncode := Contract.encode_close (s := ⟨pid, ms, sg⟩) (b := b) (full h.target) (full h.dest)
        hNeKey enc1 (MemStackOr.stack_then hWMem run1.mem) rfl
      refine .ok hOk ?_
      unfold Query.Close.model
      rw [hEv]
      exact hEncode.of_mem_eq rfl

/-! #### 2b. Create Handler (`VerifiedCreateHandler`) with PDA Prefix -/

/-- Execute a `VerifiedCreateHandler` behind an extended PDA check. -/
@[inline] def runCreateWithPda {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCreateHandler ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (h.run clock) p

/-- Backward extraction for `runCreateWithPda`: success certifies BOTH `chk.matchesPda x = true`
    AND `h.PostSpec x slot (slotCursor b index) w post` (fresh zero-size/zero-lamports target +
    System CPI + initial word writes). -/
theorem backward_ok_create_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCreateHandler ι len α β) (bound : h.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0)
    {clock : SolanaM UInt64} {post : SvmState}
    (time : ∀ s1, MemStackOr b.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta b.sPre s1 → ∃ w, clock s1 = .ok slot w)
    (hOk : runCreateWithPda chk h clock (Query.slotCursor b index) { b.sPre with stackSp := sp } = .ok () post) :
    let x := Query.inputs c ms sg ix pid index
    chk.matchesPda x = true ∧
    ∃ s1 w, MemStackOr b.sPre s1 (fun _ => False) ∧ clock s1 = .ok slot w ∧
      h.PostSpec x slot (Query.slotCursor b index) w post := by
  let x := Query.inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor b index) st :=
    Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd
  obtain ⟨hMatch, s1, hBodyOk, hFrame1, hMeta1, hSp1⟩ :=
    runWithPda_ok_elim chk (h.run clock) hDec0 hPdaBnd hRoom hAlign hPtrs hOk
  obtain ⟨w, hClock⟩ := time s1 hFrame1 hSp1 hMeta1
  have hPost := h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b index full hFrame1 hIx) hClock hBodyOk
  exact ⟨hMatch, s1, w, hFrame1, hClock, hPost⟩

/-- Reject-before-mutation for `runCreateWithPda`: mismatched PDA rejects BEFORE `createCpi` or
    any account mutation can run. -/
theorem create_withPda_rejects_mismatch {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCreateHandler ι len α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) (clock : SolanaM UInt64)
    (hMismatch : chk.matchesPda (Query.inputs c ms sg ix pid index) = false) :
    ∃ s1 : SvmState,
      runCreateWithPda chk h clock (Query.slotCursor b index) { b.sPre with stackSp := sp } = .err chk.err s1 ∧
      MemStackOr { b.sPre with stackSp := sp } s1 (fun _ => False) ∧
      SameMeta { b.sPre with stackSp := sp } s1 ∧
      commitStep c ⟨pid, ms, sg⟩
        (runCreateWithPda chk h clock (Query.slotCursor b index) { b.sPre with stackSp := sp }) = c := by
  unfold runCreateWithPda
  exact runWithPda_reject_before_mutation chk (h.run clock) c ⟨pid, ms, sg⟩
    (Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _))
    hPdaBnd hRoom hAlign (chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd) hMismatch

/-! #### 2c. CPI Handlers (`VerifiedCpiHandler2` & `VerifiedCpiEffectHandler`) with PDA Prefix -/

/-- Execute a `VerifiedCpiHandler2` behind an extended PDA check. -/
@[inline] def runCpiWithPda {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCpiHandler2 ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (h.run clock) p

/-- Execute a `VerifiedCpiEffectHandler` behind an extended PDA check. -/
@[inline] def runCpiEffectWithPda {ι α β : Type} {len : UInt64}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCpiEffectHandler ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (h.run clock) p

private theorem cpiUpdate2_run_to_mid_of_frame {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (u : Query.CpiUpdate2 ι len α β) (safe : u.Safe) (bound : u.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true) {s1 w : SvmState} {clock : SolanaM UInt64}
    (hFrame1 : MemStackOr bs.sPre s1 (fun _ => False)) (slot : UInt64)
    {v : α} {res : β} {fs₁ fs₂ : Contract.Words}
    (time : TxExecState (fun _ => False) clock s1 slot w)
    (ok : u.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂)) :
    let mid := u.midState bs index w fs₁ fs₂
    u.run clock (Query.slotCursor bs index) s1 = u.after v slot res (Query.slotCursor bs index) mid ∧
    Contract.Encodes c ⟨pid, ms, sg⟩
      ((u.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) mid := by
  obtain ⟨neKey, _, _, fit₁, _, _, fit₂⟩ := safe (Query.inputs c ms sg ix pid index) slot v res fs₁ fs₂ ok
  have hPerf := u.performs bound (x := Query.inputs c ms sg ix pid index) (p := Query.slotCursor bs index)
    bs.ixSlice_len_toNat (Query.decodeSlots bs index full hFrame1) time.run
  rw [ok] at hPerf
  have hWMem : MemStackOr bs.sPre w (fun _ => False) := fun a ha => (time.mem a ha).trans (hFrame1 a ha)
  refine ⟨hPerf.trans ((wordStores_eq_local ..).trans (wordStores_eq_local ..)), ?_⟩
  dsimp only [Query.CpiUpdate2.localModel]
  rw [ok]
  exact Query.Update2.encode_words2 (s := ⟨pid, ms, sg⟩) (b := bs) (full u.first) (full u.second)
    neKey fit₁ fit₂ hWMem rfl

/-- Local no-CPI branch validation for `VerifiedCpiHandler2` behind `chk`. -/
theorem verify_cpi_local_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCpiHandler2 ι len α β)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) {clock : SolanaM UInt64}
    (time : ∀ s1, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w)
    (after_mem : ∀ s1 w, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → TxExecState (fun _ => False) clock s1 slot w →
      ∀ v res fs₁ fs₂, h.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
        let mid := h.toCpiUpdate2.midState bs index w fs₁ fs₂
        ∃ t, h.after v slot res (Query.slotCursor bs index) mid = .ok () t ∧ t.mem = mid.mem) :
    let x := Query.inputs c ms sg ix pid index
    (guardContract (chk.matchesPda x) (h.localModel x slot)).Validates (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (runCpiWithPda chk h clock (Query.slotCursor bs index) { bs.sPre with stackSp := sp }) := by
  let x := Query.inputs c ms sg ix pid index
  let st := { bs.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor bs index) st :=
    Query.decodeSlots bs index full (MemStackOr.refl bs.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor bs index full hRoom.2 hPdaBnd
  refine runWithPda_validates chk (h.run clock) hDec0 hPdaBnd hRoom hAlign hPtrs fun s1 _ hFrame1 hMeta1 hSp1 => ?_
  obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
  change (h.toCpiUpdate2.localModel x slot).Validates _ _ _ (h.toCpiUpdate2.run clock (Query.slotCursor bs index) s1)
  cases eq : h.toCpiUpdate2.eval x slot with
  | error e =>
    obtain ⟨t, hErr⟩ := h.toCpiUpdate2.run_error bound (x := x) (p := Query.slotCursor bs index)
      bs.ixSlice_len_toNat (Query.decodeSlots bs index full hFrame1) hTime.run eq
    rw [hErr]
    exact .err fun hEn => by
      simp [Query.CpiUpdate2.localModel, Query.CpiUpdate2.localContract, eq, Contract.Enabled] at hEn
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨hRun, midEnc⟩ :=
      cpiUpdate2_run_to_mid_of_frame h.toCpiUpdate2 safe bound bs index full hFrame1 slot hTime eq
    obtain ⟨t, hAfter, hMemT⟩ := after_mem s1 w hFrame1 hSp1 hMeta1 hTime v res fs₁ fs₂ eq
    rw [hRun]
    change (h.toCpiUpdate2.localModel x slot).Validates _ _ _
      (h.after v slot res (Query.slotCursor bs index) (h.toCpiUpdate2.midState bs index w fs₁ fs₂))
    rw [hAfter]
    exact .ok ((h.toCpiUpdate2.localModel_enabled safe index slot).mpr ⟨_, eq⟩) (midEnc.of_mem_eq hMemT)

/-- Full CPI composition validation for `VerifiedCpiHandler2` behind `chk`:
    rejects before any local write or CPI on PDA mismatch, and validates
    `guardContract (chk.matchesPda x) (h.cpiModel x slot child body)` on match. -/
theorem verify_cpi_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCpiHandler2 ι len α β)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) {clock : SolanaM UInt64}
    {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (time : ∀ s1, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w)
    (after_req : ∀ s1 w, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → TxExecState (fun _ => False) clock s1 slot w →
      ∀ v res fs₁ fs₂ t, h.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
        h.after v slot res (Query.slotCursor bs index) (h.toCpiUpdate2.midState bs index w fs₁ fs₂) = .ok () t →
        (⟨pid, ms, sg⟩ : Scope).grants child pda ∧
          body.Enabled pda child ((h.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty))
    (after_ok : ∀ s1 w, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → TxExecState (fun _ => False) clock s1 slot w →
      ∀ v res fs₁ fs₂, h.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
        (⟨pid, ms, sg⟩ : Scope).grants child pda →
        body.Enabled pda child ((h.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) →
        let mid := h.toCpiUpdate2.midState bs index w fs₁ fs₂
        ∃ t, h.after v slot res (Query.slotCursor bs index) mid = .ok () t ∧
          Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ child
            (h.localModel (Query.inputs c ms sg ix pid index) slot) body mid t) :
    let x := Query.inputs c ms sg ix pid index
    (guardContract (chk.matchesPda x) (h.cpiModel x slot child body)).Validates pda ⟨pid, ms, sg⟩ c
      (runCpiWithPda chk h clock (Query.slotCursor bs index) { bs.sPre with stackSp := sp }) := by
  let x := Query.inputs c ms sg ix pid index
  let st := { bs.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor bs index) st :=
    Query.decodeSlots bs index full (MemStackOr.refl bs.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor bs index full hRoom.2 hPdaBnd
  refine runWithPda_validates chk (h.run clock) hDec0 hPdaBnd hRoom hAlign hPtrs fun s1 _ hFrame1 hMeta1 hSp1 => ?_
  obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
  change (Contract.seq (h.toCpiUpdate2.localModel x slot) (.invoke child body)).Validates pda ⟨pid, ms, sg⟩ c
    (h.toCpiUpdate2.run clock (Query.slotCursor bs index) s1)
  cases eq : h.toCpiUpdate2.eval x slot with
  | error e =>
    obtain ⟨t, hErr⟩ := h.toCpiUpdate2.run_error bound (x := x) (p := Query.slotCursor bs index)
      bs.ixSlice_len_toNat (Query.decodeSlots bs index full hFrame1) hTime.run eq
    rw [hErr]
    exact .err fun en => by
      have h1 := en.1
      simp [Query.CpiUpdate2.localModel, Query.CpiUpdate2.localContract, eq, Contract.Enabled] at h1
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨hRun, midEnc⟩ :=
      cpiUpdate2_run_to_mid_of_frame h.toCpiUpdate2 safe bound bs index full hFrame1 slot hTime eq
    rw [hRun]
    exact Contract.Validates.seq_invoke_of_runs
      (a := h.toCpiUpdate2.localModel x slot) (child := child) (body := body)
      (fun t hOk => ⟨(h.toCpiUpdate2.localModel_enabled safe index slot).mpr ⟨_, eq⟩,
        after_req s1 w hFrame1 hSp1 hMeta1 hTime v res fs₁ fs₂ t eq hOk⟩)
      fun _ grants bodyEn =>
        let ⟨t, hAfter, hSlots⟩ := after_ok s1 w hFrame1 hSp1 hMeta1 hTime v res fs₁ fs₂ eq grants bodyEn
        ⟨t, hAfter, Contract.Encodes.of_cpi_writeback midEnc bodyEn hSlots⟩

/-- Backward extraction for `runCpiEffectWithPda`: success certifies `chk.matchesPda x = true` and
    `h.toCpiHandler.PostSpec` from the post-check state. -/
theorem backward_ok_cpiEffect_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCpiEffectHandler ι len α β) (bound : h.toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) {clock : SolanaM UInt64} {post : SvmState}
    (time : ∀ s1, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → ∃ w, clock s1 = .ok slot w)
    (hOk : runCpiEffectWithPda chk h clock (Query.slotCursor bs index) { bs.sPre with stackSp := sp } = .ok () post) :
    let x := Query.inputs c ms sg ix pid index
    chk.matchesPda x = true ∧
    ∃ s1 w, MemStackOr bs.sPre s1 (fun _ => False) ∧ clock s1 = .ok slot w ∧
      h.toCpiHandler.PostSpec x slot (Query.slotCursor bs index) w post := by
  let x := Query.inputs c ms sg ix pid index
  let st := { bs.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor bs index) st :=
    Query.decodeSlots bs index full (MemStackOr.refl bs.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor bs index full hRoom.2 hPdaBnd
  obtain ⟨hMatch, s1, hBodyOk, hFrame1, hMeta1, hSp1⟩ :=
    runWithPda_ok_elim chk (h.run clock) hDec0 hPdaBnd hRoom hAlign hPtrs hOk
  obtain ⟨w, hClock⟩ := time s1 hFrame1 hSp1 hMeta1
  have hPost := h.toCpiHandler.backward_ok bound bs.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots bs index full hFrame1 hIx) hClock hBodyOk
  exact ⟨hMatch, s1, w, hFrame1, hClock, hPost⟩

/-- End-to-end `Contract.Validates` for `VerifiedCpiEffectHandler` (`.none` local branch) behind `chk`. -/
theorem verify_cpiEffect_none_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : VerifiedPdaCheckExt ι) (h : VerifiedCpiEffectHandler ι len α β) (hEff : h.effect = .none)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) {clock : SolanaM UInt64}
    (time : ∀ s1, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w) :
    let x := Query.inputs c ms sg ix pid index
    (guardContract (chk.matchesPda x) (h.model x slot c.acctOrEmpty)).Validates (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (runCpiEffectWithPda chk h clock (Query.slotCursor bs index) { bs.sPre with stackSp := sp }) := by
  dsimp only
  have hMod : h.model (Query.inputs c ms sg ix pid index) slot c.acctOrEmpty =
      h.toCpiHandler.localModel (Query.inputs c ms sg ix pid index) slot := by
    simp [VerifiedCpiEffectHandler.model, hEff, VerifiedCpiEffectHandler.localModel]
  rw [hMod]
  exact verify_cpi_local_withPda chk h.toCpiHandler safe bound bs index full hPdaBnd sp slot hRoom hAlign time
    fun _ w _ _ _ _ _ _ fs₁ fs₂ _ => ⟨h.toCpiHandler.toCpiUpdate2.midState bs index w fs₁ fs₂,
      by simp [VerifiedCpiEffectHandler.toCpiHandler, hEff, CpiEffect.toAfter], rfl⟩

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
