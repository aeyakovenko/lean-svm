import LeanSVM.Verify.DslPdaGate
import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaExt

PDA check prefix combinators in front of ANY `SolanaM`, Update, Close, Silent Close and Create handler
(`aeyakovenko/lean-svm#137`). Each takes a `PdaGate`, so it accepts every kind of check: use `PdaCheck`, the one
canonical address of the seeds. The handler is a function of the checked bump, for signing or storing: write
`fun bump => createVote bump`, or `fun _ => closeVote` if it does not need the bump.
1. **Generic `runWithPda` prefix combinator**:
   - `runWithPda_exec`, `runWithPda_ok_elim`, `runWithPda_reject_before_mutation`, `runWithPda_validates`.
   - `entryWithPda`: parse the accounts, check, run the handler. Compile it with `unroll_entry`.
2. **First-class handler combinators**:
   - `runUpdateWithPdaExt` / `verifySlots_withPdaExt` (`Query.Update`)
   - `runCloseWithPda` / `verify_close_withPda` (`VerifiedCloseHandler`)
   - `runCloseSilentWithPda` / `verify_close_silent_withPda` (`VerifiedCloseHandlerSilent`)
   - `runCreateWithPda` / `create_withPda_rejects_mismatch` (`VerifiedCreateHandler`)

The CPI handlers are in `DslPdaExtCpi`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslCloseSilent
open LeanSVM.Verify.DslLifecycle

theorem wordStores_eq_local (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit) (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons f rest ih => exact ih (w.writeU64 (p + f.1) f.2)

/-! ### 1. Generic `runWithPda` Prefix Combinator -/

/-- Generic PDA-prefix combinator: verifies `chk` BEFORE executing ANY continuation `body`,
    which gets the bump of the checked address. -/
@[inline] def runWithPda {ι α : Type} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM α) (p : Query.Cursor ι) : SolanaM α := do
  let bump ← chk.run p
  body bump p

/-- Exact execution reduction for `runWithPda` before ANY `SolanaM` body:
    rejects before invoking `body` on mismatch, or steps to `body (chk.bump x) p s1` with `MemStackOr` + `SameMeta`. -/
theorem runWithPda_exec {ι α : Type} {l : Nat} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    ∃ s1 : SvmState,
      runWithPda chk body p s = (if chk.matchesPda x then body (chk.bump x) p s1 else .err chk.err s1) ∧
      MemStackOr s s1 (fun _ => False) ∧ SameMeta s s1 ∧ s1.stackSp = s.stackSp - 144 ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s1.mem a = s.mem a := by
  obtain ⟨s1, hRun, hFrame, hMeta, hSp, hAbove⟩ := chk.exec hDec hBnd hRoom hAlign hPtrs
  refine ⟨s1, ?_, hFrame, hMeta, hSp, hAbove⟩
  unfold runWithPda
  simp only [Bind.bind, SolanaM.bind, hRun]
  cases chk.matchesPda x with
  | false => rfl
  | true => rfl

/-- Backward extraction: if `runWithPda chk body p s = .ok a post`, then the PDA matched AND
    `body (chk.bump x) p` succeeded from the state `s1` after the check, which left the accounts unchanged. -/
theorem runWithPda_ok_elim {ι α : Type} {l : Nat} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s post : SvmState} {a : α}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hOk : runWithPda chk body p s = .ok a post) :
    chk.matchesPda x = true ∧
    ∃ s1 : SvmState, chk.run p s = .ok (chk.bump x) s1 ∧ body (chk.bump x) p s1 = .ok a post ∧
      MemStackOr s s1 (fun _ => False) ∧ SameMeta s s1 ∧ s1.stackSp = s.stackSp - 144 := by
  obtain ⟨s1, hRun, hFrame, hMeta, hSp, _⟩ := chk.exec hDec hBnd hRoom hAlign hPtrs
  unfold runWithPda at hOk
  simp only [Bind.bind, SolanaM.bind, hRun] at hOk
  cases hM : chk.matchesPda x with
  | false =>
    rw [hM] at hOk
    cases hOk
  | true =>
    rw [hM] at hOk hRun
    exact ⟨rfl, s1, hRun, hOk, hFrame, hMeta, hSp⟩

/-- Out-of-bounds rejection for `runWithPda`: if any ix/field seed, bump, or key is out of bounds,
    `runWithPda` rejects immediately with `chk.err` at the unchanged state `s` (before `body`). -/
theorem runWithPda_oob_rejects {ι α : Type} {l : Nat} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hOob : ¬ chk.bounded x) :
    runWithPda chk body p s = .err chk.err s := by
  unfold runWithPda
  simp only [Bind.bind, SolanaM.bind, chk.oob_rejects hDec hOob]

/-- If the check does not match, `runWithPda` fails with `chk.err` and the chain does not change. The memory outside the
    stack region and the six fields of `SameMeta` (slot, Unix time, epoch, CPI trace, caller program id, CPI handler)
    are as before. The theorem says nothing about the other fields of the state, such as the stack pointer. -/
theorem runWithPda_reject_before_mutation {ι : Type} {l : Nat} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM Unit) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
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

/-- Any validated body stays validated behind `chk`, with the PDA check added to the contract. `after` is the account
    database right after the instruction. -/
theorem runWithPda_validatesTo {ι : Type} {l : Nat} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM Unit) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    {a : Contract} {after : AccountDb} {pda : Pubkey → Pubkey → Prop} {sc : Scope} {c : Chain}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hBody : ∀ s1, chk.matchesPda x = true → MemStackOr s s1 (fun _ => False) → SameMeta s s1 →
      s1.stackSp = s.stackSp - 144 → a.ValidatesTo after pda sc c (body (chk.bump x) p s1)) :
    (guardContract (chk.matchesPda x) a).ValidatesTo after pda sc c (runWithPda chk body p s) := by
  obtain ⟨s1, hRun, hFrame, hMeta, hSp, _⟩ := runWithPda_exec chk body hDec hBnd hRoom hAlign hPtrs
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .err fun hEn => by simp [guardContract, Contract.Enabled] at hEn
  | true =>
    simp only [↓reduceIte]
    have hV := hBody s1 hM hFrame hMeta hSp
    generalize hBRun : body (chk.bump x) p s1 = r at hV ⊢
    cases hV with
    | err hDis =>
      exact .err fun hEn => hDis hEn.2
    | ok hEn hEnc =>
      exact .ok ⟨rfl, hEn⟩ hEnc

/-- `runWithPda_validatesTo` for a body whose accounts right after the instruction are what its contract computes. -/
theorem runWithPda_validates {ι : Type} {l : Nat} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM Unit) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    {a : Contract} {pda : Pubkey → Pubkey → Prop} {sc : Scope} {c : Chain}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hBody : ∀ s1, chk.matchesPda x = true → MemStackOr s s1 (fun _ => False) → SameMeta s s1 →
      s1.stackSp = s.stackSp - 144 → a.Validates pda sc c (body (chk.bump x) p s1)) :
    (guardContract (chk.matchesPda x) a).Validates pda sc c (runWithPda chk body p s) :=
  Contract.validatesTo_apply.mp (runWithPda_validatesTo chk body hDec hBnd hRoom hAlign hPtrs
    fun s1 hit frame same sp => Contract.validatesTo_apply.mpr (hBody s1 hit frame same sp))

/-- Parse the first `n` accounts, run the check, then the handler with the bump of the checked address. -/
@[inline] def entryWithPda (n : Nat) (chk : PdaGate (Fin n)) (body : UInt8 → Query.Cursor (Fin n) → SolanaM Unit)
    (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  runWithPda chk body cur

/-- The first `n` accounts are different slots of the transaction. -/
theorem prefixIndex_injective {ms : List TxAccMeta} {n : Nat} {hLen : n ≤ ms.length} {i j : Fin n}
    (h : prefixIndex n hLen i = prefixIndex n hLen j) : i = j :=
  Fin.ext (congrArg (fun k : Fin ms.length => k.val) h)

/-- On a serialized transaction, `entryWithPda` is the check and the handler on its account slots. `s` may have any
    CPI handler and any stack pointer. -/
theorem entryWithPda_route_mem {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (chk : PdaGate (Fin n)) (body : UInt8 → Query.Cursor (Fin n) → SolanaM Unit) (dupErr : UInt64)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) {s : SvmState} (hMem : s.mem = b.sPre.mem) :
    entryWithPda n chk body ACC_MEM_LO dupErr s =
      runWithPda chk body (Query.slotCursor b (prefixIndex n hLen)) s := by
  unfold entryWithPda
  rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr b hLen hNd hMem)]

/-- `entryWithPda_route_mem` in the form of the `route` argument of `verifySlots_withPdaExt`. -/
theorem entryWithPda_route {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (chk : PdaGate (Fin n)) (body : UInt8 → Query.Cursor (Fin n) → SolanaM Unit) (dupErr sp : UInt64)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) :
    entryWithPda n chk body ACC_MEM_LO dupErr { b.sPre with stackSp := sp } =
      runWithPda chk body (Query.slotCursor b (prefixIndex n hLen)) { b.sPre with stackSp := sp } :=
  entryWithPda_route_mem chk body dupErr b hLen hNd rfl

/-! ### 2. First-Class Combinators: Update, Close, Silent Close & Create -/

/-- Execute a `Query.Update` behind an extended PDA check (`runWithPda`). -/
@[inline] def runUpdateWithPdaExt {ι α β : Type} {len : UInt64}
    (chk : PdaGate ι) (u : UInt8 → Query.Update ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (fun bump => (u bump).run clock) p

def modelWithPdaExt {ι α β : Type} {len : UInt64}
    (chk : PdaGate ι) (u : UInt8 → Query.Update ι len α β)
    (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  guardContract (chk.matchesPda x) ((u (chk.bump x)).model x slot)

open Contract in
theorem verifySlots_withPdaExt {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : PdaGate ι) (u : UInt8 → Query.Update ι len α β)
    (safe : ∀ bump, (u bump).Safe) (bound : ∀ bump, (u bump).Bounded)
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
    let x := Query.inputs c ms sg ix pid index
    let i := index (u (chk.bump x)).target
    Verified (modelWithPdaExt chk u x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { b.sPre with stackSp := sp } prog (dirtyData b [i])
      (fun t => chk.matchesPda x = true ∧ (u (chk.bump x)).Written x slot (b.dataPtr i) b.sPre t) := by
  let x := Query.inputs c ms sg ix pid index
  let i := index (u (chk.bump x)).target
  let st := { b.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor b index) st :=
    Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs : chk.ptrsAbove (Query.slotCursor b index) st.stackSp :=
    chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd
  obtain ⟨s1, hPdaRun, hFrame1, hMeta1, hSp1, _⟩ := chk.exec hDec0 hPdaBnd hRoom hAlign hPtrs
  have hRunEq : prog st = (chk.run (Query.slotCursor b index) >>= fun bump =>
      (u bump).run clock (Query.slotCursor b index)) st := route
  cases hM : chk.matchesPda x with
  | false =>
    have hDis : ¬ (modelWithPdaExt chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      simp [modelWithPdaExt, guardContract, Contract.Enabled, hM]
    refine ⟨?_, fun h => False.elim (hDis h)⟩
    have hErr : prog st = .err chk.err s1 := by
      rw [hRunEq]
      simp only [Bind.bind, SolanaM.bind, hPdaRun, hM, Bool.false_eq_true, ↓reduceIte]
    rw [hErr]
    exact .err hDis
  | true =>
    have hOk1 : chk.run (Query.slotCursor b index) st = .ok (chk.bump x) s1 := by
      rw [hPdaRun, hM]
      rfl
    have hProgStep : prog st = (u (chk.bump x)).run clock (Query.slotCursor b index) s1 := by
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
    have hPerf : Query.Update.Performs (prog st) w (b.dataPtr i) ((u (chk.bump x)).eval x slot) := by
      rw [hProgStep]
      exact (u (chk.bump x)).performs (bound _) (p := Query.slotCursor b index) (x := x) b.ixSlice_len_toNat
        (Query.decodeSlots b index full hFrame1) hTime.run
    have hModEq : (modelWithPdaExt chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
        ((u (chk.bump x)).model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      simp [modelWithPdaExt, guardContract, Contract.Enabled, Contract.apply, hM]
    have hAppEq : (modelWithPdaExt chk u x slot).apply c.acctOrEmpty =
        ((u (chk.bump x)).model x slot).apply c.acctOrEmpty := by
      simp [modelWithPdaExt, guardContract, Contract.apply]
    cases hEv : (u (chk.bump x)).eval x slot with
    | error e =>
      rw [hEv] at hPerf
      obtain ⟨t, hErr⟩ := hPerf
      have hDisU : ¬ ((u (chk.bump x)).model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
        simp [Query.Update.model, Query.Update.contract, hEv, Contract.Enabled]
      have hDis : ¬ (modelWithPdaExt chk u x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
        fun h => hDisU (hModEq.mp h)
      refine ⟨?_, fun h => False.elim (hDis h)⟩
      rw [hErr]
      exact .err hDis
    | ok fs =>
      rw [hEv] at hPerf
      obtain ⟨ev, ok⟩ := hPerf
      obtain ⟨wr, own, fit⟩ := (safe _) x slot fs hEv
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
    (chk : PdaGate ι) (h : UInt8 → VerifiedCloseHandler ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (fun bump => (h bump).run clock) p

/-- Execute a `VerifiedCloseHandlerSilent` (zero log syscalls) behind an extended PDA check. -/
@[inline] def runCloseSilentWithPda {ι α β : Type} {len : UInt64}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCloseHandlerSilent ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (fun bump => (h bump).run clock) p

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

/-- End-to-end `ValidatesTo` theorem for `VerifiedCloseHandlerSilent` behind `chk`: rejects before any mutation on PDA
    mismatch and validates `guardContract (chk.matchesPda x) ((h (chk.bump x)).model x slot)`. -/
theorem verify_close_silent_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCloseHandlerSilent ι len α β)
    (safe : ∀ bump, (h bump).Safe) (bound : ∀ bump, (h bump).Bounded)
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
    (guardContract (chk.matchesPda x) ((h (chk.bump x)).model x slot)).ValidatesTo
      ((h (chk.bump x)).after x slot c.acctOrEmpty) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (runCloseSilentWithPda chk h clock (Query.slotCursor b index) { b.sPre with stackSp := sp }) := by
  let x := Query.inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor b index) st :=
    Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd
  refine runWithPda_validatesTo chk (fun bump => (h bump).run clock) hDec0 hPdaBnd hRoom hAlign hPtrs
    fun s1 _ hFrame1 hMeta1 hSp1 => ?_
  change ((h (chk.bump x)).model x slot).ValidatesTo ((h (chk.bump x)).after x slot c.acctOrEmpty) _ _ _
    ((h (chk.bump x)).run clock (Query.slotCursor b index) s1)
  have safe := safe (chk.bump x)
  have bound := bound (chk.bump x)
  generalize h (chk.bump x) = h at safe bound ⊢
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
      have hFs := (h.toCloseModel.enabled safe index slot).mp hEn
      have hEv' : h.toCloseModel.eval x slot = .error e := hEv
      rw [hEv'] at hFs
      cases hFs
  | ok =>
    rw [hEv] at hPerf
    dsimp only [VerifiedCloseHandlerSilent.PerformsSilent] at hPerf
    rw [hPerf]
    have hEv' : h.toCloseModel.eval x slot = .ok () := hEv
    obtain ⟨hNeKey, _, _, _⟩ := safe x slot hEv'
    refine .ok ((h.toCloseModel.enabled safe index slot).mpr hEv') ?_
    unfold VerifiedCloseHandlerSilent.after Query.Close.after Query.Close.model
    rw [hEv']
    exact Contract.encode_closed_entry (s := ⟨pid, ms, sg⟩) (b := b) (full h.target) (full h.dest) hNeKey hWMem rfl

/-- End-to-end `ValidatesTo` theorem for `VerifiedCloseHandler` (with event) behind `chk`. -/
theorem verify_close_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCloseHandler ι len α β)
    (safe : ∀ bump, (h bump).toClose.Safe) (bound : ∀ bump, (h bump).toClose.Bounded)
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
    (guardContract (chk.matchesPda x) ((h (chk.bump x)).model x slot)).ValidatesTo
      ((h (chk.bump x)).after x slot c.acctOrEmpty) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (runCloseWithPda chk h clock (Query.slotCursor b index) { b.sPre with stackSp := sp }) := by
  let x := Query.inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor b index) st :=
    Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd
  refine runWithPda_validatesTo chk (fun bump => (h bump).run clock) hDec0 hPdaBnd hRoom hAlign hPtrs
    fun s1 _ hFrame1 hMeta1 hSp1 => ?_
  change ((h (chk.bump x)).model x slot).ValidatesTo ((h (chk.bump x)).after x slot c.acctOrEmpty) _ _ _
    ((h (chk.bump x)).run clock (Query.slotCursor b index) s1)
  have safe := safe (chk.bump x)
  have bound := bound (chk.bump x)
  generalize h (chk.bump x) = h at safe bound ⊢
  obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
  have hWMem : MemStackOr b.sPre w (fun _ => False) := fun a ha => (hTime.mem a ha).trans (hFrame1 a ha)
  have hPerf := h.toClose.performs bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b index full hFrame1 hIx)
    hTime.run (readLam_of_frame b index full hWMem h.target) (readLam_of_frame b index full hWMem h.dest)
  cases hEv : h.toClose.eval x slot with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨t, hErr⟩ := hPerf
    change (h.toClose.model x slot).ValidatesTo _ _ _ _ (h.toClose.run clock (Query.slotCursor b index) s1)
    rw [hErr]
    exact .err fun hEn => by
      have hFs := (h.toClose.enabled safe index slot).mp hEn
      rw [hEv] at hFs
      cases hFs
  | ok =>
    rw [hEv] at hPerf
    obtain ⟨ev, hRun⟩ := hPerf
    obtain ⟨hNeKey, _, _, _⟩ := safe x slot hEv
    obtain ⟨tL, hLog, hMemL⟩ := Contract.logged ev.id ev.a ev.b ev.c ev.d (Contract.closedState
      (b.slotPtr (index h.target)) (b.slotPtr (index h.dest))
      ((x.acct h.dest).lamports + (x.acct h.target).lamports) w)
    have hOut : h.toClose.run clock (Query.slotCursor b index) s1 = .ok () tL := by
      rw [hRun]
      unfold Query.Close.tail
      rw [CheckedDispatch.bind_ok (Query.Close.release_run _ _ _ w)]
      exact hLog.run
    change (h.toClose.model x slot).ValidatesTo _ _ _ _ (h.toClose.run clock (Query.slotCursor b index) s1)
    rw [hOut]
    refine .ok ((h.toClose.enabled safe index slot).mpr hEv) ?_
    unfold VerifiedCloseHandler.after Query.Close.after Query.Close.model
    rw [hEv]
    exact Contract.encode_closed_entry (s := ⟨pid, ms, sg⟩) (b := b) (full h.target) (full h.dest) hNeKey hWMem hMemL

/-! #### 2b. Create Handler (`VerifiedCreateHandler`) with PDA Prefix -/

/-- Execute a `VerifiedCreateHandler` behind an extended PDA check. -/
@[inline] def runCreateWithPda {ι α β : Type} {len : UInt64}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCreateHandler ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (fun bump => (h bump).run clock) p

/-- Reject-before-mutation for `runCreateWithPda`: mismatched PDA rejects BEFORE `createCpi` or
    any account mutation can run. -/
theorem create_withPda_rejects_mismatch {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCreateHandler ι len α β)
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
  exact runWithPda_reject_before_mutation chk (fun bump => (h bump).run clock) c ⟨pid, ms, sg⟩
    (Query.decodeSlots b index full (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _))
    hPdaBnd hRoom hAlign (chk.ptrsAbove_slotCursor b index full hRoom.2 hPdaBnd) hMismatch

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
