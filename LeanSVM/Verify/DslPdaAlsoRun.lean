import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.Hygiene

/-!
# INTERNAL: what `PdaCheck.also` runs (`lean-svm#301`)

The steps of `DslPdaAlso.lean`, which a program uses. `searchAt` does not check the bounds of the seeds.

`PdaCheck.run` takes 144 bytes of stack and never gives them back, and a handler expects that one check takes so many.
So both searches use one buffer. The `...At` forms are the existing steps in a buffer that is already there:
`writeTable_at` ties the table to `PdaSeeds.writeTable`, and `searchAt_exec` follows from the theorem about the table
and the search of `PdaSeeds.findUnchecked`.

No check stops the run between the searches. `certify --kernel-proof` follows a stack buffer within one basic block
only (`PdaWitness`), and the buffer must hold the seeds of both.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

/-- The table that `PdaSeeds.findUnchecked` writes (`PdaSeeds.writeTable`), in a buffer that is already
    there. -/
@[inline, dsl_unroll] def PdaSeeds.writeTableAt {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (buf : Ptr) :
    SolanaM Unit := do
  storeU64 buf 0 (buf + 112)
  storeU64 buf 8 4
  let (s1Ptr, s1Len) := seeds.seed1.pair p (buf + 112) (buf + 120)
  storeU64 buf 16 s1Ptr
  storeU64 buf 24 s1Len
  let (s2Ptr, s2Len) := seeds.seed2.pair p (buf + 112) (buf + 128)
  storeU64 buf 32 s2Ptr
  storeU64 buf 40 s2Len
  let (s3Ptr, s3Len) := seeds.seed3.pair p (buf + 112) (buf + 136)
  storeU64 buf 48 s3Ptr
  storeU64 buf 56 s3Len
  storeU64 buf 64 (buf + 116)
  storeU64 buf 72 1
  storeU32 buf 112 seeds.tag
  storeU8 buf 116 0
  storeU64 buf 120 seeds.seed1.constVal
  storeU64 buf 128 seeds.seed2.constVal
  storeU64 buf 136 seeds.seed3.constVal

theorem PdaSeeds.writeTable_at {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) :
    seeds.writeTable p (fun buf => buf + 116) 0 = (do
      let buf ← stackAlloc 144
      seeds.writeTableAt p buf
      return buf) := by
  funext s
  unfold PdaSeeds.writeTable PdaSeeds.writeTableAt
  simp only [Bind.bind, SolanaM.bind, show stackAlloc 144 s =
    .ok (s.stackSp - 144) { s with stackSp := s.stackSp - 144 } from rfl, storeU64, storeU32, storeU8, rawStoreU64,
    rawStoreU32, rawStoreU8]

private theorem Quiet.writeTableAt {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (buf : Ptr) :
    Quiet (seeds.writeTableAt p buf) :=
  step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ =>
  step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ =>
  step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ =>
  step (storeU64 _ _ _) fun _ => step (storeU32 _ _ _) fun _ => step (storeU8 _ _ _) fun _ =>
  step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ => storeU64 _ _ _

namespace PdaCheck
variable {ι : Type}

/-- The search of `PdaCheck.run` in a buffer that is already there, WITHOUT the bounds of the seeds. It decides nothing:
    it returns the result of the search (0 if there is an address) and whether the account has the address found. It
    leaves the bump at `+116`. -/
@[inline, dsl_unroll] def searchAt (chk : PdaCheck ι) (p : Query.Cursor ι) (buf : Ptr) : SolanaM (UInt64 × Bool) := do
  chk.toPdaSeeds.writeTableAt p buf
  let rc ← tryFindProgramAddress buf 4 (chk.prog.ptr p) (buf + 80) (buf + 116)
  let eq ← pubkeyEq (buf + 80) (AccountView.keyPtr (p.slot chk.account))
  return (rc, eq)

/-- Require both accounts at their canonical addresses and return the bump of the first. -/
@[inline, dsl_unroll] def runAlso (chk other : PdaCheck ι) (p : Query.Cursor ι) : SolanaM UInt8 := do
  chk.toPdaSeeds.requireFits p chk.err
  other.toPdaSeeds.requireFits p chk.err
  let buf ← stackAlloc 144
  let first ← chk.searchAt p buf
  let bump ← loadU8 buf 116
  let second ← other.searchAt p buf
  SolanaM.require (first.1 == 0) chk.err
  SolanaM.require first.2 chk.err
  SolanaM.require (second.1 == 0) chk.err
  SolanaM.require second.2 chk.err
  return bump

private theorem run_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α}
    (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [h]

private theorem run_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {c : UInt64}
    (h : m s = .err c t) : (m >>= f) s = .err c t := by
  change SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [h]

/-- `searchAt` in the buffer `buf` that `stackAlloc` takes in `w`. The accounts are read at `s₀`. -/
private theorem searchAt_exec {l : Nat} (chk : PdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s₀ w v : SvmState} (hDec : Query.Decodes l x p s₀)
    (hKept : ∀ a : Ptr, w.stackSp.toNat ≤ a.toNat → w.mem a = s₀.mem a) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : w.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p w.stackSp) {buf : Ptr}
    (hBuf : w.stackSp - 144 = buf) (hAlloc : v = { w with stackSp := buf }) :
    ∃ (t : SvmState) (r : UInt64 × Bool), chk.searchAt p buf v = .ok r t ∧ (r.1 == 0 && r.2) = chk.matchesPda x ∧
      SameMeta w t ∧ t.stackSp = buf ∧
      (∀ a : Ptr, a.toNat < w.stackSp.toNat - 144 ∨ w.stackSp.toNat ≤ a.toNat → t.mem a = w.mem a) ∧
      (chk.matchesPda x = true → loadU8 buf 116 t = .ok (chk.bump x) t) := by
  obtain ⟨sPre, t, rc, hTab, hCall, hMeta, hSp, hOut, hNone, hSome⟩ :=
    chk.toPdaSeeds.search_exec_from hDec hKept hBnd hRoom hAlign hPtrs.1
  rw [hBuf] at hTab hCall hSp hSome
  have hTaken : stackAlloc 144 w = .ok buf v := by
    rw [hAlloc, ← hBuf]
    rfl
  have hWritten : chk.toPdaSeeds.writeTableAt p buf v = .ok () sPre := by
    rw [PdaSeeds.writeTable_at] at hTab
    have hRest := (run_ok hTaken).symm.trans hTab
    cases hTable : chk.toPdaSeeds.writeTableAt p buf v with
    | err c u => cases (run_err hTable).symm.trans hRest
    | ok _ u =>
      cases (run_ok hTable).symm.trans hRest
      rfl
  obtain ⟨eq, hIs, hEq⟩ : ∃ eq : Bool,
      eq = decide (readPubkey t (buf + 80) = readPubkey t (AccountView.keyPtr (p.slot chk.account))) ∧
        pubkeyEq (buf + 80) (AccountView.keyPtr (p.slot chk.account)) t = .ok eq t :=
    ⟨_, rfl, (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩⟩
  refine ⟨t, (rc, eq), (run_ok hWritten).trans ((run_ok hCall).trans (run_ok hEq)), ?_, hMeta, hSp, hOut, ?_⟩
  · unfold matchesPda
    generalize hF : chk.canonical x = found
    cases found with
    | none =>
      rw [hNone hF]
      rfl
    | some r =>
      obtain ⟨address, b⟩ := r
      obtain ⟨hFound, hAddr, -⟩ := hSome address b hF
      have hKey : readPubkey t (AccountView.keyPtr (p.slot chk.account)) = x.key chk.account := by
        rw [readPubkey_congr (s₂ := s₀) hPtrs.2.2 fun a ha _ =>
          have hAbove := Nat.le_trans hPtrs.2.1 ha
          (hOut a (Or.inr hAbove)).trans (hKept a hAbove)]
        exact hDec.key (.account chk.account) trivial
      have hAddr' : pubkeyToBytes (readPubkey t (buf + 80)) = address := by
        rw [← memReadBytes_32_eq_pubkeyToBytes, ← SvmState.readBytes_eq_memReadBytes, hAddr]
      rw [hFound, hIs, hKey, Option.any_some, ← hAddr']
      simp only [beq_self_eq_true, Bool.true_and]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
      exact ⟨fun h => congrArg pubkeyToBytes h, fun h => pubkeyToBytes_injective h⟩
  · intro hMatch
    obtain ⟨-, -, hBump⟩ := hSome _ _ ((chk.matchesPda_iff x).mp hMatch)
    simp only [loadU8, rawLoadU8, hBump]

private theorem require_all {α : Type} (a b c d : Bool) (err : UInt64) (r : α) (s : SvmState) :
    (SolanaM.require a err >>= fun _ => SolanaM.require b err >>= fun _ => SolanaM.require c err >>= fun _ =>
      SolanaM.require d err >>= fun _ => (pure r : SolanaM α)) s =
      if (a && b) && (c && d) then .ok r s else .err err s := by
  cases a with
  | false => rfl
  | true =>
    cases b with
    | false => rfl
    | true =>
      cases c with
      | false => rfl
      | true => cases d with
        | false => rfl
        | true => rfl

theorem runAlso_exec {l : Nat} (chk other : PdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x ∧ other.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp ∧ other.ptrsAbove p s.stackSp) :
    ∃ s' : SvmState, chk.runAlso other p s =
        (if chk.matchesPda x && other.matchesPda x then .ok (chk.bump x) s' else .err chk.err s') ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧ s'.stackSp = s.stackSp - 144 ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  obtain ⟨buf, hBuf⟩ : ∃ b : Ptr, s.stackSp - 144 = b := ⟨_, rfl⟩
  obtain ⟨v, hAlloc⟩ : ∃ v : SvmState, v = { s with stackSp := buf } := ⟨_, rfl⟩
  have hTaken : stackAlloc 144 s = .ok buf v := by
    rw [hAlloc, ← hBuf]
    rfl
  rw [hBuf]
  obtain ⟨t, ⟨rc₁, eq₁⟩, hRun₁, hIs₁, hMeta₁, hSp₁, hOut₁, hBump⟩ :=
    chk.searchAt_exec hDec (fun _ _ => rfl) hBnd.1 hRoom hAlign hPtrs.1 hBuf hAlloc
  have hAbove₁ : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a := fun a ha => hOut₁ a (Or.inr ha)
  obtain ⟨b, hLoad⟩ : ∃ b : UInt8, loadU8 buf 116 t = .ok b t := ⟨_, rfl⟩
  -- The second search runs in the same buffer, as if the first had given it back.
  obtain ⟨w, hBack⟩ : ∃ w : SvmState, w = { t with stackSp := s.stackSp } := ⟨_, rfl⟩
  have hTop : w.stackSp = s.stackSp := by rw [hBack]
  have hMem : w.mem = t.mem := by rw [hBack]
  have hAgain : t = { w with stackSp := buf } := by rw [hBack, ← hSp₁]
  have hSameMeta : SameMeta t w := by
    rw [hBack]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTopLe := hRoom.2
  rw [← hTop] at hAbove₁ hRoom hAlign hPtrs hBuf
  obtain ⟨u, ⟨rc₂, eq₂⟩, hRun₂, hIs₂, hMeta₂, hSp₂, hOut₂, -⟩ := other.searchAt_exec hDec
    (fun a ha => (congrFun hMem a).trans (hAbove₁ a ha)) hBnd.2 hRoom hAlign hPtrs.2 hBuf hAgain
  have hAbove : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → u.mem a = s.mem a := fun a ha =>
    have ha' := hTop ▸ ha
    (hOut₂ a (Or.inr ha')).trans ((congrFun hMem a).trans (hAbove₁ a ha'))
  have hRun : chk.runAlso other p s = (SolanaM.require (rc₁ == 0) chk.err >>= fun _ =>
      SolanaM.require eq₁ chk.err >>= fun _ => SolanaM.require (rc₂ == 0) chk.err >>= fun _ =>
      SolanaM.require eq₂ chk.err >>= fun _ => (pure b : SolanaM UInt8)) u :=
    (run_ok ((chk.toPdaSeeds.requireFits_eq hDec chk.err).1 hBnd.1)).trans
      ((run_ok ((other.toPdaSeeds.requireFits_eq hDec chk.err).1 hBnd.2)).trans
        ((run_ok hTaken).trans ((run_ok hRun₁).trans ((run_ok hLoad).trans (run_ok hRun₂)))))
  refine ⟨u, ?_, fun a hNot => hAbove a (Nat.le_trans hTopLe (Nat.le_of_not_lt fun hLt => hNot (Or.inl hLt))),
    (hMeta₁.trans hSameMeta).trans hMeta₂, hSp₂, hAbove⟩
  have hFound : chk.matchesPda x = true → b = chk.bump x := fun h => by
    cases hLoad.symm.trans (hBump h)
    rfl
  rw [hRun, require_all]
  simp only at hIs₁ hIs₂
  rw [hIs₁, hIs₂]
  cases hFirst : chk.matchesPda x with
  | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | true => rw [hFound hFirst]

theorem runAlso_oob {l : Nat} (chk other : PdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hOob : ¬ (chk.bounded x ∧ other.bounded x)) :
    chk.runAlso other p s = .err chk.err s := by
  by_cases hBnd : chk.bounded x
  · exact (run_ok ((chk.toPdaSeeds.requireFits_eq hDec chk.err).1 hBnd)).trans
      (run_err ((other.toPdaSeeds.requireFits_eq hDec chk.err).2 fun h => hOob ⟨hBnd, h⟩))
  · exact run_err ((chk.toPdaSeeds.requireFits_eq hDec chk.err).2 hBnd)

theorem runAlso_quiet (chk other : PdaCheck ι) (p : Query.Cursor ι) : Quiet (chk.runAlso other p) :=
  have search (c : PdaCheck ι) (buf : Ptr) : Quiet (c.searchAt p buf) :=
    .step (.writeTableAt _ _ _) fun _ => .step (.tryFind _ _ _ _ _) fun _ => .step (.pubkeyEq _ _) fun _ => .pure _
  .step (.seedsFit _ _ _) fun _ => .step (.seedsFit _ _ _) fun _ => .step (.stackAlloc _) fun _ =>
  .step (search _ _) fun _ => .step (.of_pure (PureM.loadU8 _ _)) fun _ => .step (search _ _) fun _ =>
  .step (.require _ _) fun _ => .step (.require _ _) fun _ => .step (.require _ _) fun _ =>
  .step (.require _ _) fun _ => .pure _

end PdaCheck

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
