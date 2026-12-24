import LeanSVM.Verify.DslMultiWrite

/-!
Conditional and joined writes for the `fields` of a handler, and a conditional `Scalar`: `condWrites`, `whenWrites`,
`appendWrites`, `condScalar`, with what they write (`words`), and when that fits into the account (`Contract.Fits`).
-/
namespace LeanSVM.Verify.DslBranch
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite

theorem wordStores_append (p : Ptr) (ws₁ ws₂ : Contract.Words) (done : SolanaM Unit) :
    wordStores p (ws₁ ++ ws₂) done = wordStores p ws₁ (wordStores p ws₂ done) := by
  induction ws₁ with
  | nil => rfl
  | cons f rest ih => simp only [List.cons_append, wordStores, ih]
theorem writeWords_append (p : Ptr) (st : SvmState) (ws₁ ws₂ : Contract.Words) :
    Contract.writeWords p st (ws₁ ++ ws₂) =
      Contract.writeWords p (Contract.writeWords p st ws₁) ws₂ := by
  induction ws₁ generalizing st with
  | nil => rfl
  | cons f rest ih => exact ih _
/-- Conditional write batch: compiles to `if c then wTrue.emit ... else wFalse.emit ...`
    with zero heap allocation and exact `words` semantics. -/
@[inline] def condWrites (c : Bool) (wTrue wFalse : LeanSVM.Writes) : LeanSVM.Writes :=
  ⟨if c then wTrue.words else wFalse.words,
   fun p done => if c then wTrue.emit p done else wFalse.emit p done,
   fun p done => by
     cases c
     · exact wFalse.valid p done
     · exact wTrue.valid p done⟩
/-- Guarded write batch: emits `w` when `c = true` and performs no stores when `c = false`. -/
@[inline] def whenWrites (c : Bool) (w : LeanSVM.Writes) : LeanSVM.Writes := condWrites c w Writes.nil
/-- Sequential composition of two write batches (e.g. common fields followed by a branch). -/
@[inline] def appendWrites (w₁ w₂ : LeanSVM.Writes) : LeanSVM.Writes :=
  ⟨w₁.words ++ w₂.words, fun p done => w₁.emit p (w₂.emit p done),
   fun p done => by rw [w₁.valid, w₂.valid, wordStores_append]⟩
/-- Conditional checked scalar computation compiling directly to `if c then ... else ...`. -/
@[inline] def condScalar {β : Type} (c : Bool) (sTrue sFalse : Scalar β) : Scalar β :=
  ⟨if c then sTrue.run else sFalse.run, if c then sTrue.eval else sFalse.eval,
   fun s => by
     cases c
     · exact sFalse.valid s
     · exact sTrue.valid s⟩

@[simp] theorem condWrites_words_true (wT wF : LeanSVM.Writes) :
    (condWrites true wT wF).words = wT.words := rfl
@[simp] theorem condWrites_words_false (wT wF : LeanSVM.Writes) :
    (condWrites false wT wF).words = wF.words := rfl
@[simp] theorem condWrites_emit_true (wT wF : LeanSVM.Writes) (p : Ptr) (done : SolanaM Unit) :
    (condWrites true wT wF).emit p done = wT.emit p done := rfl
@[simp] theorem condWrites_emit_false (wT wF : LeanSVM.Writes) (p : Ptr) (done : SolanaM Unit) :
    (condWrites false wT wF).emit p done = wF.emit p done := rfl
@[simp] theorem whenWrites_words_true (w : LeanSVM.Writes) :
    (whenWrites true w).words = w.words := rfl
@[simp] theorem whenWrites_words_false (w : LeanSVM.Writes) :
    (whenWrites false w).words = [] := rfl
@[simp] theorem appendWrites_words (w₁ w₂ : LeanSVM.Writes) :
    (appendWrites w₁ w₂).words = w₁.words ++ w₂.words := rfl
@[simp] theorem condScalar_eval_true {β : Type} (sT sF : Scalar β) :
    (condScalar true sT sF).eval = sT.eval := rfl
@[simp] theorem condScalar_eval_false {β : Type} (sT sF : Scalar β) :
    (condScalar false sT sF).eval = sF.eval := rfl

theorem condWrites_fits {n : Nat} {c : Bool} {wT wF : LeanSVM.Writes}
    (hT : c = true → Contract.Fits n wT.words) (hF : c = false → Contract.Fits n wF.words) :
    Contract.Fits n (condWrites c wT wF).words := by
  cases c
  · exact hF rfl
  · exact hT rfl
theorem whenWrites_fits {n : Nat} {c : Bool} {w : LeanSVM.Writes}
    (hW : c = true → Contract.Fits n w.words) : Contract.Fits n (whenWrites c w).words :=
  condWrites_fits hW (fun _ _ hm => nomatch hm)
theorem appendWrites_fits {n : Nat} {w₁ w₂ : LeanSVM.Writes}
    (h₁ : Contract.Fits n w₁.words) (h₂ : Contract.Fits n w₂.words) :
    Contract.Fits n (appendWrites w₁ w₂).words := fun f hf =>
  (List.mem_append.mp hf).elim (h₁ f) (h₂ f)
theorem words_apply_append (k : Pubkey) (ws₁ ws₂ : Contract.Words) (db : AccountDb) :
    (Contract.words k (ws₁ ++ ws₂)).apply db =
      (Contract.words k ws₂).apply ((Contract.words k ws₁).apply db) := by
  induction ws₁ generalizing db with
  | nil => rfl
  | cons _ _ ih => exact ih _

@[inline] def vec2 {α : Type} (a₀ a₁ : α) : Fin 2 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁

theorem vec2_0 {α : Type} (a₀ a₁ : α) : vec2 a₀ a₁ 0 = a₀ := rfl
theorem vec2_1 {α : Type} (a₀ a₁ : α) : vec2 a₀ a₁ 1 = a₁ := rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBranch."

end LeanSVM.Verify.DslBranch
