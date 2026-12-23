import LeanSVM.Verify.OfferCallKeep
import LeanSVM.Verify.OfferCallStep
import LeanSVM.Verify.OfferCallTable
import LeanSVM.Verify.PassedWalkPass
import LeanSVM.Verify.PassedWalkRuns
import LeanSVM.Verify.PassedWalkWorks

/-!
# The end of an `OfferCall`: `settle`, then the sums, the check and the two table headers

`settle_run`: the compiled `settle` step does what the calculation does on the state. `finish_run`: the compiled sums,
check and header writes are `finishModel`: the same two tables, or both fail.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslLifecycle LeanSVM.Verify.Query
open LeanSVM.Verify.PassedWalk (Table Window sumAll sumWords data_bounds sumWords_run sumWords_runs)
open LeanSVM.Verify.OfferCall.OfferCall (recAt put sumOf Done)
open LeanSVM.Verify.OfferCall.Rep

/-! ## The sums over a table -/

/-- `sumAll` hands on the sums that the model computes, or fails where the model fails. -/
theorem sumAll_table {n : Nat} {t : Table n} {s : SvmState} {head : Ptr} {T : ByteArray} (w : Window s head T)
    (holds : Inside t T) (small : t.size.toNat < 65536) :
    ∀ (offs : List Nat), (∀ off ∈ offs, off + 8 ≤ t.size.toNat) → ∀ (k : List UInt64 → SolanaM Unit),
      (∀ sums, offs.mapM (sumOf t T) = .ok sums → sumAll (head + t.first) t.size t.count (words offs) k s = k sums s) ∧
      (∀ e, offs.mapM (sumOf t T) = .error e →
        ∃ code s', sumAll (head + t.first) t.size t.count (words offs) k s = .err code s')
  | [], _, k => ⟨fun sums h => by
      cases h
      rfl, fun _ h => nomatch h⟩
  | off :: rest, fits, k => by
    have fit := fits off List.mem_cons_self
    have o : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' (show off < 2 ^ 64 by omega)
    have read : ∀ i : UInt64, i.toNat < t.count.toNat →
        loadU64 (head + t.first + UInt64.ofNat off + i * t.size) 0 s =
          .ok (UInt64.ofNat (byteArrayReadU64 T (recAt t i.toNat + off)).toNat) s ∧
          (byteArrayReadU64 T (recAt t i.toNat + off)).toNat < 2 ^ 64 := by
      intro i lt
      refine ⟨?_, (byteArrayReadU64 T _).toNat_lt⟩
      have inside := rec_le holds lt
      rw [(TxForward.fwd_loadU64 _ _ s).run, UInt64.ofNat_toNat, UInt64.add_zero,
        show head + t.first + UInt64.ofNat off + i * t.size = head + t.first + i * t.size + UInt64.ofNat off by
          rw [UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat off), ← UInt64.add_assoc],
        record_ptr, UInt64.add_assoc, ← UInt64.ofNat_add, w.word _ (by omega)]
    have split : words (off :: rest) = UInt64.ofNat off :: words rest := rfl
    have one : sumOf t T off =
        if ((List.range t.count.toNat).map fun j => (byteArrayReadU64 T (recAt t j + off)).toNat).sum < 2 ^ 64 then
          .ok (UInt64.ofNat ((List.range t.count.toNat).map fun j => (byteArrayReadU64 T (recAt t j + off)).toNat).sum)
        else .error Err.arithmeticOverflow := rfl
    by_cases room : ((List.range t.count.toNat).map fun j => (byteArrayReadU64 T (recAt t j + off)).toNat).sum < 2 ^ 64
    case neg =>
      rw [ite_eq_right room] at one
      refine ⟨fun sums h => ?_, fun e _ => ?_⟩
      · rw [List.mapM_cons, one] at h
        cases h
      · rw [split, sumAll]
        cases run : sumWords (head + t.first + UInt64.ofNat off) t.size t.count 0 0 s with
        | err code s' => exact ⟨code, s', by simp only [Bind.bind, SolanaM.bind, run]⟩
        | ok v s' =>
          obtain ⟨-, total⟩ := sumWords_run (fun j => (byteArrayReadU64 T (recAt t j + off)).toNat) read run
          exact absurd (total ▸ v.toNat_lt) room
    rw [ite_eq_left room] at one
    obtain ⟨v, summed⟩ := sumWords_runs (fun j => (byteArrayReadU64 T (recAt t j + off)).toNat) read room
    obtain ⟨-, total⟩ := sumWords_run (fun j => (byteArrayReadU64 T (recAt t j + off)).toNat) read summed
    rw [← total, UInt64.ofNat_toNat] at one
    have step : sumAll (head + t.first) t.size t.count (words (off :: rest)) k s =
        sumAll (head + t.first) t.size t.count (words rest) (fun l => k (v :: l)) s := by
      rw [split, sumAll]
      simp only [Bind.bind, SolanaM.bind, summed]
    have ih := sumAll_table w holds small rest (fun o m => fits o (List.mem_cons_of_mem _ m)) (fun l => k (v :: l))
    cases more : rest.mapM (sumOf t T) with
    | error e =>
      refine ⟨fun sums h => ?_, fun _ _ => ?_⟩
      · rw [List.mapM_cons, one, more] at h
        cases h
      · rw [step]
        exact ih.2 e more
    | ok vs =>
      refine ⟨fun sums h => ?_, fun e h => ?_⟩
      · rw [List.mapM_cons, one, more] at h
        cases h
        rw [step]
        exact ih.1 vs more
      · rw [List.mapM_cons, one, more] at h
        cases h

/-! ## The end of `main` -/

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

/-- `settle` as `main` does it. -/
theorem settle_run (room : Nat) (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ)
    (F : Fits h room) (R : Rep h C room y base s a g d) :
    Matches ((do
        let g ← InMemory.load (α := γ) (C.run + 288)
        let st ← (h.atEnd.settle (← InMemory.load (C.run + 192)) a g).run
        InMemory.store (C.run + 192) st) s) (h.atEnd.settle d.state a g).eval
      fun st _ s' => Rep h C room y base s' a g { d with state := st } := by
  have answer : InMemory.load (α := γ) (C.run + 288) s = .ok g s := by rw [InMemory.load_eq, R.answer]
  have state : InMemory.load (α := σ) (C.run + 192) s = .ok d.state s := by rw [InMemory.load_eq, R.state]
  cases e : (h.atEnd.settle d.state a g).eval with
  | error code =>
    refine ⟨code, s, ?_⟩
    simp only [Bind.bind, SolanaM.bind, answer, state, (Scalar.run_err_iff ..).mpr e]
  | ok st =>
    have top := R.fixed.top
    have small := stack_small
    have start := R.fixed.at_ 192 (by omega)
    have fit : (C.run + 192).toNat + InMemory.bytes σ < 2 ^ 64 := by
      have := F.state
      change (C.run + UInt64.ofNat 192).toNat + _ < _
      omega
    refine ⟨(), InMemory.write s (C.run + 192) st, ?_, ?_⟩
    · simp only [Bind.bind, SolanaM.bind, answer, state, (Scalar.run_ok_iff ..).mpr e, InMemory.store_eq]
    have away : ∀ x : Ptr, ¬ inSpanNat (C.run + 192) (InMemory.bytes σ) x →
        (InMemory.write s (C.run + 192) st).mem x = s.mem x := fun x out =>
      InMemory.outside s _ st x fit (by
          unfold inSpanNat at out
          omega)
    have held (j : Fin ms.length) (T : ByteArray) (w : Holds C s j T) :
        Holds C (InMemory.write s (C.run + 192) st) j T := by
      refine ⟨w.1, Same.window (fun x at_ => away x fun inState => ?_) w.2⟩
      have := (data_bounds (b := C.b) w.1).1
      have := R.fixed.inState F.state inState
      unfold inSpanNat at at_
      omega
    refine R.wrote F (j := C.decl h.reads.taker.acc) (d' := { d with state := st })
      ⟨InMemory.frame _ _ _, fun x _ out => away x out⟩ (.inl rfl) rfl rfl
      (InMemory.read_write _ _ _ fit) (held _ _ R.taker) (held _ _ R.maker) ⟨rfl, rfl⟩

/-- Words in the data of one account, before the records. -/
private theorem head_put {s : SvmState} {head : Ptr} {T : ByteArray} (w : Window s head T) (ws : LeanSVM.Writes)
    {size : Nat} (inside : Rep.Inside ws size) (le : size ≤ T.size) :
    Window (Contract.writeWords head s ws.words) head (put T 0 ws) ∧
      (∀ x, ¬ inSpanNat head T.size x → (Contract.writeWords head s ws.words).mem x = s.mem x) ∧
      Contract.writeWords head s ws.words = { s with mem := (Contract.writeWords head s ws.words).mem } := by
  have fits : Contract.Fits T.size ws.words := fun p m => Nat.le_trans (inside p m) le
  have size : (put T 0 ws).size = T.size := put_size ..
  have same : ∀ (fs : Contract.Words) (s : SvmState),
      Contract.writeWords head s fs = { s with mem := (Contract.writeWords head s fs).mem } := by
    intro fs
    induction fs with
    | nil => exact fun _ => rfl
    | cons f rest ih => exact fun s => (ih (s.writeU64 (head + f.1) f.2)).trans rfl
  refine ⟨⟨by
      rw [size]
      exact w.fit, ?_⟩, fun x out => DslCreateRecord.writeWords_outside w.fit out _ s fits,
    same _ _⟩
  rw [size, put_zero]
  exact DslCreateRecord.writeWords_read _ s T w.fit fits w.held

/-- The sums, the check, and the two table headers. -/
theorem finish_run (room : Nat) (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ)
    (F : Fits h room) (R : Rep h C room y base s a g d) :
    Matches (finish h a g (C.b.dataPtr (C.decl h.reads.taker.acc)) (C.b.dataPtr (C.decl h.reads.maker.acc))
        (C.table h.reads.taker) (C.table h.reads.maker) C.run s) (finishModel h a g d)
      fun t _ s' => Holds C s' (C.decl h.reads.taker.acc) t.1 ∧ Holds C s' (C.decl h.reads.maker.acc) t.2 ∧
        (∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
          Holds C s' (C.passed p lt) (marketNow d C.x.rest[p])) ∧
        Only h C base s' := by
  have static := R.fixed.static
  have sizeT : d.taker.size = (C.b.acct (C.decl h.reads.taker.acc)).data.size := by
    rw [R.sizes.1, static.declAcct]
  have sizeM : d.maker.size = (C.b.acct (C.decl h.reads.maker.acc)).data.size := by
    rw [R.sizes.2, static.declAcct]
  have insideT : Inside h.reads.taker d.taker := by
    unfold Inside
    rw [R.sizes.1]
    exact static.takerRoom
  have insideM : Inside h.reads.maker d.maker := by
    unfold Inside
    rw [R.sizes.2]
    exact static.makerRoom
  have takers := sumAll_table R.taker.2 insideT F.taker.shape.size h.atEnd.takerSums F.takerSums
  have makers := sumAll_table R.maker.2 insideM F.maker.shape.size h.atEnd.makerSums F.makerSums
  unfold finish finishModel Ctx.table
  cases et : h.atEnd.takerSums.mapM (sumOf h.reads.taker d.taker) with
  | error e => exact (takers _).2 e et
  | ok ts =>
  rw [(takers _).1 ts et]
  cases em : h.atEnd.makerSums.mapM (sumOf h.reads.maker d.maker) with
  | error e => exact (makers _).2 e em
  | ok ms' =>
  rw [(makers _).1 ms' em]
  have pass {β γ' : Type} (a : β) (f : β → Except UInt64 γ') : (Except.ok a >>= f) = f a := rfl
  simp only [pass]
  have state : InMemory.load (α := σ) (C.run + 192) s = .ok d.state s := by rw [InMemory.load_eq, R.state]
  cases ev : (h.atEnd.check d.state a g ts ms').eval with
  | error code =>
    refine ⟨code, s, ?_⟩
    simp only [Bind.bind, SolanaM.bind, state, (Scalar.run_err_iff ..).mpr ev]
  | ok v =>
    have roomT : h.reads.taker.first.toNat ≤ d.taker.size := Nat.le_trans (Nat.le_add_right ..) insideT
    have roomM : h.reads.maker.first.toNat ≤ d.maker.size := Nat.le_trans (Nat.le_add_right ..) insideM
    obtain ⟨wt, outT, sameT⟩ := head_put R.taker.2 (h.atEnd.takerHead v) (F.takerHead v) roomT
    generalize es1 : Contract.writeWords (C.b.dataPtr (C.decl h.reads.taker.acc)) s (h.atEnd.takerHead v).words = s1
      at wt outT sameT
    have neTM : C.decl h.reads.taker.acc ≠ C.decl h.reads.maker.acc := Ctx.decl_ne F.tables.1
    have makerAt : Window s1 (C.b.dataPtr (C.decl h.reads.maker.acc)) d.maker :=
      window_other C neTM R.taker.1 R.maker.1 R.maker.2 (by omega) fun x out => outT x (sizeT ▸ out)
    obtain ⟨wm, outM, sameM⟩ := head_put makerAt (h.atEnd.makerHead v) (F.makerHead v) roomM
    generalize es2 : Contract.writeWords (C.b.dataPtr (C.decl h.reads.maker.acc)) s1 (h.atEnd.makerHead v).words = s2
      at wm outM sameM
    refine ⟨(), s2, ?_, ?_⟩
    · simp only [Bind.bind, SolanaM.bind, state, (Scalar.run_ok_iff ..).mpr ev, PassedWalk.emit_run, es1, es2]
    have takerAfter : Window s2 (C.b.dataPtr (C.decl h.reads.taker.acc)) (put d.taker 0 (h.atEnd.takerHead v)) :=
      window_other C neTM.symm R.maker.1 R.taker.1 wt (by
          rw [put_size]
          omega) fun x out => outM x (sizeM ▸ out)
    refine ⟨⟨R.taker.1, takerAfter⟩, ⟨R.maker.1, wm⟩, fun p lt once => ?_, ?_⟩
    · have was := R.markets p lt once
      have small : (marketNow d C.x.rest[p]).size ≤
          (C.b.acct (C.passed p lt)).data.size + ABI.maxPermittedDataIncrease.toNat := by
        rw [(R.kept _ (List.getElem_mem lt)).1, ((R.fixed.passed p lt).2 once).2]
        omega
      have neT : C.decl h.reads.taker.acc ≠ C.passed p lt := (Ctx.passed_ne _ p lt).symm
      have neM : C.decl h.reads.maker.acc ≠ C.passed p lt := (Ctx.passed_ne _ p lt).symm
      have first := window_other C neT R.taker.1 was.1 was.2 small fun x out => outT x (sizeT ▸ out)
      exact ⟨was.1, window_other C neM R.maker.1 was.1 first small fun x out => outM x (sizeM ▸ out)⟩
    · have only := R.only
      refine ⟨by rw [sameM, sameT, only.same], fun x high far => ?_⟩
      have awayT : ¬ inSpanNat (C.b.dataPtr (C.decl h.reads.taker.acc)) d.taker.size x := fun at_ => by
        have := far (C.decl h.reads.taker.acc) (.inl rfl)
        unfold inSpanNat at at_
        omega
      have awayM : ¬ inSpanNat (C.b.dataPtr (C.decl h.reads.maker.acc)) d.maker.size x := fun at_ => by
        have := far (C.decl h.reads.maker.acc) (.inr (.inl rfl))
        unfold inSpanNat at at_
        omega
      rw [outM x awayM, outT x awayT]
      exact only.mem x high far

end LeanSVM.Verify.OfferCall
