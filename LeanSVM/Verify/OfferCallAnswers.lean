import LeanSVM.Verify.OfferCallPasses
import LeanSVM.Verify.OfferCallTopUp

/-!
# From the call to the end of an `OfferCall` (`lean-svm#188`)

`answer_pass`: the compiled end succeeds exactly if `after` does, and then the accounts hold what `after` lists.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.PassedWalk (Window Table)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-! ## The list of markets that the steps wrote -/

/-- The steps list each market at most once, in the order of the passed accounts. -/
theorem steps_list (x y : Query.Inputs (Fin n)) (g : γ) : ∀ (l : List TrailEntry) (k : Nat) (d d' : Done σ),
    (l.zipIdx k).foldlM (h.stepOne x y g) d = .ok d' →
    ∃ added, d'.markets = d.markets ++ added ∧ (added.map Prod.fst).Sublist (l.map (·.key))
  | [], _, d, _, ran => by
    cases ran
    exact ⟨[], (List.append_nil _).symm, .slnil⟩
  | e :: l, k, d, d', ran => by
    rw [List.zipIdx_cons, List.foldlM_cons] at ran
    obtain ⟨m, first, rest⟩ := bind_ok.mp ran
    obtain ⟨added, eq, sub⟩ := steps_list x y g l (k + 1) m d' rest
    have one : m.markets = d.markets ∨ ∃ w, m.markets = d.markets ++ [(e.key, w)] := by
      unfold OfferCall.stepOne at first
      dsimp only at first
      split at first
      · cases first
        exact Or.inl rfl
      · obtain ⟨_, -, first⟩ := bind_ok.mp first
        obtain ⟨_, -, first⟩ := bind_ok.mp first
        obtain ⟨_, -, first⟩ := bind_ok.mp first
        cases first
        exact Or.inr ⟨_, rfl⟩
    rcases one with same | ⟨w, same⟩
    · exact ⟨added, by rw [eq, same], sub.cons _⟩
    · refine ⟨(e.key, w) :: added, by rw [eq, same, List.append_assoc]; rfl, ?_⟩
      exact sub.cons_cons _

theorem tops_list (u : TopUp lr σ π τ) (x : Query.Inputs (Fin n)) : ∀ (l : List (TrailEntry × Nat)) (d d' : Done σ),
    l.foldlM (h.topBoth u x) d = .ok d' → d'.markets = d.markets
  | [], _, _, ran => by
    cases ran
    rfl
  | (e, i) :: l, d, d', ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨m, first, rest⟩ := bind_ok.mp ran
    refine (tops_list u x l m d' rest).trans ?_
    unfold OfferCall.topBoth at first
    dsimp only at first
    split at first
    · cases first
      rfl
    · obtain ⟨_, -, first⟩ := bind_ok.mp first
      obtain ⟨_, -, first⟩ := bind_ok.mp first
      cases first
      rfl

/-- In a list without repeats, looking up a listed key gives its entry. -/
theorem lookup_listed {β : Type} : ∀ {l : List (Pubkey × β)}, (l.map Prod.fst).Nodup → ∀ m ∈ l,
    l.lookup m.1 = some m.2
  | (k, v) :: l, once, m, at_ => by
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.lookup_cons]
    rcases List.mem_cons.mp at_ with rfl | at_
    · simp
    · have ne : (m.1 == k) = false := beq_eq_false_iff_ne.mpr fun eq =>
        once.1 (eq ▸ List.mem_map.mpr ⟨m, at_, rfl⟩)
      rw [ne]
      exact lookup_listed once.2 m at_

/-! ## The end -/

section
variable [InMemory α] [InMemory σ] [InMemory γ]
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (C : Ctx n c ms sg ix pid)

/-- The accounts at the end hold what is listed in `out`, and no other data has changed. `base` is the state after the
call. -/
def Ended (base : SvmState) (out : List (Pubkey × ByteArray)) (s : SvmState) : Prop :=
  ∃ (d : Done σ) (t m : ByteArray),
    out = d.markets ++ [(C.x.key h.reads.taker.acc, t), (C.x.key h.reads.maker.acc, m)] ∧
    (Holds C s (C.decl h.reads.taker.acc) t ∧ t.size = (C.x.acct h.reads.taker.acc).data.size) ∧
    (Holds C s (C.decl h.reads.maker.acc) m ∧ m.size = (C.x.acct h.reads.maker.acc).data.size) ∧
    (∀ p (lt : p < C.x.rest.length), Holds C s (C.passed p lt) (marketNow d C.x.rest[p]) ∧
      (marketNow d C.x.rest[p]).size = C.x.rest[p].acct.data.size) ∧
    (∀ l ∈ d.markets, ∃ p, ∃ lt : p < C.x.rest.length, l = (C.x.rest[p].key, marketNow d C.x.rest[p])) ∧
    Only h C base s

/-- `settle` as `main` does it (part F). -/
def SettleRuns (room : Nat) : Prop :=
  ∀ (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ), Rep h C room y base s a g d →
    Matches ((do
        let g ← InMemory.load (α := γ) (C.run + 288)
        let st ← (h.atEnd.settle (← InMemory.load (C.run + 192)) a g).run
        InMemory.store (C.run + 192) st) s) (h.atEnd.settle d.state a g).eval
      fun st _ s' => Rep h C room y base s' a g { d with state := st }

/-- The sums, the check and the headers (part F). -/
def FinishRuns (room : Nat) : Prop :=
  ∀ (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ), Rep h C room y base s a g d →
    Matches (finish h a g (C.b.dataPtr (C.decl h.reads.taker.acc)) (C.b.dataPtr (C.decl h.reads.maker.acc))
        (C.table h.reads.taker) (C.table h.reads.maker) C.run s) (finishModel h a g d)
      fun t _ s' => Holds C s' (C.decl h.reads.taker.acc) t.1 ∧ Holds C s' (C.decl h.reads.maker.acc) t.2 ∧
        (∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
          Holds C s' (C.passed p lt) (marketNow d C.x.rest[p])) ∧
        Only h C base s'

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem finish_sizes {a : α} {g : γ} {d : Done σ} {t : ByteArray × ByteArray} (ran : finishModel h a g d = .ok t) :
    t.1.size = d.taker.size ∧ t.2.size = d.maker.size := by
  unfold finishModel at ran
  obtain ⟨_, -, ran⟩ := bind_ok.mp ran
  obtain ⟨_, -, ran⟩ := bind_ok.mp ran
  obtain ⟨_, -, ran⟩ := bind_ok.mp ran
  cases ran
  exact ⟨put_size _ _ _, put_size _ _ _⟩

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- `after`, piece by piece. -/
theorem after_eq (x y : Query.Inputs (Fin n)) (b : Asked α σ) (g : γ) : h.after x y b g =
    (x.rest.zipIdx.foldlM (h.stepOne x y g)
        ⟨(x.acct h.reads.taker.acc).data, (x.acct h.reads.maker.acc).data, [], 0, b.state⟩ >>= fun d =>
      (h.atEnd.settle d.state b.read g).eval >>= fun st =>
      (match h.atEnd.topUp with
        | none => pure { d with state := st }
        | some u => x.rest.zipIdx.foldlM (h.topBoth u x) { d with state := st }) >>= fun d =>
      finishModel h b.read g d >>= fun t =>
      pure (d.markets ++ [(x.key h.reads.taker.acc, t.1), (x.key h.reads.maker.acc, t.2)])) := by
  unfold OfferCall.after finishModel
  cases h.atEnd.topUp with
  | none => simp only [bind_assoc, pure_bind]
  | some u => simp only [bind_assoc, pure_bind]

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem same_program {β β' : Type} {f f' : SolanaM β} (eq : f = f') {s : SvmState} {m : Except UInt64 β'}
    {R : β' → β → SvmState → Prop} (matches_ : Matches (f' s) m R) : Matches (f s) m R :=
  eq ▸ matches_

/-- From the call to the end. -/
theorem answer_pass {step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit} {room : Nat}
    {work : Ptr → σ → γ → L → A → μ → κ → κ → SolanaM ρ} (fits : Fits h room) (works : Rep.Works h room work)
    (stepIs : Loop (stepBody h work) step) (topIs : ∀ u, h.atEnd.topUp = some u → Loop (topBody u h) top)
    (settles : SettleRuns h C room) (finishes : FinishRuns h C room)
    (most : C.x.rest.length ≤ h.reads.max) {y : Query.Inputs (Fin n)} {b : Asked α σ} {g : γ} {base s : SvmState}
    (answersSize : h.asks.answerFirst + maxOffers * la ≤ (y.acct h.asks.answers).data.size)
    (few : C.x.rest.zipIdx.countP (fun e => h.traded C.x e.2) ≤ maxOffers)
    (rep : Rep h C room y base s b.read g
      ⟨(C.x.acct h.reads.taker.acc).data, (C.x.acct h.reads.maker.acc).data, [], 0, b.state⟩) :
    Matches (afterCall h step top b.read (C.b.slotPtr n) (C.b.dataPtr (C.decl h.reads.taker.acc))
        (C.b.dataPtr (C.decl h.reads.maker.acc)) (C.table h.reads.taker) (C.table h.reads.maker) C.run s)
      (h.after C.x y b g) fun out _ s' => Ended h C base out s' := by
  rw [after_eq]
  unfold afterCall
  have steps := stepLoop h C room 0 work step y base s b.read g _ stepIs fits works answersSize (Nat.zero_le _) most
    (fun _ at_ => absurd at_ List.not_mem_nil) (by rw [List.drop_zero, Nat.zero_add]; exact few) rep
  rw [List.drop_zero, Nat.add_zero] at steps
  refine Matches.bind steps fun d _ s₁ stepped rep₁ => ?_
  obtain ⟨added, listed, sub⟩ := steps_list h _ _ _ _ _ _ _ stepped
  rw [List.nil_append] at listed
  subst listed
  have load : InMemory.load (α := γ) (C.run + 288) s₁ = .ok g s₁ := by
    rw [InMemory.load_eq, rep₁.answer]
  have settle := settles y base s₁ b.read g d rep₁
  rw [CheckedDispatch.bind_ok load] at settle
  rw [CheckedDispatch.bind_ok load]
  refine same_program (f' := (InMemory.load (α := σ) (C.run + 192) >>= fun st =>
    (h.atEnd.settle st b.read g).run >>= fun st => InMemory.store (C.run + 192) st) >>= fun _ =>
      ending h top b.read g (C.b.slotPtr n) (C.b.dataPtr (C.decl h.reads.taker.acc))
        (C.b.dataPtr (C.decl h.reads.maker.acc)) (C.table h.reads.taker) (C.table h.reads.maker) C.run)
    (by simp only [bind_assoc]) ?_
  refine Matches.bind settle fun st _ s₂ _ rep₂ => ?_
  -- what is left after the top-ups
  have last : ∀ (d' : Done σ) (s₃ : SvmState), d'.markets = d.markets → Rep h C room y base s₃ b.read g d' →
      Matches (finish h b.read g (C.b.dataPtr (C.decl h.reads.taker.acc)) (C.b.dataPtr (C.decl h.reads.maker.acc))
        (C.table h.reads.taker) (C.table h.reads.maker) C.run s₃)
        (finishModel h b.read g d' >>= fun t =>
          pure (d'.markets ++ [(C.x.key h.reads.taker.acc, t.1), (C.x.key h.reads.maker.acc, t.2)]))
        fun out _ s' => Ended h C base out s' := by
    intro d' s₃ same rep₃
    have done := finishes y base s₃ b.read g d' rep₃
    cases model : finishModel h b.read g d' with
    | error e =>
      rw [model] at done
      exact done
    | ok t =>
      rw [model] at done
      obtain ⟨v, s', ran, holdsT, holdsM, markets, only⟩ := done
      have sizes := finish_sizes h model
      refine ⟨v, s', ran, d', t.1, t.2, rfl, ⟨holdsT, sizes.1.trans rep₃.sizes.1⟩,
        ⟨holdsM, sizes.2.trans rep₃.sizes.2⟩, fun p lt => ⟨markets p lt (rep₃.full p lt),
          (rep₃.kept _ (List.getElem_mem lt)).1⟩, fun l at_ => ?_, only⟩
      have once : (d'.markets.map Prod.fst).Nodup := by
        rw [same]
        exact sub.nodup rep₃.nodup
      have key : l.1 ∈ C.x.rest.map (·.key) := by
        rw [same] at at_
        exact sub.subset (List.mem_map.mpr ⟨l, at_, rfl⟩)
      obtain ⟨e, mem, eq⟩ := List.mem_map.mp key
      obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp mem
      refine ⟨p, lt, Prod.ext eq.symm ?_⟩
      unfold marketNow
      rw [eq, lookup_listed once l at_]
      rfl
  unfold ending
  cases top_ : h.atEnd.topUp with
  | none => exact last _ s₂ rfl rep₂
  | some u =>
    have tops := topLoop_run (h := h) (C := C) u top_ fits (Nat.le_trans most fits.most) (topIs u top_) _ 0 s₂ _ rfl
      (Nat.zero_le _) rep₂
    rw [List.drop_zero, Nat.add_zero] at tops
    exact Matches.bind tops fun d' _ s₃ topped rep₃ =>
      last d' s₃ (tops_list h u C.x C.x.rest.zipIdx { d with state := st } d' topped) rep₃

end
end LeanSVM.Verify.OfferCall.Join
