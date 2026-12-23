import Op11Works

/-! Op 11 as an instance of `OfferCall` without a quoter: what the framework asks of it. -/
set_option autoImplicit false
namespace Op11Direct
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query LeanSVM.Verify.OfferCall.Rep Percolator Percolator.Core.Impl

theorem askOne_is : askOne = askBody core askWork := by
  funext acc firstT firstM run i
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem stepOne_is : stepOne = stepBody core stepWork := by
  funext acc firstT firstM run i
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem topOne_is : topOne = topBody topUp core := by
  funext acc firstT firstM run i
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem askIs : Loop (askBody core askWork) askLoop := fun acc firstT firstM run i => by
  rw [← askOne_is, askLoop]
  split
  · rfl
  · rfl

theorem stepIs : Loop (stepBody core stepWork) stepLoop := fun acc firstT firstM run i => by
  rw [← stepOne_is, stepLoop]
  split
  · rfl
  · rfl

theorem topIs : ∀ u, core.atEnd.topUp = some u → Loop (topBody u core) topLoop := fun u is => by
  have same : topUp = u := Option.some.inj is
  subst same
  intro acc firstT firstM run i
  rw [← topOne_is, topLoop]
  split
  · rfl
  · rfl

theorem tableFits (a : Fin 5) (at_ : a = 1 ∨ a = 2) : TableFits core (holdings a) := by
  rcases at_ with rfl | rfl
  · refine ⟨?_, by decide, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, by decide⟩
    constructor
    all_goals decide
  · refine ⟨?_, by decide, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl, by decide⟩
    constructor
    all_goals decide

/-- Where `ws` writes does not depend on the values. -/
theorem inside_of {ws : LeanSVM.Writes} {size : Nat} (offs : List UInt64) (are : ws.words.map Prod.fst = offs)
    (fit : ∀ o ∈ offs, o.toNat + 8 ≤ size) : Inside ws size := fun _ at_ => fit _ (are ▸ List.mem_map_of_mem at_)

theorem spares_of {ws : LeanSVM.Writes} {at_ : Nat} (offs : List UInt64) (are : ws.words.map Prod.fst = offs)
    (clear : ∀ o ∈ offs, o.toNat + 8 ≤ at_ ∨ at_ + 8 ≤ o.toNat) : Spares ws at_ :=
  fun _ mem => clear _ (are ▸ List.mem_map_of_mem mem)

theorem fits : Rep.Fits core 944 where
  read := by decide
  state := by decide
  answer := by decide
  backRefs := by decide
  most := by decide
  legs := by decide
  signer := rfl
  magic := rfl
  tag := fun _ _ no => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj no)
    decide
  refsIn := by decide
  stack := by decide
  spare := by decide
  taker := tableFits 1 (.inl rfl)
  maker := tableFits 2 (.inr rfl)
  tables := by decide
  notPassed := by decide
  market := ⟨rfl, rfl, by decide, by decide⟩
  listed := by decide
  answerBounded := fun _ y long => by
    refine guardedRead_bounded _ _ _ _ (by decide) (fun _ _ _ _ => ?_) y long
    exact trivial
  offer := fun _ _ no => nomatch no
  head := fun _ _ _ _ no => nomatch no
  marketWords := fun v =>
    ⟨inside_of [320, 336, 328, 344, 360, 368, 376, 384, 352, 400, 296] rfl (by simp [core, reads, holdings]),
      spares_of [320, 336, 328, 344, 360, 368, 376, 384, 352, 400, 296] rfl (by simp [core, reads, holdings])⟩
  takerWords := fun v => inside_of [0, 48, 56, 64, 72, 80, 88] rfl (by simp [core, reads, holdings])
  makerWords := fun v => inside_of [0, 48, 56, 64, 72, 80, 88] rfl (by simp [core, reads, holdings])
  topWords := fun u is v => by
    have same : topUp = u := Option.some.inj is
    subst same
    exact ⟨inside_of [88] rfl (by simp [core, reads, holdings]), inside_of [88] rfl (by simp [core, reads, holdings])⟩
  takerSums := by simp [core, atEnd, reads, holdings]
  makerSums := by simp [core, atEnd, reads, holdings]
  takerHead := fun _ => inside_of [104, 112, 120, 128] rfl (by simp [core, reads, holdings])
  makerHead := fun _ => inside_of [104, 112, 120, 128] rfl (by simp [core, reads, holdings])

theorem readBounded (x : Query.Inputs (Fin 5)) (long : (2 : UInt64).toNat ≤ x.ix.size) :
    (guardedRead core.reads.specs Err.invalidAccountData core.reads.distinct core.reads.read).bounded x := by
  refine guardedRead_bounded _ _ _ _ (by decide) (fun x _ sat _ => ?_) x long
  have buyer := (sat (1, _) (List.mem_cons_of_mem _ List.mem_cons_self)).minSize (by decide)
  have seller := (sat (2, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).minSize (by decide)
  have at_ {i : Fin 5} {size : UInt64} {k : Nat} (off : UInt64) (long : size ≤ UInt64.ofNat (x.acct i).data.size)
      (fit : off.toNat + k ≤ size.toNat) : Query.Fits x i off k := Nat.le_trans fit (UInt64.le_iff_toNat_le.mp long)
  exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨trivial, trivial⟩,
    fun _ _ => ⟨trivial, fun _ _ => ⟨⟨at_ 8 buyer (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨at_ 8
    seller (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨at_ 40 buyer (by decide), trivial⟩, fun _ _
    => ⟨trivial, fun _ _ => ⟨⟨at_ 40 seller (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨at_ 104 buyer
    (by decide), fun _ _ => ⟨at_ 104 seller (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- What is still to be shown of the first pass: that `askWork` does what `asks.look` says. -/
theorem direct (askWorks : Ask.AskWorks core 944 askWork) :
    Join.Direct core askLoop stepLoop topLoop 944 askWork stepWork where
  fits := fits
  readBounded := readBounded
  askIs := askIs
  askWorks := askWorks
  stepIs := stepIs
  topIs := topIs
  works := stepWork_works
  noAnswers := by decide

theorem entry_is : entry = mainDirect core askLoop stepLoop topLoop 944 LeanSVM.getClockSlot := by
  funext input
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem ran (askWorks : Ask.AskWorks core 944 askWork) : core.RanDirect entry () :=
  entry_is ▸ Join.ranDirect core (direct askWorks) () (fun _ => rfl)

theorem works (askWorks : Ask.AskWorks core 944 askWork) : core.WorksDirect entry () :=
  entry_is ▸ Join.worksDirect core (direct askWorks) () (fun _ => rfl)

#print axioms ran
#print axioms works

end Op11Direct
