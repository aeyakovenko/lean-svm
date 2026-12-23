import LeanSVM.Verify.OfferCallProof
import LeanSVM.Verify.OfferCallTest

/-!
# The basket order does what `OfferCall` says

All premises of `Join.ran` and `Join.works` hold for the compiled basket order, so both hold for the program `entry`.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.ProofTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.Example LeanSVM.Verify.OfferCall.Test LeanSVM.Verify.OfferCall.Rep

theorem tableFits (i : Fin 5) (is : i = 0 ∨ i = 1) : TableFits basket (holdings i) := by
  rcases is with rfl | rfl
  · refine ⟨?_, by decide, _, List.mem_cons_self, rfl, rfl, by decide⟩
    constructor
    all_goals decide
  · refine ⟨?_, by decide, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, by decide⟩
    constructor
    all_goals decide

/-- One word, or two. -/
theorem inside_one {off v : UInt64} {size : Nat} (fit : off.toNat + 8 ≤ size) :
    Rep.Inside (Writes.put off v .nil) size := fun _ at_ => by
    obtain rfl := List.mem_singleton.mp at_
    exact fit

theorem inside_two {off off' v v' : UInt64} {size : Nat} (fit : off.toNat + 8 ≤ size) (fit' : off'.toNat + 8 ≤ size) :
    Rep.Inside (Writes.put off v (Writes.put off' v' .nil)) size := fun _ at_ => by
  rcases List.mem_cons.mp at_ with rfl | at_
  · exact fit
  · exact inside_one fit' _ at_

theorem fits : Fits basket 0 where
  read := by decide
  state := by decide
  answer := by decide
  backRefs := by decide
  most := by decide
  legs := by decide
  signer := rfl
  magic := rfl
  tag := fun _ _ no => nomatch no
  refsIn := by decide
  stack := by decide
  spare := by decide
  taker := tableFits 0 (.inl rfl)
  maker := tableFits 1 (.inr rfl)
  tables := by decide
  notPassed := by decide
  market := ⟨rfl, rfl, by decide, by decide⟩
  listed := by decide
  answerBounded := fun a y _ => by
    refine guardedRead_bounded _ _ _ _ (by decide) (fun x _ sat _ => ?_) y (Nat.zero_le _)
    have held := (sat (3, { writable := true, minSize := 72 }) List.mem_cons_self).minSize (by decide)
    have fit : Query.Fits x 3 0 8 := Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp held)
    exact ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨fit, fun _ _ => trivial⟩⟩⟩
  answers := ⟨_, List.mem_cons_self, by decide⟩
  offer := fun _ => inside_two (by decide) (by decide)
  head := fun _ _ _ => inside_two (by decide) (by decide)
  marketWords := fun _ => ⟨fun _ no => (nomatch no), fun _ no => (nomatch no)⟩
  takerWords := fun _ => inside_one (by decide)
  makerWords := fun _ => inside_one (by decide)
  topWords := fun _ no => nomatch no
  takerSums := fun _ no => nomatch no
  makerSums := fun _ no => nomatch no
  takerHead := fun _ => inside_one (by decide)
  makerHead := fun _ => inside_one (by decide)

theorem readBounded (x : Query.Inputs (Fin 5)) :
    (guardedRead basket.reads.specs Err.invalidAccountData basket.reads.distinct basket.reads.read).bounded x := by
  refine guardedRead_bounded _ _ _ _ (by decide) (fun x _ sat _ => ?_) x (Nat.zero_le _)
  have user := (sat (0, _) List.mem_cons_self).minSize (by decide)
  have quoter := (sat (1, _) (List.mem_cons_of_mem _ List.mem_cons_self)).minSize (by decide)
  have answers := (sat (3, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).minSize (by decide)
  have at_ {i : Fin 5} {size : UInt64} {k : Nat} (off : UInt64) (long : size ≤ UInt64.ofNat (x.acct i).data.size)
      (fit : off.toNat + k ≤ size.toNat) : Query.Fits x i off k := Nat.le_trans fit (UInt64.le_iff_toNat_le.mp long)
  exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨at_ 8 user (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨at_ 8 quoter (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial,
      fun _ _ => ⟨at_ 0 user (by decide), fun _ _ => ⟨at_ 0 quoter (by decide), fun _ _ =>
        ⟨at_ 0 answers (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem quoterOwns (x : Query.Inputs (Fin 5)) (a : Read)
    (read : (guardedRead basket.reads.specs Err.invalidAccountData basket.reads.distinct basket.reads.read).eval x =
      .ok a) : (x.acct basket.asks.answers).owner = x.key basket.asks.program := by
  obtain ⟨-, -, ok⟩ := (guardedRead_eval_ok_iff ..).mp read
  -- three checks before it, each a value and a test
  obtain ⟨_, -, ok⟩ := query_bind.mp ok
  obtain ⟨_, -, ok⟩ := query_bind.mp ok
  obtain ⟨_, -, ok⟩ := query_bind.mp ok
  obtain ⟨_, -, ok⟩ := query_bind.mp ok
  obtain ⟨_, -, ok⟩ := query_bind.mp ok
  obtain ⟨_, -, ok⟩ := query_bind.mp ok
  obtain ⟨owns, is, ok⟩ := query_bind.mp ok
  obtain ⟨_, passed, -⟩ := query_bind.mp ok
  cases is
  exact Classical.byContradiction fun no => by
    change (if decide ((x.acct 3).owner = x.key 2) then Except.ok () else _) = _ at passed
    rw [decide_eq_false (p := (x.acct 3).owner = x.key 2) no] at passed
    cases passed

theorem askOne_is : askOne = askBody basket (askInPlace basket) := by
  funext acc firstT firstM run i
  exact DslEvent.verifiedBody_eq ..

theorem stepOne_is : stepOne = stepBody basket (inPlace basket) := by
  funext acc firstT firstM run i
  exact DslEvent.verifiedBody_eq ..

theorem askIs : Loop (askBody basket (askInPlace basket)) askLoop := fun acc firstT firstM run i => by
  rw [← askOne_is, askLoop]
  split
  · rfl
  · rfl

theorem stepIs : Loop (stepBody basket (inPlace basket)) Test.stepLoop := fun acc firstT firstM run i => by
  rw [← stepOne_is, Test.stepLoop]
  split
  · rfl
  · rfl

theorem entry_is : entry = main basket askLoop Test.stepLoop topLoop
    (fun slot data len => callQuoter (slot 2) (slot 3) data len) 0 getClockSlot := by
  funext input
  exact DslEvent.verifiedBody_eq ..

theorem inPlace_works : Rep.Works basket 0 (inPlace basket) := by
  intro buf st g leg answer row p q s _
  unfold inPlace
  cases step : (basket.perAnswer.step st g leg answer row p q).eval with
  | error code => exact ⟨code, s, (Scalar.run_err_iff ..).mpr step⟩
  | ok v => exact ⟨v, s, (Scalar.run_ok_iff ..).mpr step, rfl, rfl, fun _ _ => rfl⟩

theorem compiled : Join.Compiled basket askLoop stepLoop topLoop
    (fun slot data len => callQuoter (slot 2) (slot 3) data len) 0 112 (askInPlace basket) (inPlace basket) where
  fits := fits
  readBounded := fun x _ => readBounded x
  quoterOwns := quoterOwns
  askIs := askIs
  askWorks := Ask.askInPlace_works basket 0 fits
  stepIs := stepIs
  topIs := fun _ no => nomatch no
  works := inPlace_works
  callIs := fun _ _ _ => rfl
  reserveAligned := by decide
  reserveHolds := by decide
  reserveSmall := by decide

theorem ran : basket.Ran entry := entry_is ▸ Join.ran basket compiled

theorem works : basket.Works entry := entry_is ▸ Join.works basket compiled

end LeanSVM.Verify.OfferCall.ProofTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.ProofTest."
