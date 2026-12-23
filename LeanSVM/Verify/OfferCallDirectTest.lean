import LeanSVM.Verify.OfferCallDirect
import LeanSVM.Verify.OfferCallProofTest

/-!
# A shop: an order with no quoter

The accounts and tables are those of the basket order, but nothing is called: an asset account holds the price of one
unit in its second word. All premises of `Join.ranDirect` and `Join.worksDirect` hold for the compiled shop, so both
hold for the program `entry`.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.DirectTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.Example LeanSVM.Verify.OfferCall.Rep
open LeanSVM.Verify.OfferCall.ProofTest (inside_one)
open LeanSVM.Verify.PassedWalk (View)

/-- Nothing is asked. -/
def asks : Asks 5 0 0 Read Asset UInt64 UInt64 Unit Unit UInt64 Unit where
  start _ _ := 0                 -- carried: what the user has to pay so far
  look spent _ _ _ _ _ := Scalar.pure spent
  offer _ _ _ _ _ _ := Scalar.pure ()
  offerWords _ := .nil
  headSize := 0
  offerSize := 0
  head _ _ _ := .nil
  program := 2
  accounts := []
  answerSpecs := []
  answer _ := return ()
  answers := 3
  answerFirst := 0
  record := pure ()

def perAsset : PerAnswer 56 16 UInt64 UInt64 UInt64 Unit Unit UInt64 Bought where
  row := View.u64 8              -- the price of one unit
  position := View.u64 48
  step spent _ units _ price mine theirs := do
    let cost ← checkedMul units price
    return ⟨← checkedAdd spent cost, ← checkedAdd mine units, ← checkedSub theirs units⟩
  next b := b.spent
  marketWords _ := .nil
  takerWords b := .put 48 b.userUnits .nil
  makerWords b := .put 48 b.quoterUnits .nil

def shop : OfferCall 5 0 0 56 16 8 Read Asset UInt64 UInt64 Unit Unit UInt64 Unit
    Bought Unit Cash UInt64 UInt64 UInt64 :=
  ⟨reads, asks, perAsset, atEnd⟩

/-! ## The program -/

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached shop [askBody, askInPlace, reads, holdings, atEnd, zeroAt, stackSize,
      InMemory.load, InMemory.store, InMemory.size]
    (askBody shop (askInPlace shop) acc firstT firstM run i)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached shop [stepBody, inPlace, reads, holdings, atEnd, zeroAt, stackSize,
      InMemory.load, InMemory.store, InMemory.size]
    (stepBody shop (inPlace shop) acc firstT firstM run i)

def askLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    askOne acc firstT firstM run i
    askLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def stepLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    stepOne acc firstT firstM run i
    stepLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached shop [mainDirect, mainWith, reads, holdings, atEnd, zeroAt, stackSize, words,
      LeanSVM.Verify.PassedWalk.sumAll, LeanSVM.Verify.PassedWalk.saveKeys,
      InMemory.load, InMemory.store, InMemory.size]
    (mainDirect shop askLoop stepLoop Test.topLoop 0 LeanSVM.getClockSlot input)

/-! ## The premises -/

theorem tableFits (i : Fin 5) (is : i = 0 ∨ i = 1) : TableFits shop (holdings i) := by
  rcases is with rfl | rfl
  · refine ⟨?_, by decide, _, List.mem_cons_self, rfl, rfl, by decide⟩
    constructor
    all_goals decide
  · refine ⟨?_, by decide, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, by decide⟩
    constructor
    all_goals decide

theorem fits : Fits shop 0 where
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
  notPassed := fun _ no => nomatch no
  market := ⟨rfl, rfl, by decide, by decide⟩
  listed := by decide
  answerBounded := fun _ y _ => guardedRead_bounded _ _ _ _ (by decide) (fun _ _ _ _ => trivial) y (Nat.zero_le _)
  offer := fun _ _ no => nomatch no
  head := fun _ _ _ _ no => nomatch no
  marketWords := fun _ => ⟨fun _ no => (nomatch no), fun _ no => (nomatch no)⟩
  takerWords := fun _ => inside_one (by decide)
  makerWords := fun _ => inside_one (by decide)
  topWords := fun _ no => nomatch no
  takerSums := fun _ no => nomatch no
  makerSums := fun _ no => nomatch no
  takerHead := fun _ => inside_one (by decide)
  makerHead := fun _ => inside_one (by decide)

theorem askOne_is : askOne = askBody shop (askInPlace shop) := by
  funext acc firstT firstM run i
  exact DslEvent.verifiedBody_eq ..

theorem stepOne_is : stepOne = stepBody shop (inPlace shop) := by
  funext acc firstT firstM run i
  exact DslEvent.verifiedBody_eq ..

theorem askIs : Loop (askBody shop (askInPlace shop)) askLoop := fun acc firstT firstM run i => by
  rw [← askOne_is, askLoop]
  split
  · rfl
  · rfl

theorem stepIs : Loop (stepBody shop (inPlace shop)) stepLoop := fun acc firstT firstM run i => by
  rw [← stepOne_is, stepLoop]
  split
  · rfl
  · rfl

theorem entry_is : entry = mainDirect shop askLoop stepLoop Test.topLoop 0 getClockSlot := by
  funext input
  exact DslEvent.verifiedBody_eq ..

theorem direct : Join.Direct shop askLoop stepLoop Test.topLoop 0 (askInPlace shop) (inPlace shop) where
  fits := fits
  readBounded := fun x _ => ProofTest.readBounded x
  askIs := askIs
  askWorks := Ask.askInPlace_works shop 0 fits
  stepIs := stepIs
  topIs := fun _ no => nomatch no
  works := Rep.inPlace_works shop
  noAnswers := rfl

theorem ran : shop.RanDirect entry () := entry_is ▸ Join.ranDirect shop direct () fun _ => rfl

theorem works : shop.WorksDirect entry () := entry_is ▸ Join.worksDirect shop direct () fun _ => rfl

end LeanSVM.Verify.OfferCall.DirectTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.DirectTest."
