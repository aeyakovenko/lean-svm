import LeanSVM.Compiler.MeaningSame

/-! The last theorems of `svm_same` are added without Lean's check and checked on threads (`closeLemmas`). One false
proof among them fails the call, and none of its theorems stays. -/

open Lean Meta LeanSVM.Compiler.Meaning

/-- A lemma that claims `type` with the proof `proof`: nothing here looks whether `proof` proves it. -/
def lemmaOf (type proof : Expr) : MetaM (MVarId × MVarId) := do
  let used ← mkFreshExprSyntheticOpaqueMVar type
  let proved ← mkFreshExprSyntheticOpaqueMVar type
  proved.mvarId!.assign proof
  return (used.mvarId!, proved.mvarId!)

def claim (a b : Nat) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit a) (mkNatLit b)
def byRfl (a : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit a)

def declared : MetaM Nat := return (← getEnv).constants.map₂.toList.length

run_meta do
  let good ← (List.range 20).toArray.mapM fun i => lemmaOf (claim i i) (byRfl i)
  let bad ← lemmaOf (claim 100 101) (byRfl 100)
  for threads in [1, 8, 16] do
    let before ← declared
    let said ← try
        Same.closeLemmas threads none (good.extract 0 10 ++ #[bad] ++ good.extract 10 20)
        pure "accepted"
      catch e => e.toMessageData.toString
    unless said.startsWith "svm_same: the kernel refused" do throwError "{threads} threads: {said}"
    unless (← declared) == before do throwError "{threads} threads: a theorem stays after the refusal"

run_meta do
  let good ← (List.range 20).toArray.mapM fun i => lemmaOf (claim i i) (byRfl i)
  let before ← declared
  Same.closeLemmas 8 none good
  unless (← declared) == before + 20 do throwError "not one theorem for each lemma"
