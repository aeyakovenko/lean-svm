import LeanSVM.Compiler.MeaningSegment

/-!
`svm_segment`: a proof by `svm_same` that is made in segments, each of which proves that the goals left open by it imply
those left open before it (lean-svm#173). Here all segments stand in one file.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningSegmentTest
open LeanSVM

def join3 (v : UInt64) (p : Ptr) : SolanaM Unit :=
  if v = 0 then SolanaM.fail 130 else storeU64 p 16 v

def join2 (v : UInt64) (p : Ptr) : SolanaM Unit :=
  if v ≤ 5 then join3 v p else join3 (v - 5) p

def join1 (v : UInt64) (p : Ptr) : SolanaM Unit :=
  if v = 1 then join2 v p else join2 (v + 1) p

def steps (s : UInt64) (p : Ptr) : SolanaM Unit :=
  if s = 0 then do
    let x ← loadU64 p 0
    join1 x p
  else do
    let x ← loadU64 p 8
    join1 x p

def stepsSource (s : UInt64) (p : Ptr) : SolanaM Unit := do
  let x ← if s = 0 then loadU64 p 0 else loadU64 p 8
  let w := if x = 1 then x else x + 1
  let u := if w ≤ 5 then w else w - 5
  if u = 0 then SolanaM.fail 130 else storeU64 p 16 u

-- The later segments only use the statement of the function, not what `funext` brings in.
set_option linter.unusedVariables false

set_option svm_same.segment 1
set_option svm_same.segmentState ".lake/MeaningSegmentTest"

svm_segment 1 same : steps = stepsSource := by
  funext s p
  svm_same [steps, join1, join2, join3] [] []

/-! The second segment has to prove the goals of the first as they stand. A definition that says something else is
refused: nothing of the file that the segment starts from is trusted. -/

def other.open_1 : Prop := ∀ x : UInt64, x = 0

/-- error: svm_segment: the goals are not those of the segment before -/
#guard_msgs (substring := true) in
svm_segment 2 other : steps = stepsSource := by
  funext s p
  svm_same [steps, join1, join2, join3] [] []


/-! An edited file changes what the next segment starts from, not what it has to prove. Here one pending goal is
replaced by one that says nothing: the segment proves that one, and the kernel refuses it for the goal of `open_1`. -/

open Lean Meta LeanSVM.Compiler.Meaning in
run_meta do
  let rest ← Segments.read ".lake/MeaningSegmentTest.1"
  let jumps ← rest.jumps.mapM fun (n, flags, js) => do
    let js ← js.mapM fun j => do
      let some (α, left, _) := j.type.eq? | throwError "not an equation"
      let level ← getLevel α
      return { j with type := mkApp3 (mkConst ``Eq [level]) α left left }
    return (n, flags, js)
  Segments.write ".lake/MeaningSegmentTest.edited.1" { rest with jumps }

-- Under another name: a segment that is refused leaves its own `open_k` behind.
run_meta do
  let .defnInfo d ← Lean.getConstInfo ``same.open_1 | throwError "not a definition"
  Lean.addDecl <| .defnDecl { d with name := `LeanSVM.Verify.MeaningSegmentTest.edited.open_1 }

set_option svm_same.segmentState ".lake/MeaningSegmentTest.edited" in
/-- error: (kernel) application type mismatch -/
#guard_msgs (substring := true) in
svm_segment 2 edited : steps = stepsSource := by
  funext s p
  svm_same [steps, join1, join2, join3] [] []

svm_segment 2 same : steps = stepsSource := by
  funext s p
  svm_same [steps, join1, join2, join3] [] []

svm_segment 3 same : steps = stepsSource := by
  funext s p
  svm_same [steps, join1, join2, join3] [] []

svm_segment 4 same : steps = stepsSource := by
  funext s p
  svm_same [steps, join1, join2, join3] [] []

theorem same : steps = stepsSource := same.part_1 (same.part_2 (same.part_3 same.part_4))

/-- info: 'LeanSVM.Verify.MeaningSegmentTest.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same

/-! With `svm_same.segmentJoin` a segment also stops before a large join, once it has proved a statement: the join of
`join2` starts the second segment, long before the limit of statements. A join that comes first is made where it
stands, so the second segment makes it and goes on. -/

set_option svm_same.segment 1000 in
set_option svm_same.segmentJoin 2 in
set_option svm_same.segmentState ".lake/MeaningSegmentTest.join" in
svm_segment 1 large : steps = stepsSource := by
  funext s p
  svm_same [steps, join1, join2, join3] [] []

set_option svm_same.segment 1000 in
set_option svm_same.segmentJoin 2 in
set_option svm_same.segmentState ".lake/MeaningSegmentTest.join" in
svm_segment 2 large : steps = stepsSource := by
  funext s p
  svm_same [steps, join1, join2, join3] [] []

-- One segment without the option; with it the first has a premise, and the second none.
theorem large : steps = stepsSource := large.part_1 large.part_2

end LeanSVM.Verify.MeaningSegmentTest
