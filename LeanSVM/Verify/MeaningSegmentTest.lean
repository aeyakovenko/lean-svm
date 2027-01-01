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

/-- error: (kernel) declaration type mismatch -/
#guard_msgs (substring := true) in
svm_segment 2 other : steps = stepsSource := by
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

end LeanSVM.Verify.MeaningSegmentTest
