/-
  LeanSVM.Compiler.AllocCheck (lean-svm#173): the static bound on the bytes `stackAlloc` takes.

  `checkAllocBound p maxDepth` computes, for every block of every function, the most bytes taken from that block to
  the function's return, callees included, and checks one inequality per block. An `alloc` on a loop or behind a
  recursion has no solution, so the same inequalities refuse it. `AllocBound` proves the bound.
-/
import LeanSVM.Compiler.ProgramRefinement
import Std.Data.HashMap

set_option autoImplicit false

namespace LeanSVM.Compiler.AllocBound

open LeanSVM.Compiler ProgramRefinement

/-! ## The check -/

/-- `need[b]`: the most bytes taken from block `b` to the return of its function, callees included. -/
structure AllocCert where
  entry : Array Nat
  helpers : List (String × Array Nat)
  deriving DecidableEq, Repr

def AllocCert.helper (cert : AllocCert) (lbl : String) : Array Nat :=
  (cert.helpers.lookup lbl).getD #[]

/-- The bytes a whole call of the helper `lbl` takes. -/
def AllocCert.whole (cert : AllocCert) (lbl : String) : Nat :=
  (cert.helper lbl).getD 0 0

def stmtBytes (cert : AllocCert) : Stmt → Nat
  | .alloc _ size => size.toInt.toNat
  | .call _ lbl _ => cert.whole lbl
  | .callTagWord _ _ lbl _ => cert.whole lbl
  | _ => 0

def stmtsBytes (cert : AllocCert) : List Stmt → Nat
  | [] => 0
  | s :: ss => stmtBytes cert s + stmtsBytes cert ss

def targets : Term → List BlockId
  | .jmp t _ => [t]
  | .br _ t _ e _ => [t, e]
  | .brCmp _ _ _ t _ e _ => [t, e]
  | .brCmpImm _ _ _ t _ e _ => [t, e]
  | .ret _ => []
  | .retTagWord _ _ => []
  | .unreach => []

/-- The largest need among the successors of a block. -/
def after (need : Array Nat) : List BlockId → Nat
  | [] => 0
  | t :: ts => max (need.getD t 0) (after need ts)

def blockNeed (cert : AllocCert) (need : Array Nat) (b : Block) : Nat :=
  stmtsBytes cert b.stmts.toList + after need (targets b.term)

def stmtOk (p : Program) : Stmt → Bool
  | .alloc _ size => decide (0 ≤ size.toInt)
  | .call _ lbl _ => (findHelper? p.helpers.toList lbl).isSome
  | .callTagWord _ _ lbl _ => (findHelper? p.helpers.toList lbl).isSome
  | _ => true

def checkFunc (p : Program) (cert : AllocCert) (need : Array Nat) (f : Func) : Bool :=
  f.blocks.toList.all fun b =>
    b.stmts.toList.all (stmtOk p) && decide (blockNeed cert need b ≤ need.getD b.id 0)

/-- The frames of calls of depth up to `maxDepth` end here. -/
def frameTop (maxDepth : Nat) : Nat := 0x200000000 + 4096 * (maxDepth + 1)

/-- The bytes between the deepest frame and the cell. -/
def room (maxDepth : Nat) : Nat := 0x20003FFF8 - frameTop maxDepth

/-- The inequalities, and nothing else: the theorem below depends only on them. -/
def verifyAllocCert (p : Program) (maxDepth : Nat) (cert : AllocCert) : Bool :=
  decide (frameTop maxDepth ≤ 0x20003FFF8) &&
  checkFunc p cert cert.entry p.entry &&
  decide (cert.entry.getD 0 0 ≤ room maxDepth) &&
  p.helpers.toList.all fun h => checkFunc p cert (cert.helper h.labelPrefix) h

/-! ### Computing the certificate -/

private def roundFunc (cert : AllocCert) (cap : Nat) (f : Func) (need : Array Nat) : Array Nat :=
  f.blocks.foldl (init := need) fun need b =>
    let need := need ++ Array.replicate (b.id + 1 - need.size) 0
    need.setIfInBounds b.id (min cap (max (need.getD b.id 0) (blockNeed cert need b)))

def round (p : Program) (cap : Nat) (cert : AllocCert) : AllocCert :=
  { entry := roundFunc cert cap p.entry cert.entry
    helpers := p.helpers.toList.map fun h =>
      (h.labelPrefix, roundFunc cert cap h (cert.helper h.labelPrefix)) }

def rounds (p : Program) (cap : Nat) : Nat → AllocCert → AllocCert
  | 0, cert => cert
  | n + 1, cert => rounds p cap n (round p cap cert)

def blockCount (p : Program) : Nat :=
  p.helpers.foldl (init := p.entry.blocks.size) fun n h => n + h.blocks.size

/-- Without a loop or a recursion that allocates, a longest path visits each block at most once. -/
def computeAllocCert (p : Program) (maxDepth : Nat) : AllocCert :=
  rounds p (room maxDepth + 1) (blockCount p + 1) ⟨#[], []⟩

def checkAllocBound (p : Program) (maxDepth : Nat) : Bool :=
  verifyAllocCert p maxDepth (computeAllocCert p maxDepth)

/-! ### The same check in steps

The kernel cannot evaluate all the rounds of `computeAllocCert` in one declaration of a large program. -/

theorem rounds_cons {p : Program} {cap n : Nat} {c0 c1 c2 : AllocCert} (h : round p cap c0 = c1)
    (t : rounds p cap n c1 = c2) : rounds p cap (n + 1) c0 = c2 := by
  show rounds p cap n (round p cap c0) = c2
  rw [h]
  exact t

theorem rounds_fixpoint {p : Program} {cap : Nat} {c : AllocCert} (h : round p cap c = c) (n : Nat) :
    rounds p cap n c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show rounds p cap n (round p cap c) = c
    rw [h]
    exact ih

theorem checkAllocBound_of_fixpoint {p : Program} {maxDepth k : Nat} {c : AllocCert}
    (hk : k ≤ blockCount p + 1) (hr : rounds p (room maxDepth + 1) k ⟨#[], []⟩ = c)
    (hf : round p (room maxDepth + 1) c = c) (hv : verifyAllocCert p maxDepth c = true) :
    checkAllocBound p maxDepth = true := by
  have all : rounds p (room maxDepth + 1) (blockCount p + 1) ⟨#[], []⟩ = c := by
    have more : ∀ (n m : Nat) (c0 : AllocCert), rounds p (room maxDepth + 1) n c0 = c →
        rounds p (room maxDepth + 1) (n + m) c0 = c := by
      intro n
      induction n with
      | zero =>
        intro m c0 h
        rw [Nat.zero_add, (show c0 = c from h)]
        exact rounds_fixpoint hf m
      | succ n ih =>
        intro m c0 h
        rw [Nat.succ_add]
        exact ih m _ h
    have h := more k (blockCount p + 1 - k) _ hr
    rwa [Nat.add_sub_cancel' hk] at h
  unfold checkAllocBound computeAllocCert
  rw [all]
  exact hv

/-- Why `checkAllocBound` refused. -/
def explainAllocBound (p : Program) (maxDepth : Nat) : Option String :=
  if checkAllocBound p maxDepth then none else
  let cert := computeAllocCert p maxDepth
  let next := round p (room maxDepth + 1) cert
  let funcs := (p.entry.name, cert.entry, next.entry) ::
    p.helpers.toList.map fun h => (h.name, cert.helper h.labelPrefix, next.helper h.labelPrefix)
  match funcs.find? (fun f => f.2.1 != f.2.2) with
  | some f => some s!"`{f.1}` allocates on a loop (lean-svm#258)"
  | none =>
    if frameTop maxDepth ≤ 0x20003FFF8 ∧ room maxDepth < cert.entry.getD 0 0 then
      some s!"`{p.entry.name}` may take {cert.entry.getD 0 0} bytes of stack buffers or more; {room maxDepth} are free"
    else some "an `alloc` of a negative size, a call of a missing function, or calls too deep for a buffer region"

/-- The longest chain of calls from any function, after `checkCallGraph` has found no cycle. It is the depth of
`ReplayLayout.inferFrame`. -/
def callDepth (p : Program) : Nat :=
  let funcs := #[p.entry] ++ p.helpers
  let step := fun (depth : Std.HashMap String Nat) (f : Func) => f.blocks.foldl (init := 0) fun d b =>
    b.stmts.foldl (init := d) fun d s => match s with
      | .call _ lbl _ => max d (depth.getD lbl 0 + 1)
      | .callTagWord _ _ lbl _ => max d (depth.getD lbl 0 + 1)
      | _ => d
  let rounds := (List.range funcs.size).foldl (init := ({} : Std.HashMap String Nat)) fun depth _ =>
    p.helpers.foldl (init := depth) fun depth h => depth.insert h.labelPrefix (step depth h)
  p.helpers.foldl (init := step rounds p.entry) fun d h => max d (step rounds h)

def usesAlloc (p : Program) : Bool :=
  (#[p.entry] ++ p.helpers).any fun f => f.blocks.any fun b => b.stmts.any fun
    | .alloc _ _ => true
    | _ => false

/-- The gate of `certify`: why a program that uses `stackAlloc` is refused. `depth` is taken from the lowered program,
also when `p` is the optimised one: dropping a call must not give more room. -/
def allocGate (p : Program) (depth : Nat := callDepth p) : Option String :=
  if usesAlloc p then explainAllocBound p depth else none

end LeanSVM.Compiler.AllocBound
