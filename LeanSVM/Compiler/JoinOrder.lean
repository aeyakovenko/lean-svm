/-
  LeanSVM.Compiler.JoinOrder (`lean-svm#228`): join point parameters in the order of first use.

  Lean's pass `extendJoinPointContext` adds parameters to a join point in the order of a `HashMap` keyed by internal
  variable ids. One more id anywhere earlier in the file, for example by one more theorem, gives another order, and the
  registers and the bytes follow from it. Here the parameters are put in the order in which the code first uses them.

  The compiler lowers this order (`orderDecl`), and `LowerJoinOrder` orders the source that `certify` reads, with a
  proof that the meaning stays. If the two disagree about parameters that take registers, `certify` refuses the program.
  Parameters that the code never uses come last, in the order in which Lean has them.
-/
import Lean.Compiler.LCNF.Basic
import Std.Data.HashMap

set_option autoImplicit false

namespace LeanSVM.Compiler.JoinOrder

/-- The places `0, 1, ...` of `keys`, the smallest key first. Equal keys stay in their order. -/
def places (keys : List Nat) : List Nat :=
  (keys.zipIdx.mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-- The elements of `xs` at the places `order`. A list of another length is left as it is. -/
def permute {α : Type} (order : List Nat) (xs : List α) : List α :=
  if order.length = xs.length then order.filterMap (xs[·]?) else xs

open Lean Lean.Compiler.LCNF

/-- The variables used so far, each with its rank. -/
private abbrev Uses := Std.HashMap FVarId Nat

private def use (v : FVarId) : StateM Uses Unit :=
  modify fun u => if u.contains v then u else u.insert v u.size

private def useArgs (args : Array (Arg .pure)) : StateM Uses Unit :=
  args.forM fun | .fvar v => use v | _ => pure ()

private def useValue : LetValue .pure → StateM Uses Unit
  | .proj _ _ v _ => use v
  | .const _ _ args _ => useArgs args
  | .fvar v args => do use v; useArgs args
  | .lit _ | .erased => pure ()

/-- The type of a join point with its parameter types in the new order. In mono code none depends on another. -/
private def permuteType (order : List Nat) (n : Nat) (type : Expr) : Expr :=
  let rec go : Nat → Expr → List (Name × Expr × BinderInfo) → Expr
    | n + 1, .forallE x t b i, acc => go n b ((x, t, i) :: acc)
    | _, r, acc => (permute order acc.reverse).foldr (fun (x, t, i) b => .forallE x t b i) r
  go n type []

/-- `jps` holds the order of each join point in scope. -/
private partial def orderCode (jps : List (FVarId × List Nat)) : Code .pure → StateM Uses (Code .pure)
  | .let d k => do
    useValue d.value
    return .let d (← orderCode jps k)
  | .fun d k _ => do
    let value ← orderCode jps d.value
    return .fun (.mk d.fvarId d.binderName d.params d.type value) (← orderCode jps k)
  | .jp d k => do
    let value ← orderCode jps d.value
    let uses ← get
    let order := places (d.params.toList.map fun p => uses.getD p.fvarId uses.size)
    let params := (permute order d.params.toList).toArray
    let type := permuteType order d.params.size d.type
    return .jp (.mk d.fvarId d.binderName params type value) (← orderCode ((d.fvarId, order) :: jps) k)
  | .jmp j args => do
    let args := (permute ((jps.lookup j).getD []) args.toList).toArray
    useArgs args
    return .jmp j args
  | .cases cs => do
    use cs.discr
    -- The default comes last, as in the source that `certify` reads.
    let mut alts := cs.alts
    for last in [false, true] do
      for i in [0:alts.size] do
        match alts[i]! with
        | .alt c ps k _ => if !last then alts := alts.set! i (.alt c ps (← orderCode jps k))
        | .default k => if last then alts := alts.set! i (.default (← orderCode jps k))
    return .cases (.mk cs.typeName cs.resultType cs.discr alts)
  | .return v => do
    use v
    return .return v
  | c => return c

/-- The declaration with the parameters of each join point in the order of first use. -/
def orderDecl (d : Decl .pure) : Decl .pure :=
  match d.value with
  | .code c => { d with value := .code ((orderCode [] c).run' {}) }
  | .extern _ => d

end LeanSVM.Compiler.JoinOrder
