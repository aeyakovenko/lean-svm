import Lean

/-!
# Code that is not its definition

A theorem speaks about the definition of a function, and Lean can compile other code for it. This file finds that. The
compiler refuses it below an entry point (`lowerEntrypoint`), and `#impl_check` in the modules of a program.

It is not complete: a command that changes the environment itself, instead of declaring something, can hide what it did.
-/
set_option autoImplicit false

namespace LeanSVM.Compiler
open Lean

private def peelForallTy (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => peelForallTy b
  | other => other

/-- Exact Lean 4 toolchain `Init.*` modules whose `@[implemented_by]` intrinsics are
    built into Lean itself (never a user-spoofable module-root prefix). -/
private def allowedCoreImplByModules : Std.HashSet Name :=
  Std.HashSet.ofList [
    `Init.Prelude, `Init.Core, `Init.Data.Array.Basic, `Init.Data.Array.BasicAux,
    `Init.Data.Array.Attach, `Init.Data.ByteArray.Basic, `Init.Data.List.Attach,
    `Init.Data.List.BasicAux, `Init.Data.Option.Attach, `Init.Data.Ord.Basic,
    `Init.Data.Repr, `Init.Data.String.Decode, `Init.Data.String.Slice,
    `Init.Data.String.Pattern.Basic, `Init.Data.String.Pattern.String,
    `Init.Data.Vector.Attach, `Init.Data.Format.Basic, `Init.Data.Nat.Internal.Linear,
    `Init.Data.Nat.Internal.SOM, `Init.Data.Int.Linear, `Init.Data.RArray,
    `Init.Data.Float.Model.Unpacked.Basic, `Init.Data.Float.Model.Unpacked.Round,
    `Init.Data.Float.Model.Unpacked.Sign, `Init.Data.FloatArray.Basic,
    `Init.Data.Dyadic.Basic, `Init.Data.AC, `Init.Data.Iterators.Basic,
    `Init.Data.Iterators.Combinators.Monadic.Append, `Init.Dynamic, `Init.Meta.Defs,
    `Init.MetaTypes, `Init.ShareCommon, `Init.System.IO, `Init.System.IOError,
    `Init.System.ST, `Init.Util, `Init.WFExtrinsicFix, `Init.While
  ]

private def isAllowedCoreImplByModule (env : Environment) (nm : Name) : Bool :=
  match env.getModuleIdxFor? nm with
  | some idx => allowedCoreImplByModules.contains (env.header.moduleNames[idx.toNat]!)
  | none => false

private def peelLambdaCount : Expr → Nat × Expr
  | .lam _ _ b _ =>
    let (n, body) := peelLambdaCount b
    (n + 1, body)
  | e => (0, e)

private def isCasesOnCtorIdxBody (p : Name) (numCtors : Nat) (e : Expr) : Bool :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.constName? != some (p.str "casesOn") || args.size < numCtors then false
  else
    let start := args.size - numCtors
    (List.range numCtors).all fun i =>
      let (_, armBody) := peelLambdaCount args[start + i]!
      armBody == .lit (.natVal i)

/-- True iff `nm` is Lean's compiler-generated `T.ctorIdx` for a safe multi-constructor
    non-`Prop` inductive whose kernel body is `T.casesOn` returning `0, 1, ...` and whose
    `T.ctorIdx._impl` is literally the unsafe `getObjTagNat` body at the exact arity. -/
def isAutoInductCtorIdx (env : Environment) (nm implNm : Name) : Bool :=
  if implNm != nm.str "_impl" then false
  else match nm with
  | .str p "ctorIdx" =>
    match env.find? p, env.find? nm, env.find? implNm with
    | some (.inductInfo ind), some (.defnInfo nmDef), some (.defnInfo implDef) =>
      let wantArity := ind.numParams + ind.numIndices + 1
      let (nmArity, nmBody) := peelLambdaCount nmDef.value
      let (implArity, implBody) := peelLambdaCount implDef.value
      let isObjTag := match implBody with
        | .app (.app (.const ``getObjTagNat _) tyArg) (.bvar 0) =>
          tyArg.getAppFn.constName? == some p
        | _ => false
      !ind.isUnsafe && ind.numCtors > 1 &&
        peelForallTy nmDef.type == .const ``Nat [] &&
        nmArity == wantArity && isCasesOnCtorIdxBody p ind.numCtors nmBody &&
        implDef.safety == .unsafe && implArity == wantArity && isObjTag
    | _, _, _ => false
  | _ => false

/-- Why Lean compiles something else than the definition of `n`:
    1. `@[implemented_by]` (`lean-svm#60`). Lean uses it itself for some basic functions and for `ctorIdx`.
    2. Someone wrote a definition with the name `n._unsafe_rec`. Lean makes one for a recursive `n`, marked `partial`,
       and compiles whatever has this name in place of `n`. -/
def replacedCode? (env : Environment) (n : Name) : Option String :=
  match Lean.Compiler.getImplementedBy? env n, env.find? (Lean.Compiler.mkUnsafeRecName n) with
  | some other, made =>
    if isAllowedCoreImplByModule env n || isAutoInductCtorIdx env n other then byHand made
    else some s!"'{n}' which has `@[implemented_by]`"
  | none, made => byHand made
where
  byHand : Option ConstantInfo → Option String
    | some made =>
      if made.isPartial then none else some s!"'{n}', and Lean compiles the handwritten '{made.name}' for it"
    | none => none

/-- `f` and `g` if `ci` states `@f = @g`. With `@[csimp]` on it, Lean compiles `g` for `f`. The attribute can be
    `local`, and then it leaves no trace. So the rules are about the equation. -/
def replacement? (ci : ConstantInfo) : Option (Name × Name) :=
  match ci.type.eq? with
  | some (_, .const f _, .const g _) => some (f, g)
  | _ => none

/-- Whether the equation `thm` is not proved: it is `unsafe`, or it needs an axiom besides the three standard ones. -/
def isUnproved (env : Environment) (thm : Name) : Bool := Id.run do
  if (env.find? thm).any fun ci => ci.isUnsafe || ci.isPartial then return true
  let mut work := #[thm]
  let mut seen : NameSet := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if ci matches .axiomInfo _ then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do return true
    for d in ci.getUsedConstantsAsSet do work := work.push d
  return false

/-- The equations `@f = @g` of the environment, by `f`: each `g` and the name of the equation. -/
def replacements (env : Environment) : Std.HashMap Name (List (Name × Name)) :=
  env.constants.fold (init := {}) fun all thm ci =>
    match replacement? ci with
    | some (f, g) => all.insert f ((g, thm) :: all.getD f [])
    | none => all

end LeanSVM.Compiler
