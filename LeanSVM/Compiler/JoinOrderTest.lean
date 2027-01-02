/-
  Tests for `JoinOrder` (`lean-svm#228`): one definition, compiled four times in one file, each time after more internal
  ids have been used. Lean does not give all four copies the same order of join point parameters. The ELF is the same.
-/
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Runtime

set_option autoImplicit false

namespace LeanSVM.Compiler.JoinOrderTest

open Lean LeanSVM

/-- Use up `n` ids, as a theorem in front of the definition does. -/
elab "use_ids " n:num : command => do
  for _ in [0:n.getNat] do Elab.Command.liftCoreM (discard mkFreshId)

/-- The first `if` makes the rest a join point. Lean extends the join points inside it by the values that are computed
there and used later. -/
macro "the_program " name:ident : command => `(
  def $name (input : Ptr) : SolanaM Unit := do
    let p ← loadU64 input 0
    let q ← loadU64 input 8
    let r ← loadU64 input 16
    if p == 0 then storeU64 input 24 1 else storeU64 input 24 2
    let a := p * 3
    let b := q * 5
    let c := r * 7
    let d := p ^^^ q
    let e := q ^^^ r
    let f := r ^^^ p
    let mut x := 0
    let mut y := 0
    if q == 0 then
      x := a + 1
      y := b + 2
      if r == 0 then storeU64 input 32 1 else storeU64 input 32 2
      storeU64 input 40 (a + b * c + d * e + f)
    else
      storeU64 input 40 3
    storeU64 input 48 (y + f)
    storeU64 input 56 (e * d)
    log64 f e d c x
    storeU64 input 64 (c + b * a))

the_program first
use_ids 1
the_program second
use_ids 2
the_program third
use_ids 3
the_program fourth

def copies : List Name := [``first, ``second, ``third, ``fourth]

/-- The number of different source programs, as Lean compiled them, and of different ELF files. -/
def different (env : Environment) : Except String (Nat × Nat) := do
  let sources ← copies.mapM fun n => do
    let (m, _) ← LowerExtract.extractWritten env n
    return m.decls.map fun d => toString (repr (d.params, d.body))
  let files ← copies.mapM fun n => return (← compileEntrypointCertifiedStrict env n).elfBytes.data
  return (sources.eraseDups.length, files.eraseDups.length)

#eval show CoreM Unit from do
  match different (← getEnv) with
  | .error why => throwError why
  | .ok (sources, files) =>
    unless sources > 1 do throwError "Lean gives the four copies one parameter order: this tests nothing"
    unless files == 1 do throwError "{files} different ELF files of one program"

/-- What a refused certification says of each join point. The names of the parameters are those of the source, so the
four copies have one text. -/
def texts (env : Environment) : List (List String) :=
  copies.map fun n => (List.range 300).filterMap fun j =>
    let msg := ReplayExplain.explain env n s!"refused @@jp {j}"
    if (msg.splitOn "takes").length > 1 then some (msg.replace (toString n) "copy") else none

/-- The join point after the second `if` takes `x` and `y`, in this order in Lean, and its code uses `y` first. -/
def takesYFirst (text : String) : Bool :=
  let takes := ((text.splitOn " takes:").drop 1).headD ""
  match takes.splitOn "`y" with
  | front :: _ :: _ => (front.splitOn "`x").length == 1 && (takes.splitOn "`x").length == 2
  | _ => false

#eval show CoreM Unit from do
  let all := texts (← getEnv)
  unless all.all (!·.isEmpty) do throwError "no join point is explained: this tests nothing"
  unless all.all (·.any takesYFirst) do throwError "a parameter has the name of another:\n{all.take 1}"
  unless all.eraseDups.length == 1 do throwError "the explanation depends on the copy:\n{all.eraseDups.take 2}"

end LeanSVM.Compiler.JoinOrderTest
