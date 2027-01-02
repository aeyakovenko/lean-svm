import LeanSVM.Compiler.MeaningDecls
import Std.Data.HashSet
import Std.Data.HashMap
import LeanSVM.Compiler.MeaningOps
import LeanSVM.Compiler.Meaning

/-!
Prints, for a lowered program, its code read back as a function and the script that proves the
reading (lean-svm#173). The text is checked by the kernel like the rest of a certificate, so nothing
here is trusted. It imports no proofs: the generated module imports `MeaningSame`.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.MeaningGen

open LeanSVM.Compiler.LowerSource

/-- What a lowered variable stands for in the source. -/
private inductive Value where
  | word (term : String)
  /-- In a function with a counter: the counter after one step, or the literal `1`. Every block writes the term itself:
  as a variable of the block it would hide how the counter moved. -/
  | known (term : String)
  /-- A `UInt8`, `UInt16` or `UInt32`, held zero-extended. -/
  | narrow (bits : Nat) (term : String)
  /-- The outcome of a comparison, as the condition that the source would write. -/
  | cond (term : String)
  /-- A `Bool` that the source has as a term. -/
  | bool (term : String)
  /-- A `Bool` that a join or a function takes. The lowered code holds a constructor for a literal and
  a scalar for what it computed: `held` is the lowered value, and `fact` proves which `Bool` it stands
  for. -/
  | flag (term held fact : String)
  /-- An argument that is not read. -/
  | ignored (term : String)
  | unit
  | erased
  /-- A structure with known fields. `whole` is a term of the structure itself, if the source has one. -/
  | record (tag : Nat) (fields : List Value) (whole : Option String)
  deriving Inhabited

/-- The type of an argument in the source: an integer, a `Bool`, or a structure of such types. An
argument that a function made by the compiler ignores stays the lowered value that it is. -/
inductive Shape where
  | word (bits : Nat)
  | bool
  | ignored
  | record (type ctor : String) (tag : Nat) (fields : List (String × Shape))
  deriving Inhabited

/-- What a function of the program is in the source: the types of its arguments, whether it runs in
`SolanaM`, and what it returns, with `none` for `()`. -/
structure Sig where
  params : List Shape
  monadic : Bool
  result : Option Shape
  /-- Whether the compiler made the function, so that the source has no definition of it. What is
  read back is then the definition, and the proof about its caller unfolds it. -/
  lifted : Bool

def Sig.words (s : Sig) : Nat := s.params.length

private def valueOf (bits : Nat) (term : String) : Value :=
  if bits = 64 then .word term else .narrow bits term

/-- What the variable that the source writes as `term` stands for. -/
private partial def Shape.value (term : String) : Shape → Value
  | .word bits => valueOf bits term
  | .bool => .bool term
  | .ignored => .ignored term
  | .record _ _ tag fields =>
    .record tag (fields.map fun (f, s) => s.value s!"({term}).{f}") (some term)

def Shape.type : Shape → String
  | .word bits => s!"_root_.UInt{bits}"
  | .bool => "_root_.Bool"
  | .ignored => "_root_.LeanSVM.Compiler.LowerSemantics.MonoVal"
  | .record type .. => type

private def boolWord (term : String) : String := s!"(_root_.LeanSVM.Compiler.LowerSemantics.boolW {term})"

/-- What the lowered code holds for a value. -/
private partial def Value.held : Value → String
  | .word t | .known t => s!".scalar {t}"
  | .narrow _ t => s!".scalar ({t}).toUInt64"
  | .bool t => s!".scalar {boolWord t}"
  | .cond t => s!".scalar {boolWord s!"(_root_.Decidable.decide ({t}))"}"
  | .flag _ x _ => x
  | .ignored t => t
  | .record tag fields _ => s!".ctor {tag} [{", ".intercalate (fields.map Value.held)}]"
  | .erased => ".erased"
  | _ => ".ctor 0 []"

/-- The integers in a value, as terms, without the `known` ones: a block takes no argument for those. -/
private partial def Value.leaves : Value → List String
  | .word t | .narrow _ t | .bool t | .flag t _ _ | .ignored t => [t]
  | .cond t => [s!"({t})"]
  | .record _ fields _ => fields.flatMap Value.leaves
  | _ => []

/-- The value as a jump passes it: another jump to the same join point may pass another one. -/
private partial def Value.forget : Value → Value
  | .known t => .word t
  | .record tag fields whole => .record tag (fields.map Value.forget) whole
  | x => x

/-- A value with a variable of `name` in place of each integer and `Bool` that is not `known`. -/
private partial def Value.abstract (name : String) : Value → Value
  | .word _ => .word name
  | .narrow bits _ => .narrow bits name
  | .cond _ => .cond name
  | .bool _ => .bool name
  | .flag .. => .flag name s!"x{name}" s!"h{name}"
  | .ignored _ => .ignored name
  | .record tag fields _ => .record tag (fields.zipIdx.map fun (f, i) => f.abstract s!"{name}_{i}") none
  | x => x

/-- From this length on a term is not written twice. -/
private def long (t : String) : Bool := 200 ≤ t.utf8ByteSize

/-- The value with a name in place of each long integer or `Bool`, and the `let`s that bind the
names. A condition stays: it compares terms that are bound here if they are long. -/
private partial def Value.bindLong (name : String) : Value → Value × List String :=
  let bind (t type : String) (mk : String → Value) (x : Value) : Value × List String :=
    if long t then (mk name, [s!"let {name} : {type} := {t}"]) else (x, [])
  fun x => match x with
  | .word t => bind t "_root_.UInt64" .word x
  | .narrow bits t => bind t s!"_root_.UInt{bits}" (.narrow bits) x
  | .bool t => bind t "_root_.Bool" .bool x
  | .record tag fields whole =>
    let parts := fields.zipIdx.map fun (f, i) => f.bindLong s!"{name}_{i}"
    (.record tag (parts.map (·.1)) whole, parts.flatMap (·.2))
  | x => (x, [])

/-- The binders of the variables of such a value, and what a call writes for them. A condition comes with
its `Decidable` instance. -/
private partial def Value.vars : Value → List (String × List String)
  | .word n => [(s!"({n} : _root_.UInt64)", [n])]
  | .narrow bits n => [(s!"({n} : _root_.UInt{bits})", [n])]
  | .cond n => [(s!"({n} : Prop) [_root_.Decidable {n}]", [n, "_"])]
  | .bool n | .flag n _ _ => [(s!"({n} : _root_.Bool)", [n])]
  | .ignored n => [(s!"({n} : {Shape.ignored.type})", [n])]
  | .record _ fields _ => fields.flatMap Value.vars
  | _ => []

/-- The `Bool`s in a value whose lowered value is not known: the term, the lowered value and the fact. -/
private partial def Value.flags : Value → List (String × String × String)
  | .flag t x h => [(t, x, h)]
  | .record _ fields _ => fields.flatMap Value.flags
  | _ => []

/-- What equations about the code take for these `Bool`s, after the variables. -/
private def Value.facts (x : Value) : List String := x.flags.flatMap fun (_, x, h) => [x, h]

private def flagged (x t : String) : String := s!"_root_.LeanSVM.Compiler.Meaning.flag (some {x}) = some {t}"

/-- The binders for them. -/
private def Value.factBinders (x : Value) : String :=
  String.join (x.flags.map fun (t, x, h) => s!" ({x}) ({h} : {flagged x t})")

/-- A value as a `Bool` of which only a fact is known. -/
private def Value.asFlag : Value → Option Value
  | .unit => some (.flag "_root_.Bool.false" "(.ctor 0 [])" "_root_.rfl")
  | .record 1 [] _ => some (.flag "_root_.Bool.true" "(.ctor 1 [])" "_root_.rfl")
  | .cond c =>
    let t := s!"(_root_.Decidable.decide ({c}))"
    some (.flag t s!"(.scalar {boolWord t})" "(_root_.LeanSVM.Compiler.Meaning.flag_bool _)")
  | .bool t => some (.flag t s!"(.scalar {boolWord t})" "(_root_.LeanSVM.Compiler.Meaning.flag_bool _)")
  | .flag t x h => some (.flag t x h)
  | _ => none

/-- The value with `asFlag` at these places. -/
private partial def Value.flagAt (x : Value) (places : List (List Nat)) : Value :=
  if places.contains [] then x.asFlag.getD x else match x with
    | .record tag fields whole =>
      let inside (i : Nat) := places.filterMap fun | j :: rest => if i == j then some rest else none | [] => none
      .record tag (fields.zipIdx.map fun (f, i) => f.flagAt (inside i)) whole
    | x => x

/-- The places at which two abstracted values hold a `Bool` in different ways, if they agree otherwise. -/
private partial def Value.differ : Value → Value → Option (List (List Nat))
  | .record t (f :: fs) _, .record t' (g :: gs) _ => do
    unless t == t' && fs.length == gs.length do none
    let parts ← ((f :: fs).zip (g :: gs)).zipIdx.mapM fun ((a, b), i) => return (← a.differ b).map (i :: ·)
    some parts.flatten
  | a, b =>
    if a.held == b.held && a.vars == b.vars then some []
    else if a.asFlag.isSome && b.asFlag.isSome then some [[]]
    else none

/-- The term of the source for a value of the type `shape`. -/
private partial def Shape.term : Shape → Value → Option String
  | .word 64, .word t | .word 64, .known t => some t
  | .word b, .narrow n t => if b = n then some t else none
  | .bool, .bool t => some t
  | .bool, .cond c => some s!"(_root_.Decidable.decide ({c}))"
  | .ignored, v => some s!"({v.held} : {Shape.ignored.type})"
  | .record _ ctor tag fields, .record tag' values whole => do
    unless tag == tag' && fields.length == values.length do none
    match whole with
    | some t => some t
    | none =>
      let terms ← (fields.zip values).mapM fun ((_, s), v) => s.term v
      some s!"(_root_.{ctor} {" ".intercalate terms})"
  | _, _ => none

/-- How a function of the table takes the argument `name` apart: the pattern on the lowered value, the
term of the source, and the words that must hold less than 64 bits, each with the word made from that term. -/
private partial def Shape.pattern (name : String) : Shape → String × String × List (String × String)
  | .word bits =>
    if bits = 64 then (s!".scalar {name}", name, [])
    else (s!".scalar {name}", s!"{name}.toUInt{bits}", [(name, s!"{name}.toUInt{bits}.toUInt64")])
  | .ignored => (name, name, [])
  | .bool => (s!".scalar {name}", s!"({name} != 0)", [(name, boolWord s!"({name} != 0)")])
  | .record _ ctor tag fields =>
    let parts := fields.zipIdx.map fun ((_, s), i) => s.pattern s!"{name}_{i}"
    (s!".ctor {tag} [{", ".intercalate (parts.map (·.1))}]",
     s!"(_root_.{ctor} {" ".intercalate (parts.map (·.2.1))})", parts.flatMap (·.2.2))

private structure Bound where
  value : Value
  /-- The proof that the lowered environment holds it. -/
  proof : String

private abbrev Env := List (MonoVar × Bound)

private def lib : String := "_root_.LeanSVM.Compiler.Meaning."

private def svm : String := "_root_.LeanSVM."

private def indent (s : String) : String := s.replace "\n" "\n  "

/-- The list of `xs`. From 64 elements on, Lean reads `[a, b]` as nested `let`s, which is too much for it under as many
binders. -/
private def values (xs : List String) : String :=
  if xs.length < 64 then s!"[{", ".intercalate xs}]" else s!"({" :: ".intercalate xs} :: [])"

/-- The proof that a call's arguments have the values that the environment holds. -/
private def argList (proofs : List String) : String :=
  proofs.foldr (fun p rest => s!"({lib}atoms_cons {p} {rest})") s!"({lib}atoms_nil _)"

private def atomVars : List MonoAtom → List MonoVar
  | [] => []
  | .var v :: as => v :: atomVars as
  | _ :: as => atomVars as

private def rhsVars : MonoRhs → List MonoVar
  | .atom a => atomVars [a]
  | .ctor _ as | .app _ as | .externCall _ as => atomVars as
  | .proj _ v => [v]

/-- `xs` without what is in `seen` or comes twice, first places kept: `List.eraseDups` in one pass. -/
private def uniq (xs : List MonoVar) (seen : Std.HashSet MonoVar := ∅) : List MonoVar :=
  (xs.foldl (init := (seen, ([] : List MonoVar))) fun (seen, out) x =>
    if seen.contains x then (seen, out) else (seen.insert x, x :: out)).2.reverse

/-- The variables a block reads and does not bind. `cap` gives what the joins around it read. The lists have no
variable twice, so a block's own reads go in front of what follows without going through it again. -/
private partial def freeVars (cap : List (MonoVar × List MonoVar)) : MonoCode → List MonoVar
  | .letBind v r b =>
    let here := uniq (rhsVars r)
    here ++ (freeVars cap b).filter fun x => x != v && !here.contains x
  | .jp j ps jb b =>
    let own := (freeVars cap jb).filter (!ps.contains ·)
    uniq (freeVars ((j, own) :: cap) b ++ own)
  | .jmp j as => uniq (atomVars as ++ (cap.lookup j).getD [])
  | .cases s alts d =>
    uniq (s :: (alts.flatMap fun (_, ps, b) => (freeVars cap b).filter (!ps.contains ·)) ++
      (d.map (freeVars cap)).getD [])
  | .ret v => [v]
  | .unreach => []

/-- The joins a block jumps to and does not declare. -/
private partial def jumps : MonoCode → List MonoVar
  | .letBind _ _ b => jumps b
  | .jp j _ jb b => (jumps jb ++ (jumps b).filter (· != j)).eraseDups
  | .jmp j _ => [j]
  | .cases _ alts d => (alts.flatMap (fun (_, _, b) => jumps b) ++ (d.map jumps).getD []).eraseDups
  | _ => []

/-- The SDK functions that compiled code calls, with the short name of the fact about each. -/
private def sdk : List (Lean.Name × String × String) :=
  [(`LeanSVM.AccountView.nextCursor, "hnext", "NextCall"), (`LeanSVM.Input.skipAccounts, "hskip", "SkipCall"),
   (`LeanSVM.pubkeyEq, "heq", "EqCall")]

/-- The counter of a function that calls itself. Parameters are given by their place. -/
private inductive Measure where
  /-- Goes down by one, or halves, and the function calls itself only while it is not `0`. -/
  | down (i : Nat) (halves : Bool)
  /-- Goes up by one, and the function calls itself only below the bound. -/
  | up (i : Nat) (bound : Sum Nat UInt64)

/-- The parameters that the measure reads. -/
private def Measure.places : Measure → List Nat
  | .down i _ => [i]
  | .up i (.inl j) => [i, j]
  | .up i (.inr _) => [i]

/-- The measure of the arguments `t`, as a `UInt64` term. -/
private def Measure.term (t : Nat → String) : Measure → String
  | .down i _ => t i
  | .up i (.inl j) => s!"({t j} - {t i})"
  | .up i (.inr n) => s!"(({n} : _root_.UInt64) - {t i})"

/-- The counter after one step. -/
private def Measure.next (t : Nat → String) : Measure → String
  | .down i false => s!"({t i} - (1 : _root_.UInt64))"
  | .down i true => s!"({t i} >>> (1 : _root_.UInt64))"
  | .up i _ => s!"({t i} + (1 : _root_.UInt64))"

/-- What holds where the function calls itself. -/
private def Measure.guard (t : Nat → String) : Measure → String
  | .down i _ => s!"¬{t i} = (0 : _root_.UInt64)"
  | .up i (.inl j) => s!"{t i} < {t j}"
  | .up i (.inr n) => s!"{t i} < ({n} : _root_.UInt64)"

private def Measure.lemma : Measure → String
  | .down _ false => "down_lt"
  | .down _ true => "half_lt"
  | .up .. => "up_lt"

/-- If the condition `c` decides the guard: the arm on which it holds, and the proof from that arm's `g`. -/
private def Measure.decides (t : Nat → String) (m : Measure) (c : String) : Option (Bool × String) :=
  match m with
  | .down i _ =>
    let zero := "(0 : _root_.UInt64)"
    if c == s!"{t i} = {zero}" then some (false, "g")
    else if c == s!"{zero} < {t i}" then some (true, "_root_.LeanSVM.Compiler.Meaning.ne_zero_of_pos g")
    else none
  | .up i b =>
    let n := match b with
      | .inl j => t j
      | .inr n => s!"({n} : _root_.UInt64)"
    if c == s!"{t i} < {n}" then some (true, "g")
    else if c == s!"{n} ≤ {t i}" then some (false, "_root_.UInt64.not_le.mp g")
    else none

/-- A function of the program, as its callers see it. -/
private structure Own where
  name : Lean.Name
  /-- Its place in the program. -/
  index : Nat
  sig : Sig
  /-- Above the measure of everything that it calls. -/
  height : Nat
  /-- How its successes encode their value, as a function. -/
  enc : String
  /-- How they encode `()`, if that is their value. -/
  unit : String
  /-- What its calls are written as in the generated code. -/
  fnName : String
  /-- What goes down at its calls of itself. -/
  measure : Option Measure := none
  /-- Whether it is the function that is being read. -/
  self : Bool := false
  /-- Whether it returns `()` in the source, and here the lowered value, which depends on the path. -/
  differs : Bool := false
  /-- Whether no code of it builds a failure. -/
  total : Bool := false
  /-- The places of the parameters whose words it fails with. -/
  codes : List Nat := []
  /-- For a function without a source: the functions that it calls, also through others like it. -/
  reached : List Lean.Name := []

/-- What the variable `x` holds after a call that succeeds, and the name that the source gives it. -/
private def Own.success (o : Own) (x : MonoVar) : Value × String :=
  match o.sig.result with
  | some shape => (shape.value s!"x{x}", s!"x{x}")
  | none => (if o.unit == ".erased" then .erased else .unit, s!"_u{x}")

/-- The encoding of a word result. -/
private def scalarEnc : String := "_root_.LeanSVM.Compiler.LowerSemantics.MonoVal.scalar"

private def unitEnc (unit : Option String) : String := s!"(fun _ => {unit.getD "(.ctor 0 [])"})"

/-- How a result of this type is held by the lowered code. -/
private def resultEnc (shape : Shape) : String :=
  match shape with
  | .word 64 => scalarEnc
  | _ => s!"(fun r => {(shape.value "r").held})"

/-- The type of the source of what a function returns. -/
private def resultType (result : Option Shape) : String := (result.map Shape.type).getD "_root_.Unit"

/-- The names that the calls of a block and of the blocks after it use. -/
private partial def calls (known : List Lean.Name) : MonoCode → List Lean.Name
  | .letBind _ (.app fn _) b => ((if known.contains fn then [fn] else []) ++ calls known b).eraseDups
  | .letBind _ _ b => calls known b
  | .jp _ _ jb b => (calls known jb ++ calls known b).eraseDups
  | .cases _ alts d =>
    (alts.flatMap (fun (_, _, b) => calls known b) ++ (d.map (calls known)).getD []).eraseDups
  | _ => []

private def known (own : List Own) : List Lean.Name := sdk.map (·.1) ++ own.map (·.name)

private def hypName (own : List Own) (n : Lean.Name) : String :=
  match sdk.find? (·.1 == n), own.find? (·.name == n) with
  | some (_, h, _), _ => h
  | _, some o => if o.self then "hself" else s!"hc{o.index}"
  | _, _ => "_"

private def words (n : Nat) : List String := (List.range n).map (s!"a{·}")

/-- What a function's parameter `t` stands for. -/
private def Shape.param (t : String) : Shape → Value
  | .bool => .flag t s!"x{t}" s!"h{t}"
  | s => s.value t

/-- The lowered arguments for the variables `ws` of a function with these arguments. A `Bool` comes with
the lowered value that holds it. -/
private def heldArgs (params : List Shape) (ws : List String) : List String :=
  (params.zip ws).map fun
    | (.bool, t) => s!"x{t}"
    | (s, t) => (s.value t).held

/-- The variables of `typed`, as a function's equation about its code takes them. -/
private def names (params : List Shape) (ws : List String) : List String :=
  (params.zip ws).flatMap fun
    | (.bool, t) => [t, s!"x{t}", s!"h{t}"]
    | (_, t) => [t]

/-- The variables `ws` with their types. -/
private def typed (params : List Shape) (ws : List String) : String :=
  " ".intercalate <| (params.zip ws).map fun (s, t) => s!"({t} : {s.type})"

/-- The variables `ws` with what `heldArgs` says of them. -/
private def typedHeld (params : List Shape) (ws : List String) : String :=
  " ".intercalate <| (params.zip ws).map fun
    | (.bool, t) => s!"({t} : {Shape.bool.type}) (x{t}) (h{t} : {flagged s!"x{t}" t})"
    | (s, t) => s!"({t} : {s.type})"

/-- How a function of the table takes its arguments `ws` apart. -/
private def patterns (params : List Shape) (ws : List String) :
    List String × List String × List (String × String) :=
  let parts := (params.zip ws).map fun
    | (.bool, t) => (t, s!"({lib}isTrue {t})", [(s!"{lib}flag (some {t})", s!"some ({lib}isTrue {t})")])
    | (s, t) => s.pattern t
  (parts.map (·.1), parts.map (·.2.1), parts.flatMap (·.2.2))

private def inRange (checks : List (String × String)) : Option String :=
  if checks.isEmpty then none
  else some (" ∧ ".intercalate (checks.map fun (t, w) => s!"{t} = {w}"))

/-- What a block assumes about a function that it calls. -/
private def fact (own : List Own) (now : Nat → String) (n : Lean.Name) : String :=
  match sdk.find? (·.1 == n), own.find? (·.name == n) with
  | some (_, _, f), _ => s!"{lib}{f} monoProg monoRodata call"
  | _, some o =>
    -- The arguments of a recursive call must not hide those of the function.
    let ws := if o.self then (List.range o.sig.words).map (s!"b{·}") else words o.sig.words
    let binder := if ws.isEmpty then "" else s!"∀ {typedHeld o.sig.params ws}, "
    let app := " ".intercalate (o.fnName :: ws)
    let xs := heldArgs o.sig.params ws
    let (xs, value) := if o.sig.monadic then
        (xs ++ [".erased"], s!"{lib}liftStep {o.enc} ({app})")
      else (xs, s!"{lib}pureStep {o.enc} ({app})")
    let below := match o.self, o.measure with
      | true, some m => s!"({m.term fun i => s!"b{i}"}).toNat < ({m.term now}).toNat →\n      "
      | _, _ => ""
    s!"{binder}{below}{lib}applyFn monoProg monoRodata call ({reprStr o.name}) [{", ".intercalate xs}]\n" ++
    s!"        = {value}"
  | _, _ => "_root_.False"

/-- A join point, as a jump to it sees it. -/
private structure Join where
  /-- What each jump proves for the call of itself in the body: that the guard holds (`some none`),
  or that the counter in the parameter at this place is below that of the function. -/
  needs : Option (Option Nat) := none
  /-- The block of its body. -/
  name : String
  params : List MonoVar
  /-- What its body reads, its own parameters included, in the order of the block's arguments. -/
  reads : List MonoVar
  /-- The parameter that is the result of a call, if the body does nothing but pass on its error. -/
  call : Option Nat
  /-- What the parameters stand for, with variables `b0`, `b1`, ... Known after the first jump to it. -/
  kinds : Option (List Value) := none

private structure State where
  /-- How the program's successes encode `()`. -/
  unit : Option String := none
  next : Nat := 0
  /-- Finished blocks, a block after the blocks it calls: its definition, and the theorem about its code. -/
  decls : Array (String × String) := #[]
  /-- What is true of a join point, as a definition that the statements about it use: its name and its text. -/
  after : Array (String × String) := #[]
  /-- The blocks' code, a block before the blocks cut out of it. -/
  codes : Array String := #[]
  /-- For each block's code: the code it is cut from, the way down from there, and how many cuts
  lie between that one and it. -/
  cuts : List (String × String × List Nat × Nat) := []
  funs : Array String := #[]
  joins : List (MonoVar × Join) := []
  /-- The list of joins here, in the script of the block: `J` and what the block has declared. -/
  jps : String := "J"
  /-- The functions that are done. -/
  own : List Own := []
  /-- Whether the function at hand is outside `SolanaM`. -/
  pureResult : Bool := false
  /-- What it returns, with `none` for `()`. -/
  result : Option Shape := none
  /-- The `Bool`s that the jumps to a join point hold in different ways: the join point, and the place of
  the parameter, with the way into it if it is a structure. A function is read again when one is found. -/
  flags : List (MonoVar × List Nat) := []
  /-- Whether successes return `()` in two ways. Known after the first reading of the function; the
  second one is with the lowered value as the result. -/
  differs : Bool := false
  /-- The variables of the parameters of the function at hand, and its measure. -/
  params : List MonoVar := []
  measure : Option Measure := none
  /-- What `hg` says here: that the guard of the measure holds (`some none`), or that the counter in
  this variable is below that of the function. -/
  premise : Option (Option MonoVar) := none

private abbrev ReadM := StateT State (Except String)

private def fail {α : Type} (msg : String) : ReadM α := StateT.lift (.error msg)

private def bound (env : Env) (v : MonoVar) : ReadM Bound :=
  match env.lookup v with
  | some b => pure b
  | none => fail s!"variable {v} is not bound"

private def word (env : Env) (v : MonoVar) : ReadM (String × String) := do
  match ← bound env v with
  | ⟨.word t, p⟩ | ⟨.known t, p⟩ => pure (t, p)
  | _ => fail s!"variable {v} is not a word"

/-- A variable that holds an integer of the given width. -/
private def int (bits : Nat) (env : Env) (v : MonoVar) : ReadM (String × String) := do
  match ← bound env v with
  | ⟨.word t, p⟩ | ⟨.known t, p⟩ =>
    if bits = 64 then pure (t, p) else fail s!"variable {v} is a word, not {bits} bits"
  | ⟨.narrow n t, p⟩ => if bits = n then pure (t, p) else fail s!"variable {v} has {n} bits, not {bits}"
  | _ => fail s!"variable {v} is not an integer"

/-- An argument of the type `shape`. -/
private def arg (shape : Shape) (env : Env) (v : MonoVar) : ReadM (String × String) := do
  let b ← bound env v
  match shape.term b.value with
  | some t => pure (t, b.proof)
  | none => fail s!"variable {v} is not of the type that the call takes"

/-- The arguments `vars` of a call that takes `shapes`, and the state after them: their terms, what the
fact about the function takes for them, and the proofs of their values. -/
private def callArgs (shapes : List Shape) (env : Env) (vars : List MonoVar) :
    ReadM (List String × List String × List String) := do
  let parts ← vars.zipIdx.mapM fun (v, i) => do
    let b ← bound env v
    match shapes[i]? with
    | some .bool =>
      let some x := b.value.asFlag | fail s!"variable {v} is not of the type that the call takes"
      pure (x.leaves, x.leaves ++ x.facts, b.proof)
    | some shape =>
      let (t, p) ← arg shape env v
      pure ([t], [t], p)
    | none => pure ([], [], b.proof)
  pure (parts.flatMap (·.1), parts.flatMap (·.2.1), parts.map (·.2.2))

private def setUnit (enc : String) : ReadM Unit := do
  let st ← get
  match st.unit with
  | none => set { st with unit := some enc }
  | some e => unless e == enc do set { st with differs := true }

/-- The end of a block with an action that returns `()` as `enc`, and its proof. If the function returns
`()` in two ways, what is read back returns the lowered value of it. -/
private def endsWith (enc act proof : String) : ReadM (String × List String) := do
  if (← get).differs && (← get).result.isSome then
    pure (s!"({act} >>= fun _ => {svm}SolanaM.pure ({enc} : {Shape.ignored.type}))",
      [s!"refine _root_.Eq.trans ?_ ({lib}lift_unit _ _ _)", s!"exact {proof}"])
  else
    setUnit enc
    pure (act, [s!"exact {proof}"])

private def local' (x : Value) : Bound := ⟨x, "_root_.rfl"⟩

private def captures : ReadM (List (MonoVar × List MonoVar)) := do
  return (← get).joins.map fun (j, i) => (j, i.reads.filter (!i.params.contains ·))

private def joinOf' (j : MonoVar) : ReadM Join := do
  match (← get).joins.lookup j with
  | some i => pure i
  | none => fail s!"the join point {j}"

/-- The proof of a call of `o` from the facts of the block. -/
private def callProof (o : Own) (terms : List String) : ReadM String := do
  let holes := String.join (terms.map (s!" ({·})"))
  match o.self, o.measure with
  | true, some m =>
    match (← get).premise with
    | none => fail s!"a call of {o.name} where its counter is not checked"
    | some none => pure s!"(hself{holes} ({lib}{m.lemma} hg))"
    | some (some _) => pure s!"(hself{holes} hg)"
  | _, _ => pure s!"(hc{o.index}{holes})"

/-- The variables of the parameters that the measure reads. -/
private def measureVars : ReadM (List MonoVar) := do
  let st ← get
  pure <| ((st.measure.map (·.places)).getD [] |>.filterMap (st.params[·]?)) ++
    (st.premise.bind id).toList

/-- `x` as a `known` value if it is the counter after one step, or a `1`, which may be the one of the step. The compiler
computes such a value once, so a call in the body of the loop may come between it and the end of the loop. -/
private def asStep (env : Env) (x : Value) : ReadM Value := do
  let st ← get
  let (.word t, some m) := (x, st.measure) | return x
  let param := fun i => match (st.params[i]?).bind (fun v => env.lookup v) with
    | some ⟨.word t, _⟩ => t
    | _ => "_"
  return if t == "(1 : _root_.UInt64)" || t == m.next param then .known t else x

/-- What `hg` says, given the term of each parameter and, if it is about a counter that was passed
on, the term of that counter. -/
private def premiseText (param : Nat → String) (counter : Option String) : ReadM String := do
  let some m := (← get).measure | fail "no counter"
  match counter with
  | none => pure (m.guard param)
  | some c =>
    let place := match m with | .down i _ | .up i _ => i
    pure s!"({m.term fun i => if i == place then c else param i}).toNat < ({m.term param}).toNat"

/-- The statement that `J` holds the join `j`, with the variables of `env` for what it captures.
The second value is the function applied to them. -/
private def joinFact (env : Env) (jumpName : String) (j : MonoVar) : ReadM String := do
  let i ← joinOf' j
  let some kinds := i.kinds | fail s!"a join point {j} that nothing jumps to"
  let binders := kinds.map fun k => " ".intercalate (k.vars.map (·.1)) ++ k.factBinders
  let binders := binders.filter (· != "")
  let xs := kinds.map Value.held
  let args ← i.reads.flatMapM fun v => do
    match i.params.idxOf? v with
    | some n => pure ((kinds[n]?).map Value.leaves).toList.flatten
    | none => pure (← bound env v).value.leaves
  let st ← get
  let app := " ".intercalate (i.name :: args)
  let value := if st.pureResult then s!"{lib}pureStep _enc_ ({app}) mc" else s!"{lib}liftStep _enc_ ({app}) mc"
  let all := if binders.isEmpty then "∀ mc" else s!"∀ {" ".intercalate binders} mc"
  let all ← match i.needs with
    | none => pure s!"{all}, "
    | some counter =>
      let st ← get
      let param := fun k => match (st.params[k]?).bind (fun v => env.lookup v) with
        | some ⟨.word t, _⟩ => t
        | _ => "_"
      pure s!"{all}, {← premiseText param (counter.map (s!"b{·}"))} →\n        "
  let found := s!"{lib}lookupJ {jumpName} {j} = _root_.Option.some f"
  let run (xs : List String) := s!"{lib}R.out (f {values xs}) mc"
  let ok := s!"{all}{run xs}\n        = {value}"
  let rest := match i.call with
    | none => ok
    | some n =>
      let ys := (List.range kinds.length).map fun k => if k == n then ".ctor 1 [.scalar c, .erased]" else s!"y{k}"
      let others := " ".intercalate ((ys.eraseIdx n) ++ ["c", "mc"])
      s!"({ok}) ∧\n      ∀ {others}, {run ys} = some (.ctor 1 [.scalar c, .erased], mc)"
  -- A statement with a condition on the counter names the parameters of the function: it is written out each time.
  if i.needs.isSome then return s!"∃ f, {found} ∧ {rest}"
  -- Written out in every statement that names the join, these would be elaborated together, which takes minutes.
  let outer := i.reads.filter (!i.params.contains ·)
  let bounds ← outer.mapM fun v => return (← bound env v).value
  let binders := String.join <| (outer.zip bounds).flatMap fun (v, x) =>
    (x.abstract s!"v{v}").vars.map (s!" {·.1}")
  let name := s!"{i.name}_after"
  let type := s!"(_root_.List _root_.LeanSVM.Compiler.LowerSemantics.MonoVal → {lib}R)"
  unless (← get).after.any (·.1 == name) do
    let text := s!"@[reducible] def {name}{binders} (f : {type}) : Prop :=\n  {rest}\n\n"
    modify fun s => { s with after := s.after.push (name, text) }
  let passed := String.join <| bounds.flatMap fun x => x.leaves.map (s!" {·}")
  pure s!"∃ f, {found} ∧ {name}{passed} f"

/-- How variables are computed. Branches use the same numbers again, so this is kept for each place. -/
private abbrev Defs := List (MonoVar × MonoRhs)

/-- The definitions in the body of the join point `j`: its parameters are marked as such. -/
private def inJoin (j : MonoVar) (ps : List MonoVar) (above : Defs) : Defs :=
  ps.zipIdx.map (fun (p, k) => (p, .externCall "parameter" [.var j, .lit (.uint64 k.toUInt64)])) ++ above

/-- The calls of `self`, each with the definitions above it. -/
private partial def selfCallsAt (self : Lean.Name) (above : Defs) : MonoCode → List (Defs × List MonoAtom)
  | .letBind v r b =>
    (match r with | .app f xs => if f == self then [(above, xs)] else [] | _ => []) ++
      selfCallsAt self ((v, r) :: above) b
  | .jp j ps jb b => selfCallsAt self (inJoin j ps above) jb ++ selfCallsAt self above b
  | .cases _ alts d =>
    alts.flatMap (fun (_, _, b) => selfCallsAt self above b) ++ (d.map (selfCallsAt self above)).getD []
  | _ => []

/-- The parameter of a join point with this body that is the result of a call: the body matches it at
once and passes on its error. -/
private def callParam (ps : List MonoVar) : MonoCode → Option Nat
  | .cases r [(0, [_, _], _), (1, [x, y], .letBind z (.ctor 1 [.var x', .var y']) (.ret z'))] none =>
    if x' == x && y' == y && z' == z && x != y then ps.idxOf? r else none
  | _ => none

private def loadWidth (fn : Lean.Name) : Option Nat :=
  [(`LeanSVM.rawLoadU8, 8), (`LeanSVM.rawLoadU16, 16), (`LeanSVM.rawLoadU32, 32), (`LeanSVM.rawLoadU64, 64)].lookup fn

/-- How often `v` is read in the code. -/
private partial def uses (v : MonoVar) : MonoCode → Nat
  | .letBind _ rhs b => (rhsVars rhs).count v + uses v b
  | .cases s alts dflt =>
    (if s == v then 1 else 0) + (alts.map fun a => uses v a.2.2).foldl (· + ·) 0 +
      (dflt.map (uses v)).getD 0
  | .jp _ _ jb b => uses v jb + uses v b
  | .jmp _ args => (atomVars args).count v
  | .ret r => if r == v then 1 else 0
  | .unreach => 0

private def storeWidth (fn : Lean.Name) : Option Nat :=
  [(`LeanSVM.rawStoreU8, 8), (`LeanSVM.rawStoreU16, 16), (`LeanSVM.rawStoreU32, 32),
    (`LeanSVM.rawStoreU64, 64)].lookup fn

mutual

/-- The function term of `code`, and the script proving that `code` computes it. `parent` is the
block's definition and `path` the way from it to `code`. -/
private partial def read (parent : String) (path : List Nat) (env : Env) :
    MonoCode → ReadM (String × List String)
  | .letBind v (.atom .erased) b => step parent path env v .erased "node_erased" b
  | .letBind v (.atom (.lit (.uint64 n))) b =>
    step parent path env v (.word s!"({n} : _root_.UInt64)") "node_lit" b
  | .letBind v (.atom (.lit (.uint8 n))) b =>
    step parent path env v (.narrow 8 s!"({n} : _root_.UInt8)") "node_lit" b
  | .letBind v (.atom (.lit (.uint16 n))) b =>
    step parent path env v (.narrow 16 s!"({n} : _root_.UInt16)") "node_lit" b
  | .letBind v (.atom (.lit (.uint32 n))) b =>
    step parent path env v (.narrow 32 s!"({n} : _root_.UInt32)") "node_lit" b
  | .letBind v (.ctor 0 []) b => step parent path env v .unit "node_ctor _root_.rfl" b
  | .letBind v (.ctor 1 []) b => step parent path env v (.record 1 [] none) "node_ctor _root_.rfl" b
  | .letBind v (.externCall "sol_log_64_" [.var a, .var b, .var c, .var d, .var e])
      (.letBind v' (.ctor 0 [.erased, .erased]) (.ret r)) => do
    unless v' == v && r == v do fail "a log whose result is used"
    let xs ← [a, b, c, d, e].mapM (word env)
    endsWith ".erased" s!"{svm}sysLog64 {" ".intercalate (xs.map (·.1))}"
      s!"{lib}node_log {argList (xs.map (·.2))}"
  | .letBind v (.externCall "sol_log_64_" [.var a, .var b, .var c, .var d, .var e])
      (.letBind v' (.ctor 0 [.erased, .erased]) (.cases s ((0, [x, y], k) :: _) none)) => do
    unless v' == v && s == v do fail "a log in another shape"
    let xs ← [a, b, c, d, e].mapM (word env)
    let env' := (y, local' .erased) :: (x, local' .erased) :: env
    let (t, q) ← enter parent (path ++ [0, 0, 1]) env' k
    pure (s!"{svm}sysLog64 {" ".intercalate (xs.map (·.1))} >>= fun _u{x} =>\n{t}",
      (s!"refine {lib}node_logThen {argList (xs.map (·.2))} (fun _ => ?_)") :: q)
  | .letBind v (.externCall "sol_set_return_data" [.var a, .var b])
      (.letBind v' (.ctor 0 [.erased, .erased]) (.ret r)) => do
    unless v' == v && r == v do fail "return data set before the end"
    let xs ← [a, b].mapM (word env)
    endsWith ".erased" s!"{svm}sysSetReturnData {" ".intercalate (xs.map (·.1))}"
      s!"{lib}node_returnData {argList (xs.map (·.2))}"
  | .letBind v (.externCall "sol_invoke_signed_c" [.var a1, .var a2, .var a3, .var a4, .var a5])
      (.letBind v' (.ctor 0 [.var r, .erased]) (.cases s ((0, [x, y], b) :: _) none)) => do
    unless v' == v && r == v && s == v do fail "a call in another shape"
    let xs ← [a1, a2, a3, a4, a5].mapM (word env)
    let env' := (y, local' .erased) :: (x, local' (.word s!"x{x}")) :: env
    let (t, q) ← enter parent (path ++ [0, 0, 1]) env' b
    pure (s!"{svm}sysInvokeSignedC {" ".intercalate (xs.map (·.1))} >>= fun x{x} =>\n{t}",
      (s!"refine {lib}node_invoke {argList (xs.map (·.2))} (fun x{x} _ => ?_)") :: q)
  | .letBind v (.externCall sym args@(_ :: _ :: _))
      (.letBind v' (.ctor 0 [.var r, .erased]) (.cases s ((0, [x, y], b) :: _) none)) => do
    let some (act, name) := [("sol_create_program_address", "sysCreateProgramAddress", "createAddress"),
      ("sol_try_find_program_address", "sysTryFindProgramAddress", "findAddress"),
      ("sol_sha256", "sysSha256", "sha256")].lookup sym
      | fail s!"the syscall {sym}"
    unless v' == v && r == v && s == v do fail s!"{sym} in another shape"
    let some vars := args.mapM (fun a => match a with | .var p => some p | _ => none)
      | fail s!"{sym} with an erased argument"
    let xs ← vars.mapM (word env)
    let env' := (y, local' .erased) :: (x, local' (.word s!"x{x}")) :: env
    let (t, q) ← enter parent (path ++ [0, 0, 1]) env' b
    pure (s!"{svm}{act} {" ".intercalate (xs.map (·.1))} >>= fun x{x} =>\n{t}",
      (s!"refine {lib}node_answer _root_.rfl " ++
        s!"({lib}{name}_refusal {" ".intercalate (List.replicate xs.length "_")}) " ++
        s!"({lib}{name}_call {" ".intercalate (List.replicate xs.length "_")}) {argList (xs.map (·.2))} (fun x{x} _ => ?_)") :: q)
  | .letBind v (.externCall sym [.var p])
      (.letBind v' (.ctor 0 [.var r, .erased]) (.cases s ((0, [x, y], b) :: _) none)) => do
    let some (act, name) := [("sol_get_clock_sysvar", "sysGetClock", "clock"),
      ("sol_get_rent_sysvar", "sysGetRent", "rent")].lookup sym | fail s!"the syscall {sym}"
    unless v' == v && r == v && s == v do fail s!"{sym} in another shape"
    let (tp, pp) ← word env p
    let env' := (y, local' .erased) :: (x, local' (.word s!"x{x}")) :: env
    let (t, q) ← enter parent (path ++ [0, 0, 1]) env' b
    pure (s!"{svm}{act} {tp} >>= fun x{x} =>\n{t}",
      (s!"refine {lib}node_sysvar {lib}{name}_refusal {lib}{name}_call {argList [pp]} " ++
        s!"(fun x{x} _ => ?_)") :: q)
  | .letBind v (.app fn args) rest@(.cases s alts@((0, [x, y], b) :: _) none) => do
    unless s == v do return (← appStep parent path env v fn args rest)
    let effect (value : Value) (binder act rule : String) := do
      let env' := (y, local' .erased) :: (x, local' value) :: env
      let (t, p) ← enter parent (path ++ [0, 1]) env' b
      pure (s!"{act} >>= fun {binder} =>\n{t}", s!"refine {lib}{rule} (fun {binder} _ => ?_)" :: p)
    -- A load or store does not fail, so it is a call whose error arm is not looked at.
    let access (value : Value) (binder act fact : String) (proofs : List String) :=
      effect value binder act
        s!"node_call ({lib}{fact} _ _ _ _root_.rfl) {argList proofs} (fun _ => ⟨_, _, _root_.rfl⟩)"
    let load (bits : Nat) (a st : MonoVar) := do
      let (ta, pa) ← word env a
      access (valueOf bits s!"x{x}") s!"x{x}" s!"{svm}rawLoadU{bits} {ta}" s!"apply_loadU{bits}"
        [pa, (← bound env st).proof]
    let store (bits : Nat) (a w st : MonoVar) := do
      let (ta, pa) ← word env a
      let (tw, pw) ← int bits env w
      access .erased s!"_u{x}" s!"{svm}rawStoreU{bits} {ta} {tw}" s!"apply_storeU{bits}"
        [pa, pw, (← bound env st).proof]
    match fn, args with
    | `LeanSVM.rawLoadU64, [.var a, .var st] =>
      let (ta, pa) ← word env a
      effect (.word s!"x{x}") s!"x{x}" s!"{svm}rawLoadU64 {ta}"
        s!"node_load64 _root_.rfl {pa} {(← bound env st).proof}"
    | `LeanSVM.rawLoadU8, [.var a, .var st] =>
      let (ta, pa) ← word env a
      effect (.narrow 8 s!"x{x}") s!"x{x}" s!"{svm}rawLoadU8 {ta}"
        s!"node_load8 _root_.rfl {pa} {(← bound env st).proof}"
    | `LeanSVM.rawLoadU16, [.var a, .var st] => load 16 a st
    | `LeanSVM.rawLoadU32, [.var a, .var st] => load 32 a st
    | `LeanSVM.rawStoreU8, [.var a, .var w, .var st] => store 8 a w st
    | `LeanSVM.rawStoreU16, [.var a, .var w, .var st] => store 16 a w st
    | `LeanSVM.rawStoreU32, [.var a, .var w, .var st] => store 32 a w st
    | `LeanSVM.rawStoreU64, [.var a, .var w, .var st] => store 64 a w st
    | `LeanSVM.rawStackAlloc, [.var n, .var st] =>
      let (tn, pn) ← word env n
      access (.word s!"x{x}") s!"x{x}" s!"{svm}rawStackAlloc {tn}" "apply_stackAlloc"
        [pn, (← bound env st).proof]
    | `LeanSVM.AccountView.nextCursor, [.var a, .var st] =>
      let (ta, pa) ← word env a
      let pst := (← bound env st).proof
      effect (.word s!"x{x}") s!"x{x}" s!"{svm}AccountView.nextCursor {ta}"
        s!"node_call (hnext _) {argList [pa, pst]} ({lib}next_total _)"
    | `LeanSVM.Input.skipAccounts, [.var a, .var n, .var st] =>
      let (ta, pa) ← word env a
      let (tn, pn) ← word env n
      let pst := (← bound env st).proof
      effect (.word s!"x{x}") s!"x{x}" s!"{svm}Input.skipAccounts {ta} {tn}"
        s!"node_call (hskip _ _) {argList [pa, pn, pst]} ({lib}skip_total _ _)"
    | `LeanSVM.pubkeyEq, [.var a, .var c, .var st] =>
      let (ta, pa) ← word env a
      let (tc, pc) ← word env c
      let pst := (← bound env st).proof
      let env' := (y, local' .erased) :: (x, local' (.flag s!"k{x}" s!"z{x}" s!"hk{x}")) :: env
      let (t, p) ← read parent (path ++ [0, 1]) env' b
      pure (s!"{svm}pubkeyEq {ta} {tc} >>= fun k{x} =>\n{t}",
        s!"refine {lib}node_callEq heq {argList [pa, pc, pst]} (fun z{x} k{x} hk{x} mc => ?_)" :: p)
    | _, _ =>
      let some o := (← get).own.find? (·.name == fn) | fail s!"no rule for a call of {fn}"
      unless o.sig.monadic do return (← appStep parent path env v fn args rest)
      let dropped := alts matches [_, (1, _, .unreach)]
      let returned := match alts with
        | [_, (1, [x', y'], .ret r)] => x' == x && y' == y && r == v && x != v && y != v
        | _ => false
      if dropped then
        unless o.total && !o.self do fail s!"the error of {fn} is dropped"
      else if !returned then
        let [_, (1, [x', y'], .letBind z (.ctor 1 [.var x'', .var y'']) (.ret z'))] := alts
          | fail s!"the error of {fn} is not passed on"
        unless x' == x && y' == y && x'' == x && y'' == y && z' == z do
          fail s!"the error of {fn} is not passed on"
      let vars := atomVars args
      unless vars.length == args.length && args.length == o.sig.words + 1 do fail s!"the arguments of {fn}"
      let (xs, holes, proofs) ← callArgs o.sig.params env vars
      let app := " ".intercalate (o.fnName :: xs)
      let proof ← callProof o holes
      let (value, binder) := o.success x
      let env' := (y, local' .erased) :: (x, local' value) :: (v, local' (.record 0 [value, .erased] none)) :: env
      let (t, p) ← enter parent (path ++ [0, 1]) env' b
      let line := if dropped then
          let all := String.join (xs.map (s!" {·}"))
          s!"refine {lib}node_call {proof} {argList proofs} ({o.fnName}_total{all}) " ++
            s!"(fun {binder} _ => ?_)"
        else
          let distinct := if returned then "node_bindRet" else "node_bind"
          let apart := if returned then "(by decide) (by decide)" else "(by decide)"
          s!"refine {lib}{distinct} {proof} {argList proofs} {apart} (fun {binder} _ => ?_)"
      pure (s!"{app} >>= fun {binder} =>\n{t}", line :: p)
  | .letBind v (.app fn args) b => appStep parent path env v fn args b
  | .letBind w (.ctor 1 [.var a, .var st]) (.ret r) => do
    unless r == w do fail "unexpected return"
    let (t, p) ← word env a
    pure (s!"{svm}SolanaM.fail {t}", [s!"exact {lib}node_fail {p} {(← bound env st).proof}"])
  | .jp j ps jb b => do
    let st ← get
    let n := st.next
    let name := s!"meaningBlk{n}"
    let mark := st.decls.size
    let needs : Option (Option Nat) := do
      let m ← st.measure
      let self ← st.own.find? (·.self)
      let place : Nat := match m with | .down i _ | .up i _ => i
      let passed := (selfCallsAt self.name [] jb).findSome? fun (_, xs) =>
        match (xs[place]? : Option MonoAtom) with
        | some (.var x) => ps.idxOf? x
        | _ => none
      match passed with
      | some k => some (some k)
      | none =>
        if st.premise.isNone && (calls (known st.own) jb).contains self.name then some none else none
    let premise := match needs with
      | some counter => some (counter.bind (ps[·]?))
      | none => st.premise
    -- The body is read below with this premise, which decides what it takes.
    modify fun s => { s with premise }
    let reads := (freeVars (← captures) jb ++ ps ++ (← measureVars)).eraseDups
    modify fun s => { s with premise := st.premise }
    let call := callParam ps jb
    set { st with next := n + 1, joins := (j, { name, params := ps, reads, needs, call }) :: st.joins }
    -- What follows the join first: its jumps say what the parameters are.
    let jname := s!"(({j}, g{j}) :: {st.jps})"
    modify fun s => { s with jps := jname }
    let (t, p) ← read parent (path ++ [0]) env b
    modify fun s => { s with jps := st.jps }
    let i ← joinOf' j
    let some kinds := i.kinds | fail s!"a join point {j} that nothing jumps to"
    let inner : Env := (ps.zip kinds).map (fun (v, k) => (v, local' k)) ++ env
    let later := (← get).decls.extract mark (← get).decls.size
    modify fun s => { s with decls := s.decls.extract 0 mark }
    modify fun s => { s with premise }
    let (_, _) ← blockAt n parent (path ++ [1]) inner jb
    modify fun s => { s with premise := st.premise }
    modify fun s => { s with decls := s.decls ++ later }
    -- The fact about the join is a theorem of its own, over what the join reads from around it. In the proof of the
    -- block it would be elaborated under all the facts about the joins before it, hundreds in a long function.
    let mut params := ""
    let mut args := ""
    let mut hyps := ""
    let mut proofs := ""
    let mut around : Env := []
    for v in i.reads.filter (!ps.contains ·) do
      let b ← bound env v
      let x := b.value.abstract s!"v{v}"
      params := params ++ String.join (x.vars.map (s!" {·.1}"))
      args := args ++ String.join (b.value.leaves.map (s!" {·}"))
      proofs := proofs ++ String.join (b.value.facts.map (s!" {·}")) ++ s!" {b.proof}"
      hyps := hyps ++ x.factBinders ++ s!"\n    (h{v} : {lib}look l {v} = some ({x.held}))"
      around := (v, ⟨x, s!"h{v}"⟩) :: around
    let statement ← joinFact around s!"(({j}, g{j}) :: J)" j
    let named := kinds.flatMap fun k => k.vars.flatMap (·.2) ++ k.facts
    let intro := " ".intercalate (named ++ ["mc"] ++ (if needs.isSome then ["hg"] else []))
    let taken := i.reads.map fun v => match ps.idxOf? v with
      | some k => kinds[k]?.getD .erased
      | none => ((around.lookup v).map (·.value)).getD .erased
    let values := taken.flatMap Value.leaves
    let inside := calls (known (← get).own) jb
    let st ← get
    let known' := st.own
    let jumpsGuarded ← (jumps jb).anyM fun k => return (← joinOf' k).needs.isSome
    let selfInside := inside.any fun f => known'.any fun o => o.name == f && o.self
    let guardArg := if premise.isSome && (jumpsGuarded || selfInside) then " hg" else ""
    let facts := String.join (inside.map fun f => s!" {hypName known' f}") ++ guardArg
    -- What the block theorem of the join takes besides the values: one list for the binders of the join theorem and
    -- for the arguments at its use. The condition of a loop comes from the jump if the join point has it as a premise.
    let mut extra : List (String × String) := inside.map fun f =>
      (hypName known' f, fact known' (fun i => s!"v{st.params[i]?.getD 0}") f)
    if let some counter := premise then
      if guardArg != "" && needs.isNone then
        extra := extra ++ [("hg", ← premiseText (fun i => s!"v{st.params[i]?.getD 0}") (counter.map (s!"v{·}")))]
    hyps := String.join (extra.map fun (x, type) => s!"\n    ({x} : {type})") ++ hyps
    for k in jumps jb do
      hyps := hyps ++ s!"\n    (hj{k} : {← joinFact around "J" k})"
    let outer := (jumps jb).map fun k => s!" hj{k}"
    -- Where the variable of a parameter or of `env` stands is known: `simp` would try everything in the context.
    let looks := String.join <| ← (i.reads.zip taken).mapM fun (v, x) => do
      let look ← if ps.contains v then pure "_root_.rfl" else pure (← bound around v).proof
      pure (String.join (x.facts.map (s!" {·}")) ++ s!" ({look})")
    let shift := (jumps b).filter (· != j) |>.map fun k =>
      s!"replace hj{k} := {lib}join_cons (g := g{j}) hj{k} (show (({j} : _root_.Nat) == {k}) = false by decide)"
    -- A fact that nothing after this join point needs is dropped: what stays in the context costs at every step.
    let dead := (jumps jb).filter fun k => !(jumps b).contains k
    let drop := s!"clear hg{j}" :: (if dead.isEmpty then [] else
      [s!"clear {" ".intercalate (dead.map (s!"hj{·}"))}"])
    modify fun s => { s with joins := s.joins.filter (·.1 != j) }
    let error := if i.call.isNone then "" else
      s!",\n      fun {" ".intercalate ((ps.drop 1).map fun _ => "_")} _ _ => " ++
        s!"by\n        rw [hg{j}, hc]\n        exact {lib}join_error _root_.rfl _root_.rfl (by decide)"
    let lemma :=
      s!"theorem {name}_join (call : {lib}Calls){params} \{l : {lib}Vars} \{J : {lib}Jps}\n" ++
      s!"    \{jb : _root_.LeanSVM.Compiler.LowerSource.MonoCode} (g{j}) (hg{j} : g{j} = {lib}joinOf monoProg monoRodata call l {ps} jb J)\n" ++
      s!"    (hc : jb = {name}Code){hyps} :\n    {statement} :=\n" ++
      s!"  ⟨g{j}, by simp [{lib}lookupJ], fun {intro} => by\n" ++
      s!"    rw [hg{j}]\n" ++
      -- The unifier does not look through the join by itself.
      s!"    unfold {lib}joinOf\n    simp only [{lib}bindL]\n" ++
      s!"    refine {lib}join_code (code' := {name}Code) hc ?_\n" ++
      s!"    exact {name}_lowered call {" ".intercalate values} _ _ _{facts}{looks}{String.join outer}{error}⟩\n\n"
    modify fun s => { s with decls := s.decls.push ("", lemma) }
    let extraArgs := String.join (extra.map fun (x, _) => s!" {x}")
    pure (t, [s!"refine {lib}node_jp (fun g{j} hg{j} => ?_)",
      s!"have hj{j} := {name}_join call{args} g{j} hg{j} _root_.rfl{extraArgs}{proofs}{String.join outer}"] ++ drop ++ shift ++ p)
  | .jmp j args => do
    let (t, list, taken, guard) ← jump env j args
    let i ← joinOf' j
    let error := if i.call.isSome then ", _" else ""
    pure (t, [s!"obtain ⟨f, hf, hb{error}⟩ := hj{j}", s!"exact {lib}node_jmp hf {list} (hb {taken} mc{guard})"])
  | .ret v => do
    let st ← get
    if !st.pureResult then
      -- The compiler returns the result of a call that it matched before.
      let ⟨.record 0 [x, .erased] _, p⟩ ← bound env v | fail "a return"
      let some t := (match st.result with
        | some shape => shape.term x
        | none => none) | fail "a return of another type"
      return (s!"{svm}SolanaM.pure {t}", [s!"exact {lib}node_ret {p}"])
    let some shape := st.result | fail "a return"
    let (t, p) ← arg shape env v
    pure (t, [s!"exact {lib}node_value {p}"])
  | .letBind w (.ctor 0 [.var a, .var st]) (.ret r) => do
    if (← get).pureResult then return ← build parent path env w 0 [.var a, .var st] (.ret r)
    unless r == w do fail "unexpected return"
    if let some shape := (← get).result then
      let b ← bound env a
      let some t := shape.term b.value | fail "the program returns something else than its type says"
      pure (s!"{svm}SolanaM.pure {t}", [s!"exact {lib}node_ok {b.proof} {(← bound env st).proof}"])
    else
      let b ← bound env a
      if let .ignored _ := b.value then
        modify fun s => { s with differs := true }
        return ("", [])
      let ⟨.unit, p⟩ := b | fail "the program returns something else than `()`"
      setUnit "(.ctor 0 [])"
      pure (s!"{svm}SolanaM.pure ()", [s!"exact {lib}node_ok {p} {(← bound env st).proof}"])
  | .letBind v (.ctor tag args) b => build parent path env v tag args b
  | .letBind _ (.externCall "sol_set_return_data" _) _ =>
    fail "return data set before the end (the syscall witness, not the read-back, refuses such a program first)"
  | .letBind _ (.externCall sym _) _ => fail s!"the syscall {sym}"
  | .letBind .. => fail "a literal or projection"
  | .cases s [(0, [], b0), (1, [], b1)] none => do
    let (c, p, rule) ← match ← bound env s with
      | ⟨.cond c, p⟩ => pure (c, p, "node_if")
      | ⟨.bool t, p⟩ => pure (s!"{t} = true", s!"({lib}look_bool {p})", "node_if")
      | ⟨x, p⟩ =>
        let some (.flag t _ h) := x.asFlag | fail "a match on something else than a comparison"
        pure (s!"{t} = true", s!"{p} {h}", "node_ifFlag")
    let st ← get
    let decided ← match st.measure with
      | some m =>
        let terms ← st.params.mapM fun v => do
          match env.lookup v with
          | some ⟨.word t, _⟩ => pure t
          | _ => pure "_"
        let now := fun i => terms[i]?.getD "_"
        pure ((m.decides now c).map fun (arm, proof) => (arm, s!"have hg : {m.guard now} := {proof}"))
      | none => pure none
    let arm (first : Bool) (path : List Nat) (b : MonoCode) : ReadM (String × List String) := do
      match decided with
      | some (at', line) =>
        if at' == first then
          modify fun s => { s with premise := st.premise <|> some none }
          let (t, p) ← read parent path env b
          modify fun s => { s with premise := st.premise }
          pure (t, line :: p)
        else read parent path env b
      | none => read parent path env b
    let (t1, p1) ← arm true (path ++ [2]) b1
    let (t0, p0) ← arm false (path ++ [1]) b0
    pure (s!"if {c} then\n  {indent t1}\nelse\n  {indent t0}",
      s!"refine {lib}{rule}{if st.pureResult then "Pure" else ""} {p} (fun g => ?_) (fun g => ?_)" :: p1 ++ p0)
  | .cases s ((tag, ps, b) :: _) none => do
    let ⟨.record tag' fields _, p⟩ ← bound env s | fail "a match"
    unless tag == tag' && ps.length == fields.length do fail "a match"
    let env' := (ps.zip fields).map (fun (v, x) => (v, local' x)) ++ env
    let (t, p') ← read parent (path ++ [1]) env' b
    pure (t, s!"refine {lib}node_record {p} _root_.rfl ?_" :: p')
  | .cases .. => fail "a match"
  | .unreach => fail "unreachable code"

/-- A jump: the term, the proof about its arguments, and what the fact about the join takes for them. -/
private partial def jump (env : Env) (j : MonoVar) (args : List MonoAtom) :
    ReadM (String × String × String × String) := do
    let i ← joinOf' j
    unless args.length == i.params.length do fail s!"the arguments of the join point {j}"
    let flags := (← get).flags.filterMap fun (k, place) => if k == j then some place else none
    let values ← args.zipIdx.mapM fun (a, n) => match a with
      | .var v => do
        let b ← bound env v
        let inside := flags.filterMap fun | i :: rest => if i == n then some rest else none | [] => none
        pure (b.value.forget.flagAt inside, s!"{lib}atoms_cons {b.proof}")
      | .erased => pure (Value.erased, s!"{lib}atoms_erased")
      | _ => fail s!"a literal as an argument of the join point {j}"
    let kinds := values.zipIdx.map fun (x, n) => x.1.abstract s!"b{n}"
    match i.kinds with
    | none => modify fun s => { s with joins := s.joins.map fun (k, x) =>
        if k == j then (k, { x with kinds := some kinds }) else (k, x) }
    | some ks =>
      let some places := (ks.zip kinds).zipIdx.mapM fun ((a, b), n) => return (← a.differ b).map (n :: ·)
        | fail s!"jumps to the join point {j} differ"
      modify fun s => { s with flags := s.flags ++ places.flatten.map (j, ·) }
    let args' ← i.reads.flatMapM fun v => do
      match i.params.idxOf? v with
      | some n => pure ((values[n]?).map (·.1.leaves)).toList.flatten
      | none => pure (← bound env v).value.leaves
    let list := values.foldr (fun x rest => s!"({x.2} {rest})") s!"({lib}atoms_nil _)"
    let xs := " ".intercalate (values.flatMap fun (x, _) => x.leaves ++ x.facts)
    let premise ← match i.needs with
      | none => pure ""
      | some none =>
        unless (← get).premise == some none do
          fail s!"a jump to the join point {j} where the counter is not checked"
        pure " hg"
      | some (some k) =>
        let st ← get
        let passed := match args[k]? with | some (.var x) => some x | _ => none
        match st.premise, st.measure with
        | some none, some m => pure s!" ({lib}{m.lemma} hg)"
        | some (some c), _ =>
          unless passed == some c do fail s!"the counter that the join point {j} gets"
          pure " hg"
        | _, _ => fail s!"a jump to the join point {j} where the counter is not checked"
    pure (" ".intercalate (i.name :: args'), list, xs, premise)

/-- A structure built from variables. -/
private partial def build (parent : String) (path : List Nat) (env : Env) (v : MonoVar) (tag : Nat)
    (args : List MonoAtom) (b : MonoCode) : ReadM (String × List String) := do
  let vars := atomVars args
  unless vars.length == args.length && 2 ≤ args.length do
    fail s!"a constructor {tag} with {args.length} fields"
  let bs ← vars.mapM (bound env)
  stepNamed parent path env v (.record tag (bs.map (·.value)) none)
    s!"node_ctor {argList (bs.map (·.proof))}" b

/-- A call whose result is not matched at once. -/
private partial def appStep (parent : String) (path : List Nat) (env : Env) (v : MonoVar) (fn : Lean.Name)
    (args : List MonoAtom) (b : MonoCode) : ReadM (String × List String) := do
    match (← get).own.find? (·.name == fn) with
    | some o =>
      let vars := atomVars args
      let count := if o.sig.monadic then o.sig.words + 1 else o.sig.words
      unless vars.length == args.length && args.length == count do fail s!"the arguments of {fn}"
      let (xs, holes, proofs) ← callArgs o.sig.params env vars
      let app := " ".intercalate (o.fnName :: xs)
      let proof ← callProof o holes
      if o.sig.monadic then
        if let .jmp j ys := b then
          -- The join point matches the result of the call.
          let (value, binder) := o.success v
          let (t, list, taken, guard) ← jump ((v, local' (.record 0 [value, .erased] none)) :: env) j ys
          let i ← joinOf' j
          let some n := i.call | fail s!"the result of {fn} is used"
          unless ys.map (atomVars [·]) |>.zipIdx.all fun (y, i) => (y == [v]) == (i == n) do
            fail s!"the result of {fn} is used"
          let holes := String.join ((ys.drop 1).map fun _ => " _")
          return (s!"{app} >>= fun {binder} =>\n{t}", [s!"obtain ⟨f, hf, hb, he⟩ := hj{j}",
            s!"exact {lib}node_callJmp {proof} {argList proofs} hf\n    " ++
              s!"(fun {binder} mc => ⟨_, {list}, hb {taken} mc{guard}⟩)\n    " ++
              s!"(fun c mc => ⟨_, {list}, he{holes} c mc⟩)"])
        let .ret r := b | fail s!"the result of {fn} is used"
        unless r == v do fail s!"the result of {fn} is used"
        let st ← get
        let tail := s!"{lib}node_tail {proof} {argList proofs}"
        if o.sig.result.isNone then
          let (app, tail) ← if o.self then pure (app, [s!"exact {tail}"]) else endsWith o.unit app tail
          pure (app, tail)
        else
          let differs := o.differs && !st.differs
          unless differs || resultType o.sig.result == resultType st.result do
            fail s!"{fn} ends a function with another result type"
          if differs then set { st with differs }
          pure (app, [s!"exact {tail}"])
      else
        let some shape := o.sig.result | fail s!"the result of {fn}"
        stepNamed parent path env v (shape.value s!"({app})") s!"node_app {proof} {argList proofs}" b
    | none =>
      if let ([.var a, .var w, .var st], .ret r) := (args, b) then
        if let some bits := storeWidth fn then
          unless r == v do fail s!"the result of {fn} is used"
          let (ta, pa) ← word env a
          let (tw, pw) ← int bits env w
          let fact := s!"({lib}apply_storeU{bits} _ _ _ _root_.rfl)"
          return (← endsWith ".erased" s!"{svm}rawStoreU{bits} {ta} {tw}"
            s!"{lib}node_tail {fact} {argList [pa, pw, (← bound env st).proof]}")
      if let ([.var a, .var st], .ret r) := (args, b) then
        if let some bits := loadWidth fn then
          unless r == v do fail s!"the result of {fn} is used"
          unless resultType (some (.word bits)) == resultType (← get).result do
            fail s!"{fn} ends a function with another result type"
          let (ta, pa) ← word env a
          return (s!"{svm}rawLoadU{bits} {ta}", [s!"exact {lib}node_tail ({lib}apply_loadU{bits} _ _ _ _root_.rfl) " ++
            argList [pa, (← bound env st).proof]])
      let some (bits, name) := widthOp fn | fail s!"no rule for a call of {fn}"
      match args with
      | [.var x, .var y] =>
        let (tx, px) ← int bits env x
        let (ty, py) ← int bits env y
        if bits < 64 && (name == "div" || name == "mod") then fail s!"no rule for {fn}"
        let rule := s!"{binaryRule bits name} {px} {py}"
        if let some op := comparisons.lookup name then
          stepNamed parent path env v (.cond s!"{tx} {op} {ty}") rule b
        else
          let some op := binaryOps.lookup name | fail s!"no rule for {fn}"
          stepNamed parent path env v (valueOf bits s!"({tx} {op} {ty})") rule b
      | [.var x] =>
        let some to := target name | fail s!"no rule for {fn}"
        let (tx, px) ← int bits env x
        stepNamed parent path env v (valueOf to s!"({tx}).{name}") s!"{conversionRule bits to} {px}" b
      | _ => fail s!"no rule for a call of {fn}"

private partial def step (parent : String) (path : List Nat) (env : Env) (v : MonoVar) (x : Value)
    (rule : String) (b : MonoCode) : ReadM (String × List String) := do
  let x ← asStep env x
  let (t, p) ← read parent (path ++ [0]) ((v, local' x) :: env) b
  pure (t, s!"refine {lib}{rule} ?_" :: p)

/-- `step` for a value that the generator computed. A value is text, so writing it at each place
that reads it can grow the file exponentially. A long value that is read twice, and a long
structure, goes into a block of its own, where it is a variable and its text is written once. In a
loop with a measure it is bound by a `let` instead: a block's variables are opaque, and the end of
the loop needs to see how the counter moved. -/
private partial def stepNamed (parent : String) (path : List Nat) (env : Env) (v : MonoVar) (x : Value)
    (rule : String) (b : MonoCode) : ReadM (String × List String) := do
  let several := match x with
    | .record .. => true
    | _ => 2 ≤ uses v b
  let (bound, lets) := if several then x.bindLong s!"n{v}" else (x, [])
  if lets.isEmpty then step parent path env v x rule b
  else if (← get).measure.isSome then
    let (t, p) ← step parent path env v bound rule b
    pure (String.join (lets.map (· ++ "\n")) ++ t, lets ++ p)
  else
    let (t, p) ← enter parent (path ++ [0]) ((v, local' x) :: env) b
    pure (t, s!"refine {lib}{rule} ?_" :: p)

/-- A block of its own after each load, store or call, so that no proof is deeper than a few nodes. -/
private partial def enter (parent : String) (path : List Nat) (env : Env) (code : MonoCode) :
    ReadM (String × List String) := do
  let (term, call) ← block parent path env code
  pure (term, [call])

/-- Declares a block's code, function and equation; returns the function applied to its arguments
and the proof that closes a goal about the block. -/
private partial def block (parent : String) (path : List Nat) (env : Env) (code : MonoCode) :
    ReadM (String × String) := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  blockAt n parent path env code

private partial def blockAt (n : Nat) (parent : String) (path : List Nat) (env : Env) (code : MonoCode) :
    ReadM (String × String) := do
  let name := s!"meaningBlk{n}"
  -- A cut from the block before would make unfolding the last of `n` blocks `n` deep, so blocks
  -- are cut from one in every 16.
  let (anchor, full, links) := match (← get).cuts.find? (·.1 == parent) with
    | some (_, anchor, above, links) =>
      if links < 16 then (anchor, above ++ path, links + 1) else (parent, path, 1)
    | none => (parent, path, 1)
  let cut :=
    s!"def {name}Code : _root_.LeanSVM.Compiler.LowerSource.MonoCode :=\n" ++
    s!"  {lib}subCode {full} {anchor}\n\n"
  modify fun s => { s with codes := s.codes.push cut, cuts := (s!"{name}Code", anchor, full, links) :: s.cuts }
  let mut params := ""
  let mut args := ""
  let mut hyps := ""
  let mut proofs := ""
  let mut inner : Env := []
  let own := (← get).own
  let pureResult := (← get).pureResult
  let st ← get
  let used := calls (known own) code
  for n in used do
    hyps := hyps ++ s!"\n    ({hypName own n} : {fact own (fun i => s!"v{st.params[i]?.getD 0}") n})"
  let jumpsGuarded ← (jumps code).anyM fun k => return (← joinOf' k).needs.isSome
  let guardHere := st.premise.isSome &&
    (jumpsGuarded || used.any (fun f => own.any fun o => o.name == f && o.self))
  if let some counter := st.premise then
    if guardHere then
      let text ← premiseText (fun i => s!"v{st.params[i]?.getD 0}") (counter.map (s!"v{·}"))
      hyps := hyps ++ s!"\n    (hg : {text})"
  let free := (freeVars (← captures) code ++ (← measureVars)).eraseDups
  -- A join's body is declared with all that it reads, the parameters that it does not use included.
  let taken : List MonoVar := match (← get).joins.find? (·.2.name == name) with
    | some (_, i) => i.reads
    | none => free
  for v in taken do
    let b ← bound env v
    let x := b.value.abstract s!"v{v}"
    params := params ++ String.join (x.vars.map (s!" {·.1}"))
    args := args ++ String.join (b.value.leaves.map (s!" {·}"))
    proofs := proofs ++ String.join (b.value.facts.map (s!" {·}")) ++ s!" {b.proof}"
    hyps := hyps ++ x.factBinders ++ s!"\n    (h{v} : {lib}look l {v} = some ({x.held}))"
    inner := (v, ⟨x, s!"h{v}"⟩) :: inner
  let around := (← get).jps
  modify fun s => { s with jps := "J" }
  let (term, proof) ← read s!"{name}Code" [] inner code
  modify fun s => { s with jps := around }
  let mut joinProofs := ""
  for j in jumps code do
    hyps := hyps ++ s!"\n    (hj{j} : {← joinFact inner "J" j})"
    joinProofs := joinProofs ++ s!" hj{j}"
  let names := " ".intercalate (taken.flatMap fun v =>
    ((inner.lookup v).map (·.value.leaves)).getD [])
  let result := (← get).result
  let type := if pureResult then resultType result
    else s!"{svm}SolanaM {resultType result}"
  let value := if pureResult then s!"{lib}pureStep _enc_ ({name} {names}) mc"
    else s!"{lib}liftStep _enc_ ({name} {names}) mc"
  let decl :=
    (s!"def {name}{params} : {type} :=\n  {indent term}\n\n",
    s!"theorem {name}_lowered (call : {lib}Calls){params} (l : {lib}Vars) (J : {lib}Jps) (mc)" ++
    s!"{hyps} :\n    {lib}denote monoProg monoRodata call {name}Code l J mc\n" ++
    s!"      = {value} := by\n" ++
    s!"  unfold {name}\n" ++ String.join (proof.map (s!"  {·}\n")) ++ "\n")
  modify fun s => { s with decls := s.decls.push decl, funs := s.funs.push name }
  let facts := String.join (used.map fun n => s!" {hypName own n}") ++ (if guardHere then " hg" else "")
  pure (s!"{name}{args}", s!"exact {name}_lowered call{args} _ _ _{facts}{proofs}{joinProofs}")

end

private def knownDecls : List MonoDecl := [Meaning.nextDecl, Meaning.skipDecl, Meaning.pubkeyEqDecl]

/-- A function of the source as a term. One that is private in its module has no name that another
module can write. -/
private def sourceTerm (n : Lean.Name) : String :=
  match Lean.privatePrefix? n with
  | some p => s!"(private_fn% {p.getPrefix.replacePrefix (.mkSimple "_private") .anonymous} {Lean.privateToUserName n})"
  | none => s!"_root_.{n}"

private def isKnown (d : MonoDecl) : Bool := knownDecls.any (fun k => reprStr k == reprStr d)

/-- The functions that `d` calls, callees before callers, each with its height. -/
private partial def order (decls : List MonoDecl) (seen : List Lean.Name) (d : MonoDecl) :
    List (MonoDecl × Nat) → Except String (List (MonoDecl × Nat)) := fun done => do
  if done.any (·.1.name == d.name) then return done
  if seen.contains d.name then .error s!"the recursive function {d.name}"
  let callees := (calls (decls.map (·.name)) d.body).filter (· != d.name)
  let mut done := done
  let mut height := 1
  for n in callees do
    let some c := decls.find? (·.name == n) | .error s!"a call of {n}"
    unless isKnown c do
      done ← order decls (d.name :: seen) c done
      height := max height ((done.find? (·.1.name == n)).map (·.2 + 1) |>.getD 1)
  return done ++ [(d, height)]

/-- Whether a code builds a failure. -/
private partial def fails : MonoCode → Bool
  | .letBind _ (.ctor 1 _) _ => true
  | .letBind _ (.externCall f _) b => LeanSVM.Compiler.Meaning.refusalSyms.contains f || fails b
  | .letBind _ _ b => fails b
  | .jp _ _ jb b => fails jb || fails b
  | .cases _ alts d => alts.any (fun (_, _, b) => fails b) || (d.map fails).getD false
  | _ => false

/-- The variables bound outside `c` whose words `c` may fail with. A number names different variables in
different branches, so a variable is followed only through the code where it is in scope. `needed` are the
places of the parameters of `self` found so far, and `joins` gives for each join point its parameters and
the variables that its body may fail with. -/
private partial def codeVars (own : List Own) (self : MonoDecl) (needed : List Nat)
    (joins : List (MonoVar × List MonoVar × List MonoVar)) : MonoCode → List MonoVar
  | .letBind w (.ctor 1 [.var a, .var _]) (.ret r) => if w == r then [a] else []
  | .letBind v rhs b =>
    let after := codeVars own self needed joins b
    let given : List MonoVar := match rhs with
      | .atom (.var x) => if after.contains v then [x] else []
      | .app fn args =>
        let places := if fn == self.name then needed else (own.find? (·.name == fn)).map (·.codes) |>.getD []
        places.filterMap fun i => match (args[i]? : Option MonoAtom) with
          | some (.var x) => some x
          | _ => none
      | _ => []
    (given ++ after.filter (· != v)).eraseDups
  | .jp j ps jb b =>
    let inBody := codeVars own self needed joins jb
    (inBody.filter (!ps.contains ·) ++ codeVars own self needed ((j, ps, inBody) :: joins) b).eraseDups
  | .jmp j args =>
    match joins.find? (·.1 == j) with
    | some (_, ps, inBody) => (args.zip ps).filterMap fun ((a : MonoAtom), p) =>
      match a with | .var x => if inBody.contains p then some x else none | _ => none
    | none => []
  | .cases _ alts d =>
    let ofAlts := alts.flatMap fun (_, fields, b) =>
      (codeVars own self needed joins b).filter (!fields.contains ·)
    (ofAlts ++ (d.map (codeVars own self needed joins)).getD []).eraseDups
  | _ => []

/-- What the text of a refusal starts with when there is to be no certificate at all, by any path. -/
def noCertificate : String := "no certificate: "

private def zeroLit : MonoLit → Bool
  | .nat n => n == 0
  | .uint64 v => v == 0
  | .uint32 v => v == 0
  | _ => false

/-- Where `c` fails with the constant `0`, or passes it where a callee fails with what it is given. On
Solana that is a success, so there is no certificate for it. `zeros` are the variables bound to `0`. -/
private partial def zeroCode (own : List Own) (zeros : List MonoVar) : MonoCode → Option String
  | .letBind w (.ctor 1 [.var a, .var _]) (.ret r) =>
    if w == r && zeros.contains a then some "it fails with the code 0" else none
  | .letBind v (.atom (.lit l)) b => zeroCode own (if zeroLit l then v :: zeros else zeros) b
  | .letBind _ (.app fn args) b =>
    let places := (own.find? (·.name == fn)).map (·.codes) |>.getD []
    let zero (i : Nat) : Bool := match (args[i]? : Option MonoAtom) with
      | some (.var x) => zeros.contains x
      | some (.lit l) => zeroLit l
      | _ => false
    match places.find? zero with
    | some i => some s!"argument {i} of {fn}, which it fails with, is 0"
    | none => zeroCode own zeros b
  | .letBind _ _ b => zeroCode own zeros b
  | .jp _ _ jb b => zeroCode own zeros jb <|> zeroCode own zeros b
  | .cases _ alts d =>
    alts.findSome? (fun (_, _, b) => zeroCode own zeros b) <|> d.bind (zeroCode own zeros)
  | _ => none

/-- The places below `words` of the parameters of `d` whose words reach a failure as its code. A call of
`d` by itself fails with the places found so far, so the search is repeated until it finds no more. -/
private partial def codePlaces (own : List Own) (d : MonoDecl) (words : Nat) (needed : List Nat := []) :
    List Nat :=
  let vars := codeVars own d needed [] d.body
  let found := (List.range words).filter fun i => needed.contains i || (d.params[i]?).any vars.contains
  if found.length == needed.length then found else codePlaces own d words found

-- The variable 1 is the parameter in one branch and a constant code in the other one: no place is found.
#guard codePlaces [] ⟨`f, [0], .cases 0 [(0, [], .letBind 1 (.atom (.var 0)) (.ret 1)),
  (1, [], .letBind 1 (.atom (.lit (.uint64 5))) (.letBind 2 (.ctor 1 [.var 1, .var 0]) (.ret 2)))] none⟩ 1 == []

-- The parameter is the code after a join point: its place is found.
#guard codePlaces [] ⟨`f, [0, 1], .jp 2 [3] (.letBind 4 (.ctor 1 [.var 3, .var 1]) (.ret 4)) (.jmp 2 [.var 0])⟩
  2 == [0]

/-- The jumps to join points, each with the definitions above it. -/
private partial def jumpsAt (above : Defs) : MonoCode → List (MonoVar × Defs × List MonoAtom)
  | .letBind v r b => jumpsAt ((v, r) :: above) b
  | .jp j ps jb b => jumpsAt (inJoin j ps above) jb ++ jumpsAt above b
  | .jmp j xs => [(j, above, xs)]
  | .cases _ alts d => alts.flatMap (fun (_, _, b) => jumpsAt above b) ++ (d.map (jumpsAt above)).getD []
  | _ => []

/-- The counter of a function that calls itself. -/
private def measureOf (d : MonoDecl) (shapes : List Shape) : Option Measure := do
  let words := shapes.length
  let isWord (i : Nat) := match shapes[i]? with | some (.word 64) => true | _ => false
  let calls := selfCallsAt d.name [] d.body
  let params := d.params.take words
  let place (v : MonoVar) : Option Nat := params.idxOf? v
  let lit (defs : Defs) (v : MonoVar) : Option UInt64 := match defs.lookup v with
    | some (.atom (.lit (.uint64 n))) => some n
    | _ => none
  -- The step that a variable makes from parameter `i`.
  let direct (i : Nat) (defs : Defs) (x : MonoVar) : Option Nat := do
    let .app f [.var y, .var z] ← defs.lookup x | none
    unless params[i]? == some y do none
    if f == `UInt64.add && lit defs z == some 1 then some 0
    else if f == `UInt64.sub && lit defs z == some 1 then some 1
    else if f == `UInt64.shiftRight && lit defs z == some 1 then some 2
    else none
  -- The same for an argument of a call: a parameter of a join point is what every jump to it passes.
  let jumps := jumpsAt [] d.body
  let step (i : Nat) (defs : Defs) (a : MonoAtom) : Option Nat := do
    let .var x := a | none
    match defs.lookup x with
    | some (.externCall "parameter" [.var j, .lit (.uint64 k)]) =>
      let kinds := (jumps.filter (·.1 == j)).map fun (_, above, xs) =>
        match (xs[k.toNat]? : Option MonoAtom) with
        | some (.var y) => direct i above y
        | _ => none
      let first ← kinds.head?
      if kinds.all (· == first) then first else none
    | _ => direct i defs x
  let unchanged (j : Nat) := calls.all fun (_, xs) => match (xs[j]? : Option MonoAtom) with
    | some (.var x) => params[j]? == some x
    | _ => false
  (List.range words).findSome? fun i => do
    unless isWord i do none
    let (above, xs) ← calls.head?
    let kind ← (xs[i]? : Option MonoAtom).bind (step i above)
    unless calls.all (fun (above, xs) => (xs[i]? : Option MonoAtom).bind (step i above) == some kind) do none
    if kind == 1 then some (.down i false)
    else if kind == 2 then some (.down i true)
    else
      -- The bound that the parameter is compared with, for a call in a join point before the jumps to it.
      let above := above ++ jumps.flatMap (·.2.1)
      let bound ← above.reverse.findSome? fun (_, r) => do
        let .app f [.var y, .var z] := r | none
        let other ← if f == `UInt64.decLt && params[i]? == some y then some z
          else if f == `UInt64.decLe && params[i]? == some z then some y
          else none
        match place other with
        | some j => if unchanged j && isWord j then some (Sum.inl j) else none
        | none => (lit above other).map Sum.inr
      some (.up i bound)

/-- The calls in a code, in order. -/
private partial def apps : MonoCode → List (Lean.Name × List MonoAtom)
  | .letBind _ (.app f xs) b => (f, xs) :: apps b
  | .letBind _ _ b => apps b
  | .jp _ _ jb b => apps jb ++ apps b
  | .cases _ alts d => alts.flatMap (fun (_, _, b) => apps b) ++ (d.map apps).getD []
  | _ => []

/-- The source of an argument that is a parameter, a constant, or a sum or difference of such: its text,
with `name` for parameter `i`, and the parameters that it reads. -/
private partial def argumentSource (params : List MonoVar) (defs : Defs) (name : Nat → String) :
    MonoAtom → Option (String × List Nat)
  | .lit (.uint64 n) => some (s!"({n} : _root_.UInt64)", [])
  | .var v => match params.idxOf? v with
    | some i => some (name i, [i])
    | none => match defs.lookup v with
      | some (.atom a) => argumentSource params defs name a
      | some (.app f [x, y]) => do
        unless f == `UInt64.add || f == `UInt64.sub do none
        let (x, px) ← argumentSource params defs name x
        let (y, py) ← argumentSource params defs name y
        some (s!"(_root_.{f} {x} {y})", px ++ py)
      | _ => none
  | _ => none

/-- A copy of `StepLoop.steps` for one body, when that body is a single call whose arguments are
parameters, constants, and sums and differences of them: the signature of the copy and its source,
written with the variables `a0`, `a1`, ... of its parameters. -/
private def stepsCopy (own : List Own) (d : MonoDecl) : Option (Sig × String × String) := do
  unless (toString d.name).startsWith "LeanSVM.Verify.StepLoop.steps._at_." do none
  -- The captured variables, the index, the bound and the state.
  let words := d.params.length - 1
  let calls := (apps d.body).filter fun (f, _) => f != `UInt64.add && f != `UInt64.sub
  let [(t, _), (f, xs), (self, _)] := calls | none
  unless t == `UInt64.decLt && self == d.name && 2 ≤ words do none
  let o ← own.find? (·.name == f)
  unless o.sig.monadic && o.sig.result.isNone && xs.length == o.sig.words + 1 do none
  let j := words - 2
  -- What is defined above the call: another branch can use the same variable.
  let [(defs, _)] := selfCallsAt f [] d.body | none
  let arguments (index : String) := (xs.take o.sig.words).mapM <|
    argumentSource (d.params.take words) defs fun i => if i == j then index else s!"a{i}"
  let read ← arguments "x"
  -- The place of a parameter that is an argument as it is.
  let places := (xs.take o.sig.words).map fun
    | .var v => d.params.idxOf? v
    | _ => none
  -- A captured variable has the type of the argument that it is, and is a word when it is only computed with.
  let params ← (List.range words).mapM fun i =>
    if i + 2 < words then
      match places.idxOf? (some i) with
      | some k => o.sig.params[k]?
      | none => if read.any (·.2.contains i) then some (.word 64) else none
    else some (.word 64)
  let call (arguments : List (String × List Nat)) :=
    " ".intercalate <| s!"_root_.{f}" :: arguments.map (·.1)
  let source := s!"_root_.LeanSVM.Verify.StepLoop.steps (fun x => {call read}) a{j} a{j + 1}"
  let next := " ".intercalate <| (List.range words).map fun i =>
    if i == j then s!"(a{j} + 1)" else s!"a{i}"
  let unfolded := s!"(if _h : a{j} < a{j + 1} then do\n      {call (← arguments s!"a{j}")}\n      _src_ {next}\n" ++
    "    else return ())"
  some (⟨params, true, none, false⟩, source, unfolded)

/-- The proof of what a block assumes about `n`. -/
private def give (own : List Own) (level : String) (n : Lean.Name) : String :=
  if n == `LeanSVM.AccountView.nextCursor then
    s!"({lib}next_call monoProg monoRodata _ _ (by omega) _root_.rfl _root_.rfl hc)"
  else if n == `LeanSVM.Input.skipAccounts then
    s!"(fun c r => {lib}skip_call monoProg monoRodata _ _ c r (by have := r.toNat_lt; omega) " ++
      "_root_.rfl _root_.rfl hc)"
  else if n == `LeanSVM.pubkeyEq then
    s!"({lib}eq_call monoProg monoRodata meaningPrims _ _ (by omega) _root_.rfl _root_.rfl hc)"
  else match own.find? (·.name == n) with
    | some o =>
      -- Not `a0`, `a1`, ...: the level names the arguments of the caller.
      let ws := (List.range o.sig.words).map (if o.self then (s!"b{·}") else (s!"c{·}"))
      let binders := names o.sig.params ws ++ (if o.self then ["hm"] else [])
      let lambda := if binders.isEmpty then "" else s!"fun {" ".intercalate binders} => "
      let entry := s!"meaningFn{o.index}Entry"
      let below := s!"show 2 ^ 65 * {o.height}"
      let bound := match o.measure with
        | some m =>
          let term := m.term fun i => ws[i]?.getD "_"
          s!"{below} + ({term}).toNat < {level}; have := _root_.UInt64.toNat_lt {term}; "
        | none => s!"{below} < {level}; "
      let args := s!"[{", ".intercalate (heldArgs o.sig.params ws ++
        (if o.sig.monadic then [".erased"] else []))}]"
      let call := s!"{lib}apply_table monoProg monoRodata meaningFns {entry} ({level}) {args} _root_.rfl " ++
        s!"_root_.rfl _root_.rfl (by {bound}omega) hc"
      -- The table's entry checks that the words of narrow arguments are in range.
      let call := if (patterns o.sig.params ws).2.2.isEmpty then call else
        let flags := (o.sig.params.zip ws).flatMap fun
          | (.bool, t) => [lib ++ "boolW_ne_zero", s!"{lib}isTrue_of h{t}", s!"h{t}"]
          | _ => []
        s!"({call}).trans (by show (if _ then _ else _) = _; " ++
          s!"simp [{", ".intercalate flags.eraseDups}])"
      -- A function's call of itself is stated with its source.
      if o.self then s!"({lambda}by rw [← meaningFn{o.index}_source]; exact {call})"
      else s!"({lambda}{call})"
    | none => "_"

/-- The text of one function, in the parts that can be checked in modules of their own. -/
private structure Parts where
  /-- The definitions. They come before all theorems, in the order of the functions. -/
  defs : String
  /-- What the blocks' code computes. It takes what it needs of the callees as premises. -/
  lowered : String
  /-- The comparison with the source, and the properties. It names theorems of the callees. -/
  source : String

/-- The text of the functions read so far, and what the ones after them use of it. -/
private structure Read where
  st : State := {}
  text : String := ""
  /-- The functions that have a theorem `_source`, and its name. -/
  sources : List (Lean.Name × String) := []
  /-- The sources that this text defines itself, and what it reads back of functions without a source. -/
  copies : List String := []
  /-- `text` in parts, one for each function. -/
  parts : List Parts := []

/-- Reads one function back, after those that it calls. -/
private def readFunction (m : MonoProgram) (entry : String) (sig : Lean.Name → Option Sig)
    (done : Read) (f : MonoDecl) (height : Nat) : Except String Read := do
  let mut st := done.st
  let mut text := done.text
  let mut sources := done.sources
  let mut copies := done.copies
  let isEntry := f.name == m.entry
  let copy := stepsCopy st.own f
  let some s := (if isEntry then some ⟨[.word 64], true, none, false⟩ else (copy.map (·.1)) <|> sig f.name)
    | .error s!"the signature of {f.name}"
  let index := (m.decls.findIdx (·.name == f.name))
  let fn := s!"meaningFn{index}"
  -- The entry takes no state.
  let states := if s.monadic && !isEntry then 1 else 0
  unless f.params.length == s.words + states do .error s!"the parameters of {f.name}"
  let ws := words s.words
  let calledBySelf := !(selfCallsAt f.name [] f.body).isEmpty
  let measure := if calledBySelf && !isEntry then measureOf f s.params else none
  if calledBySelf && (measure.isNone || s.lifted) then .error s!"the recursive function {f.name}: no counter found"
  let src := if copy.isSome then s!"meaningSrc{index}" else sourceTerm f.name
  let self : List Own := match measure with
    | some _ => [⟨f.name, index, s, height, "_enc_", "", src, measure, true, false, false, [], []⟩]
    | none => []
  let ofParam (i : Nat) : Value := match s.params[i]? with
    | some shape => shape.param s!"a{i}"
    | none => .erased
  let env : Env := (f.params.zipIdx.map fun (p, i) => (p, local' (ofParam i))).reverse
  let binders := if ws.isEmpty then "" else s!" {typed s.params ws}"
  let body := s!"meaningBody{index}"
  st := { st with pureResult := !s.monadic, result := s.result, unit := none, differs := false, flags := [],
                  decls := #[], after := #[], codes := #[], funs := #[], own := st.own ++ self,
                  params := f.params.take s.words, measure := measure, premise := none }
  let root := s!"meaningBlk{st.next}"
  -- Read again until nothing new is found about how the code holds a `Bool` or `()`.
  let mut start := st
  let mut settled := false
  for _ in [0:64] do
    unless settled do
      let (_, next) ← (block body [] env f.body).run start
      if next.differs == start.differs && next.flags.length == start.flags.length then
        st := next
        settled := true
      else
        start := { start with
          differs := next.differs, flags := next.flags.eraseDups
          result := if next.differs then some .ignored else start.result }
  unless settled do .error s!"the join points of {f.name}"
  let differs := st.differs
  if differs && measure.isSome then .error s!"successes of {f.name} return `()` in two ways"
  let s := { s with result := st.result }
  let enc := (s.result.map resultEnc).getD (unitEnc st.unit)
  let freeWords := (f.params.zipIdx.filter fun (_, i) => i < s.words)
  -- The block takes the arguments that it reads, in the order in which it reads them.
  let mvars := (measure.map (·.places)).getD [] |>.filterMap (f.params[·]?)
  let rootReads := (freeVars [] f.body ++ mvars).eraseDups
  let rootArgs := " ".intercalate <| rootReads.flatMap fun v =>
    (((freeWords.find? (·.1 == v)).map fun (_, i) => (ofParam i).leaves)).getD []
  let type := if !s.monadic then resultType s.result
    else s!"{svm}SolanaM {resultType s.result}"
  let held := heldArgs s.params ws
  let lowered := if ws.isEmpty then "" else s!" {typedHeld s.params ws}"
  let values := f.params.zipIdx.map fun (p, i) =>
    s!"({p}, {(held[i]?).getD ".erased"})"
  let env' := s!"[{", ".intercalate values.reverse}]"
  let used := calls (known st.own) f.body
  let now := fun i => s!"a{i}"
  let hyps := String.join <| used.map fun n => s!"\n    ({hypName st.own n} : {fact st.own now n})"
  let facts := String.join <| used.map fun n => s!" {hypName st.own n}"
  let app := " ".intercalate (fn :: ws)
  let value := if s.monadic then s!"{lib}liftStep {enc} ({app}) mc"
    else s!"{lib}pureStep {enc} ({app}) mc"
  let looks := String.join <| rootReads.map fun v => match f.params.idxOf? v with
    | some i => if s.params[i]? matches some .bool then s!" xa{i} ha{i} _root_.rfl" else " _root_.rfl"
    | none => " _root_.rfl"
  let (pats, ints, checks) := patterns s.params ws
  let pattern := s!"[{", ".intercalate (pats ++
    (if s.monadic && !isEntry then [".erased"] else []))}]"
  let call := " ".intercalate (fn :: ints)
  let runValue := if s.monadic then s!"{lib}liftStep {enc} ({call})"
    else s!"{lib}pureStep {enc} ({call})"
  let runValue := match inRange checks with
    | some c => s!"if {c} then {runValue} else fun _ => _root_.Option.none"
    | none => runValue
  let source := if isEntry && differs then
      s!"theorem meaningEntry_source \{β : Type} (k : {svm}SolanaM β) :\n" ++
      s!"    ({fn} {svm}ACC_MEM_LO >>= fun _ => k) = (_root_.{entry} {svm}ACC_MEM_LO >>= fun _ => k) := by\n"
    else if isEntry then
      -- The entry is compared with the source at the address where the input is.
      s!"theorem meaningEntry_source : {fn} {svm}ACC_MEM_LO = _root_.{entry} {svm}ACC_MEM_LO := by\n"
    else
      -- A recursive function is compared with the unfolding of its source once.
      let unfold := if measure.isSome then
          let eq := if copy.isSome then s!"{src}_eq" else sourceTerm (f.name ++ `eq_def)
          s!"  refine _root_.Eq.trans ?_ ({eq} {" ".intercalate ws}).symm\n"
        else ""
      (if differs then
        let all := " ".intercalate ws
        s!"theorem {fn}_source \{β : Type}{binders} (k : {svm}SolanaM β) :\n" ++
        s!"    ({fn} {all} >>= fun _ => k) = ({src} {all} >>= fun _ => k) := by\n"
      else
        s!"theorem {fn}_source : {fn} = {src} := by\n" ++
        (if ws.isEmpty then "" else s!"  funext {" ".intercalate ws}\n") ++ unfold)
  -- A function without a source has no theorem of its own: it is unfolded where it is called, so what it calls is
  -- called here.
  let reached := used.foldl (init := used) fun all n =>
    all ++ ((st.own.find? (·.name == n)).map (·.reached) |>.getD []).filter (!all.contains ·)
  let calledSources := (sources.filter fun x => reached.contains x.1).map (·.2)
  let list (names : List String) : String := s!"[{", ".intercalate names}]"
  let same := s!"  svm_same {list (fn :: st.funs.toList.reverse)} {list calledSources} {list copies}\n\n"
  let level := s!"2 ^ 65 * {height}"
  let meas := match measure with
    | some m =>
      s!"fun args => {level} + (match args with\n      | {pattern} => ({m.term now}).toNat\n      | _ => 0)"
    | none => s!"fun _ => {level}"
  let mut defs := ""
  if let some (_, source, unfolded) := copy then
    let all := " ".intercalate ws
    defs :=
      s!"def {src}{binders} : {type} :=\n  {source}\n\n" ++
      s!"theorem {src}_eq{binders} :\n    {src} {all} = {unfolded.replace "_src_" src} :=\n" ++
      s!"  _root_.LeanSVM.Verify.StepLoop.steps.eq_def _ _ _\n\n"
    copies := copies ++ [src]
  let bodyDef :=
    s!"def {body} : _root_.LeanSVM.Compiler.LowerSource.MonoCode :=\n" ++
    s!"  (monoProg.decls[{index}]'(by decide)).body\n\n" ++
    String.join st.codes.toList
  let blocks := st.decls.toList.map fun (d, t) => (d.replace "_enc_" enc, t.replace "_enc_" enc)
  -- The definitions of the blocks, then what is true of the join points, which names them, then the theorems.
  let code := String.join (blocks.map (·.1)) ++ String.join (st.after.toList.map fun (_, t) => t.replace "_enc_" enc)
  let fnDef := s!"def {fn}{binders} : {type} := {root} {rootArgs}\n\n"
  let fnLowered :=
    (s!"theorem {fn}_lowered (call : {lib}Calls){lowered}{hyps} (mc) :\n").replace "_enc_" enc ++
    s!"    {lib}denote monoProg monoRodata call (monoProg.decls[{index}]'(by decide)).body\n" ++
    s!"      {env'} [] mc\n" ++
    s!"      = {value} :=\n" ++
    s!"  {root}_lowered call {rootArgs} _ _ _{facts}{looks}\n\n"
  let entryDef :=
    s!"def {fn}Entry : {lib}Fn :=\n" ++
    s!"  ⟨{reprStr f.name}, monoProg.decls[{index}]'(by decide),\n" ++
    s!"    fun args => match args with\n" ++
    s!"      | {pattern} => {runValue}\n" ++
    s!"      | _ => fun _ => _root_.Option.none,\n" ++
    s!"    {meas}⟩\n\n"
  let compare := if s.lifted then "" else source ++ same
  text := text ++ defs ++ bodyDef ++ code ++ String.join (blocks.map (·.2)) ++ fnDef ++ fnLowered ++
    entryDef ++ compare
  let before := text.length
  defs := defs ++ bodyDef ++ code ++ fnDef ++ entryDef
  let lowering := String.join (blocks.map (·.2)) ++ fnLowered
  if s.lifted then copies := copies ++ fn :: st.funs.toList.reverse
  let total := s.monadic && !isEntry && !fails f.body &&
    (calls (known st.own) f.body).all fun n => n == f.name || (st.own.find? (·.name == n)).all fun o =>
      o.total || !o.sig.monadic
  let codes := if s.monadic then codePlaces st.own f s.words else []
  if let some why := zeroCode st.own [] f.body then
    .error s!"{noCertificate}the function {f.name}: {why}. A program that ends with code 0 succeeds on Solana."
  if isEntry && !codes.isEmpty then
    .error s!"{noCertificate}the entry {f.name} fails with a code taken from its argument"
  let own : Own :=
    ⟨f.name, index, s, height, enc, st.unit.getD "(.ctor 0 [])", fn, measure, false, differs, total, codes,
      if s.lifted then reached else []⟩
  sources := if isEntry || s.lifted then sources else sources ++ [(f.name, s!"{fn}_source")]
  -- A property of the function, from the same property of its blocks and of the functions that it calls.
  let property (name goal step : String) : String :=
    let all := " ".intercalate ws
    -- A function that fails with a parameter's word promises no code `0` only for words other than `0`.
    let premised := if name == "codes" then codes else []
    let steps := String.join <| (st.own.filter fun o =>
      reached.contains o.name && !o.self && (if name == "codes" then !o.sig.lifted
      else o.total) && o.sig.monadic).map fun o =>
        if name == "codes" && !o.codes.isEmpty then
          s!"(with_reducible apply {o.fnName}_{name}; all_goals first | assumption | decide) | "
        else s!"with_reducible apply {o.fnName}_{name} | "
    let premises := String.join <| premised.map fun i => s!" (hc{i} : a{i} ≠ 0)"
    let arrows := String.join <| premised.map fun i => s!" a{i} ≠ 0 →"
    let held := String.join <| premised.map fun i => s!" hc{i}"
    let rest := if premised.isEmpty then "" else "; all_goals assumption"
    -- A function without a source is unfolded where it is called: it can get the code of an error.
    let lifted := copies.filter fun c => c.startsWith "meaningFn" || c.startsWith "meaningBlk"
    let byBlocks := s!"svm_blocks {list (fn :: st.funs.toList.reverse ++ lifted)} =>"
    match measure with
    | none =>
      s!"theorem {fn}_{name}{binders}{premises} : {goal} ({fn} {all}) := by\n" ++
      s!"  {byBlocks}\n    first | {steps}{step}\n\n"
    | some m =>
      -- For a recursive function it is by induction on its counter.
      s!"theorem {fn}_{name}_below : ∀ (n : _root_.Nat){binders}, ({m.term now}).toNat < n →{arrows}\n" ++
      s!"    {goal} ({src} {all}) := by\n" ++
      s!"  intro n\n  induction n with\n" ++
      s!"  | zero => intro {all} h; exact absurd h (_root_.Nat.not_lt_zero _)\n" ++
      s!"  | succ n ih =>\n    intro {all} hk{held}\n    rw [← {fn}_source]\n    {byBlocks}\n" ++
      s!"      first\n      | (with_reducible apply ih; exact _root_.Nat.lt_of_lt_of_le (by svm_down) " ++
      s!"(_root_.Nat.le_of_lt_succ hk){rest})\n      | {steps}{step}\n\n" ++
      s!"theorem {fn}_{name}{binders}{premises} : {goal} ({fn} {all}) := by\n" ++
      s!"  rw [{fn}_source]\n  exact {fn}_{name}_below _ {all} (_root_.Nat.lt_succ_self _){held}\n\n"
  if s.monadic && !s.lifted then
    text := text ++ property "codes" "_root_.LeanSVM.Compiler.FrontendDischarge.NeverErr0" "svm_code_step"
  if total then
    text := text ++ property "total" s!"{lib}Total" "svm_total_step"
  st := { st with own := st.own.filter (!·.self) ++ [own] }
  let parts := done.parts ++ [⟨defs, lowering, compare ++ (text.drop before).toString⟩]
  return { st, text, sources, copies, parts }

/-- The table of the functions `read`, callees first, and of those of the SDK. -/
private def tableText (m : MonoProgram) (read : List MonoDecl) : String :=
  let sdkUsed := m.decls.filter isKnown
  let sdkEntry (n : Lean.Name) : String :=
    if n == `LeanSVM.AccountView.nextCursor then s!"{lib}nextFn"
    else if n == `LeanSVM.Input.skipAccounts then s!"{lib}skipFn"
    else s!"({lib}pubkeyEqFn monoProg monoRodata)"
  let entries := read.map (fun f => s!"meaningFn{m.decls.findIdx (·.name == f.name)}Entry") ++
    sdkUsed.map (sdkEntry ·.name)
  s!"def meaningFns : _root_.List {lib}Fn :=\n  [{", ".intercalate entries}]\n\n" ++
  s!"theorem meaningPrims : {lib}Prims monoProg :=\n" ++
  "  ⟨_root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩\n\n"

/-- One theorem for each of the functions `read`: its code computes what the table says. -/
private def soundTexts (m : MonoProgram) (st : State) (read : List MonoDecl) :
    Except String (List String) := do
  let mut done : List Own := []
  let mut texts := []
  for f in read do
    let isEntry := f.name == m.entry
    let some own := st.own.find? (·.name == f.name) | .error "function"
    let s := own.sig
    let fn := own.fnName
    let ws := words s.words
    let (pats, ints, checks) := patterns s.params ws
    let seen := done ++ (if own.measure.isSome then [{ own with self := true }] else [])
    let used := calls (known seen) f.body
    let level := s!"2 ^ 65 * {own.height}" ++
      (own.measure.map fun m => s!" + ({m.term fun i => s!"a{i}"}).toNat").getD ""
    let givens := String.join <| used.map (s!"\n      {give seen level ·}")
    let pattern := s!"[{", ".intercalate (pats ++
      (if s.monadic && !isEntry then [".erased"] else []))}]"
    -- A `Bool` argument also takes the value that holds it, and the check that it does.
    let (given, _) := (s.params.zip (ws.zip ints)).foldl (init := ([], 0)) fun (xs, n) (shape, w, t) =>
      match shape with
      | .bool => (xs ++ [t, w, s!"h{n}"], n + 1)
      | _ => (xs ++ [t], n + (shape.pattern w).2.2.length)
    let proof := s!"({fn}_lowered call{String.join (given.map (s!" {·}"))}" ++
      s!"{givens}\n      mc)"
    texts := texts ++ [
      s!"theorem {fn}_sound : {lib}Fn.Sound monoProg monoRodata meaningFns {fn}Entry := by\n" ++
      s!"  refine ⟨_root_.rfl, fun args l mc r call hc hl h => ?_⟩\n" ++
      s!"  match args, h with\n" ++
      s!"  | {pattern}, h =>\n" ++
      s!"    cases hl\n" ++
      s!"    replace hc : {lib}Agree meaningFns call ({level}) := hc\n" ++
      (match inRange checks with
        | none => s!"    exact {proof}.trans h\n\n"
        | some c =>
          let parts := checks.zipIdx.map fun (_, i) => s!"h{i}"
          -- From the words of the table's entry to the integers of the theorem about the code.
          s!"    change (if {c} then _ else _ : {lib}M) _ = _ at h\n" ++
          s!"    split at h\n    case isFalse => cases h\n    case isTrue hr =>\n" ++
          (if parts.length = 1 then s!"      have {parts.head!} := hr\n"
           else s!"      obtain ⟨{", ".intercalate parts}⟩ := hr\n") ++
          let widths := (checks.zip parts).filter fun ((t, _), _) => !t.startsWith s!"{lib}flag"
          if widths.isEmpty then s!"      exact {proof}.trans h\n\n" else
          s!"      refine _root_.Eq.trans ?_ (({proof}).trans h)\n" ++
          s!"      simp only [{", ".intercalate (widths.map (s!"← {·.2}"))}]\n      try rfl\n\n")]
    done := done ++ [own]
  return texts

/-- What the certificate uses, from the theorems of `soundTexts` for the whole program `read`. -/
private def closingText (m : MonoProgram) (entry : String) (st : State) (read : List MonoDecl) :
    Except String String := do
  let some d := m.decls.head? | .error "no declaration"
  let sdkUsed := m.decls.filter isKnown
  let has (n : Lean.Name) := sdkUsed.any (·.name == n)
  let cases := read.map (fun f => s!"meaningFn{m.decls.findIdx (·.name == f.name)}_sound") ++
    sdkUsed.map (fun d =>
      if d.name == `LeanSVM.AccountView.nextCursor then
        s!"({lib}next_sound monoProg monoRodata meaningPrims _ _root_.rfl)"
      else if d.name == `LeanSVM.Input.skipAccounts then
        s!"({lib}skip_sound monoProg monoRodata meaningPrims _ _root_.rfl _root_.rfl _root_.rfl _root_.rfl)"
      else s!"({lib}eq_sound monoProg monoRodata meaningPrims _ _root_.rfl)")
  if has `LeanSVM.Input.skipAccounts && !has `LeanSVM.AccountView.nextCursor then
    .error "skipAccounts without nextCursor"
  let entryIndex := 0
  let [param] := d.params | .error "lowered entry does not take a single pointer"
  let some entryOwn := st.own.find? (·.name == m.entry) | .error "entry"
  let proofs := String.join (cases.map fun c => s!"    · exact {c}\n")
  let rcases := " | ".intercalate (cases.map (fun _ => "rfl") ++ ["h"])
  let correspondence (space name statement proof last : String) : String :=
    s!"theorem {name} (P : _root_.LeanSVM.Compiler.LowerObservation.Input → " ++
      "_root_.LeanSVM.SvmState → Prop)\n" ++
    "    (hP : ∀ x s, P x s → x.ptr = _root_.LeanSVM.ACC_MEM_LO) :\n" ++
    s!"    _root_.LeanSVM.Compiler.{space}.{statement} P _root_.{entry} monoProg " ++
      "monoRodata :=\n" ++
    s!"  {lib}{proof} monoProg monoRodata ({lib}table meaningFns) meaningFns_ok\n" ++
    s!"    _root_.{entry} {param} (monoProg.decls[{entryIndex}]'(by decide)).body _root_.rfl P hP\n" ++
    (if entryOwn.differs then s!"    (fun mc => {lib}lift_dropped (meaningEntry_source _) mc){last}\n\n" else
      s!"    (fun mc => ⟨{entryOwn.enc},\n" ++
      s!"      _root_.congrArg (fun a => {lib}liftStep {entryOwn.enc} a mc)\n" ++
      s!"        meaningEntry_source⟩){last}\n\n")
  return s!"theorem meaningFns_ok : {lib}CallsOk monoProg monoRodata ({lib}table meaningFns) :=\n" ++
    s!"  {lib}table_ok monoProg monoRodata meaningFns fun f hf => by\n" ++
    s!"    simp only [meaningFns, _root_.List.mem_cons] at hf\n" ++
    s!"    rcases hf with {rcases}\n" ++ proofs ++
    s!"    · cases h\n\n" ++
    s!"theorem neverErr0 : _root_.LeanSVM.Compiler.FrontendDischarge.NeverErr0\n" ++
    s!"    (_root_.{entry} {svm}ACC_MEM_LO) := by\n" ++
    (if entryOwn.differs then
      s!"  exact _root_.LeanSVM.Compiler.FrontendDischarge.NeverErr0.of_dropped (meaningEntry_source _) " ++
        s!"({entryOwn.fnName}_codes _)\n\n"
    else s!"  rw [← meaningEntry_source]\n  exact {entryOwn.fnName}_codes _\n\n") ++
    correspondence "ExecutionContract" "meaningCorrespondenceOrRefuses" "SourceCorrespondenceOrRefusesOn"
      "sourceCorrespondenceOrRefuses" "" ++
    -- What a program that calls others is certified with.
    correspondence "Meaning" "meaningCorrespondenceWithCode" "CorrespondenceWithCodeOn"
      "sourceCorrespondenceWithCode" "" ++
    -- Without a syscall that can be refused, no run of the source is excused.
    (if LeanSVM.Compiler.Meaning.noRefusal m then
      correspondence "ExecutionContract" "meaningCorrespondence" "SourceCorrespondenceOn" "sourceCorrespondence" " (by decide +kernel)"
    else "")

/-- What came of one function of a program: its text, or why it is not read. -/
structure FunctionText where
  name : Lean.Name
  text : Except String String
  /-- The functions that it calls. -/
  calls : List Lean.Name

/-- The text after two lines that say whose it is, for `scripts/check-read-back.sh`. -/
def FunctionText.marked (f : FunctionText) : String :=
  match f.text with
  | .ok text => s!"-- function {f.name}\n-- calls {" ".intercalate (f.calls.map toString)}\n{text}"
  | .error _ => ""

/-- Each function of the program for itself, callees first, to see how far the read-back gets. A function
is left out as well if one that it calls is. Then the text of what follows from those that are read; it is
that of `render` if all are. -/
def renderEach (m : MonoProgram) (entry : String) (sig : Lean.Name → Option Sig) :
    Except String (List FunctionText × String) := do
  let some d := m.decls.head? | .error "no declaration"
  let mut done : Read := {}
  let mut out : List FunctionText := []
  for (f, height) in ← order m.decls [] d [] do
    let used := calls (m.decls.map (·.name)) f.body
    let missing := used.filter fun n =>
      out.any fun o => o.name == n && !o.text.isOk
    let now := if missing.isEmpty then readFunction m entry sig { done with text := "" } f height
      else .error s!"it calls {", ".intercalate (missing.map toString)}"
    out := out ++ [⟨f.name, now.map (·.text), used⟩]
    if let .ok next := now then done := next
  let read := out.filter (·.text.isOk)
  let decls := read.filterMap fun o => m.decls.find? (·.name == o.name)
  let sounds := (read.zip (← soundTexts m done.st decls)).map fun (o, t) => { o with text := .ok t }
  let closing ← if read.length == out.length then closingText m entry done.st decls else pure ""
  return (out, tableText m decls ++ String.join (sounds.map (·.marked)) ++ closing)

/-- The declarations about the source, as one text and in parts. -/
structure Rendered where
  whole : String
  /-- What every other part needs. -/
  defs : String
  /-- One text for each function, in no order. -/
  lowered : List String
  /-- One text for each function, after those of the functions that it calls. -/
  sources : List String
  /-- What follows from all of them. -/
  closing : String

/-- The declarations about the source: `meaningCorrespondence` states that the lowered
program `monoProg` computes what `entry` does. `sig` gives what each function of the program
is in the source. -/
def render (m : MonoProgram) (entry : String) (sig : Lean.Name → Option Sig) :
    Except String Rendered := do
  let some d := m.decls.head? | .error "no declaration"
  unless d.name == m.entry do .error "the entry is not the first declaration"
  let [_] := d.params | .error "lowered entry does not take a single pointer"
  let todo ← order m.decls [] d []
  let mut read : Read := {}
  for (f, height) in todo do
    read ← readFunction m entry sig read f height
  let st := read.st
  let todo := todo.map (·.1)
  let table := tableText m todo
  let sounds ← soundTexts m st todo
  let closing ← closingText m entry st todo
  return {
    whole := read.text ++ table ++ String.join sounds ++ closing
    defs := String.join (read.parts.map (·.defs)) ++ table
    lowered := (read.parts.zip sounds).map fun (p, sound) => p.lowered ++ sound
    sources := (read.parts.map (·.source)).filter (!·.isEmpty)
    closing }

end LeanSVM.Compiler.MeaningGen
