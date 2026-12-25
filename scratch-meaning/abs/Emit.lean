import Prog
import Lean

set_option autoImplicit false

/-!
Writes `Abs.lean` next to `Prog.lean`: the continuations of the lowered entry as typed functions,
and one theorem per block. Handles the operations of the fixture only.
-/

open LeanSVM.Compiler.LowerSource

/-- What a lowered variable holds, as text: its value, and as a word expression if it is one. -/
structure V where
  val : String
  word : Option String := none
  cond : Option String := none
  deriving Inhabited

abbrev Env := List (MonoVar × V)

def get (e : Env) (v : MonoVar) : V := (e.lookup v).getD ⟨"?missing", none, none⟩

def word (e : Env) : MonoAtom → String
  | .var v => (get e v).word.getD "?notword"
  | .lit (.uint64 n) => toString n.toNat
  | _ => "?atom"

def vword (x : String) : V := { val := s!"(.scalar {x})", word := some x }
def verased : V := { val := ".erased" }

structure Join where
  id : MonoVar
  params : List MonoVar
  body : MonoCode
  env : Env
  scope : List MonoVar
  free : List String
  args : List (Option String) := []
  deriving Inhabited

abbrev Gen := StateM (List Join)

def freeVars (e : Env) : List String :=
  (e.reverse.filterMap (fun (_, x) => x.word)).filter (fun w => w == "p" || w.startsWith "x"
    && !w.contains ' ') |>.eraseDups

def paren (l : List String) : String := " ".intercalate l

/-- A call: typed action, its result value given the name bound on success. -/
def action (e : Env) (fn : Lean.Name) (args : List MonoAtom) : Option (String × Bool) :=
  let w := word e
  match toString fn, args with
  | "LeanSVM.rawLoadU64", [a, _] => some (s!"(o.load {w a})", true)
  | "LeanSVM.rawStoreU64", [a, v, _] => some (s!"(o.store {w a} {w v})", false)
  | "Spike.bump", [a, _] => some (s!"(o.bump {w a})", false)
  | "Spike.sum", [a, b, c, _] => some (s!"(o.sum {w a} {w b} {w c})", true)
  | _, _ => none

def pureOp (e : Env) (fn : Lean.Name) (args : List MonoAtom) : Option V :=
  let w := word e
  match toString fn, args with
  | "UInt64.add", [a, b] => some (vword s!"(o.add {w a} {w b})")
  | "UInt64.land", [a, b] => some (vword s!"(o.land {w a} {w b})")
  | "UInt64.decEq", [a, b] =>
    some { val := s!"(.scalar (boolW (o.eq {w a} {w b})))", cond := some s!"o.eq {w a} {w b}" }
  | "UInt64.decLt", [a, b] =>
    some { val := s!"(.scalar (boolW (decide (o.lt {w a} {w b}))))", cond := some s!"o.lt {w a} {w b}" }
  | _, _ => none

partial def walk (e : Env) (scope : List MonoVar) : MonoCode → Gen String
  | .letBind v (.atom .erased) b => walk ((v, verased) :: e) scope b
  | .letBind v (.atom (.lit (.uint64 n))) b => walk ((v, vword (toString n.toNat)) :: e) scope b
  | .letBind v (.app fn args) b => do
    if let some x := pureOp e fn args then return ← walk ((v, x) :: e) scope b
    let some (act, hasValue) := action e fn args | return s!"?call {fn}"
    match b with
    | .ret _ => return act
    | .cases _ alts _ =>
      let some (_, [x, s], ok) := alts.find? (·.1 == 0) | return "?alts"
      let name := s!"x{x}"
      let res : V := { val := if hasValue then s!"(.ctor 0 [.scalar {name}, .erased])"
        else "(.ctor 0 [.erased, .erased])" }
      let xv := if hasValue then vword name else verased
      let rest ← walk ((s, verased) :: (x, xv) :: (v, res) :: e) scope ok
      return s!"o.sbind {act} fun {if hasValue then name else "_"} =>\n  {rest}"
    | _ => return "?shape"
  | .jp j ps jb body => do
    let new : Join := { id := j, params := ps, body := jb, env := e, scope, free := freeVars e }
    modify (· ++ [new])
    walk e (j :: scope) body
  | .jmp j args => do
    let js ← get
    let some jn := js.find? (·.id == j) | return "?jmp"
    let ws := args.map fun a => match a with
      | .var v => (get e v).word
      | _ => none
    set (js.map fun x => if x.id == j then { x with args := ws } else x)
    return s!"(K{j} o {paren jn.free} {paren (ws.filterMap id)})"
  | .cases s alts _ => do
    let some c := (get e s).cond | return "?cases"
    let some (_, _, b0) := alts.find? (·.1 == 0) | return "?b0"
    let some (_, _, b1) := alts.find? (·.1 == 1) | return "?b1"
    let t ← walk e scope b1
    let f ← walk e scope b0
    return s!"if {c} then\n  ({t})\n  else\n  ({f})"
  | _ => return "?code"

partial def code : MonoCode → String
  | .letBind v rhs b => s!"(.letBind {v} {reprArg rhs}\n {code b})"
  | .jp j ps _ b => s!"(.jp {j} {ps} code{j}\n {code b})"
  | .jmp j args => s!"(.jmp {j} {reprArg args})"
  | .cases s alts d =>
    let a := alts.map fun (t, ps, b) => s!"({t}, {ps}, {code b})"
    s!"(.cases {s} [{", ".intercalate a}] {if d.isSome then "?" else "none"})"
  | .ret v => s!"(.ret {v})"
  | .unreach => ".unreach"

def envText (e : Env) : String :=
  "[" ++ ", ".intercalate (e.map fun (v, x) => s!"({v}, {x.val})") ++ "]"

def joinText (js : List Join) (j : MonoVar) : String :=
  match js.find? (·.id == j) with
  | some x => s!"(gjoin W.I {x.params} code{j} (env{j} W.o {paren x.free}) (J{j} W {paren x.free}))"
  | none => "?"

def jpsText (js : List Join) (scope : List MonoVar) : String :=
  "[" ++ ", ".intercalate (scope.map fun j => s!"({j}, {joinText js j})") ++ "]"

def emit : String := Id.run do
  let some d := prog.decls.find? (·.name == prog.entry) | return "?entry"
  let env0 : Env := [(0, vword "p")]
  let (top, js0) := (walk env0 [] d.body).run []
  -- join bodies in the order the joins were met; walking one may meet more
  let mut js := js0
  let mut texts : List (MonoVar × String) := []
  let mut done : List MonoVar := []
  -- a join's parameter types come from its jumps, so walk a join after what jumps to it
  for _ in [0:64] do
    let some jn := js.reverse.find? (fun x => !done.contains x.id && !x.args.isEmpty) | break
    let penv : Env := (jn.params.zip jn.args).foldl (fun e (v, a) =>
      (v, match a with | some _ => vword s!"x{v}" | none => verased) :: e) jn.env
    let (t, js') := (walk penv jn.scope jn.body).run js
    js := js'
    texts := texts ++ [(jn.id, t)]
    done := jn.id :: done
  let mut out := "import World\n\nset_option autoImplicit false\n\
    set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n\n\
    open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics\n\
    open LeanSVM.Compiler.Meaning\n\n"
  -- code, innermost joins first
  for jn in js.reverse do
    out := out ++ s!"def code{jn.id} : MonoCode :=\n {code jn.body}\n\n"
  out := out ++ s!"def codeEntry : MonoCode :=\n {code d.body}\n\n"
  -- typed continuations, outer joins first: later ones call them
  for jn in js do
    let ps := (jn.params.zip jn.args).filterMap fun (v, a) => a.map fun _ => s!"x{v}"
    let t := (texts.lookup jn.id).getD "?"
    out := out ++ s!"def K{jn.id} (o : Ops) ({paren (jn.free ++ ps)} : UInt64) : o.S Unit :=\n  {t}\n\n"
  out := out ++ s!"def KEntry (o : Ops) (p : UInt64) : o.S Unit :=\n  {top}\n\n"
  -- environments and join lists, in order of meeting
  for jn in js do
    out := out ++ s!"abbrev env{jn.id} (o : Ops) ({paren jn.free} : UInt64) : Vars :=\n\x20\x20\
      {envText jn.env}\n\n"
    out := out ++ s!"abbrev J{jn.id} (W : World) ({paren jn.free} : UInt64) : GJps W.I :=\n\x20\x20\
      {jpsText js jn.scope}\n\n"
  let laws := "gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,\n\
    \x20\x20\x20\x20  W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,\n\
    \x20\x20\x20\x20  W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true"
  let loop (extra : String) := s!"  repeat (any_goals (first\n\
    \x20\x20\x20\x20| refine W.bind_load _ _ _ _ (fun _ => ?_)\n\
    \x20\x20\x20\x20| refine W.bind_store _ _ _ _ _ (fun _ => ?_)\n\
    \x20\x20\x20\x20| refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)\n\
    \x20\x20\x20\x20| refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)\n\
    \x20\x20\x20\x20| simp only [{laws}{extra}]\n\
    \x20\x20\x20\x20| simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]\n\
\x20\x20\x20\x20| split))\n"
  -- one theorem per join, outer joins first
  for jn in js do
    let ps := (jn.params.zip jn.args).filterMap fun (v, a) => a.map fun _ => s!"x{v}"
    let argl := (jn.params.zip jn.args).map fun (v, a) => match a with
      | some _ => s!".scalar x{v}"
      | none => ".erased"
    let used := jn.scope.map fun m => s!", join{m}"
    out := out ++ s!"theorem join{jn.id} (W : World) ({paren (jn.free ++ ps)} : UInt64) :\n\x20\x20\x20\x20\
      gjoin W.I {jn.params} code{jn.id} (env{jn.id} W.o {paren jn.free}) (J{jn.id} W {paren jn.free})\n\x20\x20\x20\x20\x20\x20\
      [{", ".intercalate argl}] = W.lift (fun _ => .erased) (K{jn.id} W.o {paren (jn.free ++ ps)}) := by\n\x20\x20\
      unfold gjoin code{jn.id} env{jn.id} J{jn.id} K{jn.id}\n  simp only [bindL]\n\
      {loop (String.join used ++ "")}\n"
  let all := js.map fun x => s!", join{x.id}"
  out := out ++ s!"theorem entryBlock (W : World) (p : UInt64) :\n\x20\x20\x20\x20\
    gdenote W.I codeEntry [(0, .scalar p)] [] = W.lift (fun _ => .erased) (KEntry W.o p) := by\n\x20\x20\
    unfold codeEntry KEntry\n{loop (String.join all ++ "")}"
  return out

#eval show IO Unit from do
  let dir := (← IO.getEnv "OUT").getD "."
  IO.FS.writeFile (System.FilePath.mk dir / "Abs.lean") emit
