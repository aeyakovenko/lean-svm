import LeanSVM.Compiler.MeaningDecls
import LeanSVM.Compiler.MeaningOps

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
  /-- A `UInt8`, `UInt16` or `UInt32`, held zero-extended. -/
  | narrow (bits : Nat) (term : String)
  /-- The outcome of a comparison, as the condition that the source would write. -/
  | cond (term : String)
  /-- What a call of `pubkeyEq` wrote: only a `cases` reads it. -/
  | opaque
  | unit
  | erased

/-- What a function of the program is in the source: the number of its word arguments, whether it
runs in `SolanaM`, and whether it returns a word or `()`. -/
structure Sig where
  words : Nat
  monadic : Bool
  word : Bool

private structure Bound where
  value : Value
  /-- The proof that the lowered environment holds it. -/
  proof : String

private abbrev Env := List (MonoVar × Bound)

private def lib : String := "_root_.LeanSVM.Compiler.Meaning."

private def svm : String := "_root_.LeanSVM."

private def indent (s : String) : String := s.replace "\n" "\n  "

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

/-- The variables a block reads and does not bind. `cap` gives what the joins around it read. -/
private partial def freeVars (cap : List (MonoVar × List MonoVar)) : MonoCode → List MonoVar
  | .letBind v r b => (rhsVars r ++ (freeVars cap b).filter (· != v)).eraseDups
  | .jp j ps jb b =>
    let own := (freeVars cap jb).filter (!ps.contains ·)
    (freeVars ((j, own) :: cap) b ++ own).eraseDups
  | .jmp j as => (atomVars as ++ (cap.lookup j).getD []).eraseDups
  | .cases s alts d =>
    (s :: (alts.flatMap fun (_, ps, b) => (freeVars cap b).filter (!ps.contains ·)) ++
      (d.map (freeVars cap)).getD []).eraseDups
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

/-- The encoding of a word result. -/
private def scalarEnc : String := "_root_.LeanSVM.Compiler.LowerSemantics.MonoVal.scalar"

private def unitEnc (unit : Option String) : String := s!"(fun _ => {unit.getD "(.ctor 0 [])"})"

private def Own.fnName (o : Own) : String := s!"meaningFn{o.index}"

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
  | _, some o => s!"hc{o.index}"
  | _, _ => "_"

private def words (n : Nat) : List String := (List.range n).map (s!"a{·}")

/-- What a block assumes about a function that it calls. -/
private def fact (own : List Own) (n : Lean.Name) : String :=
  match sdk.find? (·.1 == n), own.find? (·.name == n) with
  | some (_, _, f), _ => s!"{lib}{f} monoProg monoRodata call"
  | _, some o =>
    let ws := words o.sig.words
    let binder := if ws.isEmpty then "" else s!"∀ {" ".intercalate ws} : _root_.UInt64, "
    let app := " ".intercalate (o.fnName :: ws)
    let xs := ws.map (s!".scalar {·}")
    let (xs, value) := if o.sig.monadic then
        (xs ++ [".erased"], s!"{lib}liftStep {o.enc} ({app})")
      else (xs, s!"{lib}pureStep ({app})")
    s!"{binder}{lib}applyFn monoProg monoRodata call {reprStr o.name} [{", ".intercalate xs}]\n" ++
    s!"        = {value}"
  | _, _ => "_root_.False"

/-- What a join point takes. -/
private inductive Kind where
  | word
  | narrow (bits : Nat)
  | erased
  deriving BEq

/-- A join point, as a jump to it sees it. -/
private structure Join where
  /-- The block of its body. -/
  name : String
  params : List MonoVar
  /-- What its body reads, its own parameters included, in the order of the block's arguments. -/
  reads : List MonoVar
  /-- Known after the first jump to it. -/
  kinds : Option (List Kind) := none

private structure State where
  /-- How the program's successes encode `()`. -/
  unit : Option String := none
  next : Nat := 0
  /-- Finished declarations, a block after the blocks it calls. -/
  decls : Array String := #[]
  /-- The blocks' code, a block before the blocks cut out of it. -/
  codes : Array String := #[]
  funs : Array String := #[]
  joins : List (MonoVar × Join) := []
  /-- The functions that are done. -/
  own : List Own := []
  /-- Whether the function at hand returns a word. -/
  pureResult : Bool := false
  /-- Whether it returns a word in `SolanaM`. -/
  wordResult : Bool := false

private abbrev ReadM := StateT State (Except String)

private def fail {α : Type} (msg : String) : ReadM α := StateT.lift (.error msg)

private def bound (env : Env) (v : MonoVar) : ReadM Bound :=
  match env.lookup v with
  | some b => pure b
  | none => fail s!"variable {v} is not bound"

private def word (env : Env) (v : MonoVar) : ReadM (String × String) := do
  match ← bound env v with
  | ⟨.word t, p⟩ => pure (t, p)
  | _ => fail s!"variable {v} is not a word"

/-- A variable that holds an integer of the given width. -/
private def int (bits : Nat) (env : Env) (v : MonoVar) : ReadM (String × String) := do
  match ← bound env v with
  | ⟨.word t, p⟩ => if bits = 64 then pure (t, p) else fail s!"variable {v} is a word, not {bits} bits"
  | ⟨.narrow n t, p⟩ => if bits = n then pure (t, p) else fail s!"variable {v} has {n} bits, not {bits}"
  | _ => fail s!"variable {v} is not an integer"

private def valueOf (bits : Nat) (term : String) : Value :=
  if bits = 64 then .word term else .narrow bits term

private def setUnit (enc : String) : ReadM Unit := do
  let st ← get
  match st.unit with
  | none => set { st with unit := some enc }
  | some e => unless e == enc do fail "successes return `()` in two ways"

private def local' (x : Value) : Bound := ⟨x, "_root_.rfl"⟩

private def captures : ReadM (List (MonoVar × List MonoVar)) := do
  return (← get).joins.map fun (j, i) => (j, i.reads.filter (!i.params.contains ·))

private def joinOf' (j : MonoVar) : ReadM Join := do
  match (← get).joins.lookup j with
  | some i => pure i
  | none => fail s!"the join point {j}"

/-- The statement that `J` holds the join `j`, with the variables of `env` for what it captures.
The second value is the function applied to them. -/
private def joinFact (env : Env) (jumpName : String) (j : MonoVar) : ReadM String := do
  let i ← joinOf' j
  let some kinds := i.kinds | fail s!"a join point {j} that nothing jumps to"
  let binders := (kinds.zipIdx.filter (·.1 != .erased)).map fun (k, n) =>
    s!"(b{n} : _root_.UInt{match k with | .narrow bits => bits | _ => 64})"
  let xs := kinds.zipIdx.map fun (k, n) => match k with
    | .word => s!".scalar b{n}"
    | .narrow _ => s!".scalar b{n}.toUInt64"
    | .erased => ".erased"
  let args ← i.reads.filterMapM fun v => do
    match i.params.idxOf? v with
    | some n => pure (if kinds[n]? == some .erased then none else some s!"b{n}")
    | none => match ← bound env v with
      | ⟨.word t, _⟩ => pure (some t)
      | ⟨.narrow _ t, _⟩ => pure (some t)
      | _ => pure none
  let st ← get
  let app := " ".intercalate (i.name :: args)
  let value := if st.pureResult then s!"{lib}pureStep ({app}) mc" else s!"{lib}liftStep _enc_ ({app}) mc"
  let all := if binders.isEmpty then "∀ mc" else s!"∀ {" ".intercalate binders} mc"
  let found := s!"{lib}lookupJ {jumpName} {j} = _root_.Option.some f"
  pure s!"∃ f, {found} ∧ {all}, f [{", ".intercalate xs}] mc\n        = {value}"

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
  | .letBind v (.externCall "sol_log_64_" [.var a, .var b, .var c, .var d, .var e])
      (.letBind v' (.ctor 0 [.erased, .erased]) (.ret r)) => do
    unless v' == v && r == v do fail "a log whose result is used"
    let xs ← [a, b, c, d, e].mapM (word env)
    setUnit ".erased"
    pure (s!"{svm}sysLog64 {" ".intercalate (xs.map (·.1))}",
      [s!"exact {lib}node_log {argList (xs.map (·.2))}"])
  | .letBind v (.app fn args) (.cases s alts@((0, [x, y], b) :: _) none) => do
    unless s == v do fail "a result that is not matched at once"
    let effect (value : Value) (binder act rule : String) := do
      let env' := (y, local' .erased) :: (x, local' value) :: env
      let (t, p) ← enter parent (path ++ [0, 1]) env' b
      -- A store's equation takes the machine only; the others take the loaded word too.
      let binders := if value matches .erased then "_" else s!"{binder} _"
      pure (s!"{act} >>= fun {binder} =>\n{t}", s!"refine {lib}{rule} (fun {binders} => ?_)" :: p)
    match fn, args with
    | `LeanSVM.rawLoadU64, [.var a, .var st] =>
      let (ta, pa) ← word env a
      effect (.word s!"x{x}") s!"x{x}" s!"{svm}rawLoadU64 {ta}"
        s!"node_load64 _root_.rfl {pa} {(← bound env st).proof}"
    | `LeanSVM.rawLoadU8, [.var a, .var st] =>
      let (ta, pa) ← word env a
      effect (.narrow 8 s!"x{x}") s!"x{x}" s!"{svm}rawLoadU8 {ta}"
        s!"node_load8 _root_.rfl {pa} {(← bound env st).proof}"
    | `LeanSVM.rawStoreU64, [.var a, .var w, .var st] =>
      let (ta, pa) ← word env a
      let (tw, pw) ← word env w
      effect .erased s!"_u{x}" s!"{svm}rawStoreU64 {ta} {tw}"
        s!"node_store64 _root_.rfl {pa} {pw} {(← bound env st).proof}"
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
      let .cases s' [(0, [], b0), (1, [], b1)] none := b | fail "a key comparison that is not matched at once"
      unless s' == x do fail "a key comparison that is not matched at once"
      let (ta, pa) ← word env a
      let (tc, pc) ← word env c
      let pst := (← bound env st).proof
      let env' := (y, local' .erased) :: (x, local' .opaque) :: env
      let (t1, p1) ← read parent (path ++ [0, 1, 2]) env' b1
      let (t0, p0) ← read parent (path ++ [0, 1, 1]) env' b0
      let term := s!"{svm}pubkeyEq {ta} {tc} >>= fun k{x} =>\nif k{x} = true then\n  {indent t1}\n" ++
        s!"else\n  {indent t0}"
      let line := s!"refine {lib}node_callEq heq {argList [pa, pc, pst]} " ++
        "(fun _ _ => ?_) (fun _ _ => ?_) (by decide)"
      pure (term, line :: p1 ++ p0)
    | _, _ =>
      let some o := (← get).own.find? (·.name == fn) | fail s!"no rule for a call of {fn}"
      unless o.sig.monadic do fail s!"the result of the pure function {fn} is matched"
      let .cases _ [_, (1, [x', y'], .letBind z (.ctor 1 [.var x'', .var y'']) (.ret z'))] none :=
          (MonoCode.cases s alts none) | fail s!"the error of {fn} is not passed on"
      unless x' == x && y' == y && x'' == x && y'' == y && z' == z do
        fail s!"the error of {fn} is not passed on"
      let vars := atomVars args
      unless vars.length == args.length && args.length == o.sig.words + 1 do fail s!"the arguments of {fn}"
      let bs ← vars.mapM (bound env)
      let xs ← (vars.take o.sig.words).mapM (word env)
      let app := " ".intercalate (o.fnName :: xs.map (·.1))
      let proof := s!"(hc{o.index}{String.join (List.replicate o.sig.words " _")})"
      let value : Value := if o.sig.word then .word s!"x{x}" else .opaque
      let env' := (y, local' .erased) :: (x, local' value) :: env
      let (t, p) ← enter parent (path ++ [0, 1]) env' b
      let binder := if o.sig.word then s!"x{x}" else s!"_u{x}"
      pure (s!"{app} >>= fun {binder} =>\n{t}",
        s!"refine {lib}node_bind {proof} {argList (bs.map (·.proof))} (by decide) (fun {binder} _ => ?_)" :: p)
  | .letBind v (.app fn args) b => do
    match (← get).own.find? (·.name == fn) with
    | some o =>
      let vars := atomVars args
      let count := if o.sig.monadic then o.sig.words + 1 else o.sig.words
      unless vars.length == args.length && args.length == count do fail s!"the arguments of {fn}"
      let bs ← vars.mapM (bound env)
      let xs ← (vars.take o.sig.words).mapM (word env)
      let app := " ".intercalate (o.fnName :: xs.map (·.1))
      let proof := s!"(hc{o.index}{String.join (List.replicate o.sig.words " _")})"
      if o.sig.monadic then
        let .ret r := b | fail s!"the result of {fn} is used"
        unless r == v do fail s!"the result of {fn} is used"
        let st ← get
        if o.sig.word then
          unless st.wordResult do fail s!"the word that {fn} returns ends a `Unit` function"
        else
          if st.wordResult then fail s!"{fn} ends a function that returns a word"
          setUnit o.unit
        pure (app, [s!"exact {lib}node_tail {proof} {argList (bs.map (·.proof))}"])
      else
        step parent path env v (.word s!"({app})") s!"node_app {proof} {argList (bs.map (·.proof))}" b
    | none =>
      let some (bits, name) := widthOp fn | fail s!"no rule for a call of {fn}"
      match args with
      | [.var x, .var y] =>
        let (tx, px) ← int bits env x
        let (ty, py) ← int bits env y
        let rule := s!"{binaryRule bits name} {px} {py}"
        if let some op := comparisons.lookup name then
          step parent path env v (.cond s!"{tx} {op} {ty}") rule b
        else
          let some op := binaryOps.lookup name | fail s!"no rule for {fn}"
          step parent path env v (valueOf bits s!"({tx} {op} {ty})") rule b
      | [.var x] =>
        let some to := target name | fail s!"no rule for {fn}"
        let (tx, px) ← int bits env x
        step parent path env v (valueOf to s!"({tx}).{name}") s!"{conversionRule bits to} {px}" b
      | _ => fail s!"no rule for a call of {fn}"
  | .letBind w (.ctor 1 [.var a, .var st]) (.ret r) => do
    unless r == w do fail "unexpected return"
    let (t, p) ← word env a
    pure (s!"{svm}SolanaM.fail {t}", [s!"exact {lib}node_fail {p} {(← bound env st).proof}"])
  | .jp j ps jb b => do
    let st ← get
    let n := st.next
    let name := s!"meaningBlk{n}"
    let reads := (freeVars (← captures) jb ++ ps).eraseDups
    let mark := st.decls.size
    set { st with next := n + 1, joins := (j, { name, params := ps, reads }) :: st.joins }
    -- What follows the join first: its jumps say what the parameters are.
    let (t, p) ← read parent (path ++ [0]) env b
    let i ← joinOf' j
    let some kinds := i.kinds | fail s!"a join point {j} that nothing jumps to"
    let inner : Env := (ps.zip kinds).map (fun (v, k) => (v, local' (match k with
      | .word => .word s!"v{v}" | .narrow bits => .narrow bits s!"v{v}" | .erased => .erased))) ++ env
    let later := (← get).decls.extract mark (← get).decls.size
    modify fun s => { s with decls := s.decls.extract 0 mark }
    let (_, _) ← blockAt n parent (path ++ [1]) inner jb
    modify fun s => { s with decls := s.decls ++ later }
    let jname := s!"(({j}, g) :: J)"
    let fact ← joinFact env jname j
    let binders := (kinds.zipIdx.filter (·.1 != .erased)).map (fun (_, k) => s!"b{k}")
    let intro := " ".intercalate (binders ++ ["mc"])
    let values := i.reads.filterMap fun v =>
      match ps.idxOf? v with
      | some k => if kinds[k]? == some .erased then none else some s!"b{k}"
      | none => match env.lookup v with
        | some ⟨.word t, _⟩ => some t
        | some ⟨.narrow _ t, _⟩ => some t
        | _ => none
    let inside := calls (known (← get).own) jb
    let known' := (← get).own
    let facts := String.join (inside.map fun f => s!" {hypName known' f}")
    let outer := (jumps jb).map fun k => s!" hj{k}"
    let look := s!" (by simp [{lib}look, _root_.LeanSVM.Compiler.LowerSemantics.litVal, *])"
    let looks := String.join <| i.reads.map fun _ => look
    let shift := (jumps b).filter (· != j) |>.map fun k =>
      s!"replace hj{k} := {lib}join_cons (g := g) hj{k} (show (({j} : _root_.Nat) == {k}) = false by decide)"
    modify fun s => { s with joins := s.joins.filter (·.1 != j) }
    pure (t, [s!"refine {lib}node_jp (fun g hg => ?_)"] ++ shift ++
      [s!"have hj{j} : {fact} :=\n    ⟨g, by simp [{lib}lookupJ], fun {intro} => by\n" ++
        s!"      rw [hg]\n" ++
        s!"      exact {name}_lowered call {" ".intercalate values} _ _ _{facts}{String.join outer}{looks}⟩"]
      ++ p)
  | .jmp j args => do
    let i ← joinOf' j
    unless args.length == i.params.length do fail s!"the arguments of the join point {j}"
    let values ← args.mapM fun a => match a with
      | .var v => do
        match ← bound env v with
        | ⟨.word t, p⟩ => pure (Kind.word, some t, s!"{lib}atoms_cons {p}")
        | ⟨.narrow bits t, p⟩ => pure (Kind.narrow bits, some t, s!"{lib}atoms_cons {p}")
        | ⟨.erased, p⟩ => pure (Kind.erased, none, s!"{lib}atoms_cons {p}")
        | _ => fail s!"the join point {j} takes something else than words"
      | .erased => pure (Kind.erased, none, s!"{lib}atoms_erased")
      | _ => fail s!"a literal as an argument of the join point {j}"
    let kinds := values.map (·.1)
    match i.kinds with
    | none => modify fun s => { s with joins := s.joins.map fun (k, x) =>
        if k == j then (k, { x with kinds := some kinds }) else (k, x) }
    | some ks => unless ks == kinds do fail s!"jumps to the join point {j} differ"
    let args' ← i.reads.filterMapM fun v => do
      match i.params.idxOf? v with
      | some n => pure ((values[n]?).bind (·.2.1))
      | none => match ← bound env v with
        | ⟨.word t, _⟩ => pure (some t)
        | ⟨.narrow _ t, _⟩ => pure (some t)
        | _ => pure none
    let list := values.foldr (fun x rest => s!"({x.2.2} {rest})") s!"({lib}atoms_nil _)"
    let xs := " ".intercalate (values.filterMap (·.2.1))
    pure (" ".intercalate (i.name :: args'),
      [s!"obtain ⟨f, hf, hb⟩ := hj{j}", s!"exact {lib}node_jmp hf {list} (hb {xs} mc)"])
  | .ret v => do
    unless (← get).pureResult do fail "a return"
    let (t, p) ← word env v
    pure (t, [s!"exact {lib}node_word {p}"])
  | .letBind w (.ctor 0 [.var a, .var st]) (.ret r) => do
    unless r == w do fail "unexpected return"
    if (← get).wordResult then
      let (t, p) ← word env a
      pure (s!"{svm}SolanaM.pure {t}", [s!"exact {lib}node_ok {p} {(← bound env st).proof}"])
    else
      let ⟨.unit, p⟩ ← bound env a | fail "the program returns something else than `()`"
      setUnit "(.ctor 0 [])"
      pure (s!"{svm}SolanaM.pure ()", [s!"exact {lib}node_ok {p} {(← bound env st).proof}"])
  | .letBind _ (.ctor tag as) _ => fail s!"a constructor {tag} with {as.length} fields"
  | .letBind _ (.externCall sym _) _ => fail s!"the syscall {sym}"
  | .letBind .. => fail "a literal or projection"
  | .cases s [(0, [], b0), (1, [], b1)] none => do
    let ⟨.cond c, p⟩ ← bound env s | fail "a match on something else than a comparison"
    let (t1, p1) ← read parent (path ++ [2]) env b1
    let (t0, p0) ← read parent (path ++ [1]) env b0
    pure (s!"if {c} then\n  {indent t1}\nelse\n  {indent t0}",
      s!"refine {lib}node_if {p} (fun _ => ?_) (fun _ => ?_)" :: p1 ++ p0)
  | .cases .. => fail "a match"
  | .unreach => fail "unreachable code"

private partial def step (parent : String) (path : List Nat) (env : Env) (v : MonoVar) (x : Value)
    (rule : String) (b : MonoCode) : ReadM (String × List String) := do
  let (t, p) ← read parent (path ++ [0]) ((v, local' x) :: env) b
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
  let cut :=
    s!"def {name}Code : _root_.LeanSVM.Compiler.LowerSource.MonoCode :=\n" ++
    s!"  {lib}subCode {path} {parent}\n\n"
  modify fun s => { s with codes := s.codes.push cut }
  let mut params := ""
  let mut args := ""
  let mut hyps := ""
  let mut proofs := ""
  let mut inner : Env := []
  let own := (← get).own
  let pureResult := (← get).pureResult
  let used := calls (known own) code
  for n in used do
    hyps := hyps ++ s!"\n    ({hypName own n} : {fact own n})"
  let free := freeVars (← captures) code
  -- A join's body is declared with all that it reads, the parameters that it does not use included.
  let taken : List MonoVar := match (← get).joins.find? (·.2.name == name) with
    | some (_, i) => i.reads
    | none => free
  for v in taken do
    let b ← bound env v
    proofs := proofs ++ s!" {b.proof}"
    match b.value with
    | .narrow bits t =>
      params := params ++ s!" (v{v} : _root_.UInt{bits})"
      args := args ++ s!" {t}"
      hyps := hyps ++ s!"\n    (h{v} : {lib}look l {v} = some (.scalar v{v}.toUInt64))"
      inner := (v, ⟨.narrow bits s!"v{v}", s!"h{v}"⟩) :: inner
    | .cond _ => fail "a comparison that is matched after a load, a store, a call or a join"
    | .opaque => fail "a key comparison read outside its match"
    | .word t =>
      params := params ++ s!" (v{v} : _root_.UInt64)"
      args := args ++ s!" {t}"
      hyps := hyps ++ s!"\n    (h{v} : {lib}look l {v} = some (.scalar v{v}))"
      inner := (v, ⟨.word s!"v{v}", s!"h{v}"⟩) :: inner
    | .erased =>
      hyps := hyps ++ s!"\n    (h{v} : {lib}look l {v} = some .erased)"
      inner := (v, ⟨.erased, s!"h{v}"⟩) :: inner
    | .unit =>
      hyps := hyps ++ s!"\n    (h{v} : {lib}look l {v} = some (.ctor 0 []))"
      inner := (v, ⟨.unit, s!"h{v}"⟩) :: inner
  let (term, proof) ← read s!"{name}Code" [] inner code
  let mut joinProofs := ""
  for j in jumps code do
    hyps := hyps ++ s!"\n    (hj{j} : {← joinFact inner "J" j})"
    joinProofs := joinProofs ++ s!" hj{j}"
  let names := " ".intercalate (taken.filterMap fun v =>
    match inner.lookup v with | some ⟨.word t, _⟩ => some t | some ⟨.narrow _ t, _⟩ => some t | _ => none)
  let wordResult := (← get).wordResult
  let type := if pureResult then "_root_.UInt64"
    else if wordResult then s!"{svm}SolanaM _root_.UInt64" else s!"{svm}SolanaM _root_.Unit"
  let value := if pureResult then s!"{lib}pureStep ({name} {names}) mc"
    else s!"{lib}liftStep _enc_ ({name} {names}) mc"
  let decl :=
    s!"def {name}{params} : {type} :=\n  {indent term}\n\n" ++
    s!"theorem {name}_lowered (call : {lib}Calls){params} (l : {lib}Vars) (J : {lib}Jps) (mc)" ++
    s!"{hyps} :\n    {lib}denote monoProg monoRodata call {name}Code l J mc\n" ++
    s!"      = {value} := by\n" ++
    s!"  unfold {name}\n" ++ String.join (proof.map (s!"  {·}\n")) ++ "\n"
  modify fun s => { s with decls := s.decls.push decl, funs := s.funs.push name }
  let facts := String.join (used.map fun n => s!" {hypName own n}")
  pure (s!"{name}{args}", s!"exact {name}_lowered call{args} _ _ _{facts}{joinProofs}{proofs}")

end

private def knownDecls : List MonoDecl := [Meaning.nextDecl, Meaning.skipDecl, Meaning.pubkeyEqDecl]

private def isKnown (d : MonoDecl) : Bool := knownDecls.any (fun k => reprStr k == reprStr d)

/-- The functions that `d` calls, callees before callers, each with its height. -/
private partial def order (decls : List MonoDecl) (seen : List Lean.Name) (d : MonoDecl) :
    List (MonoDecl × Nat) → Except String (List (MonoDecl × Nat)) := fun done => do
  if done.any (·.1.name == d.name) then return done
  if seen.contains d.name then .error s!"the recursive function {d.name}"
  let callees := calls (decls.map (·.name)) d.body
  let mut done := done
  let mut height := 1
  for n in callees do
    let some c := decls.find? (·.name == n) | .error s!"a call of {n}"
    unless isKnown c do
      done ← order decls (d.name :: seen) c done
      height := max height ((done.find? (·.1.name == n)).map (·.2 + 1) |>.getD 1)
  return done ++ [(d, height)]

/-- The proof of what a block assumes about `n`. -/
private def give (own : List Own) (n : Lean.Name) : String :=
  if n == `LeanSVM.AccountView.nextCursor then
    s!"({lib}next_call monoProg monoRodata _ _ (by omega) _root_.rfl _root_.rfl)"
  else if n == `LeanSVM.Input.skipAccounts then
    s!"(fun c r => {lib}skip_call monoProg monoRodata _ _ c r (by have := r.toNat_lt; omega) " ++
      "_root_.rfl _root_.rfl)"
  else if n == `LeanSVM.pubkeyEq then
    s!"({lib}eq_call monoProg monoRodata meaningPrims _ _ (by omega) _root_.rfl _root_.rfl)"
  else match own.find? (·.name == n) with
    | some o =>
      let ws := words o.sig.words
      let lambda := if ws.isEmpty then "" else s!"fun {" ".intercalate ws} => "
      s!"({lambda}{lib}apply_table monoProg monoRodata _ {o.fnName}Entry _ _ _root_.rfl _root_.rfl " ++
        s!"_root_.rfl (by simp only [{o.fnName}Entry]; omega))"
    | none => "_"

/-- The declarations that replace `svm_safe_exec`: `meaningCorrespondence` states that the lowered
program `monoProg` computes what `entry` does. `defs` are the program's definitions, `sig` what each
function of the program is in the source. -/
def render (m : MonoProgram) (entry : String) (defs : List String) (sig : Lean.Name → Option Sig) :
    Except String String := do
  let some d := m.decls.head? | .error "no declaration"
  unless d.name == m.entry do .error "the entry is not the first declaration"
  let [_] := d.params | .error "lowered entry does not take a single pointer"
  let todo ← order m.decls [] d []
  let ownNames := todo.map (fun x => toString x.1.name)
  let others := (defs.filter (fun n => n != entry && !ownNames.contains n)).map (s!"_root_.{·}")
  let mut st : State := {}
  let mut text := ""
  let mut sources : List String := []
  let mut allFuns : List String := []
  for (f, height) in todo do
    let isEntry := f.name == m.entry
    let some s := (if isEntry then some ⟨1, true, false⟩ else sig f.name)
      | .error s!"the signature of {f.name}"
    let index := (m.decls.findIdx (·.name == f.name))
    let fn := s!"meaningFn{index}"
    -- The entry takes no state.
    let states := if s.monadic && !isEntry then 1 else 0
    unless f.params.length == s.words + states do .error s!"the parameters of {f.name}"
    let ws := words s.words
    let env : Env := (f.params.zipIdx.map fun (p, i) =>
      (p, local' (if i < s.words then .word s!"a{i}" else .erased))).reverse
    let binders := if ws.isEmpty then "" else s!" ({" ".intercalate ws} : _root_.UInt64)"
    let body := s!"meaningBody{index}"
    st := { st with pureResult := !s.monadic, wordResult := s.monadic && s.word, unit := none,
                    decls := #[], codes := #[], funs := #[] }
    let root := s!"meaningBlk{st.next}"
    let (_, st') ← (block body [] env f.body).run st
    st := st'
    let enc := if s.word then scalarEnc else unitEnc st.unit
    let freeWords := (f.params.zipIdx.filter fun (p, i) => i < s.words && (freeVars [] f.body).contains p)
    -- The block takes the arguments that it reads, in the order in which it reads them.
    let rootArgs := " ".intercalate <| (freeVars [] f.body).filterMap fun v =>
      (freeWords.find? (·.1 == v)).map fun (_, i) => s!"a{i}"
    let type := if !s.monadic then "_root_.UInt64"
      else if s.word then s!"{svm}SolanaM _root_.UInt64" else s!"{svm}SolanaM _root_.Unit"
    let values := f.params.zipIdx.map fun (p, i) =>
      s!"({p}, {if i < s.words then s!".scalar a{i}" else ".erased"})"
    let env' := s!"[{", ".intercalate values.reverse}]"
    let used := calls (known st.own) f.body
    let hyps := String.join <| used.map fun n => s!"\n    ({hypName st.own n} : {fact st.own n})"
    let facts := String.join <| used.map fun n => s!" {hypName st.own n}"
    let app := " ".intercalate (fn :: ws)
    let value := if s.monadic then s!"{lib}liftStep {enc} ({app}) mc"
      else s!"{lib}pureStep ({app}) mc"
    let looks := String.join <| (freeVars [] f.body).map fun _ => " _root_.rfl"
    let pattern := s!"[{", ".intercalate ((ws.map (s!".scalar {·}")) ++
      (if s.monadic && !isEntry then [".erased"] else []))}]"
    let runValue := if s.monadic then s!"{lib}liftStep {enc} ({app})"
      else s!"{lib}pureStep ({app})"
    let source := if isEntry then
        -- The entry is compared with the source at the address where the input is.
        s!"theorem meaningEntry_source : {fn} {svm}ACC_MEM_LO = _root_.{entry} {svm}ACC_MEM_LO := by\n" ++
        s!"  try delta {" ".intercalate (fn :: st.funs.toList.reverse)}\n"
      else
        s!"theorem {fn}_source : {fn} = _root_.{f.name} := by\n" ++
        (if ws.isEmpty then "" else s!"  funext {" ".intercalate ws}\n") ++
        s!"  try delta {" ".intercalate (fn :: st.funs.toList.reverse)}\n"
    let rewrite := if sources.isEmpty then ""
      else s!"  try simp only [{", ".intercalate sources}]\n"
    let sourceName := if isEntry then entry else toString f.name
    text := text ++
      s!"def {body} : _root_.LeanSVM.Compiler.LowerSource.MonoCode :=\n" ++
      s!"  (monoProg.decls[{index}]'(by decide)).body\n\n" ++
      String.join st.codes.toList ++ (String.join st.decls.toList).replace "_enc_" enc ++
      s!"def {fn}{binders} : {type} := {root} {rootArgs}\n\n" ++
      s!"theorem {fn}_lowered (call : {lib}Calls){binders}{hyps} (mc) :\n" ++
      s!"    {lib}denote monoProg monoRodata call (monoProg.decls[{index}]'(by decide)).body\n" ++
      s!"      {env'} [] mc\n" ++
      s!"      = {value} :=\n" ++
      s!"  {root}_lowered call {rootArgs} _ _ _{facts}{looks}\n\n" ++
      s!"def {fn}Entry : {lib}Fn :=\n" ++
      s!"  ⟨{reprStr f.name}, monoProg.decls[{index}]'(by decide),\n" ++
      s!"    fun args => match args with\n" ++
      s!"      | {pattern} => {runValue}\n" ++
      s!"      | _ => fun _ => _root_.Option.none,\n" ++
      s!"    fun _ => 2 ^ 64 + {height}⟩\n\n" ++
      source ++ rewrite ++
      s!"  svm_same [{", ".intercalate (others ++ [s!"_root_.{sourceName}"])}]\n\n"
    let own : Own := ⟨f.name, index, s, height, enc, st.unit.getD "(.ctor 0 [])"⟩
    sources := if isEntry then sources else sources ++ [s!"{fn}_source"]
    allFuns := (fn :: st.funs.toList.reverse) ++ allFuns
    st := { st with own := st.own ++ [own] }
  -- The table, and each entry against it.
  let sdkUsed := m.decls.filter isKnown
  let sdkEntry (n : Lean.Name) : String :=
    if n == `LeanSVM.AccountView.nextCursor then s!"{lib}nextFn"
    else if n == `LeanSVM.Input.skipAccounts then s!"{lib}skipFn"
    else s!"({lib}pubkeyEqFn monoProg monoRodata)"
  let entries := todo.map (fun x => s!"meaningFn{m.decls.findIdx (·.name == x.1.name)}Entry") ++
    sdkUsed.map (sdkEntry ·.name)
  text := text ++
    s!"def meaningFns : _root_.List {lib}Fn :=\n  [{", ".intercalate entries}]\n\n" ++
    s!"theorem meaningPrims : {lib}Prims monoProg :=\n" ++
    "  ⟨_root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩\n\n"
  let mut done : List Own := []
  for (f, height) in todo do
    let isEntry := f.name == m.entry
    let some s := (if isEntry then some ⟨1, true, false⟩ else sig f.name) | .error "signature"
    let index := (m.decls.findIdx (·.name == f.name))
    let fn := s!"meaningFn{index}"
    let ws := words s.words
    let used := calls (known done) f.body
    let givens := String.join <| used.map (s!"\n      {give done ·}")
    let pattern := s!"[{", ".intercalate ((ws.map (s!".scalar {·}")) ++
      (if s.monadic && !isEntry then [".erased"] else []))}]"
    let proof := s!"({fn}_lowered ({lib}calling meaningFns (2 ^ 64 + {height})){String.join (ws.map (s!" {·}"))}" ++
      s!"{givens}\n      mc)"
    text := text ++
      s!"theorem {fn}_sound : {lib}Fn.Sound monoProg monoRodata meaningFns {fn}Entry := by\n" ++
      s!"  refine ⟨_root_.rfl, fun args l mc r hl h => ?_⟩\n" ++
      s!"  match args, h with\n" ++
      s!"  | {pattern}, h =>\n" ++
      s!"    cases hl\n" ++
      s!"    exact {proof}.trans h\n\n"
    let some own := st.own.find? (·.name == f.name) | .error "function"
    done := done ++ [own]
  let has (n : Lean.Name) := sdkUsed.any (·.name == n)
  let cases := todo.map (fun x => s!"meaningFn{m.decls.findIdx (·.name == x.1.name)}_sound") ++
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
  .ok <| text ++
    s!"theorem meaningFns_ok : {lib}CallsOk monoProg monoRodata ({lib}table meaningFns) :=\n" ++
    s!"  {lib}table_ok monoProg monoRodata meaningFns fun f hf => by\n" ++
    s!"    simp only [meaningFns, _root_.List.mem_cons] at hf\n" ++
    s!"    rcases hf with {rcases}\n" ++ proofs ++
    s!"    · cases h\n\n" ++
    s!"theorem neverErr0 : _root_.LeanSVM.Compiler.FrontendDischarge.NeverErr0\n" ++
    s!"    (_root_.{entry} {svm}ACC_MEM_LO) := by\n" ++
    s!"  rw [← meaningEntry_source]\n" ++
    s!"  svm_codes [{", ".intercalate allFuns}]\n\n" ++
    "theorem meaningCorrespondence (P : _root_.LeanSVM.Compiler.LowerObservation.Input → " ++
      "_root_.LeanSVM.SvmState → Prop)\n" ++
    "    (hP : ∀ x s, P x s → x.ptr = _root_.LeanSVM.ACC_MEM_LO) :\n" ++
    s!"    _root_.LeanSVM.Compiler.ExecutionContract.SourceCorrespondenceOn P _root_.{entry} monoProg " ++
      "monoRodata :=\n" ++
    s!"  {lib}sourceCorrespondence monoProg monoRodata ({lib}table meaningFns) meaningFns_ok\n" ++
    s!"    _root_.{entry} {param} (monoProg.decls[{entryIndex}]'(by decide)).body _root_.rfl P hP\n" ++
    s!"    {entryOwn.enc} fun mc =>\n" ++
    s!"      _root_.congrArg (fun a => {lib}liftStep {entryOwn.enc} a mc)\n" ++
    "        meaningEntry_source\n\n"

end LeanSVM.Compiler.MeaningGen
