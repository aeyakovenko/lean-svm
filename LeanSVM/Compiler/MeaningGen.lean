import LeanSVM.Compiler.MeaningDecls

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
  | byte (term : String)
  /-- What a call of `pubkeyEq` wrote: only a `cases` reads it. -/
  | opaque
  | unit
  | erased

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

/-- The variables a block reads and does not bind. -/
private partial def freeVars : MonoCode → List MonoVar
  | .letBind v r b => (rhsVars r ++ (freeVars b).filter (· != v)).eraseDups
  | .jp _ ps jb b => (freeVars b ++ (freeVars jb).filter (!ps.contains ·)).eraseDups
  | .jmp _ as => atomVars as
  | .cases s alts d =>
    (s :: (alts.flatMap fun (_, ps, b) => (freeVars b).filter (!ps.contains ·)) ++
      (d.map freeVars).getD []).eraseDups
  | .ret v => [v]
  | .unreach => []

/-- The SDK functions that compiled code calls, with the short name of the fact about each. -/
private def sdk : List (Lean.Name × String × String) :=
  [(`LeanSVM.AccountView.nextCursor, "hnext", "NextCall"), (`LeanSVM.Input.skipAccounts, "hskip", "SkipCall"),
   (`LeanSVM.pubkeyEq, "heq", "EqCall")]

/-- The facts that the calls of a block and of the blocks after it need. -/
private partial def calls : MonoCode → List (Lean.Name × String × String)
  | .letBind _ (.app fn _) b => ((sdk.find? (·.1 == fn)).toList ++ calls b).eraseDups
  | .letBind _ _ b => calls b
  | .jp _ _ jb b => (calls jb ++ calls b).eraseDups
  | .cases _ alts d => (alts.flatMap (fun (_, _, b) => calls b) ++ (d.map calls).getD []).eraseDups
  | _ => []

private structure State where
  /-- How the program's successes encode `()`. -/
  unit : Option String := none
  next : Nat := 0
  /-- Finished declarations, a block after the blocks it calls. -/
  decls : Array String := #[]
  /-- The blocks' code, a block before the blocks cut out of it. -/
  codes : Array String := #[]
  funs : Array String := #[]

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

private def byte (env : Env) (v : MonoVar) : ReadM (String × String) := do
  match ← bound env v with
  | ⟨.byte t, p⟩ => pure (t, p)
  | _ => fail s!"variable {v} is not a byte"

private def setUnit (enc : String) : ReadM Unit := do
  let st ← get
  match st.unit with
  | none => set { st with unit := some enc }
  | some e => unless e == enc do fail "successes return `()` in two ways"

private def local' (x : Value) : Bound := ⟨x, "_root_.rfl"⟩

mutual

/-- The function term of `code`, and the script proving that `code` computes it. `parent` is the
block's definition and `path` the way from it to `code`. -/
private partial def read (parent : String) (path : List Nat) (env : Env) :
    MonoCode → ReadM (String × List String)
  | .letBind v (.atom .erased) b => step parent path env v .erased "node_erased" b
  | .letBind v (.atom (.lit (.uint64 n))) b =>
    step parent path env v (.word s!"({n} : _root_.UInt64)") "node_lit" b
  | .letBind v (.atom (.lit (.uint8 n))) b =>
    step parent path env v (.byte s!"({n} : _root_.UInt8)") "node_lit" b
  | .letBind v (.ctor 0 []) b => step parent path env v .unit "node_ctor _root_.rfl" b
  | .letBind v (.externCall "sol_log_64_" [.var a, .var b, .var c, .var d, .var e])
      (.letBind v' (.ctor 0 [.erased, .erased]) (.ret r)) => do
    unless v' == v && r == v do fail "a log whose result is used"
    let xs ← [a, b, c, d, e].mapM (word env)
    setUnit ".erased"
    pure (s!"{svm}sysLog64 {" ".intercalate (xs.map (·.1))}",
      [s!"exact {lib}node_log {argList (xs.map (·.2))}"])
  | .letBind v (.app fn [.var x, .var y]) (.cases s [(0, [], b0), (1, [], b1)] none) => do
    unless s == v do fail "a comparison whose result is not matched at once"
    let (tx, ty, px, py, rule, op) ← do
      if fn == ``UInt64.decEq then
        let (tx, px) ← word env x; let (ty, py) ← word env y
        pure (tx, ty, px, py, "node_ifEq", "=")
      else if fn == ``UInt64.decLe then
        let (tx, px) ← word env x; let (ty, py) ← word env y
        pure (tx, ty, px, py, "node_ifLe", "≤")
      else if fn == ``UInt8.decEq then
        let (tx, px) ← byte env x; let (ty, py) ← byte env y
        pure (tx, ty, px, py, "node_ifEq8", "=")
      else fail s!"no rule for a match on {fn}"
    let env' := (v, local' .erased) :: env
    let (t1, p1) ← read parent (path ++ [0, 2]) env' b1
    let (t0, p0) ← read parent (path ++ [0, 1]) env' b0
    let term := s!"if {tx} {op} {ty} then\n  {indent t1}\nelse\n  {indent t0}"
    let line := s!"refine {lib}{rule} _root_.rfl {px} {py} (fun _ => ?_) (fun _ => ?_)"
    pure (term, line :: p1 ++ p0)
  | .letBind v (.app fn args) (.cases s ((0, [x, y], b) :: _) none) => do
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
      effect (.byte s!"x{x}") s!"x{x}" s!"{svm}rawLoadU8 {ta}"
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
    | _, _ => fail s!"no rule for a call of {fn}"
  | .letBind v (.app fn [.var x, .var y]) b => do
    let (rule, op) ←
      if fn == ``UInt64.add then pure ("node_add", "+")
      else if fn == ``UInt64.sub then pure ("node_sub", "-")
      else if fn == ``UInt64.land then pure ("node_land", "&&&")
      else fail s!"no rule for {fn}"
    let (tx, px) ← word env x
    let (ty, py) ← word env y
    step parent path env v (.word s!"({tx} {op} {ty})") s!"{rule} _root_.rfl {px} {py}" b
  | .letBind w (.ctor 1 [.var a, .var st]) (.ret r) => do
    unless r == w do fail "unexpected return"
    let (t, p) ← word env a
    pure (s!"{svm}SolanaM.fail {t}", [s!"exact {lib}node_fail {p} {(← bound env st).proof}"])
  | .letBind w (.ctor 0 [.var a, .var st]) (.ret r) => do
    unless r == w do fail "unexpected return"
    let ⟨.unit, p⟩ ← bound env a | fail "the program returns something else than `()`"
    setUnit "(.ctor 0 [])"
    pure (s!"{svm}SolanaM.pure ()", [s!"exact {lib}node_ok {p} {(← bound env st).proof}"])
  | .letBind _ (.ctor tag as) _ => fail s!"a constructor {tag} with {as.length} fields"
  | .letBind _ (.externCall sym _) _ => fail s!"the syscall {sym}"
  | .letBind _ (.app fn _) _ => fail s!"a call of {fn}"
  | .letBind .. => fail "a literal or projection"
  | .jp .. => fail "a join point"
  | .jmp .. => fail "a jump to a join point"
  | .cases .. => fail "a match"
  | .ret .. => fail "a return"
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
  let name := s!"meaningBlk{n}"
  let cut :=
    s!"def {name}Code : _root_.LeanSVM.Compiler.LowerSource.MonoCode :=\n" ++
    s!"  {lib}subCode {path} {parent}\n\n"
  modify fun s => { s with next := n + 1, codes := s.codes.push cut }
  let mut params := ""
  let mut args := ""
  let mut hyps := ""
  let mut proofs := ""
  let mut inner : Env := []
  let used := calls code
  for (_, h, fact) in used do
    hyps := hyps ++ s!"\n    ({h} : {lib}{fact} monoProg monoRodata call)"
  for v in freeVars code do
    let b ← bound env v
    proofs := proofs ++ s!" {b.proof}"
    match b.value with
    | .byte t =>
      params := params ++ s!" (v{v} : _root_.UInt8)"
      args := args ++ s!" {t}"
      hyps := hyps ++ s!"\n    (h{v} : {lib}look l {v} = some (.scalar v{v}.toUInt64))"
      inner := (v, ⟨.byte s!"v{v}", s!"h{v}"⟩) :: inner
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
  let names := " ".intercalate ((freeVars code).filterMap fun v =>
    match inner.lookup v with | some ⟨.word t, _⟩ => some t | some ⟨.byte t, _⟩ => some t | _ => none)
  let decl :=
    s!"def {name}{params} : {svm}SolanaM _root_.Unit :=\n  {indent term}\n\n" ++
    s!"theorem {name}_lowered (call : {lib}Calls){params} (l : {lib}Vars) (J : {lib}Jps) (mc)" ++
    s!"{hyps} :\n    {lib}denote monoProg monoRodata call {name}Code l J mc\n" ++
    s!"      = {lib}liftStep (fun _ => _unitEnc_) ({name} {names}) mc := by\n" ++
    s!"  unfold {name}\n" ++ String.join (proof.map (s!"  {·}\n")) ++ "\n"
  modify fun s => { s with decls := s.decls.push decl, funs := s.funs.push name }
  let facts := String.join (used.map fun (_, h, _) => s!" {h}")
  pure (s!"{name}{args}", s!"exact {name}_lowered call{args} _ _ _{facts}{proofs}")

end

/-- The declarations that replace `svm_safe_exec`: `meaningCorrespondence` states that the lowered
program `monoProg` computes what `entry` does. `defs` are the program's definitions. -/
def render (m : MonoProgram) (entry : String) (defs : List String) : Except String String := do
  let some d := m.decls.head? | .error "no declaration"
  unless d.name == m.entry do .error "the entry is not the first declaration"
  for other in m.decls.tail do
    let known := [Meaning.nextDecl, Meaning.skipDecl, Meaning.pubkeyEqDecl]
    unless known.any (fun k => reprStr k == reprStr other) do
      .error s!"the program's own function {other.name} is not read back yet"
  let [param] := d.params | .error "lowered entry does not take a single pointer"
  let ((_, _), st) ← (block "meaningBody" [] [(param, local' (.word "p"))] d.body).run {}
  let unit := st.unit.getD "(.ctor 0 [])"
  let root := "meaningBlk0"
  let used := calls d.body
  let ds := ", ".intercalate
    ("meaningEntry" :: st.funs.toList ++ (defs.filter (· != entry) ++ [entry]).map (s!"_root_.{·}"))
  let has (n : Lean.Name) := m.decls.any (·.name == n)
  let factArgs := String.join <| used.map fun (_, h, _) => s!" ({h} _root_.rfl)"
  let hyp (h fact : String) (n : Lean.Name) (decl : String) :=
    s!"    ({h} : _root_.LeanSVM.Compiler.LowerSemantics.findDecl monoProg ``{n} = _root_.Option.some {lib}{decl} →\n" ++
    s!"      {lib}{fact} monoProg monoRodata call)\n"
  let skipNext :=
    if has `LeanSVM.Input.skipAccounts then "(fun _ => _root_.rfl)" else "(fun h => nomatch h)"
  .ok <|
    "def meaningBody : _root_.LeanSVM.Compiler.LowerSource.MonoCode :=\n" ++
    "  (monoProg.decls.head (by decide)).body\n\n" ++
    String.join st.codes.toList ++ (String.join st.decls.toList).replace "_unitEnc_" unit ++
    s!"def meaningEntry (p : {svm}Ptr) : {svm}SolanaM _root_.Unit := {root} p\n\n" ++
    s!"theorem meaningEntry_lowered (call : {lib}Calls)\n" ++
    hyp "hnext" "NextCall" `LeanSVM.AccountView.nextCursor "nextDecl" ++
    hyp "hskip" "SkipCall" `LeanSVM.Input.skipAccounts "skipDecl" ++
    hyp "heq" "EqCall" `LeanSVM.pubkeyEq "pubkeyEqDecl" ++
    s!"    (p : _root_.UInt64) (mc) :\n" ++
    s!"    {lib}denote monoProg monoRodata call (monoProg.decls.head (by decide)).body\n" ++
    s!"      [({param}, .scalar p)] [] mc\n" ++
    s!"      = {lib}liftStep (fun _ => {unit}) (meaningEntry p) mc :=\n" ++
    s!"  {root}_lowered call p _ _ _{factArgs} _root_.rfl\n\n" ++
    s!"theorem meaningEntry_source : meaningEntry {svm}ACC_MEM_LO = _root_.{entry} {svm}ACC_MEM_LO := by\n" ++
    s!"  svm_same [{ds}]\n\n" ++
    s!"theorem neverErr0 : _root_.LeanSVM.Compiler.FrontendDischarge.NeverErr0\n" ++
    s!"    (_root_.{entry} {svm}ACC_MEM_LO) := by\n" ++
    s!"  rw [← meaningEntry_source]\n" ++
    s!"  svm_codes [{", ".intercalate ("meaningEntry" :: st.funs.toList)}]\n\n" ++
    "theorem meaningCorrespondence (P : _root_.LeanSVM.Compiler.LowerObservation.Input → " ++
      "_root_.LeanSVM.SvmState → Prop)\n" ++
    "    (hP : ∀ x s, P x s → x.ptr = _root_.LeanSVM.ACC_MEM_LO) :\n" ++
    s!"    _root_.LeanSVM.Compiler.ExecutionContract.SourceCorrespondenceOn P _root_.{entry} monoProg " ++
      "monoRodata :=\n" ++
    s!"  {lib}sourceCorrespondence_sdk monoProg monoRodata\n" ++
    "    ⟨_root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩\n" ++
    s!"    _root_.{entry} meaningEntry {param} _ (fun _ => {unit}) _root_.rfl (by decide)\n" ++
    s!"    {skipNext} meaningEntry_lowered meaningEntry_source P hP\n\n"

end LeanSVM.Compiler.MeaningGen
