import LeanSVM.Compiler.LowerExtract

/-!
Turns the position a certification refusal carries (` @@jp j`, ` @@jmp j args`, ` @@app fn args`) into the
function, the join and the source variables. Only error text: nothing is accepted or refused here.
-/

namespace LeanSVM.Compiler.ReplayExplain

open Lean Lean.Compiler.LCNF LeanSVM.Compiler.LowerSource

/-- What is known of each variable in scope: its source name and how it comes to be. Variable numbers
    repeat between branches, so this is built along the path to the refused place. -/
private abbrev Scope := Std.HashMap MonoVar String

private def named (n : Option Name) : String :=
  match n with
  | some n => if n.toString.startsWith "_" then "a value" else s!"`{n}`"
  | none => "a value"

private def get (sc : Scope) (v : MonoVar) : String := sc.getD v s!"variable {v}"

private def atomVar : MonoAtom → Option MonoVar
  | .var v => some v
  | _ => none

private def atom (sc : Scope) (a : MonoAtom) : String := (atomVar a).elim "a constant" (get sc)

private def nameIn (sc : Scope) (v : MonoVar) : String := ((get sc v).splitOn " (").headD ""

private def origin (sc : Scope) : MonoRhs → String
  | .atom (.var x) => s!"a copy of {nameIn sc x}"
  | .atom _ => "a constant"
  | .ctor t as => if as.isEmpty then s!"constructor {t}, such as `()` or `false`"
      else s!"constructor {t} of {as.length} values"
  | .proj i x => s!"field {i} of {nameIn sc x}"
  | .app fn _ => s!"result of `{fn}`"
  | .externCall sym _ => s!"result of syscall {sym}"

private def bind (sc : Scope) (v : MonoVar) (n : Option Name) (how : String) : Scope :=
  sc.insert v s!"{named n} ({how})"

private def bindParams (sc : Scope) (vs : List MonoVar) (ns : List Name) (how : String) : Scope :=
  vs.zipIdx.foldl (fun sc (v, i) => bind sc v ns[i]? how) sc

private def rhsUses : MonoRhs → List MonoVar
  | .atom a => (atomVar a).toList
  | .ctor _ as | .app _ as | .externCall _ as => as.filterMap atomVar
  | .proj _ v => [v]

private partial def subterms (c : MonoCode) : List MonoCode :=
  c :: match c with
    | .letBind _ _ k => subterms k
    | .jp _ _ jb k => subterms jb ++ subterms k
    | .cases _ alts dflt => (alts.flatMap fun (_, _, b) => subterms b) ++ (dflt.map subterms).getD []
    | _ => []

/-- Variables the code reads but does not bind itself. -/
private partial def free (c : MonoCode) : List MonoVar :=
  let (used, bound) := (subterms c).foldl (init := (([] : List MonoVar), ([] : List MonoVar)))
    fun (used, bound) t =>
      match t with
      | .letBind v rhs _ => (used ++ rhsUses rhs, v :: bound)
      | .jp _ ps _ _ => (used, ps ++ bound)
      | .jmp _ as => (used ++ as.filterMap atomVar, bound)
      | .cases d alts _ => (d :: used, (alts.flatMap fun (_, ps, _) => ps) ++ bound)
      | .ret v => (v :: used, bound)
      | .unreach => (used, bound)
  used.eraseDups.filter fun v => !bound.contains v

/-- Visit every place with the scope there. `l` is the same place in the LCNF code, for the names; names are
    left out where the two differ. -/
private partial def places (c : MonoCode) (l : Option (Code .pure)) (sc : Scope) :
    List (MonoCode × Option (Code .pure) × Scope) :=
  (c, l, sc) :: match c with
    | .letBind v rhs k =>
      -- a syscall is one `let` in LCNF and two here, both for `v`: the name stays for the second
      let syscall := match rhs, k with
        | .externCall .., .letBind w _ _ => w == v
        | _, _ => false
      if syscall then places k l (bind sc v (match l with | some (.let d _) => some d.binderName | _ => none)
        (origin sc rhs)) else
      let (n, lk) := match l with
        | some (.let d lk) => (some d.binderName, some lk)
        | _ => (none, none)
      places k lk (bind sc v n (origin sc rhs))
    | .jp j ps jb k =>
      let (ns, ljb, lk) := match l with
        | some (.jp d lk) => (d.params.toList.map (·.binderName), some d.value, some lk)
        | _ => ([], none, none)
      -- `ps` are in the order of first use, `ns` in the order of LCNF, in which the variables are numbered
      places jb ljb (bindParams sc (ps.mergeSort (· ≤ ·)) ns s!"parameter of join {j}") ++ places k lk sc
    | .cases d alts dflt =>
      let lalts : List (Alt .pure) := match l with
        | some (.cases cs) => cs.alts.toList
        | _ => []
      let inAlts := alts.zipIdx.flatMap fun ((_, ps, b), i) =>
        let (ns, lb) := match lalts[i]? with
          | some (.alt _ lps lb _) => (lps.toList.map (·.binderName), some lb)
          | some (.default lb) => ([], some lb)
          | none => ([], none)
        places b lb (bindParams sc ps ns
          s!"taken out of {if (get sc d).length < 80 then get sc d else nameIn sc d}")
      inAlts ++ (dflt.map fun b => places b (lalts[alts.length]?.map (·.getCode)) sc).getD []
    | _ => []

private def declPlaces (env : Environment) (d : MonoDecl) : List (MonoCode × Option (Code .pure) × Scope) :=
  let (ns, l) := match LowerExtract.lookupMonoDecl? env d.name with
    | some src =>
      (src.params.toList.map (·.binderName), match src.value with | .code c => some c | .extern _ => none)
    | none => ([], none)
  let sc := bindParams {} d.params ns "parameter of the function"
  -- the entry's state parameter is dropped here and bound by a `let` that LCNF does not have
  match d.body with
  | .letBind v (.atom .erased) k =>
    if ns.length > d.params.length then places k l (bindParams sc [v] (ns.drop d.params.length) "state")
    else places d.body l sc
  | _ => places d.body l sc

private def listing (title : String) (lines : List String) : String :=
  if lines.isEmpty then "" else
    let more := if lines.length > 16 then s!"\n    ... and {lines.length - 16} more" else ""
    s!"\n  {title}:\n" ++ "\n".intercalate ((lines.take 16).map ("    " ++ ·)) ++ more

private def parseVars (s : String) : List (Option MonoVar) :=
  (s.splitOn ",").map (·.toNat?)

/-- Calls and numbers in the code: they survive compilation, so the reader can look for them in the source. -/
private def landmarks (c : MonoCode) : List String :=
  (subterms c).filterMap (fun
    | .letBind _ (.app fn _) _ => some s!"call of `{fn}`"
    | .letBind _ (.externCall sym _) _ => some s!"syscall {sym}"
    | .letBind _ (.atom (.lit (.uint64 n))) _ => if n > 4096 then some s!"the number {n}" else none
    | _ => none) |>.eraseDups.take 6

/-- The join `j`: what its first jump passes, what it takes, and what it reads from before. -/
private def aboutJoin (j : Nat) (all : List (MonoCode × Option (Code .pure) × Scope))
    (jump : MonoCode → Bool) : Option String := do
  let (ps, jb, outer) ← (all.filterMap fun
    | (.jp k ps jb _, _, sc) => if k == j then some (ps, jb, sc) else none
    | _ => none).head?
  let inner := (all.filterMap fun (c, _, sc) =>
    if c matches .jp .. then none else if jump c then some (c, sc) else none).head?
  let passed := match inner with
    | some (.jmp _ as, sc) => as.map (atom sc)
    | _ => []
  let paramScope := (all.filterMap fun (c, _, sc) =>
    if ps.head?.any fun p => (sc.get? p).any (·.endsWith s!"(parameter of join {j})") then some (c, sc)
    else none).head?.elim outer (·.2)
  some (listing s!"a jump to join {j} passes" passed ++
    listing s!"join {j} takes" (ps.map (get paramScope)) ++
    listing "it also reads, from before the join" ((free jb |>.filter (!ps.contains ·)).map (get outer)) ++
    listing s!"code after join {j} has" (landmarks jb))

/-- The message of a refused certification, with the function and the variables it is about. -/
def explain (env : Environment) (entry : Name) (msg : String) : String :=
  match msg.splitOn " @@" with
  | [head, at_] =>
    match LowerExtract.extractForLower env entry with
    | .error _ => msg
    | .ok (m, _) =>
      let words := at_.splitOn " "
      let found := m.decls.filterMap fun d =>
        let all := declPlaces env d
        match words with
        | ["jp", j] => do
          let j ← j.toNat?
          let text ← aboutJoin j all fun | .jmp k _ => k == j | _ => false
          some s!"\nin `{d.name}`{text}"
        | ["jmp", j, args] => do
          let j ← j.toNat?
          let want := parseVars args
          let jump : MonoCode → Bool := fun | .jmp k as => k == j && as.map atomVar == want | _ => false
          if !all.any (jump ·.1) then none else
          let text ← aboutJoin j all jump
          some s!"\nin `{d.name}`{text}"
        | ["app", fn, args] => do
          let want := parseVars args
          let (as, sc) ← (all.filterMap fun
            | (.letBind _ (.app f as) _, _, sc) =>
              if f.toString == fn && as.map atomVar == want then some (as, sc) else none
            | _ => none).head?
          some (s!"\nin `{d.name}`, at the call of `{fn}`" ++ listing "with" (as.map (atom sc)))
        | _ => none
      let hint := if !head.endsWith "no checked replay join block" then "" else
        "\n  Known causes: a record with a constant field chosen by an `if` and used after it (read or compute every" ++
        "\n  field, or return single words), and `||` in `require` (write `if x != 0 then Scalar.require y err`)."
      if found.isEmpty then msg else head ++ "".intercalate (found.take 3) ++ hint
  | _ => msg

end LeanSVM.Compiler.ReplayExplain
