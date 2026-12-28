/-
  LeanSVM.Compiler.CertChunk (`lean-svm#173`): joins the per-chunk theorems of a generated
  certificate into the statements the whole-program soundness theorems ask for.
-/
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Compiler.MachineReplayWalk
import Lean.Elab.Tactic.Basic

set_option autoImplicit false

deriving instance Repr for LeanSVM.Compiler.LowerHelperABI.Sig

namespace LeanSVM.Compiler.CertChunk

open LowerCertificate LowerProgramReplay

theorem all_append_true {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem all_drop_step {α : Type} {p : α → Bool} {l : List α} (k n : Nat)
    (h : ((l.drop k).take n).all p = true) (t : (l.drop (k + n)).all p = true) : (l.drop k).all p = true := by
  rw [← List.take_append_drop n (l.drop k), List.drop_drop]
  exact all_append_true h t

/-- Two neighbouring ranges. A certificate joins a thousand ranges in pairs: a chain of `all_drop_step` that long
passes the elaborator's recursion bound. -/
theorem all_take_add {α : Type} {p : α → Bool} {l : List α} (k m n : Nat)
    (a : ((l.drop k).take m).all p = true) (b : ((l.drop (k + m)).take n).all p = true) :
    ((l.drop k).take (m + n)).all p = true := by
  rw [List.take_add, List.drop_drop]
  exact all_append_true a b

theorem filterMap_take_add {α β : Type} {f : α → Option β} {l : List α} {x y : List β} (k m n : Nat)
    (a : ((l.drop k).take m).filterMap f = x) (b : ((l.drop (k + m)).take n).filterMap f = y) :
    ((l.drop k).take (m + n)).filterMap f = x ++ y := by
  rw [List.take_add, List.drop_drop, List.filterMap_append, a, b]

theorem all_take_one {α : Type} [Inhabited α] {p : α → Bool} {l : List α} (i : Nat) (hi : i < l.length)
    (h : p l[i]! = true) : ((l.drop i).take 1).all p = true := by
  rw [List.drop_eq_getElem_cons hi]
  rw [getElem!_pos l i hi] at h
  simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, h, Bool.and_self]

theorem filterMap_drop_step {α β : Type} {f : α → Option β} {l : List α} {a b : List β} (k n : Nat)
    (h : ((l.drop k).take n).filterMap f = a) (t : (l.drop (k + n)).filterMap f = b) :
    (l.drop k).filterMap f = a ++ b := by
  rw [← List.take_append_drop n (l.drop k), List.drop_drop, List.filterMap_append, h, t]

theorem filterMap_take_one {α β : Type} [Inhabited α] {f : α → Option β} {l : List α} (i : Nat)
    (hi : i < l.length) : ((l.drop i).take 1).filterMap f = (f l[i]!).toList := by
  rw [List.drop_eq_getElem_cons hi, getElem!_pos l i hi]
  rw [List.take_succ_cons, List.take_zero, List.filterMap_cons, List.filterMap_nil]
  cases f l[i]
  all_goals rfl

/-- Byte arrays are equal when their lists are. The kernel compares the lists in one pass.
    Its comparison of arrays indexes a list for each element. -/
theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  cases h
  rfl

/-- One step along a list written as a chain of definitions: no theorem walks the whole. -/
theorem all_of_split {α : Type} {p : α → Bool} {l a b : List α} (h : l = a ++ b)
    (ha : a.all p = true) (hb : b.all p = true) : l.all p = true :=
  h ▸ all_append_true ha hb

/-- A predicate that holds on every node holds on the nodes of each function. -/
theorem funcNodes_all {cert : LowerCert} {p : LowerNode → Bool} {label? : Option String}
    (h : cert.nodes.toList.all p = true) : (funcNodes cert label?).all p = true := by
  rw [List.all_eq_true] at h ⊢
  intro n hn
  exact h n (List.mem_filter.mp hn).1

open MachineReplayFast CertifiedEmission in
/-- The emitted program from the list-based code of each function, compared as lists. -/
theorem certifiedInsns_of_codeL {prog : Program} {whole : Array SBPF.Insn} (e : FuncCertSpec)
    (hs : List FuncCertSpec) (hE : e.func = prog.entry) (hH : hs.map (·.func) = prog.helpers.toList)
    (h : whole.toList = (hs.foldl (fun acc s => acc ++ s.codeL) e.codeL).toList) :
    whole = certifiedInsns prog e.toFuncCert (hs.map (·.toFuncCert)) := by
  unfold certifiedInsns
  rw [← hH, ← hE, List.zip_map', List.foldl_map]
  refine (Array.toList_inj.mp h).trans ?_
  congr 1
  · funext acc s
    exact congrArg (acc ++ ·) s.code_eq_codeL.symm
  · exact e.code_eq_codeL.symm

/-! ## The whole program from the slices the functions were checked against

`checkFrameCode` compares each function's code with its slice of `whole`. The slices are contiguous and end at the
end of `whole`, so nothing has to be generated or compared a second time. -/

open MachineReplayFast MachineReplayWalk in
theorem codeL_of_checkFrameCode {s : FuncCertSpec} {whole : Array SBPF.Insn} {offset size : Nat}
    (h : checkFrameCode s whole offset size = true) : s.codeL = codeAt whole offset size :=
  MachineReplayWalk.generate_eq_of_checkFrameCode s whole offset size h

open MachineReplayFast MachineReplayWalk in
theorem drop_of_slice {s : FuncCertSpec} {whole : Array SBPF.Insn} {offset size : Nat} {rest : List SBPF.Insn}
    (h : s.codeL = codeAt whole offset size) (t : whole.toList.drop (offset + size) = rest) :
    whole.toList.drop offset = s.codeL.toList ++ rest := by
  subst t
  rw [h, ← List.drop_drop]
  exact (List.take_append_drop _ _).symm

open MachineReplayFast CertifiedEmission in
private theorem foldl_codeL_toList (hs : List FuncCertSpec) : ∀ a : Array SBPF.Insn,
    (hs.foldl (fun acc s => acc ++ s.codeL) a).toList = a.toList ++ (hs.map (·.codeL.toList)).flatten := by
  induction hs with
  | nil => intro a; simp
  | cons s rest ih => intro a; simp [ih, List.append_assoc]

open MachineReplayFast CertifiedEmission in
/-- The emitted program is the code of the entry, then of each helper, with nothing after. -/
theorem certifiedInsns_of_slices {prog : Program} {whole : Array SBPF.Insn} (e : FuncCertSpec)
    (hs : List FuncCertSpec) (hE : e.func = prog.entry) (hH : hs.map (·.func) = prog.helpers.toList)
    (h : whole.toList.drop 0 = e.codeL.toList ++ (hs.map (·.codeL.toList)).flatten) :
    whole = certifiedInsns prog e.toFuncCert (hs.map (·.toFuncCert)) :=
  certifiedInsns_of_codeL e hs hE hH ((List.drop_zero.symm.trans h).trans (foldl_codeL_toList hs _).symm)

/-- Closes `a = b` by `Eq.refl a` and leaves the comparison to the kernel: the elaborator's
    own comparison of long computed values runs out of recursion depth first. -/
elab "kernel_rfl" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let some (_, lhs, _) := (← Lean.instantiateMVars (← goal.getType)).eq?
    | throwError "kernel_rfl: the goal is not an equation"
  goal.assign (← Lean.Meta.mkEqRefl lhs)

/-- `byte_list% "7f45"` is the list `[127, 69] : List UInt8`, built as a term. A certificate writes the bytes
    of the program with it: as many numerals are elaborated one by one, and a large program's run past a
    declaration's time limit. -/
elab "byte_list% " s:str : term => do
  let u8 := Lean.mkConst ``UInt8
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec bytes : List Char → List Nat
    | a :: b :: rest => (digit a * 16 + digit b) :: bytes rest
    | _ => []
  return (bytes s.getString.toList).foldr (init := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) u8) fun b acc =>
    Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) u8
      (Lean.mkApp (Lean.mkConst ``UInt8.ofNat) (Lean.mkRawNatLit b)) acc

section
open Lean Elab Term Meta

/-- `data_term% t` builds the term `t`, written with constructors, lists, pairs, structure instances and
    literals, field by field from the expected type, without unification: the usual elaboration of a
    certificate's large data takes many times as long. Anything else is elaborated as usual. It is not trusted:
    the kernel checks the term, as with `byte_list%`. -/
partial def buildData (cache : IO.Ref (Std.HashMap (Expr × Nat) Expr)) (stx : Syntax) (type : Expr) :
    TermElabM Expr := do
  let fallback : TermElabM Expr := do
    let e ← elabTermEnsuringType stx type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let listOf (elem : Expr) (lvl : Level) (xs : Array Syntax) : TermElabM Expr := do
    let mut acc := mkApp (mkConst ``List.nil [lvl]) elem
    for x in xs.reverse do
      acc := mkApp3 (mkConst ``List.cons [lvl]) elem (← buildData cache x elem) acc
    return acc
  -- A constructor `c` of the expected type applied to `args`.
  let ctor (c : Name) (args : Array Syntax) : TermElabM Expr := do
    let t ← whnfD type
    let .const tn lvls := t.getAppFn | fallback
    let some (.ctorInfo ci) := (← getEnv).find? c | fallback
    unless ci.induct == tn && ci.numFields == args.size do return ← fallback
    let params := t.getAppArgs[:ci.numParams].toArray
    let mut fty ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams lvls) params
    let mut e := mkAppN (mkConst c lvls) params
    for a in args do
      let .forallE _ d b bi := fty | return ← fallback
      unless bi.isExplicit do return ← fallback
      let v ← buildData cache a d.consumeTypeAnnotations
      e := mkApp e v
      fty := b.instantiate1 v
    return e
  let named (head : Syntax) (args : Array Syntax) : TermElabM Expr := do
    if head.getKind == ``Parser.Term.dotIdent then
      let .const tn _ := (← whnfR type).getAppFn | fallback
      ctor (tn ++ head[1].getId.eraseMacroScopes) args
    else if head.isIdent then
      let some (.const c _) ← (try resolveId? head catch _ => pure none) | fallback
      if (← getEnv).find? c matches some (.ctorInfo _) then ctor c args else fallback
    else fallback
  let k := stx.getKind
  if let some n := stx.isNatLit? then
    if type.isConstOf ``Nat then return mkApp3 (mkConst ``OfNat.ofNat [.zero]) type (mkRawNatLit n) (
      mkApp (mkConst ``instOfNatNat) (mkRawNatLit n))
    if let some e := (← cache.get)[(type, n)]? then return e
    let e ← fallback
    unless e.hasMVar do cache.modify (·.insert (type, n) e)
    return e
  if let some s := stx.isStrLit? then
    if type.isConstOf ``String then return mkStrLit s else return ← fallback
  if k == ``Parser.Term.paren then return ← buildData cache stx[1] type
  if k == ``«term[_]» || k == ``«term#[_,]» then
    let t ← whnfR type
    let .const tn lvls := t.getAppFn | return ← fallback
    let #[elem] := t.getAppArgs | return ← fallback
    unless tn == (if k == ``«term[_]» then ``List else ``Array) do return ← fallback
    let l ← listOf elem lvls.head! stx[1].getSepArgs
    return if tn == ``List then l else mkApp2 (mkConst ``List.toArray lvls) elem l
  if k == ``Parser.Term.tuple then
    let inner := stx[1]
    if inner.getNumArgs == 0 then return ← fallback
    let xs := #[inner[0]] ++ inner[2].getSepArgs
    let rec pairs (i : Nat) (type : Expr) : TermElabM Expr := do
      if i + 1 == xs.size then buildData cache xs[i]! type else
      let t ← whnfR type
      let .const ``Prod lvls := t.getAppFn | throwErrorAt stx "data_term%: a pair where the type is{indentExpr type}"
      let #[a, b] := t.getAppArgs | throwErrorAt stx "data_term%: not a pair"
      return mkApp4 (mkConst ``Prod.mk lvls) a b (← buildData cache xs[i]! a) (← pairs (i + 1) b)
    return ← pairs 0 type
  if k == ``Parser.Term.anonymousCtor then
    let .const tn _ := (← whnfD type).getAppFn | return ← fallback
    let some (.inductInfo ii) := (← getEnv).find? tn | return ← fallback
    let [c] := ii.ctors | return ← fallback
    return ← ctor c stx[1].getSepArgs
  if k == ``Parser.Term.structInst then
    let .const tn _ := (← whnfD type).getAppFn | return ← fallback
    let some info := getStructureInfo? (← getEnv) tn | return ← fallback
    unless stx[1].getNumArgs == 0 do return ← fallback
    let fields := stx[2][0].getSepArgs
    unless fields.size == info.fieldNames.size do return ← fallback
    let mut values : NameMap Syntax := {}
    for f in fields do
      -- `lval := value`
      let body := f[1][2]
      unless body.getKind == ``Parser.Term.structInstFieldDef do return ← fallback
      values := values.insert f[0][0].getId.eraseMacroScopes body[2]
    let mut args := #[]
    for name in info.fieldNames do
      let some v := values.find? name | return ← fallback
      args := args.push v
    return ← ctor (getStructureCtor (← getEnv) tn).name args
  if k == ``Parser.Term.app then return ← named stx[0] stx[1].getArgs
  if stx.isIdent || k == ``Parser.Term.dotIdent then return ← named stx #[]
  fallback

elab "data_term% " t:term : term <= type => do
  let cache ← IO.mkRef {}
  buildData cache t (← instantiateMVars type)
end

end LeanSVM.Compiler.CertChunk

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertChunk."
