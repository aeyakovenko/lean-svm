/-
  LeanSVM.Compiler.CertChunk (`lean-svm#173`): joins the per-chunk theorems of a generated
  certificate into the statements the whole-program soundness theorems ask for.
-/
import LeanSVM.Compiler.LowerReachEndToEnd
import LeanSVM.Compiler.MachineReplayWalk
import LeanSVM.Compiler.CodeTree
import Lean.Elab.Tactic.Basic

set_option autoImplicit false

deriving instance Repr for LeanSVM.Compiler.LowerHelperABI.Sig

namespace LeanSVM.Compiler.CertChunk

open LowerCertificate LowerProgramReplay

theorem all_append_true {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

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

/-! ### The two all-pairs checks, over allocation sites only

`checkNoCodeAliasWith` and `checkSiteNodeConsistencyWith` compare every pair of nodes. Only a
node with a checked allocation can make either fail, so the versions below filter first. -/

open LowerReachAlloc LowerReachEndToEnd LowerStackAlloc LowerRegFacts Proofs RuntimeFrameSafety

/-- `n` has a call site, a call depth and a checked stack allocation. -/
def allocSite (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (nodeSiteWithFacts? (atLoc ctx.target rf n.irLoc) ctx n).isSome && n.callDepth?.isSome &&
    checkStackAllocNodeCert rf ctx n

def noCodeAliasFast (rf : RegFactsCert) (ctx : LowerCtx) : Bool :=
  let sites := ctx.cert.nodes.toList.filter (allocSite rf ctx)
  sites.all fun n1 => sites.all fun n2 =>
    n1.srcCode != n2.srcCode || match nodeSiteWithFacts? (atLoc ctx.target rf n1.irLoc) ctx n1,
      n1.callDepth?, nodeSiteWithFacts? (atLoc ctx.target rf n2.irLoc) ctx n2, n2.callDepth? with
      | some s1, some d1, some s2, some d2 =>
        !(checkStackAllocNodeCert rf ctx n1 && checkStackAllocNodeCert rf ctx n2) ||
          ((UInt64.ofNat (4096 * d1) + signExt16 s1.off + UInt64.ofNat (align8 s1.bytes)) ==
            (UInt64.ofNat (4096 * d2) + signExt16 s2.off + UInt64.ofNat (align8 s2.bytes)))
      | _, _, _, _ => true

theorem noCodeAlias_of_fast {rf : RegFactsCert} {ctx : LowerCtx}
    (h : noCodeAliasFast rf ctx = true) : checkNoCodeAliasWith rf ctx = true := by
  unfold checkNoCodeAliasWith
  rw [List.all_eq_true]
  intro n1 hn1
  rw [List.all_eq_true]
  intro n2 hn2
  cases hne : n1.srcCode != n2.srcCode
  case true => rfl
  cases hs1 : nodeSiteWithFacts? (atLoc ctx.target rf n1.irLoc) ctx n1 with
  | none => simp
  | some s1 =>
    cases hd1 : n1.callDepth? with
    | none => simp
    | some d1 =>
      cases hs2 : nodeSiteWithFacts? (atLoc ctx.target rf n2.irLoc) ctx n2 with
      | none => simp
      | some s2 =>
        cases hd2 : n2.callDepth? with
        | none => simp
        | some d2 =>
          cases ha1 : checkStackAllocNodeCert rf ctx n1
          case false => simp
          cases ha2 : checkStackAllocNodeCert rf ctx n2
          case false => simp
          have m1 : n1 ∈ ctx.cert.nodes.toList.filter (allocSite rf ctx) :=
            List.mem_filter.mpr ⟨hn1, by simp [allocSite, hs1, hd1, ha1]⟩
          have m2 : n2 ∈ ctx.cert.nodes.toList.filter (allocSite rf ctx) :=
            List.mem_filter.mpr ⟨hn2, by simp [allocSite, hs2, hd2, ha2]⟩
          have := List.all_eq_true.mp (List.all_eq_true.mp h n1 m1) n2 m2
          simpa [hne, hs1, hd1, hs2, hd2, ha1, ha2] using this

def siteNodeConsistencyFast (rf : RegFactsCert) (ctx : LowerCtx) : Bool :=
  let good := ctx.cert.nodes.toList.filter (allocSite rf ctx)
  let bad := ctx.cert.nodes.toList.filter (fun n => !allocSite rf ctx n)
  good.all fun n2 => bad.all fun n1 => n1.srcCode != n2.srcCode

theorem siteNodeConsistency_of_fast {rf : RegFactsCert} {ctx : LowerCtx}
    (h : siteNodeConsistencyFast rf ctx = true) : checkSiteNodeConsistencyWith rf ctx = true := by
  unfold checkSiteNodeConsistencyWith
  rw [List.all_eq_true]
  intro n1 hn1
  rw [List.all_eq_true]
  intro n2 hn2
  change (n1.srcCode != n2.srcCode || !allocSite rf ctx n2 || allocSite rf ctx n1) = true
  cases h2 : allocSite rf ctx n2
  case false => simp
  cases h1 : allocSite rf ctx n1
  case true => simp
  have m2 : n2 ∈ ctx.cert.nodes.toList.filter (allocSite rf ctx) :=
    List.mem_filter.mpr ⟨hn2, h2⟩
  have m1 : n1 ∈ ctx.cert.nodes.toList.filter (fun n => !allocSite rf ctx n) :=
    List.mem_filter.mpr ⟨hn1, by simp [h1]⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h n2 m2) n1 m1
  simp [this]

/-! ### The allocation frontier in pieces -/

/-- `checkCursorReplayBundleWith` without the frontier check of each node, and with the two all-pairs
    checks in their filtered form. -/
def cursorBundleRest (rf : RegFactsCert) (b : CursorReplayBundle) (ctx : LowerCtx) : Bool :=
  RuntimeFrameSafety.checkFrameLayout b.frame ctx.target &&
  LowerReachSafety.checkCertCallDepths b.frame ctx &&
  checkFrontierHead b.alloc ctx &&
  noCodeAliasFast rf ctx && siteNodeConsistencyFast rf ctx &&
  LowerReachClock.checkClockLayout b.frame b.clock ctx &&
  checkBoundaryLoads b.frame b.loads ctx &&
  (b.loads.allowedStackLoadNodes.isEmpty && b.loads.allowedStackShaNodes.isEmpty ||
    checkStackAllocScratchDisjoint b.alloc b.clock ctx)

theorem all_range_join {p : Nat → Bool} {first count rest : Nat}
    (h : (List.range' first count).all p = true)
    (hrest : (List.range' (first + count) rest).all p = true) :
    (List.range' first (count + rest)).all p = true := by
  rw [← List.range'_append_1, List.all_append, h, hrest]
  rfl

/-- The frontier check of the nodes `l`, reading nodes through trees. -/
def checkFrontierPiece (rf : RegFactsCert) (layout : FrameLayoutCert) (fcert : AllocFrontierCert)
    (ctx : LowerCtx) (l : List Nat) : Bool :=
  let nodes := CodeTree.build 8 ctx.cert.nodes.toList
  let fronts := CodeTree.build 8 fcert.nodes.toList
  l.all fun i =>
    match nodes.get i, fronts.get i with
    | some n, some nf => checkNodeFrontierWith nodes.get fronts.get layout fcert rf ctx i n nf
    | _, _ => false

theorem frontier_of_piece {rf : RegFactsCert} {layout : FrameLayoutCert} {fcert : AllocFrontierCert}
    {ctx : LowerCtx} {l : List Nat} (h : checkFrontierPiece rf layout fcert ctx l = true) :
    l.all (checkFrontierNode rf layout fcert ctx) = true := by
  have hn : (CodeTree.build 8 ctx.cert.nodes.toList).get = (ctx.cert.nodes[·]?) :=
    funext fun i => by rw [CodeTree.get_build, Array.getElem?_toList]
  have hf : (CodeTree.build 8 fcert.nodes.toList).get = (fcert.nodes[·]?) :=
    funext fun i => by rw [CodeTree.get_build, Array.getElem?_toList]
  unfold checkFrontierPiece at h
  simp only [hn, hf] at h
  exact h

theorem cursorBundle_of_pieces {rf : RegFactsCert} {b : CursorReplayBundle} {ctx : LowerCtx}
    {count : Nat}
    (hrest : cursorBundleRest rf b ctx = true) (hcount : ctx.cert.nodes.size = count)
    (hnodes : (List.range' 0 count).all (checkFrontierNode rf b.frame b.alloc ctx) = true) :
    checkCursorReplayBundleWith rf b ctx = true := by
  unfold cursorBundleRest at hrest
  unfold checkCursorReplayBundleWith checkAllocFrontierWith
  rw [hcount, List.range_eq_range', hnodes, Bool.and_true]
  simp only [Bool.and_eq_true] at hrest ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hrest
  exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, noCodeAlias_of_fast h4⟩, siteNodeConsistency_of_fast h5⟩, h6⟩,
    h7⟩, h8⟩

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

`checkFrame` compares each function's code with its slice of `whole`. The slices are contiguous and end at the
end of `whole`, so nothing has to be generated or compared a second time. -/

open MachineReplayFast MachineReplayWalk in
theorem codeL_of_checkFrame {s : FuncCertSpec} {prog : Program} {whole : Array SBPF.Insn} {func : Func}
    {offset size : Nat} (h : checkFrame s prog whole func offset size = true) :
    s.codeL = codeAt whole offset size := by
  unfold checkFrame at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1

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

end LeanSVM.Compiler.CertChunk

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertChunk."
