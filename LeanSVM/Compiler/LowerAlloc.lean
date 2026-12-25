import LeanSVM.Compiler.LowerStackAlloc

set_option autoImplicit false

/-!
The replay rule for `stackAlloc` (lean-svm#173): the source's `rawStackAlloc` of a static size is the IR's
`alloc dst size`. Both take the next buffer from the count in `stackCell`; no frame layout enters.
-/

namespace LeanSVM.Compiler.LowerAlloc

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerRegFacts

/-- The IR register of the `alloc` at the node, if its size is the source's static size rounded up to 8. -/
def site? (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Option VReg := do
  let .letBind _ (.app fn [sizeAtom, stateAtom]) _ := n.srcCode | none
  if fn != `LeanSVM.rawStackAlloc || !allocErased n.varMap stateAtom then none else do
    let bytes ← allocSize? fs n.varMap sizeAtom
    let f ← n.irLoc.func? ctx.target
    let b ← findBlock? f.blocks.toList n.irLoc.blockId
    let .alloc dst size :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | none
    if Proofs.signExt32 size == sourceAlign8 bytes then some dst else none

def checkNode (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.succs with
  | .letBind dst (.app fn _) body, [j] =>
    match site? (atLoc ctx.target rf n.irLoc) ctx n, ctx.cert.nodes[j]? with
    | some r, some s =>
      decide (findDecl ctx.source fn = none ∧ s.srcCode = body ∧
        NodePreserves ctx n s dst ⟨0, 0, r, [], []⟩)
    | _, _ => false
  | _, _ => false

end LeanSVM.Compiler.LowerAlloc
