/-!
The operations that the read-back knows, as data: for each, the lowered name, the lemma that
proves a node of it, and how the generated function writes it (lean-svm#173). `MeaningGen` reads
these tables; the lemmas are in `MeaningNodes` and `MeaningArith`.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.MeaningGen

/-- A word from two words. -/
structure BinOp where
  fn : Lean.Name
  rule : String
  /-- Written between the two operands. -/
  op : String

/-- A comparison whose result is matched at once. -/
structure CmpOp where
  fn : Lean.Name
  rule : String
  /-- The condition, written between the two operands. -/
  op : String
  /-- The operands are bytes, not words. -/
  bytes : Bool := false

def binOps : List BinOp :=
  [⟨`UInt64.add, "node_add", "+"⟩, ⟨`UInt64.sub, "node_sub", "-"⟩, ⟨`UInt64.land, "node_land", "&&&"⟩]

def cmpOps : List CmpOp :=
  [⟨`UInt64.decEq, "node_ifEq", "=", false⟩, ⟨`UInt64.decLe, "node_ifLe", "≤", false⟩,
   ⟨`UInt8.decEq, "node_ifEq8", "=", true⟩]

end LeanSVM.Compiler.MeaningGen
