/-!
The operations that the read-back knows, as data (lean-svm#173): for a lowered name such as
`UInt32.add`, its width, how the generated function writes it, and the lemma that proves a node of
it. `MeaningGen` reads this; the lemmas are in `MeaningNodes` and `MeaningArith`.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.MeaningGen

/-- `UInt32.add` as `(32, "add")`. -/
def widthOp (fn : Lean.Name) : Option (Nat × String) := do
  let .str (.str .anonymous ty) op := fn | none
  let bits ← [("UInt8", 8), ("UInt16", 16), ("UInt32", 32), ("UInt64", 64)].lookup ty
  pure (bits, op)

/-- Two integers of a width to one, with the symbol written between them. -/
def binaryOps : List (String × String) :=
  [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/"), ("mod", "%"), ("land", "&&&"), ("lor", "|||"),
   ("xor", "^^^"), ("shiftLeft", "<<<"), ("shiftRight", ">>>")]

/-- Two integers of a width to a condition. -/
def comparisons : List (String × String) := [("decEq", "="), ("decLt", "<"), ("decLe", "≤")]

/-- The width that `UInt8.toUInt64` and its like convert to. -/
def target : String → Option Nat
  | "toUInt8" => some 8
  | "toUInt16" => some 16
  | "toUInt32" => some 32
  | "toUInt64" => some 64
  | _ => none

private def lemmas : String := "_root_.LeanSVM.Compiler.Meaning."

/-- The proof of a node of a two-operand operation, up to the facts about its operands. Three word
operations have a node of their own. Some lemmas of `Meaning` also take the program, the rodata and
the oracle. -/
def binaryRule (bits : Nat) (name : String) : String :=
  if bits = 64 && ["add", "sub", "land"].contains name then s!"node_{name} _root_.rfl"
  else
    let fact :=
      if bits = 64 && ["decEq", "decLt", "decLe"].contains name then s!"apply_{name} _ _ _"
      else if bits = 8 && name == "decEq" then "apply_decEq8 _ _ _"
      else s!"apply_{name}{bits}"
    s!"node_two ({lemmas}{fact} _root_.rfl)"

/-- The proof of a node of a conversion. -/
def conversionRule (bits to : Nat) : String := s!"node_one ({lemmas}apply_{bits}to{to} _root_.rfl)"

end LeanSVM.Compiler.MeaningGen
