/-
  The tag of the lemmas `calls_clear` uses (`lean-svm#173`). An attribute must be registered in a module of its own.
-/
import Lean.LabelAttribute

/-- A lemma `calls_clear` may use to show that an entry's calls to other programs read only what they may. -/
register_label_attr calls_clear_lemma
