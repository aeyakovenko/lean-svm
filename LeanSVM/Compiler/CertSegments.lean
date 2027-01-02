/-! A comparison with the source that does not fit in one process goes on in segments (lean-svm#173,
`MeaningSegment`). This is the text side of it: how a module of a certificate, one of whose `svm_same` proofs has
reached the limit of `svm_same.segment`, is written as a chain of modules. Nothing here is trusted: the last module
states the theorem as the module did, and the kernel checks it. -/

namespace LeanSVM.Compiler.CertSegments

/-- The theorem that `svm_same` stopped in, and the attempt it was at, from what Lean printed. -/
def overLimit? (output : String) : Option (String × Nat) := do
  let _ :: after :: _ := output.splitOn "svm_same: over the limit of svm_same.segment in " | none
  let theorem' :: rest :: _ := after.splitOn ", attempt " | none
  let attempt ← (rest.takeWhile Char.isDigit).toString.toNat?
  return (theorem', attempt)

/-- A module around one of its theorems. -/
structure Split where
  /-- The `import` lines. -/
  imports : String
  /-- What follows them, up to the theorem. -/
  before : String
  statement : String
  tactics : String
  after : String

/-- `text` around `theorem short : statement := by tactics`, where the tactics are the indented lines that follow. -/
def split (text short : String) : Except String Split := do
  let [head, tail] := text.splitOn s!"\ntheorem {short} : " |
    .error s!"the module does not have one theorem {short} without binders"
  let statement :: rest := tail.splitOn " := by\n" | .error s!"theorem {short} is not proved by tactics"
  if rest.isEmpty then .error s!"theorem {short} is not proved by tactics"
  let lines := (" := by\n".intercalate rest).splitOn "\n"
  let tactics := lines.takeWhile (·.startsWith " ")
  let isImport (l : String) := l.startsWith "import "
  let headLines := head.splitOn "\n"
  return {
    imports := "".intercalate ((headLines.filter isImport).map (· ++ "\n"))
    before := "\n".intercalate (headLines.filter (!isImport ·)) ++ "\n"
    statement
    tactics := "".intercalate (tactics.map (· ++ "\n"))
    after := "\n".intercalate (lines.drop tactics.length) }

/-- The module that every segment imports: what the module had before the theorem. -/
def pre (s : Split) : String :=
  s.imports ++ "import LeanSVM.Compiler.MeaningSegment\n" ++ s.before

/-- The module of segment `k`. It begins with the `header` of every module of the certificate, and imports `pre` and,
after the first, the module with the goals that the segment before left open. -/
def segment (s : Split) (header short : String) (k : Nat) (pre : String) (opened : Option String) : String :=
  s.imports ++ "import LeanSVM.Compiler.MeaningSegment\n" ++ s!"import {pre}\n" ++
    (opened.elim "" fun m => s!"import {m}\n") ++ header ++
    s!"\nsvm_segment {k} {short} : {s.statement} := by\n{s.tactics}"

/-- The module as it is when the segments have proved the theorem: it imports them and composes their parts. -/
def composed (s : Split) (header short pre : String) (segments : List String) : String :=
  let n := segments.length
  let term := (List.range (n - 1)).reverse.foldl (init := s!"{short}.part_{n}") fun term i =>
    s!"{short}.part_{i + 1} ({term})"
  s.imports ++ "".intercalate ((pre :: segments).map fun m => s!"import {m}\n") ++ header ++
    s!"\ntheorem {short} : {s.statement} := {term}\n" ++ s.after

end LeanSVM.Compiler.CertSegments
