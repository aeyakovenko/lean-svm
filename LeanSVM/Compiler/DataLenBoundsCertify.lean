/-
  LeanSVM.Compiler.DataLenBoundsCertify
  Runs the read-bounds VC (`checkDataLenBounds`) for `lean-svm certify` / `--dump-cert`
  (`aeyakovenko/lean-svm#136`).

  A `PASS` is an IR-level fact about the optimized `SbfIR` program; see `DataLenBoundsSound` for
  its premises.  A rejection means "not proven", not "out of bounds".
-/
import LeanSVM.Compiler.DataLenBoundsSynth

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

/-- Synthesize a certificate and keep it only when the checker accepts it. -/
def certifyReadBounds (prog : LeanSVM.Compiler.Program) : Option DataLenBoundsCert :=
  match synthDataLenBoundsCert prog with
  | some cert => if checkDataLenBounds cert prog then some cert else none
  | none => none

/-- Whatever `certifyReadBounds` returns is accepted by the checker. -/
theorem certifyReadBounds_checks {prog : LeanSVM.Compiler.Program} {cert : DataLenBoundsCert}
    (h : certifyReadBounds prog = some cert) : checkDataLenBounds cert prog = true := by
  unfold certifyReadBounds at h
  split at h
  · split at h
    · rename_i hOk
      cases h
      exact hOk
    · cases h
  · cases h

/-- One-line CLI status. -/
def readBoundsStatus (prog : LeanSVM.Compiler.Program) : String :=
  match certifyReadBounds prog with
  | some cert => s!"  read-bounds  : PASS (IR account-data bounds, minSlots={cert.minSlots})"
  | none => "  read-bounds  : NOT CERTIFIED (checkDataLenBounds found no certificate)"

/-- Section appended to a `--dump-cert` module, stated about its `optProg` definition. -/
def renderReadBoundsSection (prog : LeanSVM.Compiler.Program) : String :=
  match certifyReadBounds prog with
  | some cert =>
    "/-- Read-bounds certificate (`lean-svm#136`). -/\n" ++
    "def dataLenCert : LeanSVM.Compiler.DataLenBounds.DataLenBoundsCert :=\n" ++
    "  " ++ (reprStr cert).replace "\n" "\n  " ++ "\n\n" ++
    "/-- Kernel-checked read-bounds VC on the optimized IR. -/\n" ++
    "theorem dataLenBoundsChecked :\n" ++
    "    LeanSVM.Compiler.DataLenBounds.checkDataLenBounds dataLenCert optProg = true := by\n" ++
    "  decide +kernel\n\n"
  | none => "-- read-bounds: NOT CERTIFIED (checkDataLenBounds found no certificate).\n\n"

end LeanSVM.Compiler.DataLenBounds
