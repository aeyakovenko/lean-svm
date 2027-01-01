/-
  LeanSVM.Compiler.DataLenBoundsCertify
  Runs the read-bounds VC (`checkDataLenBounds`) for `lean-svm certify` / `--dump-cert`
  (`aeyakovenko/lean-svm#136`).

  A `PASS` is an IR-level fact about the optimized `SbfIR` program. See `DataLenBoundsSound` for
  its premises.  A rejection means "not proven", not "out of bounds".  Accesses through a stack buffer (a
  `Clock` or `Rent` read, `stackAlloc`) are checked against the buffer (`lean-svm#265`); refused are those
  through a buffer taken in a loop, taken after a CPI, or whose address went through memory.
-/
import LeanSVM.Compiler.DataLenBoundsInfer

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

/-- Synthesize a certificate, inferring helper contracts from call sites, and keep it only when
    the checker accepts it. -/
def certifyReadBounds (prog : LeanSVM.Compiler.Program) : Option DataLenBoundsCert :=
  (inferDataLenBoundsCert prog).filter (fun cert => checkDataLenBounds cert prog)

/-- Whatever `certifyReadBounds` returns is accepted by the checker. -/
theorem certifyReadBounds_checks {prog : LeanSVM.Compiler.Program} {cert : DataLenBoundsCert}
    (h : certifyReadBounds prog = some cert) : checkDataLenBounds cert prog = true :=
  (Option.filter_eq_some_iff.mp h).2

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
    "def dataLenCert : _root_.LeanSVM.Compiler.DataLenBounds.DataLenBoundsCert :=\n" ++
    "  " ++ (reprStr cert).replace "\n" "\n  " ++ "\n\n" ++
    "/-- Kernel-checked read-bounds VC on the optimized IR. -/\n" ++
    "theorem dataLenBoundsChecked :\n" ++
    "    _root_.LeanSVM.Compiler.DataLenBounds.checkDataLenBounds dataLenCert optProg = true := by\n" ++
    "  decide +kernel\n\n"
  | none => "-- read-bounds: NOT CERTIFIED (checkDataLenBounds found no certificate).\n\n"

end LeanSVM.Compiler.DataLenBounds
