/-
  LeanSVM.Compiler.ReturnDataDischarge (`lean-svm#173`): the host-safety witnesses for `sol_set_return_data` and
  `sol_sha256`, at the stack pointer every certificate runs with. `certify` refuses other syscalls here
  (`checkExternSupported`).
-/
import LeanSVM.Compiler.SourceSimKit
import LeanSVM.Compiler.ReturnDataWitness
import LeanSVM.Compiler.Sha256Witness
import LeanSVM.Compiler.MemWitness

set_option autoImplicit false

namespace LeanSVM.Compiler.ReturnDataDischarge

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerCertificate LowerReachEndToEnd ExecutionContract ProgramRefinement
open StrictElfDischargeCursor SourceSimKit
open RuntimeFrameSafety LowerHelperABI SpillReachability

/-- Every syscall node of the lowered program is one the certificate has a host-safety argument for. -/
def checkExternSupported (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    match n.srcCode with
    | .letBind _ (.externCall sym _) _ => sym == "sol_set_return_data" || sym == "sol_sha256" || sym == "sol_log_64_" ||
        sym == "sol_log_compute_units_" || sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar" ||
        sym == "sol_create_program_address" || sym == "sol_try_find_program_address" ||
        sym == "sol_invoke_signed_c" || sym == "sol_memcpy_" || sym == "sol_memset_" ||
        sym == "sol_memcmp_"
    | _ => true

private theorem frameSpillPrivate_below_acc {p : Program} {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} (hLay : checkFrameLayout fcert p = true)
    (hCert : checkCertFrames fcert ec hs = true) :
    ∀ a, frameSpillPrivate p fcert ec hs sbpfInitStackSp a → a.toNat < ACC_MEM_LO.toNat := by
  intro a ha
  have hL := hLay
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate hL.1.1.2 hCert hB.1 hB.2 ha).2
    (by decide)

/-- `HostSyscallExtraWitness` at the stack pointer every certificate runs with. -/
theorem syscallWitness_of_check {p : Program} {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} (hC : ReturnDataWitness.checkReturnDataArgs p = true)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hPtr : x.ptr = ACC_MEM_LO) :
    HostSafeCert.HostSyscallExtraWitness p ec hs
      (frameSpillPrivate p fcert ec hs sbpfInitStackSp) x :=
  ReturnDataWitness.hostSyscallExtraWitness_of_check hC hPtr (frameSpillPrivate_below_acc hLay hCert)

/-- The `sol_sha256` counterpart of `syscallWitness_of_check`. -/
theorem syscallWitness_of_sha256Check {p : Program} {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} (hC : Sha256Witness.checkSha256Args p = true)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hPtr : x.ptr = ACC_MEM_LO) :
    HostSafeCert.HostSyscallExtraWitness p ec hs
      (frameSpillPrivate p fcert ec hs sbpfInitStackSp) x :=
  Sha256Witness.hostSyscallExtraWitness_of_check hC hPtr (frameSpillPrivate_below_acc hLay hCert)

/-- The `sol_memcpy_` / `sol_memset_` / `sol_memcmp_` counterpart of `syscallWitness_of_check`. -/
theorem syscallWitness_of_memCheck {p : Program} {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} (hC : MemWitness.checkMemArgs p = true)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hPtr : x.ptr = ACC_MEM_LO) :
    HostSafeCert.HostSyscallExtraWitness p ec hs
      (frameSpillPrivate p fcert ec hs sbpfInitStackSp) x :=
  MemWitness.hostSyscallExtraWitness_of_check hC hPtr (frameSpillPrivate_below_acc hLay hCert)

end LeanSVM.Compiler.ReturnDataDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReturnDataDischarge."
