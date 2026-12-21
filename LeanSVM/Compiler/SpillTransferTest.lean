/-
  LeanSVM.Compiler.SpillTransferTest
  Kernel-verified regression tests for `spillBinTransfer` and `checkSpillStmtRange` on
  `callerBox _ _ .hdrSafe + ixBound _ _ l h` (`aeyakovenko/lean-svm#110`:
  `Percolator.Matcher.entrypoint` `copyAllowedMarketsLoop`).

  Every test compiles purely in the Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`).
-/
import LeanSVM.Compiler.SpillTransfer
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.SpillTransfer.Tests

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer

/-! ### 1. Positive `spillBinTransfer` Tests (`callerBox .hdrSafe + ixBound`) -/

theorem callerBox_hdrSafe_add_ixBound_matcher_site :
    spillBinTransfer .add64 (.callerBox true 10040 .hdrSafe) (.ixBound 36 1 0 56) =
      .callerBox true 9984 .hdrSafe := rfl

theorem ixBound_add_callerBox_hdrSafe_symm :
    spillBinTransfer .add64 (.ixBound 36 1 0 56) (.callerBox true 10040 .hdrSafe) =
      .callerBox true 9984 .hdrSafe := rfl

theorem callerBox_hdrSafe_dirty_add_ixBound :
    spillBinTransfer .add64 (.callerBox false 64 .hdrSafe) (.ixBound 36 1 0 56) =
      .callerBox false 8 .hdrSafe := rfl

/-! ### 2. Negative `spillBinTransfer` Tests (Oversized / Invalid Bounds / Wrong Op) -/

theorem callerBox_hdrSafe_add_ixBound_eq_bound_rejected :
    spillBinTransfer .add64 (.callerBox true 56 .hdrSafe) (.ixBound 36 1 0 56) = .unknown := rfl

theorem callerBox_hdrSafe_add_ixBound_over_bound_rejected :
    spillBinTransfer .add64 (.callerBox true 40 .hdrSafe) (.ixBound 36 1 0 56) = .unknown := rfl

theorem ixBound_add_callerBox_hdrSafe_over_bound_rejected :
    spillBinTransfer .add64 (.ixBound 36 1 0 56) (.callerBox true 56 .hdrSafe) = .unknown := rfl

theorem callerBox_hdrSafe_sub_ixBound_rejected :
    spillBinTransfer .sub64 (.callerBox true 10040 .hdrSafe) (.ixBound 36 1 0 56) = .unknown := rfl

theorem callerBox_hdrSafe_add_ixBound_neg_lo_rejected :
    spillBinTransfer .add64 (.callerBox true 10040 .hdrSafe) (.ixBound 36 1 (-1) 56) = .unknown := rfl

theorem callerBox_hdrSafe_add_ixBound_inverted_bounds_rejected :
    spillBinTransfer .add64 (.callerBox true 10040 .hdrSafe) (.ixBound 36 1 57 56) = .unknown := rfl

/-! ### 3. Statement-Level Regression: `v20 = v0 + v13` then `store.b8 v20 0 v15` -/

private def matcherCopyEnv (boxBytes : Nat) : SpillEnv :=
  { entries := [
      (0, .callerBox true boxBytes .hdrSafe),
      (13, .ixBound 36 1 0 56),
      (15, .range 0 255)
    ] }

private def matcherAddStmt : Stmt := .binOp .add64 20 0 13
private def matcherStoreStmt : Stmt := .store .b8 20 0 15

theorem matcher_copy_store_accepted :
    let sp : Int := 0x200001000
    let frameLo : Int := 0x200000000
    let pre := matcherCopyEnv 10040
    let mid := spillStmtEnvRange sp sp frameLo 0 pre matcherAddStmt true true
    checkSpillStmtRange sp sp frameLo 0 pre mid matcherAddStmt true true = true ∧
      checkSpillStmtRange sp sp frameLo 0 mid mid matcherStoreStmt true true = true := by
  decide

theorem matcher_copy_store_oversized_rejected :
    let sp : Int := 0x200001000
    let frameLo : Int := 0x200000000
    let pre := matcherCopyEnv 56
    let mid := spillStmtEnvRange sp sp frameLo 0 pre matcherAddStmt true true
    checkSpillStmtRange sp sp frameLo 0 mid mid matcherStoreStmt true true = false := by
  decide

theorem matcher_copy_store_tail_overflow_rejected :
    let sp : Int := 0x200001000
    let frameLo : Int := 0x200000000
    let pre := matcherCopyEnv 60
    let mid := spillStmtEnvRange sp sp frameLo 0 pre matcherAddStmt true true
    checkSpillStmtRange sp sp frameLo 0 mid mid matcherStoreStmt true true = false := by
  decide

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillTransfer.Tests.")

end LeanSVM.Compiler.SpillTransfer.Tests
