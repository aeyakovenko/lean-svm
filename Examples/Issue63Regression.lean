/-
Examples.Issue63Regression

Regression suite for lean-svm#63. On Agave a CPI whose callee fails aborts the
calling instruction with the callee error and the caller never regains control.
The model now matches: `sysInvokeSignedC` returns `.err rc s` whenever the
callee returns a nonzero code, so post-CPI caller code never runs and caller
memory plus `returnData` are completely unchanged. A successful CPI with
`rc = 0` still commits through `.ok 0 s'`.
-/
import LeanSVM
import LeanSVM.Verify.Hygiene

open LeanSVM

namespace Examples.Issue63Regression

/-- General rollback law for every failing CPI, including argument errors,
    privilege failures, nonzero callee codes, and allocation overflow. -/
theorem sysInvokeSignedC_err_preserves_state
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .err rc s') :
    s' = s ∧ s'.mem = s.mem ∧ s'.returnData = s.returnData := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · dsimp only at h
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · split at h
        · cases h
          exact ⟨rfl, rfl, rfl⟩
        · split at h
          · cases h
            exact ⟨rfl, rfl, rfl⟩
          · split at h
            · cases h
              exact ⟨rfl, rfl, rfl⟩
            · split at h
              · cases h
                exact ⟨rfl, rfl, rfl⟩
              · cases h

/-- SPL Token `TransferChecked` state matching the issue repro parameters.
    The proven test state is patched so the transfer amount is `9` and the
    source token balance at `0x400000100 + 88 + 64` is `0`. -/
def issue63SplState : SvmState :=
  ((mkSplV1TransferTestState true 165 2 1 1 4 0 0 0).writeU64 0x200000081 9).writeU64
    0x400000198 0

/-- The issue repro shape: run the CPI, then write its return code to `out`.
    On failure the write is unreachable because the CPI step is `.err`. -/
def issue63Entry (out : AccountView) : SolanaM Unit := do
  let rc ← sysInvokeSignedC 0x200000040 0x200000100 4 0 0
  AccountView.writeDataU64 out 0 rc

#guard (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 issue63SplState with
  | .err 1 s' => s'.readU64 (0x400000700 + 88) == 0
  | _ => false)

#guard (match issue63Entry 0x400000700 issue63SplState with
  | .err 1 s' => s'.readU64 (0x400000700 + 88) == 0
  | _ => false)

/-- The failing SPL transfer aborts with code `1` and the exact pre-CPI state.
    Hence the post-CPI `writeDataU64 out 0 rc` never runs and `out` stays `0`. -/
theorem issue63SplTransfer_aborts_out_unchanged :
    issue63Entry 0x400000700 issue63SplState = .err 1 issue63SplState ∧
    issue63SplState.readU64 (0x400000700 + 88) = 0 :=
  ⟨rfl, rfl⟩

/-- Arbitrary failing callee: returns code `42` with mutated proposed memory.
    Pre-CPI `returnData` is `[7, 8, 9]` so rollback is observable. -/
def issue63Fail42State : SvmState :=
  { issue63SplState with
    cpiHandler := fun mem _ => (42, memWriteU64 mem 0x400000758 99)
    returnData := [7, 8, 9] }

#guard (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 issue63Fail42State with
  | .err 42 s' => (s'.returnData == [7, 8, 9]) && (s'.readU64 0x400000758 == 0)
  | _ => false)

/-- The `42` callee is rolled back completely: `.err 42 s` with caller memory
    and `returnData` unchanged, despite the mutated proposed memory. -/
theorem issue63Handler42_rolls_back :
    sysInvokeSignedC 0x200000040 0x200000100 4 0 0 issue63Fail42State =
      .err 42 issue63Fail42State ∧
    issue63Fail42State.returnData = [7, 8, 9] ∧
    issue63Fail42State.readU64 0x400000758 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Legal callee: returns code `0` after writing `12345` to the source balance
    inside its writable window. -/
def issue63OkState : SvmState :=
  { issue63SplState with
    cpiHandler := fun mem _ => (0, memWriteU64 mem 0x400000198 12345)
    returnData := [7, 8, 9] }

#guard (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 issue63OkState with
  | .ok 0 s' => (s'.readU64 0x400000198 == 12345) && (s'.returnData == [])
  | _ => false)

run_cmd Lean.Elab.Command.liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue63Regression."

end Examples.Issue63Regression
