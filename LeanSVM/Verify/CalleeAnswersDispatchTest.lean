import LeanSVM.Verify.CalleeAnswersDispatch
import LeanSVM.Verify.CalleeAnswersTransfer
import LeanSVM.Verify.WitnessAuto

/-! Concrete tests for `CheckedDispatch.runs_of_dispatchRows_exactly` (lean-svm#235). -/
set_option autoImplicit false

namespace LeanSVM.Verify.CalleeAnswersDispatchTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch

def caller : Pubkey := Pubkey.mk 8 8 8 8
def prog : Pubkey := Pubkey.mk 7 7 7 7
def k0 : Pubkey := Pubkey.mk 1 1 1 1
def k1 : Pubkey := Pubkey.mk 2 2 2 2
def spec0 : AccountSpec (Fin 1) := { writable := true, owner := .program }

def handler : UInt64 -> Handler 1 (Fin 1) 1 Unit Unit := fun _ =>
  { targets := fun _ => 0, specs := [(0, spec0)], read := Query.pure (),
    compute := fun _ _ => Pure.pure (), fields := fun _ _ _ _ => Writes.nil,
    event := fun _ _ _ => Event.mk 2 0 0 0 0 }

def rowEntry : Ptr -> SolanaM Unit := Handler.entry handler getClockSlot 88
def rows : OpcodeRows := [(1, exactly 1 (fun _ => SolanaM.fail 99) 77), (2, exactly 1 rowEntry 77)]
def entry : Ptr -> SolanaM Unit := dispatchRows rows 66

def ch : Chain := WitnessAuto.mkChain 10
  [ChainAcct.mk k0 prog 100 ByteArray.empty false, ChainAcct.mk k1 prog 50 ByteArray.empty false]
def accts : List (Pubkey × Bool × Bool) := [(k0, true, false)]
def accts2 : List (Pubkey × Bool × Bool) := [(k0, true, false), (k1, false, false)]

private theorem hSafe (s : UInt64) : (handler s).toUpdateN.Safe :=
  (handler s).safe (tSpecs := fun _ => spec0)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ h => nomatch h)

private theorem hBound (s : UInt64) : (handler s).toUpdateN.Bounded := by
  refine (handler s).bounded (fun p h => ?_) (fun _ _ _ _ => trivial)
  simp only [handler, List.mem_singleton] at h
  cases h
  exact And.intro trivial trivial

private theorem okBounds : AgaveTxBounds ch (metasOf accts) [] (ByteArray.mk #[2]) :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 1 <= _ by decide) (by decide) fun m _ =>
    Nat.le_trans (by
      revert m
      decide +kernel : (ch.acctOrEmpty m.key).data.size <= 10_000) (by decide)

theorem quiet_row_runs : Runs caller prog rowEntry [2] accts ch := by
  refine VerifiedCpiHandler.runs_of_quiet handler (hSafe ch.slot) (hBound ch.slot)
    (fun _ _ _ _ => rfl) rfl caller rfl (fun _ => by simp [accts]) (by decide) okBounds
    fun inner linked returns policy unlinked => ?_
  let dep := Deployment.anyone prog rowEntry (fun _ => False) (fun _ => False)
  obtain ⟨_, _, _, post, -, -, -, run, -⟩ := Handler.works_stored handler (hSafe ch.slot) (hBound ch.slot)
    (dupErr := 88) dep policy unlinked rfl (fun _ h => absurd h List.not_mem_nil) okBounds (Nat.le_refl 1)
    (by decide) (by decide) (fun p h => by
      simp only [handler, List.mem_singleton] at h
      cases h
      exact
        { writable := fun _ => by decide +kernel
          signer := fun h => absurd h (by decide)
          owner := by
            dsimp only [spec0]
            decide +kernel
          minSize := fun h => absurd h (by decide)
          magic := fun _ _ h => nomatch h
          tag := fun _ _ h => nomatch h
          lamports := fun _ => by decide +kernel
          exactSize := fun _ h => nomatch h })
    (fun _ h => absurd h List.not_mem_nil) rfl rfl (fun _ _ _ => Exists.intro _ rfl)
  exact Exists.intro post run

/-- Positive: valid opcode row + exact account count lifts `Runs`. -/
theorem dispatch_runs : Runs caller prog entry [2] accts ch :=
  runs_of_dispatchRows_exactly (List.Mem.tail _ (List.Mem.head _)) (by decide) rfl quiet_row_runs

theorem dispatch_accepts (cpi : VerifyCpiHandler) (ans : AnswersIfRuns cpi caller prog entry [2] accts ch) :
    Accepts cpi prog [2] accts ch :=
  ans (by decide) dispatch_runs

/-- Wrong opcode fails row lookup and `Runs`. -/
theorem wrong_opcode_not_member : Not (((9 : UInt8), exactly 1 rowEntry 77) ∈ rows) := by
  intro h
  simp only [rows, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem wrong_opcode_not_runs : Not (Runs caller prog entry [9] accts ch) := by
  intro ⟨_, _, d, _, _, b, body⟩
  obtain ⟨_, run, -⟩ := body defaultCpiHandler [] (fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested prog) unlinked_nil
  obtain ⟨ne, hd⟩ := opcode_head_of_data d
  rw [show entry = dispatchRows rows 66 from rfl, dispatchRows_eq rows 66 (hd ▸ Handler.opcodeInput_at b rfl ne)] at run
  simp only [rows, selectOp, beq_iff_eq] at run
  cases run

/-- Wrong account length fails exact-length hypothesis and `Runs`. -/
theorem wrong_accounts_length : Not (accts2.length = 1) := by decide

theorem wrong_accounts_not_runs : Not (Runs caller prog entry [2] accts2 ch) := by
  intro ⟨_, _, d, _, _, b, body⟩
  obtain ⟨_, run, -⟩ := body defaultCpiHandler [] (fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested prog) unlinked_nil
  obtain ⟨ne, hd⟩ := opcode_head_of_data d
  rw [show entry = dispatchRows rows 66 from rfl, dispatchRows_eq rows 66 (hd ▸ Handler.opcodeInput_at b rfl ne)] at run
  simp only [rows, selectOp, show ((2 : UInt8) == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at run
  exact absurd (exactly_ok b rfl run (by decide)).1 (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CalleeAnswersDispatchTest."

end LeanSVM.Verify.CalleeAnswersDispatchTest
