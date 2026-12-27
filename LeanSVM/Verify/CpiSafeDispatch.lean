import LeanSVM.Compiler.CpiSafe
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.CheckedDispatchPrelude
import LeanSVM.Verify.Layout
import LeanSVM.Verify.World
import LeanSVM.Verify.Hygiene

/-!
# The dispatch around the entries runs the same under the guard (`lean-svm#173`)

One lemma per combinator. Each only reads the input before it runs an entry, so what holds of every entry holds of the
dispatch.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract

variable {C : Input → Clear}

/-- The layout of the input that the contract gives. -/
private theorem layout {x : Input} {s : SvmState} (contract : RuntimeInputContract x s) :
    ∃ specs ixLen, ValidSerializedInput s ACC_MEM_LO specs ixLen := by
  have valid := contract.serializedValid
  rwa [contract.ptrEq] at valid

/-- A check on the number of accounts, then an entry that runs the same. -/
private theorem counted {x : Input} {s : SvmState} (contract : RuntimeInputContract x s) (g : LeanSVM.Compiler.StackHostFree.Handler)
    (check : UInt64 → SolanaM Unit → SolanaM Unit) (entry : SolanaM Unit)
    (passes : ∀ num, (∀ t : SvmState, check num entry t = entry t) ∨ ∃ e, ∀ t : SvmState, check num entry t = .err e t)
    (same : entry { s with cpiHandler := g } = setHandler g (entry s)) :
    (numAccounts ACC_MEM_LO >>= fun num => check num entry) { s with cpiHandler := g } =
      setHandler g ((numAccounts ACC_MEM_LO >>= fun num => check num entry) s) := by
  obtain ⟨specs, ixLen, valid⟩ := layout contract
  have read : ∀ t : SvmState, t.mem = s.mem → numAccounts ACC_MEM_LO t = .ok (UInt64.ofNat specs.length) t :=
    fun t eq => congrArg (SvmStep.ok · t) (ValidSerializedInput.of_mem_eq eq valid).numAccsEq
  rw [CheckedDispatch.bind_ok (read { s with cpiHandler := g } rfl), CheckedDispatch.bind_ok (read s rfl)]
  rcases passes (UInt64.ofNat specs.length) with pass | ⟨e, fail⟩
  · rw [pass, pass]
    exact same
  · rw [fail, fail]
    rfl

private theorem two_checks (a b : Bool) (ea eb : UInt64) (entry : SolanaM Unit) :
    (∀ t : SvmState, (SolanaM.require a ea >>= fun _ => SolanaM.require b eb >>= fun _ => entry) t = entry t) ∨
      ∃ e, ∀ t : SvmState, (SolanaM.require a ea >>= fun _ => SolanaM.require b eb >>= fun _ => entry) t = .err e t := by
  cases a with
  | false => exact .inr ⟨ea, fun _ => rfl⟩
  | true =>
    cases b with
    | false => exact .inr ⟨eb, fun _ => rfl⟩
    | true => exact .inl fun _ => rfl

theorem upTo_runsSame {entry : Ptr → SolanaM Unit} (same : RunsSameGuarded C entry) (n more : Nat)
    (tooMany : UInt64) : RunsSameGuarded C (upTo n more entry tooMany) := by
  intro x s contract stack _
  exact counted contract _ (fun num body => SolanaM.require (num >= UInt64.ofNat n) Err.notEnoughAccountKeys >>= fun _ =>
    SolanaM.require (num <= UInt64.ofNat (n + more)) tooMany >>= fun _ => body) (entry ACC_MEM_LO)
    (fun _ => two_checks _ _ _ _ _) (same x s contract stack)

theorem exactly_runsSame {entry : Ptr → SolanaM Unit} (same : RunsSameGuarded C entry) (n : Nat)
    (tooMany : UInt64) : RunsSameGuarded C (exactly n entry tooMany) := by
  rw [← upTo_zero]
  exact upTo_runsSame same n 0 tooMany

theorem selectOp_runsSame {rows : OpcodeRows} (same : ∀ row ∈ rows, RunsSameGuarded C row.2) (bad : UInt64)
    (op : UInt8) : RunsSameGuarded C (selectOp rows bad op) := by
  induction rows with
  | nil => exact fun _ _ _ _ _ => rfl
  | cons row rest ih =>
    intro x s contract stack _
    unfold selectOp
    split
    · exact same row List.mem_cons_self x s contract stack
    · exact ih (fun r h => same r (List.mem_cons_of_mem _ h)) x s contract stack

/-- The instruction data is found and nothing changes. -/
private theorem ix_read {specs : List SerializedAccSpec} {ixLen : UInt64} {t : SvmState}
    (valid : ValidSerializedInput t ACC_MEM_LO specs ixLen) :
    parseIxOnly ACC_MEM_LO t = .ok (UInt64.ofNat specs.length, firstAccount ACC_MEM_LO,
      { ptr := afterAccsPtr ACC_MEM_LO specs + 8, len := ixLen }, afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) t := by
  have num : numAccounts ACC_MEM_LO t = .ok (UInt64.ofNat specs.length) t :=
    congrArg (SvmStep.ok · t) valid.numAccsEq
  have first : firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO specs 0 := by
    have : accOffsetNat specs 0 = 0 := by cases specs <;> rfl
    unfold accPtr firstAccount
    rw [this]
    rfl
  have skip : skipAccounts (firstAccount ACC_MEM_LO) (UInt64.ofNat specs.length) t =
      .ok (afterAccsPtr ACC_MEM_LO specs) t := by
    rw [first]
    exact valid.skipAccounts_valid 0 (Nat.zero_le _)
  have length : rawLoadU64 (afterAccsPtr ACC_MEM_LO specs) t = .ok ixLen t :=
    congrArg (SvmStep.ok · t) valid.ixLenEq
  unfold parseIxOnly
  rw [CheckedDispatch.bind_ok num]
  dsimp only
  rw [CheckedDispatch.bind_ok skip, CheckedDispatch.bind_ok length]
  rfl

/-- A dispatch written by hand: a byte of the instruction data, after a check of its length, picks what runs. -/
theorem byteDispatch_runsSame {next : UInt8 → Ptr → SolanaM Unit} (same : ∀ kind, RunsSameGuarded C (next kind))
    (least : UInt64) (err : UInt64) (off : UInt64) :
    RunsSameGuarded C (fun input => do
      let (_, _, ix, _) ← parseIxOnly input
      SolanaM.require (ix.len >= least) err
      let kind ← loadU8 ix.ptr off
      next kind input) := by
  intro x s contract stack _
  obtain ⟨specs, ixLen, valid⟩ := layout contract
  dsimp only
  rw [CheckedDispatch.bind_ok (ix_read (t := { s with cpiHandler := guardHandler (C x) s.cpiHandler })
    (ValidSerializedInput.of_mem_eq (s1 := s) (s2 := { s with cpiHandler := guardHandler (C x) s.cpiHandler }) rfl
      valid)),
    CheckedDispatch.bind_ok (ix_read valid)]
  dsimp only
  by_cases long : ixLen >= least
  · have pass : ∀ (t : SvmState) (next : Unit → SolanaM Unit),
        (SolanaM.require (ixLen >= least) err >>= next) t = next () t := fun t next => by
      rw [decide_eq_true long]
      rfl
    rw [pass, pass]
    have load : ∀ t : SvmState, t.mem = s.mem → loadU8 (afterAccsPtr ACC_MEM_LO specs + 8) off t =
        .ok (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + off)) t := fun t mem =>
      congrArg (SvmStep.ok · t) (show t.readU8 _ = s.readU8 _ by unfold SvmState.readU8; rw [mem])
    rw [CheckedDispatch.bind_ok (load { s with cpiHandler := guardHandler (C x) s.cpiHandler } rfl),
      CheckedDispatch.bind_ok (load s rfl)]
    exact same _ x s contract stack
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, long, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- One branch of an `if` chain over entries. -/
theorem ite_runsSame {c : Prop} [Decidable c] {yes no : Ptr → SolanaM Unit} (one : RunsSameGuarded C yes)
    (two : RunsSameGuarded C no) : RunsSameGuarded C (fun input => if c then yes input else no input) := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using one
  · simpa only [h, ↓reduceIte] using two

/-- An instruction the program does not have. -/
theorem fail_runsSame (err : UInt64) : RunsSameGuarded C (fun _ => SolanaM.fail err) := fun _ _ _ _ _ => rfl

theorem dispatchRows_runsSame {rows : OpcodeRows} (same : ∀ row ∈ rows, RunsSameGuarded C row.2) (bad : UInt64) :
    RunsSameGuarded C (dispatchRows rows bad) := by
  intro x s contract stack _
  obtain ⟨specs, ixLen, valid⟩ := layout contract
  generalize guarded : guardHandler (C x) s.cpiHandler = g
  unfold dispatchRows
  rw [CheckedDispatch.bind_ok (ix_read (t := { s with cpiHandler := g })
    (ValidSerializedInput.of_mem_eq (s1 := s) (s2 := { s with cpiHandler := g }) rfl valid)),
    CheckedDispatch.bind_ok (ix_read valid)]
  dsimp only
  by_cases long : ixLen >= 1
  · have pass : ∀ (t : SvmState) (next : Unit → SolanaM Unit),
        (SolanaM.require (ixLen >= 1) Err.invalidInstructionData >>= next) t = next () t := fun t next => by
      rw [decide_eq_true long]
      rfl
    rw [pass, pass]
    subst guarded
    exact selectOp_runsSame same bad (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 0)) x s contract stack
  · have fail : ∀ (t : SvmState) (next : Unit → SolanaM Unit),
        (SolanaM.require (ixLen >= 1) Err.invalidInstructionData >>= next) t =
          .err Err.invalidInstructionData t := fun t next => by
      rw [decide_eq_false long]
      rfl
    rw [fail, fail]
    rfl

end LeanSVM.Verify.CpiSafeDispatch

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeDispatch."
