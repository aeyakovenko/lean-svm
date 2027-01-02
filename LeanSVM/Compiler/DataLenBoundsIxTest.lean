/-
  LeanSVM.Compiler.DataLenBoundsIxTest
  Positive and negative tests for instruction-data reads in `checkDataLenBounds`
  (`aeyakovenko/lean-svm#136`): the second entry argument, and the walk from `input + 8`.
-/
import LeanSVM.Compiler.DataLenBoundsIxSound
import LeanSVM.Compiler.DataLenBoundsSynth
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds.IxTests

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

/-! ### 1. `ix` through the second entry argument: `ix_len >= 1`, then read `ix[off]` -/

def paramProg (off : Int16) : Program where
  entry := {
    name := "ix_param_handler"
    params := #[0, 1]
    blocks := #[
      { id := 0, stmts := #[.load .b8 2 1 (-8)], term := .brCmpImm .ult 2 1 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 3 1], term := .ret 3 },
      { id := 2, stmts := #[.load .b1 3 1 off], term := .ret 3 }
    ]
  }
  rodata := ByteArray.empty

def paramCert : DataLenBoundsCert :=
  (synthDataLenBoundsCert (paramProg 0) (ixParam := true)).getD default

theorem param_ix0_certified :
    (synthDataLenBoundsCert (paramProg 0) (ixParam := true)).isSome = true := by
  decide

theorem param_ix0_checks : checkDataLenBounds paramCert (paramProg 0) = true := by
  decide

theorem param_cert_usesIx : usesIxParam paramCert = true := by
  decide

/-- `ix[1]` is not covered by `ix_len >= 1`. -/
theorem param_ix1_rejected : checkDataLenBounds paramCert (paramProg 1) = false := by
  decide

theorem param_ix1_no_cert : synthDataLenBoundsCert (paramProg 1) (ixParam := true) = none := by
  decide

/-- Without the two-argument ABI the second register is unknown and the read is rejected. -/
theorem param_needs_ixParam : synthDataLenBoundsCert (paramProg 0) = none := by
  decide

/-! ### 2. `ix` by walking past zero accounts: `n == 0`, `input + 8`, `ix_len >= 1` -/

def walkProg (off : Int16) : Program where
  entry := {
    name := "ix_walk0_handler"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 0], term := .brCmpImm .ne 1 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 5 1], term := .ret 5 },
      { id := 2, stmts := #[.binImm .add64 2 0 8, .load .b8 3 2 0],
        term := .brCmpImm .ult 3 1 1 #[] 3 #[] },
      { id := 3, stmts := #[.load .b1 4 2 off], term := .ret 4 }
    ]
  }
  rodata := ByteArray.empty

def walkCert : DataLenBoundsCert :=
  (synthDataLenBoundsCert (walkProg 8)).getD default

theorem walk_ix0_certified : (synthDataLenBoundsCert (walkProg 8)).isSome = true := by
  decide

theorem walk_ix0_checks : checkDataLenBounds walkCert (walkProg 8) = true := by
  decide

theorem walk_ix1_rejected : checkDataLenBounds walkCert (walkProg 9) = false := by
  decide

theorem walk_ix1_no_cert : synthDataLenBoundsCert (walkProg 9) = none := by
  decide

/-- The same read folded into the input pointer, past a zero account count, is not mistaken for an
    account-0 header read. -/
def foldedPastCountProg : Program where
  entry := {
    name := "ix_folded_handler"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 0], term := .brCmpImm .ne 1 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 5 1], term := .ret 5 },
      { id := 2, stmts := #[.load .b1 4 0 17], term := .ret 4 }
    ]
  }
  rodata := ByteArray.empty

theorem folded_past_count_rejected : synthDataLenBoundsCert foldedPastCountProg = none := by
  decide

/-- Without the account-count guard `input + 8` is account 0, not `ix_len`: the certificate then
    requires one account, so it says nothing about zero-account transactions. -/
def unguardedCountProg : Program where
  entry := {
    name := "ix_unguarded_count_handler"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.binImm .add64 2 0 8, .load .b8 3 2 0],
        term := .brCmpImm .ult 3 1 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 5 1], term := .ret 5 },
      { id := 2, stmts := #[.load .b1 4 2 8], term := .ret 4 }
    ]
  }
  rodata := ByteArray.empty

theorem unguarded_count_needs_account :
    (synthDataLenBoundsCert unguardedCountProg).map DataLenBoundsCert.minSlots = some 1 := by
  decide

/-! ### 3. `ix` by walking past one account: count guard, dup marker, stride -/

def walk1Prog (off : Int16) : Program where
  entry := {
    name := "ix_walk1_handler"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 10 0 0], term := .brCmpImm .ne 10 1 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 5 1], term := .ret 5 },
      { id := 2, stmts := #[.binImm .add64 1 0 8, .load .b1 11 1 0],
        term := .brCmpImm .ne 11 255 1 #[] 3 #[] },
      { id := 3,
        stmts := #[
          .load .b8 2 1 80,
          .binImm .add64 12 2 10343,
          .binImm .and64 13 12 (-8),
          .binOp .add64 14 1 13,
          .load .b8 15 14 0
        ]
        term := .brCmpImm .ult 15 1 1 #[] 4 #[] },
      { id := 4, stmts := #[.load .b1 16 14 off], term := .ret 16 }
    ]
  }
  rodata := ByteArray.empty

def walk1Cert : DataLenBoundsCert :=
  (synthDataLenBoundsCert (walk1Prog 8)).getD default

theorem walk1_ix0_certified : (synthDataLenBoundsCert (walk1Prog 8)).isSome = true := by
  decide

theorem walk1_ix0_checks : checkDataLenBounds walk1Cert (walk1Prog 8) = true := by
  decide

theorem walk1_ix1_rejected : checkDataLenBounds walk1Cert (walk1Prog 9) = false := by
  decide

theorem walk1_ix1_no_cert : synthDataLenBoundsCert (walk1Prog 9) = none := by
  decide

/-! ### 4. Concrete execution reaching the `ix[0]` load -/

/-- Zero accounts, one instruction byte. -/
def emptyLayout : DataLenLayout where
  inputBase := ACC_MEM_LO
  slots := []
  ixBase := ACC_MEM_LO + 16
  ixLen := 1
  hIxLen := by decide
  hNumLt := by decide
  hIxGe := by decide
  hIxEnd := by decide
  rodataBase := 0x100000000
  hInputGe := by decide
  hInputNW := by decide
  hSlot0 := fun _ h => by cases h
  hSlotStep := fun _ _ _ h => by cases h
  hDisjSlots := fun _ _ _ _ h => by cases h
  hInputDisj := fun _ h => by cases h
  hIxNW := by decide
  hIxDisj := fun _ h => by cases h
  hProgNW := by decide
  hRodataLo := by decide

def ixInput : Input where
  ptr := ACC_MEM_LO
  initMem := fun a => if a == ACC_MEM_LO + 8 then 1 else 0
  initStackSp := 0x200001000
  rodataBase := 0x100000000
  hostState := {}

private theorem ixInput_valid :
    ValidDataLenMemState paramCert emptyLayout (paramProg 0) ixInput :=
  { hMinSlots := by decide
    hHeaders := fun _ h => by cases h
    hIxHeaders := ⟨by decide, by decide⟩
    hInputPtr := rfl
    hRodata := rfl
    hStackLo := by decide
    hStackHi := by decide
    hStackZero := by decide }

/-- The `ix[0]` load is reached, and `checkDataLenBounds_ix_loads_ix` places it inside `ix`. -/
theorem param_reaches_ix_load :
    ∃ c : IRCursor,
      c.stmts = [.load .b1 3 1 0] ∧
      IRReachWithCalls (paramProg 0)
        (initCursorIx (paramProg 0) ixInput emptyLayout.ixBase (paramProg 0).entry.blocks[0]!) c ∧
      IxAccessInBounds emptyLayout (c.st.vregs 1 + signExt16 0) 1 := by
  let c0 := initCursorIx (paramProg 0) ixInput emptyLayout.ixBase (paramProg 0).entry.blocks[0]!
  have hV1 : c0.st.vregs 1 = emptyLayout.ixBase := rfl
  have hLen : loadBytes c0.st.mem (c0.st.vregs 1 + signExt16 (-8)) .b8 = 1 := by
    rw [hV1]
    decide
  let c1 : IRCursor := { c0 with stmts := [], st := c0.st.setVReg 2 1 }
  have hS1 : IRStep (paramProg 0) c0 c1 := by
    have hEval : evalIRStmt (.load .b8 2 1 (-8)) c0.st = some (c0.st.setVReg 2 1) := by
      simp only [evalIRStmt, hLen]
    exact .plain rfl rfl hEval
  let c2 : IRCursor := { c1 with
    bid := 2, stmts := [.load .b1 3 1 0], st := bindBlockParams #[] #[] c1.st }
  have hJ : IRStep (paramProg 0) c1 c2 := by
    have hTerm : evalIRTerm ((paramProg 0).entry.blocks[0]!).term c1.st = .jump 2 #[] := by
      simp [paramProg, evalIRTerm, c1, IRState.setVReg, CmpOp.evalU64]
      decide
    have hB0 : findBlock? c1.func.blocks.toList 0 = some (paramProg 0).entry.blocks[0]! := by
      change findBlock? (paramProg 0).entry.blocks.toList 0 = some (paramProg 0).entry.blocks[0]!
      decide
    have hB2 : findBlock? c1.func.blocks.toList 2 = some (paramProg 0).entry.blocks[2]! := by
      change findBlock? (paramProg 0).entry.blocks.toList 2 = some (paramProg 0).entry.blocks[2]!
      decide
    exact .jump rfl hB0 hTerm hB2 rfl
  have hReach : IRReachWithCalls (paramProg 0) c0 c2 :=
    irReachWithCalls_of_irSegs (.step hS1 (.single hJ))
  refine ⟨c2, rfl, hReach, ?_⟩
  have hCpi : CpiHostBounded emptyLayout ixInput.hostState :=
    fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  have h := checkDataLenBounds_ix_loads_ix (layout := emptyLayout) param_ix0_checks
    param_cert_usesIx ixInput_valid hCpi (by rfl) hReach (sz := .b1) (d := 3) (base := 1)
    (off := 0) (rest := []) rfl
  have hAddr : c2.st.vregs 1 + signExt16 0 = emptyLayout.ixBase := by
    change c0.st.vregs 1 + signExt16 0 = emptyLayout.ixBase
    rw [hV1]
    decide
  rcases h with hBelow | hIn | hProg
  · rw [hAddr] at hBelow
    exact absurd hBelow (by decide)
  · exact hIn
  · have hLo := hProg.1
    rw [hAddr] at hLo
    exact absurd hLo (by decide)

private theorem walkInput_valid :
    ValidDataLenEntryState walkCert emptyLayout (walkProg 8) ixInput :=
  { hMinSlots := by decide
    hHeaders := fun _ h => by cases h
    hIxHeaders := ⟨by decide, by decide⟩
    hInputPtr := rfl
    hRodata := rfl
    hStackLo := by decide
    hStackHi := by decide
    hStackZero := by decide
    hStdAbi := by decide }

/-- Same on the one-argument entry: the walk from `input + 8` reaches the `ix[0]` load. -/
theorem walk_reaches_ix_load :
    ∃ c : IRCursor,
      c.stmts = [.load .b1 4 2 8] ∧
      IRReachWithCalls (walkProg 8)
        (initCursor (walkProg 8) ixInput (walkProg 8).entry.blocks[0]!) c ∧
      IxAccessInBounds emptyLayout (c.st.vregs 2 + signExt16 8) 1 := by
  let c0 := initCursor (walkProg 8) ixInput (walkProg 8).entry.blocks[0]!
  have hV0 : c0.st.vregs 0 = ACC_MEM_LO := rfl
  have hN : loadBytes c0.st.mem (c0.st.vregs 0 + signExt16 0) .b8 = 0 := by
    rw [hV0]
    decide
  let c1 : IRCursor := { c0 with stmts := [], st := c0.st.setVReg 1 0 }
  have hS1 : IRStep (walkProg 8) c0 c1 := by
    have hEval : evalIRStmt (.load .b8 1 0 0) c0.st = some (c0.st.setVReg 1 0) := by
      simp only [evalIRStmt, hN]
    exact .plain rfl rfl hEval
  let c2 : IRCursor := { c1 with
    bid := 2, stmts := [.binImm .add64 2 0 8, .load .b8 3 2 0],
    st := bindBlockParams #[] #[] c1.st }
  have hJ1 : IRStep (walkProg 8) c1 c2 := by
    have hTerm : evalIRTerm ((walkProg 8).entry.blocks[0]!).term c1.st = .jump 2 #[] := by
      simp [walkProg, evalIRTerm, c1, IRState.setVReg, CmpOp.evalU64]
      decide
    have hB0 : findBlock? c1.func.blocks.toList 0 = some (walkProg 8).entry.blocks[0]! := by
      change findBlock? (walkProg 8).entry.blocks.toList 0 = some (walkProg 8).entry.blocks[0]!
      decide
    have hB2 : findBlock? c1.func.blocks.toList 2 = some (walkProg 8).entry.blocks[2]! := by
      change findBlock? (walkProg 8).entry.blocks.toList 2 = some (walkProg 8).entry.blocks[2]!
      decide
    exact .jump rfl hB0 hTerm hB2 rfl
  let c3 : IRCursor := { c2 with
    stmts := [.load .b8 3 2 0], st := c2.st.setVReg 2 (c2.st.vregs 0 + signExt32 8) }
  have hS2 : IRStep (walkProg 8) c2 c3 := .plain rfl rfl rfl
  have hV2 : c3.st.vregs 2 = ACC_MEM_LO + 8 := by
    change ACC_MEM_LO + signExt32 8 = ACC_MEM_LO + 8
    decide
  have hL : loadBytes c3.st.mem (c3.st.vregs 2 + signExt16 0) .b8 = 1 := by
    rw [hV2]
    decide
  let c4 : IRCursor := { c3 with stmts := [], st := c3.st.setVReg 3 1 }
  have hS3 : IRStep (walkProg 8) c3 c4 := by
    have hEval : evalIRStmt (.load .b8 3 2 0) c3.st = some (c3.st.setVReg 3 1) := by
      simp only [evalIRStmt, hL]
    exact .plain rfl rfl hEval
  let c5 : IRCursor := { c4 with
    bid := 3, stmts := [.load .b1 4 2 8], st := bindBlockParams #[] #[] c4.st }
  have hJ2 : IRStep (walkProg 8) c4 c5 := by
    have hTerm : evalIRTerm ((walkProg 8).entry.blocks[2]!).term c4.st = .jump 3 #[] := by
      simp [walkProg, evalIRTerm, c4, IRState.setVReg, CmpOp.evalU64]
      decide
    have hB2 : findBlock? c4.func.blocks.toList 2 = some (walkProg 8).entry.blocks[2]! := by
      change findBlock? (walkProg 8).entry.blocks.toList 2 = some (walkProg 8).entry.blocks[2]!
      decide
    have hB3 : findBlock? c4.func.blocks.toList 3 = some (walkProg 8).entry.blocks[3]! := by
      change findBlock? (walkProg 8).entry.blocks.toList 3 = some (walkProg 8).entry.blocks[3]!
      decide
    exact .jump rfl hB2 hTerm hB3 rfl
  have hReach : IRReachWithCalls (walkProg 8) c0 c5 :=
    irReachWithCalls_of_irSegs
      (.step hS1 (.step hJ1 (.step hS2 (.step hS3 (.single hJ2)))))
  refine ⟨c5, rfl, hReach, ?_⟩
  have hCpi : CpiHostBounded emptyLayout ixInput.hostState :=
    fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  have h := checkDataLenBounds_ix_loads (layout := emptyLayout) walk_ix0_checks
    walkInput_valid hCpi (by rfl) hReach (sz := .b1) (d := 4) (base := 2) (off := 8)
    (rest := []) rfl
  have hAddr : c5.st.vregs 2 + signExt16 8 = emptyLayout.ixBase := by
    change c3.st.vregs 2 + signExt16 8 = emptyLayout.ixBase
    rw [hV2]
    decide
  rcases h with hBelow | hIn | hProg
  · rw [hAddr] at hBelow
    exact absurd hBelow (by decide)
  · exact hIn
  · have hLo := hProg.1
    rw [hAddr] at hLo
    exact absurd hLo (by decide)

end LeanSVM.Compiler.DataLenBounds.IxTests

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds.IxTests"
