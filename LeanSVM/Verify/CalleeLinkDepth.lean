/-
  LeanSVM.Verify.CalleeLinkDepth
  Depth-Indexed Program Registry `Π` & Rely-Guarantee Reentrant Multi-Program CPI (`lean-svm#76` Part 1):

  1. **Program Registry (`ProgramRegistry`) & Step-Indexed Handler (`depthCpiHandler`)**:
     - `MAX_INSTRUCTION_STACK_DEPTH = 5` (`Fin 5` depth bound matching Agave's stack-depth limit).
     - `depthCpiFullHandler Π d fallback stack linkedProgs`:
       * At `d = 0` (depth exhaustion), rejects CPI cleanly (`((1, mem), none)`).
       * At `d + 1`, enforces Agave's reentrancy rule (`isIndirectReentrancy`): rejects indirect
         reentrancy (`A -> B -> A`), while allowing direct self-recursion (`A -> A`) and acyclic chains.
       * When registered in `Π`, resolves metas via `cpiMetasResolveOk`, forwards caller sysvars,
         nested `depthCpiFullHandler` (with updated `calleeId :: effStack`), `linkedCalleeProgs` (for
         nested `.committed` writeback), and `cpiReturnDataHandler`, validates `cpiDirectDiffValid`,
         commits via `commitCpiCalleeWritable`, and propagates callee `returnData` back to caller.
  2. **Rely-Guarantee Depth-Induction Theorem (`depthCpiHandler_preserves_inv`)**:
     - If `fallback` preserves `Inv` and every registered program in `Π` preserves `Inv` whenever its
       own nested CPI handler preserves `Inv`, then `depthCpiHandler Π d fallback` preserves `Inv`
       for EVERY depth `d : Nat` (including `d : Fin 5` and arbitrary direct self-reentrant callbacks).
     - Includes `programPreservesCpiInv_of_state_inv` lifting state-level rely-guarantee triples.
  3. **Kernel-Checked Witnesses (`decide +kernel`)**:
     - Witness 1: Sysvar forwarding (`slot = 42, unixTimestamp = 1700000000` via `sysGetClock`).
     - Witness 2a: Acyclic depth-2 (`A -> B -> C` at `d = 2`) forwarding sysvars, propagating
       `linkedCalleeProgs`, and propagating callee `returnData` from `C` through `B` back to `A`.
     - Witness 2b: Direct self-recursion (`A -> A` at `d = 1`) succeeds.
     - Witness 2c: Indirect reentrancy (`A -> B -> A` at `d = 2`) is rejected.
     - Witness 2d: Depth exhaustion (`d = 0`, and 2-hop `A -> B -> C` at `d = 1`) is rejected.

  Pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`), zero gaps, kernel-checked witnesses.
-/
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Harness
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.CalleeLinkDepth

open LeanSVM
open LeanSVM.Verify.Harness

/-! ===========================================================================
    SECTION 1: PROGRAM REGISTRY, STACK TRACKING & STEP-INDEXED HANDLER
    =========================================================================== -/

/-- Agave `MAX_INSTRUCTION_STACK_DEPTH = 5` (top-level + up to 4 nested CPI levels). -/
abbrev MAX_INSTRUCTION_STACK_DEPTH : Nat := 5

/-- Partial map from program IDs to concrete `SvmProgram` (`Ptr → SolanaM Unit`) entrypoints. -/
abbrev ProgramRegistry := Pubkey → Option (Ptr → SolanaM Unit)

/-- Agave instruction-stack reentrancy predicate: rejects indirect reentrancy (`calleeId ∈ effStack`
    with `calleeId ≠ currentProg`, e.g. `A -> B -> A`), while allowing direct self-recursion
    (`calleeId == currentProg`, e.g. `A -> A`). -/
def isIndirectReentrancy (inv : CpiInvocation) (stack : List Pubkey) (calleeId : Pubkey) : Bool :=
  let effStack := if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack
  let currentProg := effStack.headD (bytesToPubkey inv.callerProgramId)
  effStack.contains calleeId && calleeId != currentProg

/-- Step-indexed multi-program CPI full handler returning `((rc, mem), returnData?)`.
    At `d = 0`, aborts with `((1, mem), none)`. At `d + 1`, rejects indirect reentrancy,
    dispatches registered callees in `Π` with forwarded sysvars, nested `stack`, `linkedProgs`,
    and nested return-data handler, and returns callee `returnData` on commit. -/
def depthCpiFullHandler (reg : ProgramRegistry) :
    Nat → VerifyCpiFullHandler → List Pubkey → List (List UInt8) → VerifyCpiFullHandler
  | 0, _, _, _ => fun mem _ => ((1, mem), none)
  | d + 1, fallback, stack, linkedProgs => fun mem inv =>
    let calleeId := memReadPubkey mem inv.progKeyPtr
    if isIndirectReentrancy inv stack calleeId then
      ((1, mem), none)
    else
      match reg calleeId with
      | none => fallback mem inv
      | some callee =>
        if !cpiMetasResolveOk mem inv then ((1, mem), none)
        else
          let effStack := if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack
          let innerFull := depthCpiFullHandler reg d fallback (calleeId :: effStack) linkedProgs
          match marshalCpiCalleeStateWith calleeId mem inv
              (fun m i => (innerFull m i).1)
              linkedProgs
              (fun m i => (innerFull m i).2) with
          | none => ((1, mem), none)
          | some cs =>
            match callee ACC_MEM_LO cs with
            | .ok () cs' =>
              if cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
                  (pubkeyToBytes calleeId) cs.cpiBaselineSlots then
                let ret := if cs'.returnData.isEmpty then none
                  else some (cs'.returnDataProgramId, cs'.returnData)
                ((0, commitCpiCalleeWritable mem inv cs'), ret)
              else ((1, mem), none)
            | .err _ _ => ((1, mem), none)

/-- Step-indexed multi-program CPI handler with depth budget `d`, caller stack, and linked
    program propagation (`linkedProgs`). -/
def depthCpiHandler (reg : ProgramRegistry) (d : Nat)
    (fallback : VerifyCpiHandler := defaultCpiHandler)
    (stack : List Pubkey := []) (linkedProgs : List (List UInt8) := []) : VerifyCpiHandler :=
  fun mem inv =>
    (depthCpiFullHandler reg d (fun m i => (fallback m i, none)) stack linkedProgs mem inv).1

/-- Return-data handler projecting the second component of `depthCpiFullHandler`. -/
def depthCpiReturnDataHandler (reg : ProgramRegistry) (d : Nat)
    (fallback : VerifyCpiFullHandler := fun m i => (defaultCpiHandler m i, none))
    (stack : List Pubkey := []) (linkedProgs : List (List UInt8) := []) :
    (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8) :=
  fun mem inv =>
    (depthCpiFullHandler reg d fallback stack linkedProgs mem inv).2

/-- `Fin MAX_INSTRUCTION_STACK_DEPTH` (`Fin 5`) specialization of `depthCpiHandler`. -/
def depthCpiHandlerFin (reg : ProgramRegistry) (d : Fin MAX_INSTRUCTION_STACK_DEPTH)
    (fallback : VerifyCpiHandler := defaultCpiHandler)
    (stack : List Pubkey := []) (linkedProgs : List (List UInt8) := []) : VerifyCpiHandler :=
  depthCpiHandler reg d.val fallback stack linkedProgs

/-- Install `depthCpiFullHandler reg d`, seed the caller stack with `s.callerProgramId`,
    propagate `linked` programs for nested `.committed` writeback, and wire return-data forwarding. -/
def withDepthCpi (s : SvmState) (reg : ProgramRegistry) (d : Nat)
    (linked : List Pubkey := []) (fallback : VerifyCpiHandler := defaultCpiHandler) : SvmState :=
  let linkedBytes := linked.map pubkeyToBytes ++ s.linkedCalleeProgs
  let fullH := depthCpiFullHandler reg d
    (fun m i => (fallback m i, s.cpiReturnDataHandler m i))
    [bytesToPubkey s.callerProgramId] linkedBytes
  { s with
    cpiHandler := fun m i => (fullH m i).1
    cpiReturnDataHandler := fun m i => (fullH m i).2
    linkedCalleeProgs := linkedBytes }

theorem depthCpiHandler_zero (reg : ProgramRegistry) (fallback : VerifyCpiHandler)
    (stack : List Pubkey := []) (linkedProgs : List (List UInt8) := [])
    (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    depthCpiHandler reg 0 fallback stack linkedProgs mem inv = (1, mem) := rfl

theorem depthCpiFullHandler_zero (reg : ProgramRegistry) (fallback : VerifyCpiFullHandler)
    (stack : List Pubkey := []) (linkedProgs : List (List UInt8) := [])
    (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    depthCpiFullHandler reg 0 fallback stack linkedProgs mem inv = ((1, mem), none) := rfl

theorem depthCpiHandler_indirect_reentrancy (reg : ProgramRegistry) (d : Nat)
    (fallback : VerifyCpiHandler) (stack : List Pubkey) (linkedProgs : List (List UInt8))
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hReent : isIndirectReentrancy inv stack (memReadPubkey mem inv.progKeyPtr) = true) :
    depthCpiHandler reg (d + 1) fallback stack linkedProgs mem inv = (1, mem) := by
  unfold depthCpiHandler depthCpiFullHandler
  simp [hReent]

theorem depthCpiHandler_fallback (reg : ProgramRegistry) (d : Nat) (fallback : VerifyCpiHandler)
    (stack : List Pubkey) (linkedProgs : List (List UInt8))
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hNoReent : isIndirectReentrancy inv stack (memReadPubkey mem inv.progKeyPtr) = false)
    (hNone : reg (memReadPubkey mem inv.progKeyPtr) = none) :
    depthCpiHandler reg (d + 1) fallback stack linkedProgs mem inv = fallback mem inv := by
  unfold depthCpiHandler depthCpiFullHandler
  simp [hNoReent, hNone]

private theorem depthCpiFullHandler_succ (reg : ProgramRegistry) (d : Nat)
    (fallback : VerifyCpiFullHandler) (stack : List Pubkey) (linkedProgs : List (List UInt8))
    (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    depthCpiFullHandler reg (d + 1) fallback stack linkedProgs mem inv =
      let calleeId := memReadPubkey mem inv.progKeyPtr
      if isIndirectReentrancy inv stack calleeId then
        ((1, mem), none)
      else
        match reg calleeId with
        | none => fallback mem inv
        | some callee =>
          if !cpiMetasResolveOk mem inv then ((1, mem), none)
          else
            let effStack := if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack
            let innerFull := depthCpiFullHandler reg d fallback (calleeId :: effStack) linkedProgs
            match marshalCpiCalleeStateWith calleeId mem inv
                (fun m i => (innerFull m i).1)
                linkedProgs
                (fun m i => (innerFull m i).2) with
            | none => ((1, mem), none)
            | some cs =>
              match callee ACC_MEM_LO cs with
              | .ok () cs' =>
                if cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
                    (pubkeyToBytes calleeId) cs.cpiBaselineSlots then
                  let ret := if cs'.returnData.isEmpty then none
                    else some (cs'.returnDataProgramId, cs'.returnData)
                  ((0, commitCpiCalleeWritable mem inv cs'), ret)
                else ((1, mem), none)
              | .err _ _ => ((1, mem), none) := rfl

theorem depthCpiFullHandler_callee_ok (reg : ProgramRegistry) (d : Nat)
    (fallback : VerifyCpiFullHandler) (stack : List Pubkey) (linkedProgs : List (List UInt8))
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (callee : Ptr → SolanaM Unit)
    (hReg : reg (memReadPubkey mem inv.progKeyPtr) = some callee)
    (hOk : (depthCpiFullHandler reg (d + 1) fallback stack linkedProgs mem inv).1 =
      (0, proposedMem)) :
    let calleeId := memReadPubkey mem inv.progKeyPtr
    let effStack := if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack
    let innerFull := depthCpiFullHandler reg d fallback (calleeId :: effStack) linkedProgs
    isIndirectReentrancy inv stack calleeId = false ∧
    ∃ cs cs',
      marshalCpiCalleeStateWith calleeId mem inv
        (fun m i => (innerFull m i).1) linkedProgs (fun m i => (innerFull m i).2) = some cs ∧
      callee ACC_MEM_LO cs = .ok () cs' ∧
      proposedMem = commitCpiCalleeWritable mem inv cs' ∧
      (depthCpiFullHandler reg (d + 1) fallback stack linkedProgs mem inv).2 =
        (if cs'.returnData.isEmpty then none
         else some (cs'.returnDataProgramId, cs'.returnData)) ∧
      cs.linkedCalleeProgs = linkedProgs ∧
      cs.slot = inv.slot ∧
      cs.epochStartTimestamp = inv.epochStartTimestamp ∧
      cs.epoch = inv.epoch ∧
      cs.leaderScheduleEpoch = inv.leaderScheduleEpoch ∧
      cs.unixTimestamp = inv.unixTimestamp ∧
      cs.rent = inv.rent := by
  rw [depthCpiFullHandler_succ] at hOk ⊢
  dsimp only at hOk ⊢
  cases hReent : isIndirectReentrancy inv stack (memReadPubkey mem inv.progKeyPtr) with
  | true => simp [hReent] at hOk
  | false =>
    simp only [hReent, Bool.false_eq_true, ↓reduceIte, hReg] at hOk ⊢
    cases hRes : cpiMetasResolveOk mem inv with
    | false => simp [hRes] at hOk
    | true =>
      simp only [hRes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hM : marshalCpiCalleeStateWith (memReadPubkey mem inv.progKeyPtr) mem inv
          (fun m i => (depthCpiFullHandler reg d fallback
            (memReadPubkey mem inv.progKeyPtr ::
              if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack)
            linkedProgs m i).1)
          linkedProgs
          (fun m i => (depthCpiFullHandler reg d fallback
            (memReadPubkey mem inv.progKeyPtr ::
              if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack)
            linkedProgs m i).2) with
      | none =>
        rw [hM] at hOk
        cases hOk
      | some cs =>
        rw [hM] at hOk
        dsimp only at hOk ⊢
        cases hRun : callee ACC_MEM_LO cs with
        | err _ _ =>
          rw [hRun] at hOk
          cases hOk
        | ok u cs' =>
          cases u
          rw [hRun] at hOk
          dsimp only at hOk ⊢
          split at hOk
          · rename_i hDiff
            simp only [hDiff, ↓reduceIte]
            obtain ⟨hSlot, hETs, hEp, hLdr, hUTs, hRent⟩ := marshalCpiCalleeStateWith_sysvars hM
            have hLinked := marshalCpiCalleeStateWith_linked hM
            exact ⟨trivial, cs, cs', rfl, hRun, (Prod.mk.inj hOk).2.symm, rfl,
              hLinked.1, hSlot, hETs, hEp, hLdr, hUTs, hRent⟩
          · cases hOk

theorem depthCpiHandler_callee_ok (reg : ProgramRegistry) (d : Nat) (fallback : VerifyCpiHandler)
    (stack : List Pubkey) (linkedProgs : List (List UInt8))
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (callee : Ptr → SolanaM Unit)
    (hReg : reg (memReadPubkey mem inv.progKeyPtr) = some callee)
    (hOk : depthCpiHandler reg (d + 1) fallback stack linkedProgs mem inv = (0, proposedMem)) :
    let calleeId := memReadPubkey mem inv.progKeyPtr
    let effStack := if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack
    let innerFull := depthCpiFullHandler reg d (fun m i => (fallback m i, none))
      (calleeId :: effStack) linkedProgs
    isIndirectReentrancy inv stack calleeId = false ∧
    ∃ cs cs',
      marshalCpiCalleeStateWith calleeId mem inv
        (fun m i => (innerFull m i).1) linkedProgs (fun m i => (innerFull m i).2) = some cs ∧
      callee ACC_MEM_LO cs = .ok () cs' ∧
      proposedMem = commitCpiCalleeWritable mem inv cs' ∧
      cs.linkedCalleeProgs = linkedProgs ∧
      cs.slot = inv.slot ∧
      cs.epochStartTimestamp = inv.epochStartTimestamp ∧
      cs.epoch = inv.epoch ∧
      cs.leaderScheduleEpoch = inv.leaderScheduleEpoch ∧
      cs.unixTimestamp = inv.unixTimestamp ∧
      cs.rent = inv.rent := by
  obtain ⟨hNoR, cs, cs', hM, hRun, hProp, _, hLinked, hSlot, hETs, hEp, hLdr, hUTs, hRent⟩ :=
    depthCpiFullHandler_callee_ok reg d (fun m i => (fallback m i, none)) stack linkedProgs
      mem proposedMem inv callee hReg hOk
  exact ⟨hNoR, cs, cs', hM, hRun, hProp, hLinked, hSlot, hETs, hEp, hLdr, hUTs, hRent⟩

theorem depthCpiHandler_preserves_readonly (reg : ProgramRegistry) (d : Nat)
    (fallback : VerifyCpiHandler) (stack : List Pubkey) (linkedProgs : List (List UInt8))
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (callee : Ptr → SolanaM Unit)
    (hReg : reg (memReadPubkey mem inv.progKeyPtr) = some callee)
    (hOk : depthCpiHandler reg (d + 1) fallback stack linkedProgs mem inv = (0, proposedMem))
    (x : UInt64)
    (hOwnerOut : ∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat info.ownerPtr 32 x)
    (hInfoLenOut : ∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat (info.infoPtr + 16) 8 x)
    (hLamLenOut : ∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat (info.lamportsPtr + 8) 8 x)
    (hDataOut : ∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat info.dataPtr (commitDataRoom info) x)
    (hLamOut : ∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x) :
    proposedMem x = mem x := by
  obtain ⟨_, _, cs', _, _, rfl, _⟩ :=
    depthCpiHandler_callee_ok reg d fallback stack linkedProgs mem proposedMem inv callee hReg hOk
  exact commitCpiCalleeWritable_preserves_outside mem inv cs' x
    hOwnerOut hInfoLenOut hLamLenOut hDataOut hLamOut

/-! ===========================================================================
    SECTION 2: RELY-GUARANTEE DEPTH-INDUCTION THEOREM
    =========================================================================== -/

/-- A `VerifyCpiHandler` preserves public memory invariant `Inv` whenever committed CPIs (`rc = 0`)
    map `Inv mem` to `Inv proposedMem`. -/
def HandlerPreservesInv (Inv : (UInt64 → UInt8) → Prop) (h : VerifyCpiHandler) : Prop :=
  ∀ mem inv proposedMem, Inv mem → h mem inv = (0, proposedMem) → Inv proposedMem

/-- Rely-Guarantee condition for a registered program `p` at `calleeId`: assuming its nested
    `innerCpi` preserves `Inv`, any valid marshaled execution committed via
    `commitCpiCalleeWritable` preserves `Inv`. -/
def ProgramPreservesCpiInv (Inv : (UInt64 → UInt8) → Prop)
    (calleeId : Pubkey) (p : Ptr → SolanaM Unit) : Prop :=
  ∀ innerCpi linkedProgs innerRet, HandlerPreservesInv Inv innerCpi →
    ∀ mem inv cs cs',
      Inv mem →
      memReadPubkey mem inv.progKeyPtr = calleeId →
      cpiMetasResolveOk mem inv = true →
      marshalCpiCalleeStateWith calleeId mem inv innerCpi linkedProgs innerRet = some cs →
      p ACC_MEM_LO cs = .ok () cs' →
      cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
        (pubkeyToBytes calleeId) cs.cpiBaselineSlots = true →
      Inv (commitCpiCalleeWritable mem inv cs')

/-- Bridge from a state-level Rely-Guarantee `SvmProgram` specification (plus marshal/writeback
    invariance of `Inv`) to `ProgramPreservesCpiInv`. -/
theorem programPreservesCpiInv_of_state_inv
    (Inv : (UInt64 → UInt8) → Prop) (calleeId : Pubkey) (p : Ptr → SolanaM Unit)
    (hMarshalInv : ∀ mem inv innerCpi linkedProgs innerRet cs,
      Inv mem →
      marshalCpiCalleeStateWith calleeId mem inv innerCpi linkedProgs innerRet = some cs →
      Inv cs.mem)
    (hProgramSpec : ∀ s s',
      HandlerPreservesInv Inv s.cpiHandler →
      Inv s.mem →
      p ACC_MEM_LO s = .ok () s' →
      Inv s'.mem)
    (hCommitInv : ∀ mem inv cs',
      Inv mem → Inv cs'.mem → Inv (commitCpiCalleeWritable mem inv cs')) :
    ProgramPreservesCpiInv Inv calleeId p := by
  intro innerCpi linkedProgs innerRet hInner mem inv cs cs' hInv _ _ hMar hRun _
  have hCsMem : Inv cs.mem := hMarshalInv mem inv innerCpi linkedProgs innerRet cs hInv hMar
  have hHandler : HandlerPreservesInv Inv cs.cpiHandler := by
    rw [(marshalCpiCalleeStateWith_elim hMar).2.2.2.2.2]
    exact hInner
  exact hCommitInv mem inv cs' hInv (hProgramSpec cs cs' hHandler hCsMem hRun)

/-- **RELY-GUARANTEE DEPTH-INDUCTION THEOREM (`depthCpiFullHandler_preserves_inv`)**:
    If `fallback` preserves `Inv` and every program `p` registered in `Π` satisfies
    `ProgramPreservesCpiInv Inv calleeId p`, then for EVERY step depth `d : Nat`, caller stack,
    and linked-program list, `(depthCpiFullHandler Π d fallback stack linkedProgs · ·).1`
    preserves `Inv`. -/
theorem depthCpiFullHandler_preserves_inv
    (reg : ProgramRegistry) (Inv : (UInt64 → UInt8) → Prop) (fallback : VerifyCpiFullHandler)
    (hFallback : HandlerPreservesInv Inv (fun m i => (fallback m i).1))
    (hReg : ∀ calleeId p, reg calleeId = some p → ProgramPreservesCpiInv Inv calleeId p) :
    ∀ (d : Nat) (stack : List Pubkey) (linkedProgs : List (List UInt8)),
      HandlerPreservesInv Inv (fun m i => (depthCpiFullHandler reg d fallback stack linkedProgs m i).1)
  | 0, _, _ => fun _ _ _ _ hCall => by
    unfold depthCpiFullHandler at hCall
    cases hCall
  | d + 1, stack, linkedProgs => fun mem inv proposedMem hInv hCall => by
    unfold depthCpiFullHandler at hCall
    dsimp only at hCall
    cases hReent : isIndirectReentrancy inv stack (memReadPubkey mem inv.progKeyPtr) with
    | true => simp [hReent] at hCall
    | false =>
      simp only [hReent, Bool.false_eq_true, ↓reduceIte] at hCall
      cases hLookup : reg (memReadPubkey mem inv.progKeyPtr) with
      | none =>
        rw [hLookup] at hCall
        exact hFallback mem inv proposedMem hInv hCall
      | some callee =>
        rw [hLookup] at hCall
        dsimp only at hCall
        cases hRes : cpiMetasResolveOk mem inv with
        | false => simp [hRes] at hCall
        | true =>
          simp only [hRes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCall
          let effStack := if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack
          let nextStack := memReadPubkey mem inv.progKeyPtr :: effStack
          have ih := depthCpiFullHandler_preserves_inv reg Inv fallback hFallback hReg d
            nextStack linkedProgs
          cases hM : marshalCpiCalleeStateWith (memReadPubkey mem inv.progKeyPtr) mem inv
              (fun m i => (depthCpiFullHandler reg d fallback nextStack linkedProgs m i).1)
              linkedProgs
              (fun m i => (depthCpiFullHandler reg d fallback nextStack linkedProgs m i).2) with
          | none =>
            rw [hM] at hCall
            cases hCall
          | some cs =>
            rw [hM] at hCall
            dsimp only at hCall
            cases hRun : callee ACC_MEM_LO cs with
            | err _ _ =>
              rw [hRun] at hCall
              cases hCall
            | ok u cs' =>
              cases u
              rw [hRun] at hCall
              dsimp only at hCall
              split at hCall
              · rename_i hDiff
                have hProp : proposedMem = commitCpiCalleeWritable mem inv cs' :=
                  (Prod.mk.inj hCall).2.symm
                rw [hProp]
                exact hReg (memReadPubkey mem inv.progKeyPtr) callee hLookup
                  (fun m i => (depthCpiFullHandler reg d fallback nextStack linkedProgs m i).1)
                  linkedProgs
                  (fun m i => (depthCpiFullHandler reg d fallback nextStack linkedProgs m i).2)
                  ih mem inv cs cs' hInv rfl hRes hM hRun hDiff
              · cases hCall

/-- Corollary of `depthCpiFullHandler_preserves_inv` for `depthCpiHandler`. -/
theorem depthCpiHandler_preserves_inv
    (reg : ProgramRegistry) (Inv : (UInt64 → UInt8) → Prop) (fallback : VerifyCpiHandler)
    (hFallback : HandlerPreservesInv Inv fallback)
    (hReg : ∀ calleeId p, reg calleeId = some p → ProgramPreservesCpiInv Inv calleeId p)
    (d : Nat) (stack : List Pubkey := []) (linkedProgs : List (List UInt8) := []) :
    HandlerPreservesInv Inv (depthCpiHandler reg d fallback stack linkedProgs) :=
  depthCpiFullHandler_preserves_inv reg Inv (fun m i => (fallback m i, none))
    hFallback hReg d stack linkedProgs

/-- `Fin MAX_INSTRUCTION_STACK_DEPTH` (`Fin 5`) corollary of `depthCpiHandler_preserves_inv`. -/
theorem depthCpiHandler_preserves_inv_fin5
    (reg : ProgramRegistry) (Inv : (UInt64 → UInt8) → Prop) (fallback : VerifyCpiHandler)
    (hFallback : HandlerPreservesInv Inv fallback)
    (hReg : ∀ calleeId p, reg calleeId = some p → ProgramPreservesCpiInv Inv calleeId p)
    (d : Fin MAX_INSTRUCTION_STACK_DEPTH)
    (stack : List Pubkey := []) (linkedProgs : List (List UInt8) := []) :
    HandlerPreservesInv Inv (depthCpiHandlerFin reg d fallback stack linkedProgs) :=
  depthCpiHandler_preserves_inv reg Inv fallback hFallback hReg d.val stack linkedProgs

/-! ===========================================================================
    SECTION 3: KERNEL-CHECKED CONCRETE WITNESSES (`decide +kernel`)
    =========================================================================== -/

private def wCallerId : Pubkey := testPubkey 0x10
private def wProgAId  : Pubkey := testPubkey 0xA1
private def wProgBId  : Pubkey := testPubkey 0xB2
private def wProgCId  : Pubkey := testPubkey 0xC3
private def wAccAKey  : Pubkey := testPubkey 0xA2
private def wAccBKey  : Pubkey := testPubkey 0xB3
private def wAccCKey  : Pubkey := testPubkey 0xC4

/-- Callee program that reads `Clock` via `sysGetClock` and writes `(slot, unixTimestamp)` into
    its writable owned account `acc` at data offsets `0` and `8`. -/
private def wClockCalleeProg (input : Ptr) : SolanaM Unit := do
  let (acc, _ix, _progId) ← Input.parseStrict1 input
  let clkPtr ← stackAlloc 40
  let rc ← sysGetClock clkPtr
  SolanaM.require (rc == 0) Err.customBase
  let obsSlot ← loadU64 clkPtr 0
  let obsTs ← loadU64 clkPtr 32
  AccountView.writeDataU64 acc 0 obsSlot
  AccountView.writeDataU64 acc 8 obsTs

/-- Caller program for Witness 1: invokes `calleeProg` passing writable `acc`. -/
private def w1CallerProg (input : Ptr) : SolanaM Unit := do
  let (calleeProg, acc, _ix, _progId) ← Input.parseStrict2 input
  let buf ← stackAlloc 128
  CPI.writeMeta buf acc 1 0
  CPI.writeAccountInfo (buf + 16) acc
  CPI.writeInstruction (buf + 72) (AccountView.keyPtr calleeProg) buf 1 (buf + 112) 0
  let rc ← sysInvokeSignedC (buf + 72) (buf + 16) 1 0 0
  SolanaM.require (rc == 0) Err.customBase

private def w1Registry : ProgramRegistry := fun pk =>
  if pk == wProgAId then some wClockCalleeProg else none

private def w1Tx : HarnessTx :=
  { programId := wCallerId
    slot := 42
    unixTimestamp := 1700000000
    accounts :=
      [ { key := wProgAId, executable := true },
        { key := wAccAKey, owner := wProgAId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true } ]
    cpiHandler := depthCpiHandler w1Registry 1 defaultCpiHandler }

private noncomputable def w1Check : Bool :=
  match w1Tx.run w1CallerProg with
  | .ok () s' =>
    let pAcc := accPtrAt w1Tx 1
    readAccDataU64 s' pAcc 0 == 42 && readAccDataU64 s' pAcc 8 == 1700000000
  | .err _ _ => false

/-- **Witness 1 (Sysvar Forwarding)**: caller at `slot = 42, unixTimestamp = 1700000000` invokes
    linked callee via `depthCpiHandler`, observing `slot = 42` and `unixTimestamp = 1700000000`. -/
theorem witness1_sysvar_forwarding : w1Check = true := by
  decide +kernel

private def wProgDId : Pubkey := testPubkey 0xD4

/-- Leaf program D: writes `42` at offset `0` of its single writable account. -/
private def w2LeafD (input : Ptr) : SolanaM Unit := do
  let (accD, _ix, _progId) ← Input.parseStrict1 input
  AccountView.writeDataU64 accD 0 42

/-- Program C (depth 2): reads `Clock`, writes `(slot, unixTimestamp)` into `acc`, and sets
    8-byte return data `0xCAFEBABE12345678` via `sysSetReturnData`. -/
private def w2ProgC (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 2 then
    let (accD, progD, _ix, _progId) ← Input.parseStrict2 input
    let buf ← stackAlloc 128
    CPI.writeMeta buf accD 1 0
    CPI.writeAccountInfo (buf + 16) accD
    CPI.writeInstruction (buf + 72) (AccountView.keyPtr progD) buf 1 (buf + 112) 0
    let rc ← sysInvokeSignedC (buf + 72) (buf + 16) 1 0 0
    SolanaM.require (rc == 0) Err.customBase
  else
    wClockCalleeProg input
    let retPtr ← stackAlloc 8
    storeU64 retPtr 0 0xCAFEBABE12345678
    sysSetReturnData retPtr 8

/-- Program B (depth 1): reads `Clock`, writes `(slot, unixTimestamp)` into `accB`, then
    invokes `targetProg` passing writable `targetAcc` (without overwriting return data). -/
private def w2ProgB (input : Ptr) : SolanaM Unit := do
  let (accB, targetAcc, targetProg, _ix, _progId) ← Input.parseStrict3 input
  let clkPtr ← stackAlloc 40
  let rcClk ← sysGetClock clkPtr
  SolanaM.require (rcClk == 0) Err.customBase
  let obsSlot ← loadU64 clkPtr 0
  let obsTs ← loadU64 clkPtr 32
  AccountView.writeDataU64 accB 0 obsSlot
  AccountView.writeDataU64 accB 8 obsTs
  let buf ← stackAlloc 128
  CPI.writeMeta buf targetAcc 1 0
  CPI.writeAccountInfo (buf + 16) targetAcc
  CPI.writeInstruction (buf + 72) (AccountView.keyPtr targetProg) buf 1 (buf + 112) 0
  let rcCpi ← sysInvokeSignedC (buf + 72) (buf + 16) 1 0 0
  SolanaM.require (rcCpi == 0) Err.customBase

/-- Minimal caller B invoking C with `[accD, progD]` (which invokes D with `[accD]`). -/
private def w2RelayBToC (input : Ptr) : SolanaM Unit := do
  let (progC, progD, accD, _ix, _progId) ← Input.parseStrict3 input
  let buf ← stackAlloc 192
  CPI.writeMeta buf accD 1 0
  CPI.writeMeta (buf + 16) progD 0 0
  CPI.writeAccountInfo (buf + 32) accD
  CPI.writeAccountInfo (buf + 88) progD
  CPI.writeInstruction (buf + 144) (AccountView.keyPtr progC) buf 2 buf 0
  let rc ← sysInvokeSignedC (buf + 144) (buf + 32) 2 0 0
  SolanaM.require (rc == 0) Err.customBase

/-- Program A:
    - On 1 account `[acc]` (callee mode for `A -> A`): runs `w2ProgC`.
    - On 2 accounts `[progA, accA]` (top-level self-recursion test): invokes `progA` on `[accA]`.
    - On 5 accounts `[progB, targetProg, accA, accB, targetAcc]` (top-level 2-hop test):
      invokes `progB` on `[accB, targetAcc, targetProg]`, then reads `sysGetReturnData` and
      stores `(returnDataWord0, returnDataProgWord0)` into `accA`. -/
private def w2ProgA (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 1 then
    w2ProgC input
  else if n == 2 then
    let (progA, accA, _ix, _progId) ← Input.parseStrict2 input
    let buf ← stackAlloc 128
    CPI.writeMeta buf accA 1 0
    CPI.writeAccountInfo (buf + 16) accA
    CPI.writeInstruction (buf + 72) (AccountView.keyPtr progA) buf 1 (buf + 112) 0
    let rc ← sysInvokeSignedC (buf + 72) (buf + 16) 1 0 0
    SolanaM.require (rc == 0) Err.customBase
  else
    SolanaM.require (n == 5) Err.customBase
    let progB := Input.firstAccount input
    let targetProg ← AccountView.nextCursor progB
    let accA ← AccountView.nextCursor targetProg
    let accB ← AccountView.nextCursor accA
    let targetAcc ← AccountView.nextCursor accB
    let buf ← stackAlloc 256
    CPI.writeMeta buf accB 1 0
    CPI.writeMeta (buf + 16) targetAcc 1 0
    CPI.writeMeta (buf + 32) targetProg 0 0
    CPI.writeAccountInfo (buf + 48) accB
    CPI.writeAccountInfo (buf + 104) targetAcc
    CPI.writeAccountInfo (buf + 160) targetProg
    CPI.writeInstruction (buf + 216) (AccountView.keyPtr progB) buf 3 buf 0
    let rc ← sysInvokeSignedC (buf + 216) (buf + 48) 3 0 0
    SolanaM.require (rc == 0) Err.customBase
    let retBuf ← stackAlloc 8
    let retPid ← stackAlloc 32
    let rLen ← sysGetReturnData retBuf 8 retPid
    SolanaM.require (rLen == 8) Err.customBase
    let retVal ← loadU64 retBuf 0
    let pidW0 ← loadU64 retPid 0
    AccountView.writeDataU64 accA 0 retVal
    AccountView.writeDataU64 accA 8 pidW0

private def w2Registry : ProgramRegistry := fun pk =>
  if pk == wProgAId then some w2ProgA
  else if pk == wProgBId then some w2ProgB
  else if pk == wProgCId then some w2ProgC
  else if pk == wProgDId then some w2LeafD
  else none

private def w2AcyclicTx : HarnessTx :=
  { programId := wProgAId
    slot := 42
    unixTimestamp := 1700000000
    accounts :=
      [ { key := wProgBId, executable := true },
        { key := wProgCId, executable := true },
        { key := wAccAKey, owner := wProgAId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true },
        { key := wAccBKey, owner := wProgBId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true },
        { key := wAccCKey, owner := wProgCId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true } ] }

private def w2DirectSelfTx : HarnessTx :=
  { programId := wProgAId
    slot := 42
    unixTimestamp := 1700000000
    accounts :=
      [ { key := wProgAId, executable := true },
        { key := wAccAKey, owner := wProgAId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true } ] }

private def w2IndirectReentTx : HarnessTx :=
  { programId := wProgAId
    slot := 42
    unixTimestamp := 1700000000
    accounts :=
      [ { key := wProgBId, executable := true },
        { key := wProgAId, executable := true },
        { key := wAccAKey, owner := wProgAId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true },
        { key := wAccBKey, owner := wProgBId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true },
        { key := wAccCKey, owner := wProgAId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true } ] }

private def w2InnerBReentTx : HarnessTx :=
  { programId := wProgBId
    slot := 42
    unixTimestamp := 1700000000
    accounts :=
      [ { key := wAccBKey, owner := wProgBId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true },
        { key := wAccCKey, owner := wProgAId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true },
        { key := wProgAId, executable := true } ] }

private def w2NestedCommitTx : HarnessTx :=
  { programId := wProgBId
    slot := 42
    unixTimestamp := 1700000000
    accounts :=
      [ { key := wProgCId, executable := true },
        { key := wProgDId, executable := true },
        { key := testPubkey 0xAD, owner := wProgDId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0), isWritable := true } ] }

private def runW2 (tx : HarnessTx) (d : Nat) (linked : List Pubkey) : SvmStep Unit :=
  let (s0, input) := tx.build
  w2ProgA input (withDepthCpi s0 w2Registry d linked)

private def runInnerB (stack : List Pubkey) : SvmStep Unit :=
  let (s0, input) := w2InnerBReentTx.build
  let s1 :=
    { s0 with
      linkedCalleeProgs := [wProgBId, wProgAId].map pubkeyToBytes
      cpiHandler := depthCpiHandler w2Registry 1 defaultCpiHandler stack
        ([wProgBId, wProgAId].map pubkeyToBytes) }
  w2ProgB input s1

private def w2ModeCheckFor (linked : List Pubkey) : Bool :=
  let (s0, _) := w2InnerBReentTx.build
  let progCPtr : Ptr := 0x200000000
  let invAB : CpiInvocation :=
    decodeCpiInvocation s0.mem 0 0 0 0 0 s0.callerProgramId s0.txDataAllocated
      s0.callerSlotPrivileges s0.slot s0.epochStartTimestamp s0.epoch
      s0.leaderScheduleEpoch s0.unixTimestamp s0.rent s0.callerSlotOrigDataLens
  match marshalCpiCalleeStateWith wProgBId s0.mem invAB defaultCpiHandler
      (linked.map pubkeyToBytes) with
  | some csB =>
    let memB := memWritePubkey csB.mem progCPtr wProgCId
    let invBC : CpiInvocation :=
      { decodeCpiInvocation memB 0 0 0 0 0 csB.callerProgramId csB.txDataAllocated
          csB.callerSlotPrivileges csB.slot csB.epochStartTimestamp csB.epoch
          csB.leaderScheduleEpoch csB.unixTimestamp csB.rent csB.callerSlotOrigDataLens with
        progKeyPtr := progCPtr }
    match marshalCpiCalleeStateWith wProgCId memB invBC defaultCpiHandler
        csB.linkedCalleeProgs with
    | some csC =>
      csB.linkedCalleeProgs == linked.map pubkeyToBytes &&
      csC.linkedCalleeProgs == linked.map pubkeyToBytes &&
      (cpiModeOf { csB with mem := memB } invBC == .committed)
    | none => false
  | none => false

private noncomputable def w2AcyclicCheck : Bool :=
  match runW2 w2AcyclicTx 2 [wProgBId, wProgCId] with
  | .ok () s' =>
    let pA := accPtrAt w2AcyclicTx 2
    let pB := accPtrAt w2AcyclicTx 3
    let pC := accPtrAt w2AcyclicTx 4
    readAccDataU64 s' pA 0 == 0xCAFEBABE12345678 && readAccDataU64 s' pA 8 == wProgCId.w0 &&
    readAccDataU64 s' pB 0 == 42 && readAccDataU64 s' pB 8 == 1700000000 &&
    readAccDataU64 s' pC 0 == 42 && readAccDataU64 s' pC 8 == 1700000000
  | .err _ _ => false

private def w2NestedCommittedWriteVal (linked : List Pubkey) : Option UInt64 :=
  let (s0, input) := w2NestedCommitTx.build
  match w2RelayBToC input (withDepthCpi s0 w2Registry 2 linked) with
  | .ok () s' => some (readAccDataU64 s' (accPtrAt w2NestedCommitTx 2) 0)
  | .err _ _ => none

private noncomputable def w2DirectSelfCheck : Bool :=
  match runW2 w2DirectSelfTx 1 [wProgAId] with
  | .ok () s' =>
    let pA := accPtrAt w2DirectSelfTx 1
    readAccDataU64 s' pA 0 == 42 && readAccDataU64 s' pA 8 == 1700000000
  | .err _ _ => false

private def isErrStep (st : SvmStep Unit) : Bool :=
  match st with | .err _ _ => true | .ok _ _ => false

private def isOkStep (st : SvmStep Unit) : Bool :=
  match st with | .ok _ _ => true | .err _ _ => false

/-- **Witness 2a (Acyclic Depth-2 `A -> B -> C` + `linkedCalleeProgs` + Return Data)**:
    `A` invokes `B`, which invokes `C` at depth 2 via `withDepthCpi`:
    - `B` and `C` both observe forwarded sysvars (`slot = 42, unixTimestamp = 1700000000`).
    - `B` preserves `C`'s return data, and `A` receives `(0xCAFEBABE12345678, wProgCId)` via `sysGetReturnData`.
    - Marshaling propagates `linkedCalleeProgs` into nested callees (`w2ModeCheckFor`), putting
      `C` into `.committed` mode iff `wProgCId ∈ linked`. -/
theorem witness2_acyclic_depth2 :
    w2AcyclicCheck = true ∧
    w2ModeCheckFor [wProgBId, wProgCId] = true ∧
    w2ModeCheckFor [wProgBId] = false := by
  decide +kernel

/-- **Witness 2a' (Nested `C` Runtime `.committed` vs `.direct` Writeback)**:
    When `B -> C -> D` runs at depth 2 with `accD` owned by `D ≠ C`, `B -> C` commits `D`'s write
    (`42`) into `accD` when `linked = [B, C]` (`.committed` mode), and leaves `accD = 0` when
    `linked = [B]` (`.direct` mode for `C`). -/
theorem witness2_nested_committed_writeback :
    w2NestedCommittedWriteVal [wProgBId, wProgCId] = some 42 ∧
    w2NestedCommittedWriteVal [wProgBId] = some 0 := by
  decide +kernel

/-- **Witness 2b (Direct Self-Recursion `A -> A`)**:
    Agave allows direct self-recursion (`calleeId == currentProg`) at `d = 1`. -/
theorem witness2_direct_self_recursion : w2DirectSelfCheck = true := by
  decide +kernel

/-- **Witness 2c (Indirect Reentrancy Rejected `A -> B -> A`)**:
    Agave strictly rejects indirect reentrancy (`calleeId ∈ stack ∧ calleeId ≠ currentProg`):
    running the exact same inner `B -> A` invocation (`w2InnerBReentTx`) succeeds when `A` is absent
    from the caller stack (`[wProgBId]`) and aborts solely when `A` is on the stack (`[wProgBId, wProgAId]`),
    matching end-to-end `A -> B -> A` rejection. -/
theorem witness2_indirect_reentrancy_rejected :
    isErrStep (runW2 w2IndirectReentTx 2 [wProgBId, wProgAId]) = true ∧
    isOkStep (runInnerB [wProgBId]) = true ∧
    isErrStep (runInnerB [wProgBId, wProgAId]) = true := by
  decide +kernel

/-- **Witness 2d (Depth Exhaustion Rejected)**:
    At `d = 0`, 1-hop CPI (`A -> B`) is rejected, and at `d = 1`, 2-hop CPI (`A -> B -> C`) is rejected. -/
theorem witness2_depth_exhausted_rejected :
    isErrStep (runW2 w2DirectSelfTx 0 [wProgAId]) = true ∧
    isErrStep (runW2 w2AcyclicTx 1 [wProgBId, wProgCId]) = true := by
  decide +kernel

/-- Non-breaking variant of `marshalCpiCalleeStateWith` that propagates the caller's
    `linkedCalleeProgs` (plus optional `extraLinked` program IDs) into the callee `SvmState`. -/
def marshalCpiCalleeStateWithLinked (calleeProgId : Pubkey) (caller : SvmState)
    (inv : CpiInvocation) (innerCpi : VerifyCpiHandler)
    (extraLinked : List (List UInt8) := []) : Option SvmState :=
  (marshalCpiCalleeStateWith calleeProgId caller.mem inv innerCpi).map fun cs =>
    { cs with linkedCalleeProgs := extraLinked ++ caller.linkedCalleeProgs }

theorem marshalCpiCalleeStateWithLinked_linked (calleeProgId : Pubkey) (caller : SvmState)
    (inv : CpiInvocation) (innerCpi : VerifyCpiHandler)
    (extraLinked : List (List UInt8)) (cs : SvmState)
    (h : marshalCpiCalleeStateWithLinked calleeProgId caller inv innerCpi extraLinked = some cs) :
    cs.linkedCalleeProgs = extraLinked ++ caller.linkedCalleeProgs := by
  unfold marshalCpiCalleeStateWithLinked at h
  cases hM : marshalCpiCalleeStateWith calleeProgId caller.mem inv innerCpi with
  | none => simp [hM] at h
  | some cs0 =>
    simp only [hM, Option.map_some, Option.some.injEq] at h
    subst h
    rfl

theorem marshalCpiCalleeStateWithLinked_sysvars (calleeProgId : Pubkey) (caller : SvmState)
    (inv : CpiInvocation) (innerCpi : VerifyCpiHandler)
    (extraLinked : List (List UInt8)) (cs : SvmState)
    (h : marshalCpiCalleeStateWithLinked calleeProgId caller inv innerCpi extraLinked = some cs) :
    ∃ cs0, marshalCpiCalleeStateWith calleeProgId caller.mem inv innerCpi = some cs0 ∧
      cs.mem = cs0.mem ∧ cs.cpiHandler = cs0.cpiHandler ∧
      cs.slot = inv.slot ∧ cs.unixTimestamp = inv.unixTimestamp ∧ cs.rent = inv.rent := by
  unfold marshalCpiCalleeStateWithLinked at h
  cases hM : marshalCpiCalleeStateWith calleeProgId caller.mem inv innerCpi with
  | none => simp [hM] at h
  | some cs0 =>
    simp only [hM, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hSlot, _, _, _, hUTs, hRent⟩ := marshalCpiCalleeStateWith_sysvars hM
    exact ⟨cs0, rfl, rfl, rfl, hSlot, hUTs, hRent⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.CalleeLinkDepth.")

end LeanSVM.Verify.CalleeLinkDepth
