import LeanSVM.Compiler.SyscallSemantics
import LeanSVM.Verify.Hygiene

/-!
# Only `sol_invoke_signed_c` reads the host's call handler (`lean-svm#173`)

The other syscalls answer the same with another handler in its place (the proofs of `StackHostFree`).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.CpiHandlerFree

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs

abbrev Handler := (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)

/-- A syscall result with another stack pointer in its state. -/
def withSp {α : Type} (sp : Handler) : SvmStep α → SvmStep α
  | .ok a s => .ok a { s with cpiHandler := sp }
  | .err c s => .err c { s with cpiHandler := sp }

variable (s : SvmState) (h : Handler)

theorem log (m : String) : sysLog m { s with cpiHandler := h } = withSp h (sysLog m s) := rfl

theorem log64 (a b c d e : UInt64) :
    sysLog64 a b c d e { s with cpiHandler := h } = withSp h (sysLog64 a b c d e s) := rfl

theorem logUnits : sysLogComputeUnits { s with cpiHandler := h } = withSp h (sysLogComputeUnits s) := rfl

theorem nullSlice (p : UInt64) (n : Nat) :
    SvmState.hasNullSlice { s with cpiHandler := h } p n = s.hasNullSlice p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.hasNullSlice, ih]
    rfl

theorem sliceVec (p : UInt64) (n : Nat) :
    SvmState.readSliceVec { s with cpiHandler := h } p n = s.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readSliceVec, ih, SvmState.readBytes_eq_memReadBytes]
    rfl

theorem writeBytes (p : UInt64) (bytes : List UInt8) :
    SvmState.writeBytes { s with cpiHandler := h } p bytes = { s.writeBytes p bytes with cpiHandler := h } := by
  induction bytes generalizing p s with
  | nil => rfl
  | cons b bs ih => exact ih (s.writeU8 p b) (p + 1)

theorem sha256 (a b c : UInt64) : sysSha256 a b c { s with cpiHandler := h } = withSp h (sysSha256 a b c s) := by
  unfold sysSha256
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem keccak256 (a b c : UInt64) : sysKeccak256 a b c { s with cpiHandler := h } = withSp h (sysKeccak256 a b c s) := by
  unfold sysKeccak256
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem blake3 (a b c : UInt64) : sysBlake3 a b c { s with cpiHandler := h } = withSp h (sysBlake3 a b c s) := by
  unfold sysBlake3
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem setReturn (a b : UInt64) :
    sysSetReturnData a b { s with cpiHandler := h } = withSp h (sysSetReturnData a b s) := by
  have bytes : SvmState.readBytes { s with cpiHandler := h } a b.toNat = s.readBytes a b.toNat := by
    simp only [SvmState.readBytes_eq_memReadBytes]
  unfold sysSetReturnData
  simp only [bytes]
  split
  all_goals rfl

private def stepRebase (sp : Handler) : SvmStep UInt64 → SvmStep UInt64
  | .ok rc s' => .ok rc { s' with cpiHandler := sp }
  | .err code s' => .err code { s' with cpiHandler := sp }

private theorem stepRebase_eq (sp : Handler) (r : SvmStep UInt64) : stepRebase sp r = withSp sp r := by
  cases r <;> rfl

private theorem writeBytes_stackSp (s : SvmState) (sp : Handler) (p : UInt64) (bs : List UInt8) :
    ({ s with cpiHandler := sp } : SvmState).writeBytes p bs = { s.writeBytes p bs with cpiHandler := sp } :=
  writeBytes s sp p bs

private theorem hasNullSlice_stackSp (s : SvmState) (sp : Handler) (p : UInt64) (n : Nat) :
    ({ s with cpiHandler := sp } : SvmState).hasNullSlice p n = s.hasNullSlice p n := nullSlice s sp p n

private theorem readBytes_stackSp (s : SvmState) (sp : Handler) (p : UInt64) (n : Nat) :
    ({ s with cpiHandler := sp } : SvmState).readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [SvmState.readBytes, SvmState.readU8, ih]

private theorem applyPdaResult_stackSp (d e : UInt64) (sp : Handler) (s : SvmState)
    (r : Option (List UInt8 × UInt8)) :
    applyPdaResult d e { s with cpiHandler := sp } r = stepRebase sp (applyPdaResult d e s r) := by
  cases r with
  | none => rfl
  | some p =>
    rcases p with ⟨digest, bump⟩
    dsimp only [applyPdaResult]
    by_cases h : (d == 0 || e == 0 || (d.toNat ≤ e.toNat && e.toNat < d.toNat + 32)) = true
    · simp only [h, ↓reduceIte, stepRebase]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, stepRebase]
      have hw8 : ({ s with cpiHandler := sp } : SvmState).writeU8 e bump =
          { s.writeU8 e bump with cpiHandler := sp } := rfl
      rw [hw8, writeBytes_stackSp]

private theorem tryFindPdaDecoded_stackSp (c d e : UInt64) (sp : Handler) (s : SvmState)
    (r : Option (List UInt8)) :
    tryFindPdaDecoded c d e { s with cpiHandler := sp } r =
      stepRebase sp (tryFindPdaDecoded c d e s r) := by
  cases r with
  | none => rfl
  | some seedBytes =>
    unfold tryFindPdaDecoded
    rw [readBytes_stackSp s sp c 32]
    exact applyPdaResult_stackSp d e sp s _

private theorem pda_step_stackSp (a b c d e : UInt64) (sp : Handler) (s : SvmState) :
    sysTryFindProgramAddress a b c d e { s with cpiHandler := sp } =
      stepRebase sp (sysTryFindProgramAddress a b c d e s) := by
  unfold sysTryFindProgramAddress
  by_cases h1 : (c == 0 || b > MAX_PDA_SEEDS ||
      (b != 0 && (a == 0 || a.toNat % 8 != 0))) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hmem : ({ s with cpiHandler := sp } : SvmState).mem = s.mem := rfl
    rw [hmem]
    generalize decodeSignerSeedGroup s.mem a b.toNat = dec
    cases dec with
    | none => rfl
    | some seedBytes =>
      dsimp only
      by_cases h2 : (b == MAX_PDA_SEEDS) = true
      · simp only [h2, ↓reduceIte, stepRebase]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact tryFindPdaDecoded_stackSp c d e sp s (some seedBytes)

private theorem rent_step_stackSp (p : UInt64) (sp : Handler) (s : SvmState) :
    sysGetRent p { s with cpiHandler := sp } = stepRebase sp (sysGetRent p s) := by
  unfold sysGetRent
  by_cases h1 : (p == 0) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || (p.toNat % 8 != 0)) = true
    · simp only [h2, ↓reduceIte, stepRebase]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, stepRebase]
      have hrent : ({ s with cpiHandler := sp } : SvmState).rent = s.rent := rfl
      rw [hrent, writeBytes_stackSp]

private theorem getReturnData_step_stackSp (a b c : UInt64) (sp : Handler) (s : SvmState) :
    sysGetReturnData a b c { s with cpiHandler := sp } =
      stepRebase sp (sysGetReturnData a b c s) := by
  have hrd : ({ s with cpiHandler := sp } : SvmState).returnData = s.returnData := rfl
  have hid : ({ s with cpiHandler := sp } : SvmState).returnDataProgramId =
      s.returnDataProgramId := rfl
  unfold sysGetReturnData
  dsimp only
  rw [hrd, hid]
  by_cases h1 : (min b.toNat s.returnData.length == 0) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (a == 0 || c == 0 ||
        !(a.toNat + min b.toNat s.returnData.length ≤ c.toNat || c.toNat + 32 ≤ a.toNat)) = true
    · simp only [h2, ↓reduceIte, stepRebase]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, stepRebase, writeBytes_stackSp]

private theorem readSliceVec_stackSp (s : SvmState) (sp : Handler) (p : UInt64) (n : Nat) :
    ({ s with cpiHandler := sp } : SvmState).readSliceVec p n = s.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h64 : ∀ a, ({ s with cpiHandler := sp } : SvmState).readU64 a = s.readU64 a := fun _ => rfl
    simp only [SvmState.readSliceVec, ih, h64, readBytes_stackSp]

private theorem secp256k1_step_stackSp (hashPtr recoveryId sigPtr resultPtr : UInt64) (sp : Handler)
    (s : SvmState) :
    sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr { s with cpiHandler := sp } =
      stepRebase sp (sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr s) := by
  unfold sysSecp256k1Recover
  simp only [readBytes_stackSp]
  repeat' split
  all_goals simp only [stepRebase, writeBytes_stackSp]

private theorem createPda_step_stackSp (a b c d : UInt64) (sp : Handler) (s : SvmState) :
    sysCreateProgramAddress a b c d { s with cpiHandler := sp } =
      stepRebase sp (sysCreateProgramAddress a b c d s) := by
  unfold sysCreateProgramAddress
  by_cases h1 : (c == 0 || b > MAX_PDA_SEEDS || (b != 0 && a == 0)) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h1b : (b != 0 && a.toNat % 8 != 0) = true
    · simp only [h1b, ↓reduceIte, stepRebase]
    · simp only [h1b, Bool.false_eq_true, ↓reduceIte]
      cases decodeSignerSeedGroup s.mem a b.toNat with
      | none => rfl
      | some seedBytes =>
        dsimp only
        rw [readBytes_stackSp]
        cases Ed25519.isOffCurveBytes (Sha256.hash (seedBytes ++ s.readBytes c 32 ++ pdaMarkerBytes)) with
        | false => rfl
        | true =>
          by_cases hd : (d == 0) = true
          · simp only [hd, ↓reduceIte, stepRebase]
          · simp only [hd, Bool.false_eq_true, ↓reduceIte, stepRebase, writeBytes_stackSp]

private theorem writeU8 (t : SvmState) (p : UInt64) (v : UInt8) :
    ({ t with cpiHandler := h } : SvmState).writeU8 p v = { t.writeU8 p v with cpiHandler := h } := rfl

private theorem writeU16 (t : SvmState) (p : UInt64) (v : UInt16) :
    ({ t with cpiHandler := h } : SvmState).writeU16 p v = { t.writeU16 p v with cpiHandler := h } := by
  unfold SvmState.writeU16
  simp only [writeU8]

private theorem writeU32 (t : SvmState) (p : UInt64) (v : UInt32) :
    ({ t with cpiHandler := h } : SvmState).writeU32 p v = { t.writeU32 p v with cpiHandler := h } := by
  unfold SvmState.writeU32
  simp only [writeU16]

private theorem writeU64 (t : SvmState) (p v : UInt64) :
    ({ t with cpiHandler := h } : SvmState).writeU64 p v = { t.writeU64 p v with cpiHandler := h } := by
  unfold SvmState.writeU64
  simp only [writeU32]

theorem clockGet (p : UInt64) :
    sysGetClock p { s with cpiHandler := h } = withSp h (sysGetClock p s) := by
  have w := writeU64 (h := h)
  unfold sysGetClock
  split
  · rfl
  · split
    · rfl
    · simp only [w, withSp]

theorem memset (a b c : UInt64) : sysMemset a b c { s with cpiHandler := h } = withSp h (sysMemset a b c s) := by
  unfold sysMemset
  split <;> rfl

private theorem copyLoop (dst src len : UInt64) (i : Nat) (st : SvmState) :
    sysMemcpy.loop dst src len i { st with cpiHandler := h } =
      { sysMemcpy.loop dst src len i st with cpiHandler := h } := by
  induction i generalizing st with
  | zero => rfl
  | succ n ih => exact ih (st.writeU8 _ _)

theorem memcpy (a b c : UInt64) : sysMemcpy a b c { s with cpiHandler := h } = withSp h (sysMemcpy a b c s) := by
  unfold sysMemcpy
  split
  · rfl
  · split
    · rfl
    · simp only [copyLoop, withSp]

private theorem cmpLoop (a b : UInt64) (n : Nat) (off : UInt64) :
    ({ s with cpiHandler := h } : SvmState).memcmpLoop a b n off = s.memcmpLoop a b n off := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.memcmpLoop, ih]
    rfl

theorem memcmp (a b c d : UInt64) :
    sysMemcmp a b c d { s with cpiHandler := h } = withSp h (sysMemcmp a b c d s) := by
  unfold sysMemcmp
  split
  · rfl
  · rw [cmpLoop]
    rfl

/-- A syscall's answer with another stack pointer in the host state. -/
def rebaseCall (sp : Handler) (r : Option (UInt64 × (UInt64 → UInt8) × SvmMeta)) :=
  r.map fun (v, mem, host) => (v, mem, { host with cpiHandler := sp })

private theorem of_step (fn : SvmState → SvmStep UInt64) (s : SvmState) (sp : Handler)
    (step : fn { s with cpiHandler := sp } = withSp sp (fn s)) :
    (match fn { s with cpiHandler := sp } with
     | .ok rc s' => some (rc, s'.mem, s'.toMeta)
     | .err _ _ => none) =
    rebaseCall sp (match fn s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _ => none) := by
  rw [step]
  cases fn s <;> rfl

private theorem of_unit (fn : SvmState → SvmStep Unit) (s : SvmState) (sp : Handler)
    (step : fn { s with cpiHandler := sp } = withSp sp (fn s)) :
    (match fn { s with cpiHandler := sp } with
     | .ok () s' => some ((0 : UInt64), s'.mem, s'.toMeta)
     | .err _ _ => none) =
    rebaseCall sp (match fn s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _ => none) := by
  rw [step]
  cases fn s <;> rfl

/-- No syscall reads the host's stack pointer: every one answers the same with another in its place. -/
theorem call (sym : String) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (mem : UInt64 → UInt8)
    (host : SvmMeta) (sp : Handler) (other : sym ≠ "sol_invoke_signed_c") :
    solanaSyscallSem.call sym args mem { host with cpiHandler := sp } =
      rebaseCall sp (solanaSyscallSem.call sym args mem host) := by
  have hs : SvmState.ofMemMeta mem { host with cpiHandler := sp } =
      { SvmState.ofMemMeta mem host with cpiHandler := sp } := rfl
  simp only [solanaSyscallSem, hs]
  generalize SvmState.ofMemMeta mem host = st
  split
  · exact of_unit (sysLog _) st sp (log ..)
  · exact of_unit (sysLog64 _ _ _ _ _) st sp (log64 ..)
  · exact of_unit sysLogComputeUnits st sp (logUnits ..)
  · exact of_unit (sysMemcpy _ _ _) st sp (memcpy ..)
  · exact of_unit (sysMemset _ _ _) st sp (memset ..)
  · exact of_unit (sysMemcmp _ _ _ _) st sp (memcmp ..)
  · exact of_step (sysSha256 _ _ _) st sp (sha256 ..)
  · exact of_step (sysKeccak256 _ _ _) st sp (keccak256 ..)
  · exact of_step (sysBlake3 _ _ _) st sp (blake3 ..)
  · exact of_step (sysSecp256k1Recover _ _ _ _) st sp ((secp256k1_step_stackSp _ _ _ _ _ _).trans (stepRebase_eq ..))
  · exact of_step (sysGetClock _) st sp (clockGet ..)
  · exact of_step (sysGetRent _) st sp ((rent_step_stackSp _ _ _).trans (stepRebase_eq ..))
  · exact of_unit (sysSetReturnData _ _) st sp (setReturn ..)
  · exact of_step (sysGetReturnData _ _ _) st sp ((getReturnData_step_stackSp _ _ _ _ _).trans (stepRebase_eq ..))
  · exact of_step (sysCreateProgramAddress _ _ _ _) st sp
      ((createPda_step_stackSp _ _ _ _ _ _).trans (stepRebase_eq ..))
  · exact of_step (sysTryFindProgramAddress _ _ _ _ _) st sp ((pda_step_stackSp _ _ _ _ _ _ _).trans (stepRebase_eq ..))
  · exact absurd rfl other
  · rfl

end LeanSVM.Compiler.CpiHandlerFree

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CpiHandlerFree."
