import LeanSVM.Compiler.SyscallSemantics
import LeanSVM.Verify.Hygiene

/-!
# No syscall reads the host's stack pointer (`lean-svm#173`)

`SvmState.stackSp` is the source model's allocation cursor. The raw machine and the syscalls only carry it, so two
runs that differ in it alone stay so.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.StackHostFree

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs

/-- A syscall result with another stack pointer in its state. -/
def withSp {α : Type} (sp : UInt64) : SvmStep α → SvmStep α
  | .ok a s => .ok a { s with stackSp := sp }
  | .err c s => .err c { s with stackSp := sp }

variable (s : SvmState) (h : UInt64)

theorem log (m : String) : sysLog m { s with stackSp := h } = withSp h (sysLog m s) := rfl

theorem log64 (a b c d e : UInt64) :
    sysLog64 a b c d e { s with stackSp := h } = withSp h (sysLog64 a b c d e s) := rfl

theorem logUnits : sysLogComputeUnits { s with stackSp := h } = withSp h (sysLogComputeUnits s) := rfl

theorem nullSlice (p : UInt64) (n : Nat) :
    SvmState.hasNullSlice { s with stackSp := h } p n = s.hasNullSlice p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.hasNullSlice, ih]
    rfl

theorem sliceVec (p : UInt64) (n : Nat) :
    SvmState.readSliceVec { s with stackSp := h } p n = s.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readSliceVec, ih, SvmState.readBytes_eq_memReadBytes]
    rfl

theorem writeBytes (p : UInt64) (bytes : List UInt8) :
    SvmState.writeBytes { s with stackSp := h } p bytes = { s.writeBytes p bytes with stackSp := h } := by
  induction bytes generalizing p s with
  | nil => rfl
  | cons b bs ih => exact ih (s.writeU8 p b) (p + 1)

theorem sha256 (a b c : UInt64) : sysSha256 a b c { s with stackSp := h } = withSp h (sysSha256 a b c s) := by
  unfold sysSha256
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem keccak256 (a b c : UInt64) : sysKeccak256 a b c { s with stackSp := h } = withSp h (sysKeccak256 a b c s) := by
  unfold sysKeccak256
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem blake3 (a b c : UInt64) : sysBlake3 a b c { s with stackSp := h } = withSp h (sysBlake3 a b c s) := by
  unfold sysBlake3
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem setReturn (a b : UInt64) :
    sysSetReturnData a b { s with stackSp := h } = withSp h (sysSetReturnData a b s) := by
  have bytes : SvmState.readBytes { s with stackSp := h } a b.toNat = s.readBytes a b.toNat := by
    simp only [SvmState.readBytes_eq_memReadBytes]
  unfold sysSetReturnData
  simp only [bytes]
  split
  all_goals rfl

private def stepRebase (sp : UInt64) : SvmStep UInt64 → SvmStep UInt64
  | .ok rc s' => .ok rc { s' with stackSp := sp }
  | .err code s' => .err code { s' with stackSp := sp }

private theorem stepRebase_eq (sp : UInt64) (r : SvmStep UInt64) : stepRebase sp r = withSp sp r := by
  cases r <;> rfl

private theorem writeBytes_stackSp (s : SvmState) (sp p : UInt64) (bs : List UInt8) :
    ({ s with stackSp := sp } : SvmState).writeBytes p bs = { s.writeBytes p bs with stackSp := sp } :=
  writeBytes s sp p bs

private theorem hasNullSlice_stackSp (s : SvmState) (sp p : UInt64) (n : Nat) :
    ({ s with stackSp := sp } : SvmState).hasNullSlice p n = s.hasNullSlice p n := nullSlice s sp p n

private theorem readBytes_stackSp (s : SvmState) (sp p : UInt64) (n : Nat) :
    ({ s with stackSp := sp } : SvmState).readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [SvmState.readBytes, SvmState.readU8, ih]

private theorem applyPdaResult_stackSp (d e sp : UInt64) (s : SvmState)
    (r : Option (List UInt8 × UInt8)) :
    applyPdaResult d e { s with stackSp := sp } r = stepRebase sp (applyPdaResult d e s r) := by
  cases r with
  | none => rfl
  | some p =>
    rcases p with ⟨digest, bump⟩
    dsimp only [applyPdaResult]
    by_cases h : (d == 0 || e == 0 || (d.toNat ≤ e.toNat && e.toNat < d.toNat + 32)) = true
    · simp only [h, ↓reduceIte, stepRebase]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, stepRebase]
      have hw8 : ({ s with stackSp := sp } : SvmState).writeU8 e bump =
          { s.writeU8 e bump with stackSp := sp } := rfl
      rw [hw8, writeBytes_stackSp]

private theorem tryFindPdaDecoded_stackSp (c d e sp : UInt64) (s : SvmState)
    (r : Option (List UInt8)) :
    tryFindPdaDecoded c d e { s with stackSp := sp } r =
      stepRebase sp (tryFindPdaDecoded c d e s r) := by
  cases r with
  | none => rfl
  | some seedBytes =>
    unfold tryFindPdaDecoded
    rw [readBytes_stackSp s sp c 32]
    exact applyPdaResult_stackSp d e sp s _

private theorem pda_step_stackSp (a b c d e sp : UInt64) (s : SvmState) :
    sysTryFindProgramAddress a b c d e { s with stackSp := sp } =
      stepRebase sp (sysTryFindProgramAddress a b c d e s) := by
  unfold sysTryFindProgramAddress
  by_cases h1 : (c == 0 || b > MAX_PDA_SEEDS ||
      (b != 0 && (a == 0 || a.toNat % 8 != 0))) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hmem : ({ s with stackSp := sp } : SvmState).mem = s.mem := rfl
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

private theorem rent_step_stackSp (p sp : UInt64) (s : SvmState) :
    sysGetRent p { s with stackSp := sp } = stepRebase sp (sysGetRent p s) := by
  unfold sysGetRent
  by_cases h1 : (p == 0) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || (p.toNat % 8 != 0)) = true
    · simp only [h2, ↓reduceIte, stepRebase]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, stepRebase]
      have hrent : ({ s with stackSp := sp } : SvmState).rent = s.rent := rfl
      rw [hrent, writeBytes_stackSp]

private theorem getReturnData_step_stackSp (a b c sp : UInt64) (s : SvmState) :
    sysGetReturnData a b c { s with stackSp := sp } =
      stepRebase sp (sysGetReturnData a b c s) := by
  have hrd : ({ s with stackSp := sp } : SvmState).returnData = s.returnData := rfl
  have hid : ({ s with stackSp := sp } : SvmState).returnDataProgramId =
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

private theorem readSliceVec_stackSp (s : SvmState) (sp p : UInt64) (n : Nat) :
    ({ s with stackSp := sp } : SvmState).readSliceVec p n = s.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h64 : ∀ a, ({ s with stackSp := sp } : SvmState).readU64 a = s.readU64 a := fun _ => rfl
    simp only [SvmState.readSliceVec, ih, h64, readBytes_stackSp]

private theorem secp256k1_step_stackSp (hashPtr recoveryId sigPtr resultPtr sp : UInt64)
    (s : SvmState) :
    sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr { s with stackSp := sp } =
      stepRebase sp (sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr s) := by
  unfold sysSecp256k1Recover
  simp only [readBytes_stackSp]
  repeat' split
  all_goals simp only [stepRebase, writeBytes_stackSp]

private theorem createPda_step_stackSp (a b c d sp : UInt64) (s : SvmState) :
    sysCreateProgramAddress a b c d { s with stackSp := sp } =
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

private theorem invoke_step_stackSp (a b c d e sp : UInt64) (s : SvmState) :
    sysInvokeSignedC a b c d e { s with stackSp := sp } =
      stepRebase sp (sysInvokeSignedC a b c d e s) := by
  unfold sysInvokeSignedC
  dsimp only
  by_cases h1 : (a == 0 || (c != 0 && b == 0) || c > 255 ||
      !cpiInfoLensValid s.callerSlots (decodeCpiInfos s.mem b c.toNat)) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    generalize decodeCpiInvocation s.mem a b c d e s.callerProgramId
      s.txDataAllocated s.callerSlotPrivileges s.slot s.epochStartTimestamp
      s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlots = inv
    have hcode : cpiRefusalCode { s with stackSp := sp } inv = cpiRefusalCode s inv := rfl
    rw [hcode]
    by_cases h2 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv) = true
    · simp only [h2, ↓reduceIte, stepRebase]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (s.cpiBaselineMem.isSome &&
          !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
            s.cpiBaselineSlots) = true
      · simp only [h3, ↓reduceIte, stepRebase]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hmode : cpiModeOf { s with stackSp := sp } inv = cpiModeOf s inv := rfl
        rw [hmode]
        by_cases h4 : ((s.cpiHandler s.mem inv).1 != 0) = true
        · simp only [h4, ↓reduceIte, stepRebase]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (!cpiLamportsBalanced s.mem (s.cpiHandler s.mem inv).2 inv) = true
          · simp only [h5, ↓reduceIte, stepRebase]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (!cpiDataLensValid s.mem (s.cpiHandler s.mem inv).2 inv (cpiActiveInfos s.mem inv)) = true
            · simp only [h6, ↓reduceIte, stepRebase]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              generalize cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv (cpiActiveInfos s.mem inv) = growth
              by_cases h7 : (s.txDataAllocated + growth < s.txDataAllocated ||
                  s.txDataAllocated + growth > MAX_TX_DATA_ALLOC) = true
              · simp only [h7, ↓reduceIte, stepRebase]
              · simp only [h7, Bool.false_eq_true, ↓reduceIte, stepRebase]

private theorem writeU8 (t : SvmState) (p : UInt64) (v : UInt8) :
    ({ t with stackSp := h } : SvmState).writeU8 p v = { t.writeU8 p v with stackSp := h } := rfl

private theorem writeU16 (t : SvmState) (p : UInt64) (v : UInt16) :
    ({ t with stackSp := h } : SvmState).writeU16 p v = { t.writeU16 p v with stackSp := h } := by
  unfold SvmState.writeU16
  simp only [writeU8]

private theorem writeU32 (t : SvmState) (p : UInt64) (v : UInt32) :
    ({ t with stackSp := h } : SvmState).writeU32 p v = { t.writeU32 p v with stackSp := h } := by
  unfold SvmState.writeU32
  simp only [writeU16]

private theorem writeU64 (t : SvmState) (p v : UInt64) :
    ({ t with stackSp := h } : SvmState).writeU64 p v = { t.writeU64 p v with stackSp := h } := by
  unfold SvmState.writeU64
  simp only [writeU32]

theorem clockGet (p : UInt64) :
    sysGetClock p { s with stackSp := h } = withSp h (sysGetClock p s) := by
  have w := writeU64 (h := h)
  unfold sysGetClock
  split
  · rfl
  · split
    · rfl
    · simp only [w, withSp]

theorem memset (a b c : UInt64) : sysMemset a b c { s with stackSp := h } = withSp h (sysMemset a b c s) := by
  unfold sysMemset
  split <;> rfl

private theorem copyLoop (dst src len : UInt64) (i : Nat) (st : SvmState) :
    sysMemcpy.loop dst src len i { st with stackSp := h } =
      { sysMemcpy.loop dst src len i st with stackSp := h } := by
  induction i generalizing st with
  | zero => rfl
  | succ n ih => exact ih (st.writeU8 _ _)

theorem memcpy (a b c : UInt64) : sysMemcpy a b c { s with stackSp := h } = withSp h (sysMemcpy a b c s) := by
  unfold sysMemcpy
  split
  · rfl
  · split
    · rfl
    · simp only [copyLoop, withSp]

private theorem cmpLoop (a b : UInt64) (n : Nat) (off : UInt64) :
    ({ s with stackSp := h } : SvmState).memcmpLoop a b n off = s.memcmpLoop a b n off := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.memcmpLoop, ih]
    rfl

theorem memcmp (a b c d : UInt64) :
    sysMemcmp a b c d { s with stackSp := h } = withSp h (sysMemcmp a b c d s) := by
  unfold sysMemcmp
  split
  · rfl
  · rw [cmpLoop]
    rfl

/-- A syscall's answer with another stack pointer in the host state. -/
def rebaseCall (sp : UInt64) (r : Option (UInt64 × (UInt64 → UInt8) × SvmMeta)) :=
  r.map fun (v, mem, host) => (v, mem, { host with stackSp := sp })

private theorem of_step (fn : SvmState → SvmStep UInt64) (s : SvmState) (sp : UInt64)
    (step : fn { s with stackSp := sp } = withSp sp (fn s)) :
    (match fn { s with stackSp := sp } with
     | .ok rc s' => some (rc, s'.mem, s'.toMeta)
     | .err _ _ => none) =
    rebaseCall sp (match fn s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _ => none) := by
  rw [step]
  cases fn s <;> rfl

private theorem of_unit (fn : SvmState → SvmStep Unit) (s : SvmState) (sp : UInt64)
    (step : fn { s with stackSp := sp } = withSp sp (fn s)) :
    (match fn { s with stackSp := sp } with
     | .ok () s' => some ((0 : UInt64), s'.mem, s'.toMeta)
     | .err _ _ => none) =
    rebaseCall sp (match fn s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _ => none) := by
  rw [step]
  cases fn s <;> rfl

/-- No syscall reads the host's stack pointer: every one answers the same with another in its place. -/
theorem call (sym : String) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (mem : UInt64 → UInt8)
    (host : SvmMeta) (sp : UInt64) :
    solanaSyscallSem.call sym args mem { host with stackSp := sp } =
      rebaseCall sp (solanaSyscallSem.call sym args mem host) := by
  have hs : SvmState.ofMemMeta mem { host with stackSp := sp } =
      { SvmState.ofMemMeta mem host with stackSp := sp } := rfl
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
  · exact of_step (sysInvokeSignedC _ _ _ _ _) st sp ((invoke_step_stackSp _ _ _ _ _ _ _).trans (stepRebase_eq ..))
  · rfl

/-- So no syscall moves it either. -/
theorem call_stackSp {sym : String} {args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {mem mem' : UInt64 → UInt8}
    {host host' : SvmMeta} {r : UInt64} (h : solanaSyscallSem.call sym args mem host = some (r, mem', host')) :
    host'.stackSp = host.stackSp := by
  have moved := call sym args mem host host.stackSp
  rw [show ({ host with stackSp := host.stackSp } : SvmMeta) = host from rfl, h] at moved
  exact congrArg (fun o => (o.map (·.2.2.stackSp)).getD 0) moved

end LeanSVM.Compiler.StackHostFree

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StackHostFree."
