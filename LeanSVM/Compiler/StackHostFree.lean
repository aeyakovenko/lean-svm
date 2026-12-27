import LeanSVM.Compiler.SyscallSemantics
import LeanSVM.Verify.Hygiene

/-!
# What the syscalls do not read in the host state (`lean-svm#173`)

`SvmState.stackSp` is the source model's allocation cursor. The raw machine and the syscalls only carry it, so two
runs that differ in it alone stay so. The call handler is read by the call to another program only.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.StackHostFree

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs

/-- A syscall result with another stack pointer and call handler in its state. -/
def withSp {α : Type} (sp : UInt64) (g : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : SvmStep α → SvmStep α
  | .ok a s => .ok a { s with stackSp := sp, cpiHandler := g }
  | .err c s => .err c { s with stackSp := sp, cpiHandler := g }

abbrev Handler := (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)

variable (s : SvmState) (h : UInt64) (g : Handler)

theorem log (m : String) : sysLog m { s with stackSp := h, cpiHandler := g } = withSp h g (sysLog m s) := rfl

theorem log64 (a b c d e : UInt64) :
    sysLog64 a b c d e { s with stackSp := h, cpiHandler := g } = withSp h g (sysLog64 a b c d e s) := rfl

theorem logUnits : sysLogComputeUnits { s with stackSp := h, cpiHandler := g } = withSp h g (sysLogComputeUnits s) := rfl

theorem nullSlice (p : UInt64) (n : Nat) :
    SvmState.hasNullSlice { s with stackSp := h, cpiHandler := g } p n = s.hasNullSlice p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.hasNullSlice, ih]
    rfl

theorem sliceVec (p : UInt64) (n : Nat) :
    SvmState.readSliceVec { s with stackSp := h, cpiHandler := g } p n = s.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readSliceVec, ih, SvmState.readBytes_eq_memReadBytes]
    rfl

theorem writeBytes (p : UInt64) (bytes : List UInt8) :
    SvmState.writeBytes { s with stackSp := h, cpiHandler := g } p bytes = { s.writeBytes p bytes with stackSp := h, cpiHandler := g } := by
  induction bytes generalizing p s with
  | nil => rfl
  | cons b bs ih => exact ih (s.writeU8 p b) (p + 1)

theorem sha256 (a b c : UInt64) : sysSha256 a b c { s with stackSp := h, cpiHandler := g } = withSp h g (sysSha256 a b c s) := by
  unfold sysSha256
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem keccak256 (a b c : UInt64) : sysKeccak256 a b c { s with stackSp := h, cpiHandler := g } = withSp h g (sysKeccak256 a b c s) := by
  unfold sysKeccak256
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem blake3 (a b c : UInt64) : sysBlake3 a b c { s with stackSp := h, cpiHandler := g } = withSp h g (sysBlake3 a b c s) := by
  unfold sysBlake3
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem setReturn (a b : UInt64) :
    sysSetReturnData a b { s with stackSp := h, cpiHandler := g } = withSp h g (sysSetReturnData a b s) := by
  have bytes : SvmState.readBytes { s with stackSp := h, cpiHandler := g } a b.toNat = s.readBytes a b.toNat := by
    simp only [SvmState.readBytes_eq_memReadBytes]
  unfold sysSetReturnData
  simp only [bytes]
  split
  all_goals rfl

private def stepRebase (sp : UInt64) (g : Handler) : SvmStep UInt64 → SvmStep UInt64
  | .ok rc s' => .ok rc { s' with stackSp := sp, cpiHandler := g }
  | .err code s' => .err code { s' with stackSp := sp, cpiHandler := g }

private theorem stepRebase_eq (sp : UInt64) (g : Handler) (r : SvmStep UInt64) : stepRebase sp g r = withSp sp g r := by
  cases r <;> rfl

private theorem writeBytes_stackSp (s : SvmState) (sp : UInt64) (g : Handler) (p : UInt64) (bs : List UInt8) :
    ({ s with stackSp := sp, cpiHandler := g } : SvmState).writeBytes p bs = { s.writeBytes p bs with stackSp := sp, cpiHandler := g } :=
  writeBytes s sp g p bs

private theorem hasNullSlice_stackSp (s : SvmState) (sp : UInt64) (g : Handler) (p : UInt64) (n : Nat) :
    ({ s with stackSp := sp, cpiHandler := g } : SvmState).hasNullSlice p n = s.hasNullSlice p n := nullSlice s sp g p n

private theorem readBytes_stackSp (s : SvmState) (sp : UInt64) (g : Handler) (p : UInt64) (n : Nat) :
    ({ s with stackSp := sp, cpiHandler := g } : SvmState).readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [SvmState.readBytes, SvmState.readU8, ih]

private theorem applyPdaResult_stackSp (d e sp : UInt64) (g : Handler) (s : SvmState)
    (r : Option (List UInt8 × UInt8)) :
    applyPdaResult d e { s with stackSp := sp, cpiHandler := g } r = stepRebase sp g (applyPdaResult d e s r) := by
  cases r with
  | none => rfl
  | some p =>
    rcases p with ⟨digest, bump⟩
    dsimp only [applyPdaResult]
    by_cases h : (d == 0 || e == 0 || (d.toNat ≤ e.toNat && e.toNat < d.toNat + 32)) = true
    · simp only [h, ↓reduceIte, stepRebase]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, stepRebase]
      have hw8 : ({ s with stackSp := sp, cpiHandler := g } : SvmState).writeU8 e bump =
          { s.writeU8 e bump with stackSp := sp, cpiHandler := g } := rfl
      rw [hw8, writeBytes_stackSp]

private theorem tryFindPdaDecoded_stackSp (c d e sp : UInt64) (g : Handler) (s : SvmState)
    (r : Option (List UInt8)) :
    tryFindPdaDecoded c d e { s with stackSp := sp, cpiHandler := g } r =
      stepRebase sp g (tryFindPdaDecoded c d e s r) := by
  cases r with
  | none => rfl
  | some seedBytes =>
    unfold tryFindPdaDecoded
    rw [readBytes_stackSp s sp g c 32]
    exact applyPdaResult_stackSp d e sp g s _

private theorem pda_step_stackSp (a b c d e sp : UInt64) (g : Handler) (s : SvmState) :
    sysTryFindProgramAddress a b c d e { s with stackSp := sp, cpiHandler := g } =
      stepRebase sp g (sysTryFindProgramAddress a b c d e s) := by
  unfold sysTryFindProgramAddress
  by_cases h1 : (c == 0 || b > MAX_PDA_SEEDS ||
      (b != 0 && (a == 0 || a.toNat % 8 != 0))) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hmem : ({ s with stackSp := sp, cpiHandler := g } : SvmState).mem = s.mem := rfl
    rw [hmem]
    generalize decodeSignerSeedGroup s.mem a b.toNat = dec
    cases dec with
    | none => rfl
    | some seedBytes =>
      dsimp only
      by_cases h2 : (b == MAX_PDA_SEEDS) = true
      · simp only [h2, ↓reduceIte, stepRebase]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact tryFindPdaDecoded_stackSp c d e sp g s (some seedBytes)

private theorem rent_step_stackSp (p sp : UInt64) (g : Handler) (s : SvmState) :
    sysGetRent p { s with stackSp := sp, cpiHandler := g } = stepRebase sp g (sysGetRent p s) := by
  unfold sysGetRent
  by_cases h1 : (p == 0) = true
  · simp only [h1, ↓reduceIte, stepRebase]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || (p.toNat % 8 != 0)) = true
    · simp only [h2, ↓reduceIte, stepRebase]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, stepRebase]
      have hrent : ({ s with stackSp := sp, cpiHandler := g } : SvmState).rent = s.rent := rfl
      rw [hrent, writeBytes_stackSp]

private theorem getReturnData_step_stackSp (a b c sp : UInt64) (g : Handler) (s : SvmState) :
    sysGetReturnData a b c { s with stackSp := sp, cpiHandler := g } =
      stepRebase sp g (sysGetReturnData a b c s) := by
  have hrd : ({ s with stackSp := sp, cpiHandler := g } : SvmState).returnData = s.returnData := rfl
  have hid : ({ s with stackSp := sp, cpiHandler := g } : SvmState).returnDataProgramId =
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

private theorem readSliceVec_stackSp (s : SvmState) (sp : UInt64) (g : Handler) (p : UInt64) (n : Nat) :
    ({ s with stackSp := sp, cpiHandler := g } : SvmState).readSliceVec p n = s.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h64 : ∀ a, ({ s with stackSp := sp, cpiHandler := g } : SvmState).readU64 a = s.readU64 a := fun _ => rfl
    simp only [SvmState.readSliceVec, ih, h64, readBytes_stackSp]

private theorem secp256k1_step_stackSp (hashPtr recoveryId sigPtr resultPtr sp : UInt64) (g : Handler)
    (s : SvmState) :
    sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr { s with stackSp := sp, cpiHandler := g } =
      stepRebase sp g (sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr s) := by
  unfold sysSecp256k1Recover
  simp only [readBytes_stackSp]
  repeat' split
  all_goals simp only [stepRebase, writeBytes_stackSp]

private theorem createPda_step_stackSp (a b c d sp : UInt64) (g : Handler) (s : SvmState) :
    sysCreateProgramAddress a b c d { s with stackSp := sp, cpiHandler := g } =
      stepRebase sp g (sysCreateProgramAddress a b c d s) := by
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

private def stackOnly (sp : UInt64) : SvmStep UInt64 → SvmStep UInt64
  | .ok rc s' => .ok rc { s' with stackSp := sp }
  | .err code s' => .err code { s' with stackSp := sp }

private theorem invoke_step_stackSp (a b c d e sp : UInt64) (s : SvmState) :
    sysInvokeSignedC a b c d e { s with stackSp := sp } =
      stackOnly sp (sysInvokeSignedC a b c d e s) := by
  unfold sysInvokeSignedC
  dsimp only
  by_cases h1 : (a == 0 || (c != 0 && b == 0) || c > 255 ||
      !cpiInfoLensValid s.callerSlots (decodeCpiInfos s.mem b c.toNat)) = true
  · simp only [h1, ↓reduceIte, stackOnly]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    generalize decodeCpiInvocation s.mem a b c d e s.callerProgramId
      s.txDataAllocated s.callerSlotPrivileges s.slot s.epochStartTimestamp
      s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlots = inv
    have hcode : cpiRefusalCode { s with stackSp := sp } inv = cpiRefusalCode s inv := rfl
    rw [hcode]
    by_cases h2 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv) = true
    · simp only [h2, ↓reduceIte, stackOnly]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (s.cpiBaselineMem.isSome &&
          !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
            s.cpiBaselineSlots) = true
      · simp only [h3, ↓reduceIte, stackOnly]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hmode : cpiModeOf { s with stackSp := sp } inv = cpiModeOf s inv := rfl
        rw [hmode]
        by_cases h4 : ((s.cpiHandler s.mem inv).1 != 0) = true
        · simp only [h4, ↓reduceIte, stackOnly]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (!cpiLamportsBalanced s.mem (s.cpiHandler s.mem inv).2 inv) = true
          · simp only [h5, ↓reduceIte, stackOnly]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (!cpiDataLensValid s.mem (s.cpiHandler s.mem inv).2 inv (cpiActiveInfos s.mem inv)) = true
            · simp only [h6, ↓reduceIte, stackOnly]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              generalize cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv (cpiActiveInfos s.mem inv) = growth
              by_cases h7 : (s.txDataAllocated + growth < s.txDataAllocated ||
                  s.txDataAllocated + growth > MAX_TX_DATA_ALLOC) = true
              · simp only [h7, ↓reduceIte, stackOnly]
              · simp only [h7, Bool.false_eq_true, ↓reduceIte, stackOnly]

private theorem writeU8 (t : SvmState) (p : UInt64) (v : UInt8) :
    ({ t with stackSp := h, cpiHandler := g } : SvmState).writeU8 p v = { t.writeU8 p v with stackSp := h, cpiHandler := g } := rfl

private theorem writeU16 (t : SvmState) (p : UInt64) (v : UInt16) :
    ({ t with stackSp := h, cpiHandler := g } : SvmState).writeU16 p v = { t.writeU16 p v with stackSp := h, cpiHandler := g } := by
  unfold SvmState.writeU16
  simp only [writeU8]

private theorem writeU32 (t : SvmState) (p : UInt64) (v : UInt32) :
    ({ t with stackSp := h, cpiHandler := g } : SvmState).writeU32 p v = { t.writeU32 p v with stackSp := h, cpiHandler := g } := by
  unfold SvmState.writeU32
  simp only [writeU16]

private theorem writeU64 (t : SvmState) (p v : UInt64) :
    ({ t with stackSp := h, cpiHandler := g } : SvmState).writeU64 p v = { t.writeU64 p v with stackSp := h, cpiHandler := g } := by
  unfold SvmState.writeU64
  simp only [writeU32]

theorem clockGet (p : UInt64) :
    sysGetClock p { s with stackSp := h, cpiHandler := g } = withSp h g (sysGetClock p s) := by
  have w := writeU64 (h := h)
  unfold sysGetClock
  split
  · rfl
  · split
    · rfl
    · simp only [w, withSp]

theorem memset (a b c : UInt64) : sysMemset a b c { s with stackSp := h, cpiHandler := g } = withSp h g (sysMemset a b c s) := by
  unfold sysMemset
  split <;> rfl

private theorem copyLoop (dst src len : UInt64) (i : Nat) (st : SvmState) :
    sysMemcpy.loop dst src len i { st with stackSp := h, cpiHandler := g } =
      { sysMemcpy.loop dst src len i st with stackSp := h, cpiHandler := g } := by
  induction i generalizing st with
  | zero => rfl
  | succ n ih => exact ih (st.writeU8 _ _)

theorem memcpy (a b c : UInt64) : sysMemcpy a b c { s with stackSp := h, cpiHandler := g } = withSp h g (sysMemcpy a b c s) := by
  unfold sysMemcpy
  split
  · rfl
  · split
    · rfl
    · simp only [copyLoop, withSp]

private theorem cmpLoop (a b : UInt64) (n : Nat) (off : UInt64) :
    ({ s with stackSp := h, cpiHandler := g } : SvmState).memcmpLoop a b n off = s.memcmpLoop a b n off := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.memcmpLoop, ih]
    rfl

theorem memcmp (a b c d : UInt64) :
    sysMemcmp a b c d { s with stackSp := h, cpiHandler := g } = withSp h g (sysMemcmp a b c d s) := by
  unfold sysMemcmp
  split
  · rfl
  · rw [cmpLoop]
    rfl

/-- A syscall's answer with another stack pointer in the host state. -/
def rebaseCall (sp : UInt64) (r : Option (UInt64 × (UInt64 → UInt8) × SvmMeta)) :=
  r.map fun (v, mem, host) => (v, mem, { host with stackSp := sp })

/-- The same with another call handler too. -/
def rebaseBoth (sp : UInt64) (g : Handler) (r : Option (UInt64 × (UInt64 → UInt8) × SvmMeta)) :=
  r.map fun (v, mem, host) => (v, mem, { host with stackSp := sp, cpiHandler := g })

private theorem of_step (fn : SvmState → SvmStep UInt64) (s : SvmState) (sp : UInt64) (g : Handler)
    (step : fn { s with stackSp := sp, cpiHandler := g } = withSp sp g (fn s)) :
    (match fn { s with stackSp := sp, cpiHandler := g } with
     | .ok rc s' => some (rc, s'.mem, s'.toMeta)
     | .err _ _ => none) =
    rebaseBoth sp g (match fn s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _ => none) := by
  rw [step]
  cases fn s <;> rfl

private theorem of_unit (fn : SvmState → SvmStep Unit) (s : SvmState) (sp : UInt64) (g : Handler)
    (step : fn { s with stackSp := sp, cpiHandler := g } = withSp sp g (fn s)) :
    (match fn { s with stackSp := sp, cpiHandler := g } with
     | .ok () s' => some ((0 : UInt64), s'.mem, s'.toMeta)
     | .err _ _ => none) =
    rebaseBoth sp g (match fn s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _ => none) := by
  rw [step]
  cases fn s <;> rfl

/-- Every syscall but the call to another program answers the same with another stack pointer and handler. -/
theorem call_other (sym : String) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (mem : UInt64 → UInt8)
    (host : SvmMeta) (sp : UInt64) (g : Handler) (other : sym ≠ "sol_invoke_signed_c") :
    solanaSyscallSem.call sym args mem { host with stackSp := sp, cpiHandler := g } =
      rebaseBoth sp g (solanaSyscallSem.call sym args mem host) := by
  have hs : SvmState.ofMemMeta mem { host with stackSp := sp, cpiHandler := g } =
      { SvmState.ofMemMeta mem host with stackSp := sp, cpiHandler := g } := rfl
  simp only [solanaSyscallSem, hs]
  generalize SvmState.ofMemMeta mem host = st
  split
  · exact of_unit (sysLog _) st sp g (log ..)
  · exact of_unit (sysLog64 _ _ _ _ _) st sp g (log64 ..)
  · exact of_unit sysLogComputeUnits st sp g (logUnits ..)
  · exact of_unit (sysMemcpy _ _ _) st sp g (memcpy ..)
  · exact of_unit (sysMemset _ _ _) st sp g (memset ..)
  · exact of_unit (sysMemcmp _ _ _ _) st sp g (memcmp ..)
  · exact of_step (sysSha256 _ _ _) st sp g (sha256 ..)
  · exact of_step (sysKeccak256 _ _ _) st sp g (keccak256 ..)
  · exact of_step (sysBlake3 _ _ _) st sp g (blake3 ..)
  · exact of_step (sysSecp256k1Recover _ _ _ _) st sp g ((secp256k1_step_stackSp _ _ _ _ _ _ _).trans (stepRebase_eq ..))
  · exact of_step (sysGetClock _) st sp g (clockGet ..)
  · exact of_step (sysGetRent _) st sp g ((rent_step_stackSp _ _ _ _).trans (stepRebase_eq ..))
  · exact of_unit (sysSetReturnData _ _) st sp g (setReturn ..)
  · exact of_step (sysGetReturnData _ _ _) st sp g ((getReturnData_step_stackSp _ _ _ _ _ _).trans (stepRebase_eq ..))
  · exact of_step (sysCreateProgramAddress _ _ _ _) st sp g
      ((createPda_step_stackSp _ _ _ _ _ _ _).trans (stepRebase_eq ..))
  · exact of_step (sysTryFindProgramAddress _ _ _ _ _) st sp g ((pda_step_stackSp _ _ _ _ _ _ _ _).trans (stepRebase_eq ..))
  · exact absurd rfl other
  · rfl

/-- No syscall reads the host's stack pointer: every one answers the same with another in its place. -/
theorem call (sym : String) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (mem : UInt64 → UInt8)
    (host : SvmMeta) (sp : UInt64) :
    solanaSyscallSem.call sym args mem { host with stackSp := sp } =
      rebaseCall sp (solanaSyscallSem.call sym args mem host) := by
  by_cases invoke : sym = "sol_invoke_signed_c"
  · subst invoke
    obtain ⟨a, b, c, d, e⟩ := args
    have step := invoke_step_stackSp a b c d e sp (SvmState.ofMemMeta mem host)
    change (match sysInvokeSignedC a b c d e { SvmState.ofMemMeta mem host with stackSp := sp } with
        | .ok rc s' => some (rc, s'.mem, s'.toMeta)
        | .err _ _ => none) =
      rebaseCall sp (match sysInvokeSignedC a b c d e (SvmState.ofMemMeta mem host) with
        | .ok rc s' => some (rc, s'.mem, s'.toMeta)
        | .err _ _ => none)
    rw [step]
    cases sysInvokeSignedC a b c d e (SvmState.ofMemMeta mem host) <;> rfl
  · rw [show ({ host with stackSp := sp } : SvmMeta) = { host with stackSp := sp, cpiHandler := host.cpiHandler }
      from rfl, call_other sym args mem host sp host.cpiHandler invoke]
    -- the answer keeps the handler: `call_other` with the host's own two fields
    have kept := call_other sym args mem host host.stackSp host.cpiHandler invoke
    rw [show ({ host with stackSp := host.stackSp, cpiHandler := host.cpiHandler } : SvmMeta) = host from rfl] at kept
    cases run : solanaSyscallSem.call sym args mem host with
    | none => rfl
    | some r =>
      obtain ⟨v, mem', host'⟩ := r
      rw [run] at kept
      have same := congrArg (fun o => (o.map (·.2.2.cpiHandler)).getD host.cpiHandler) kept
      change host'.cpiHandler = host.cpiHandler at same
      simp only [rebaseBoth, rebaseCall, Option.map_some, ← same]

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
