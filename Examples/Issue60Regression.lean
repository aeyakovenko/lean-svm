/-
  Examples.Issue60Regression
  Build-time regression suite for lean-svm#60.

  Three repro shapes from the issue are pinned here.

  (a) A helper that forwards an `SvmStep` error unchanged must stay fallible.
      The auto-outlined `applyFee` (called twice, no attributes) and the
      `@[noinline]` helpers `launder64`, `mapStep` and `launderU` all forward
      `.err` values. Each entrypoint must certify and its raw and optimized
      IR must return error 7 (and store nothing) on a zero amount, exactly
      like the pure `SolanaM` model on the serialized harness state.

  (b) A user definition named `UInt64.ble` with custom behaviour
      (`a != 0 && a <= b`) must run its own body. It must not be hijacked
      to a raw unsigned `<=`, which would accept a zero amount.

  (c) A user function carrying `@[implemented_by]` must be rejected by the
      compiler, certified or not, because its native replacement body is
      invisible to the sBPF compiler and to the certifier.
-/
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Harness
import LeanSVM.Verify.Hygiene

/-- Bool-valued `a <= b` that also refuses `a = 0`. Ordinary definition. -/
def UInt64.ble (a b : UInt64) : Bool := a != 0 && a <= b

namespace Examples.Issue60Regression
open LeanSVM LeanSVM.Verify.Harness

/-! ## (a) Error-forwarding helpers -/

/-- Fails with 7 when `a = 0`, else returns `a`. -/
def check64 (a : UInt64) : SolanaM UInt64 :=
  fun s => if a == 0 then .err 7 s else .ok a s

/-- Fails with 7 when `a = 0`. -/
def checkU (a : UInt64) : SolanaM Unit :=
  fun s => if a == 0 then .err 7 s else .ok () s

/-- Takes a fee from a successful amount and forwards an error unchanged.
    Called twice by `entryFee` with no attributes, so the compiler may
    outline it on its own. -/
def applyFee (r : SvmStep UInt64) (feeBps : UInt64) : SvmStep UInt64 :=
  match r with
  | .ok v s =>
    let fee := v / 10000 * feeBps + (v % 10000) * feeBps / 10000
    let fee := if fee == 0 && feeBps != 0 && v != 0 then 1 else fee
    if fee > v then .ok 0 s else .ok (v - fee) s
  | .err e s => .err e s

/-- Reads two amounts, takes the fee from each, stores the sum. -/
def entryFee (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e s1 => .err e s1
  | .ok (acc, ix, _) s1 =>
    match loadU64 ix.ptr 0 s1 with
    | .err e s2 => .err e s2
    | .ok a s2 =>
      match applyFee (check64 a s2) 30 with
      | .err e s3 => .err e s3
      | .ok x s3 =>
        match loadU64 ix.ptr 8 s3 with
        | .err e s4 => .err e s4
        | .ok b s4 =>
          match applyFee (check64 b s4) 30 with
          | .err e s5 => .err e s5
          | .ok y s5 => storeU64 (AccountView.dataPtr acc) 0 (x + y) s5

/-- Identity on a step result, forced out of line. -/
@[noinline] def launder64 (r : SvmStep UInt64) : SvmStep UInt64 := r

/-- Adds `extra` to a successful result and forwards an error unchanged. -/
@[noinline] def mapStep (r : SvmStep UInt64) (extra : UInt64) : SvmStep UInt64 :=
  match r with
  | .ok v s => .ok (v + extra) s
  | .err e s => .err e s

/-- Identity on a `Unit` step result, forced out of line. -/
@[noinline] def launderU (r : SvmStep Unit) : SvmStep Unit := r

def entryLaunder (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e s1 => .err e s1
  | .ok (acc, ix, _) s1 =>
    match loadU64 ix.ptr 0 s1 with
    | .err e s2 => .err e s2
    | .ok a s2 =>
      match launder64 (check64 a s2) with
      | .err e s3 => .err e s3
      | .ok v s3 => storeU64 (AccountView.dataPtr acc) 0 (v + 0x100) s3

def entryMap (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e s1 => .err e s1
  | .ok (acc, ix, _) s1 =>
    match loadU64 ix.ptr 0 s1 with
    | .err e s2 => .err e s2
    | .ok a s2 =>
      match mapStep (check64 a s2) 0x100 with
      | .err e s3 => .err e s3
      | .ok v s3 => storeU64 (AccountView.dataPtr acc) 0 v s3

def entryUnit (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e s1 => .err e s1
  | .ok (acc, ix, _) s1 =>
    match loadU64 ix.ptr 0 s1 with
    | .err e s2 => .err e s2
    | .ok a s2 =>
      match launderU (checkU a s2) with
      | .err e s3 => .err e s3
      | .ok _ s3 => storeU64 (AccountView.dataPtr acc) 0 (a + 0x100) s3

theorem entryFee_rejects_zero (input : Ptr) (s s1 s2 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2) :
    entryFee input s = .err 7 s2 := by
  simp [entryFee, h1, h2, applyFee, check64]

theorem entryLaunder_rejects_zero (input : Ptr) (s s1 s2 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2) :
    entryLaunder input s = .err 7 s2 := by
  simp [entryLaunder, h1, h2, launder64, check64]

theorem entryMap_rejects_zero (input : Ptr) (s s1 s2 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2) :
    entryMap input s = .err 7 s2 := by
  simp [entryMap, h1, h2, mapStep, check64]

theorem entryUnit_rejects_zero (input : Ptr) (s s1 s2 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2) :
    entryUnit input s = .err 7 s2 := by
  simp [entryUnit, h1, h2, launderU, checkU]

/-- The caller must observe the exact error payload across an outlined boundary. -/
def entryErrorPayload (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e t => .err e t
  | .ok (acc, ix, _) t =>
    match loadU64 ix.ptr 0 t with
    | .err e u => .err e u
    | .ok n u =>
      match launder64 (.err n u) with
      | .ok v w => storeU64 (AccountView.dataPtr acc) 0 v w
      | .err e w =>
        match storeU64 (AccountView.dataPtr acc) 8 e w with
        | .err c z => .err c z
        | .ok _ z => storeU64 (AccountView.dataPtr acc) 0 (if e == 0 then 11 else 22) z

theorem launder64_preserves_error (n : UInt64) (s : SvmState) :
    launder64 (.err n s) = .err n s := rfl

@[noinline] def forwardPacked (r : SvmStep UInt64) (a b c d : UInt64) : SvmStep UInt64 :=
  match r with
  | .ok v t => .ok (v + a + b + c + d) t
  | .err e t => .err e t

def entryErrorPacked (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e t => .err e t
  | .ok (acc, ix, _) t =>
    match loadU64 ix.ptr 0 t with
    | .err e u => .err e u
    | .ok n u =>
      match forwardPacked (.err n u) 1 2 3 4 with
      | .ok v w => storeU64 (AccountView.dataPtr acc) 0 v w
      | .err e w =>
        match storeU64 (AccountView.dataPtr acc) 8 e w with
        | .err c z => .err c z
        | .ok _ z => storeU64 (AccountView.dataPtr acc) 0 (if e == 0 then 11 else 22) z

/-- Recovery from CPI VM exceptions must fail compilation. -/
def cpiCatchTest (input : Ptr) : SolanaM Unit := fun s =>
  match sysInvokeSignedC input 0 0 0 0 s with
  | .ok rc t => .err (rc + 13) t
  | .err _ t => .ok () t

def cpiPropagateTest (input : Ptr) : SolanaM Unit := do
  let rc ← sysInvokeSignedC input 0 0 0 0
  SolanaM.require (rc == 0) rc

def cpiRunEntryTest (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (cpiPropagateTest input) s

def cpiRunEntryInlineTest (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (do
    let rc ← sysInvokeSignedC input 0 0 0 0
    SolanaM.require (rc == 0) rc) s

def cpiBadNormalizeTest (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  match sysInvokeSignedC input 0 0 0 0 s with
  | .ok _ t => (0, t)
  | .err code t => (if code == 0 then Err.customBase else 0, t)

def memsetCatchTest (input : Ptr) : SolanaM Unit := fun s =>
  match sysMemset input 0 8 s with
  | .ok _ t => .err 13 t
  | .err _ t => .ok () t

def findCatchTest (input : Ptr) : SolanaM Unit := fun s =>
  match sysTryFindProgramAddress input 1 input input input s with
  | .ok rc t => .err (rc + 13) t
  | .err _ t => .ok () t

/-- Unit results use the same exact tag/payload convention as scalar results. -/
def entryUnitErrorPayload (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e t => .err e t
  | .ok (acc, ix, _) t =>
    match loadU64 ix.ptr 0 t with
    | .err e u => .err e u
    | .ok n u =>
      match launderU (.err n u) with
      | .ok _ w => storeU64 (AccountView.dataPtr acc) 0 33 w
      | .err e w => storeU64 (AccountView.dataPtr acc) 0 (if e == 0 then 11 else 22) w

/-- A successful pointer retains its bounds across a helper that can also return an error. -/
@[noinline] def checkedPtr (p : Ptr) (reject : Bool) : SolanaM UInt64 := fun s =>
  if reject then .err 0 s else .ok p s

def entryPtrResult (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let n ← loadU64 ix.ptr 0
  let p ← stackAlloc 8
  storeU64 p 0 777
  fun s =>
    match checkedPtr p (n == 0) s with
    | .err e t => storeU64 (AccountView.dataPtr acc) 0 (if e == 0 then 11 else 22) t
    | .ok q t =>
      (do
        let v ← loadU64 q 0
        storeU64 (AccountView.dataPtr acc) 0 v) t

/-- Exercise modular Fin arithmetic with inputs that overflow intermediate Nat arithmetic. -/
def entryFin (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let a ← loadU64 ix.ptr 0
  let b ← loadU64 ix.ptr 8
  let x : Fin 18446744073709551616 := ⟨a.toNat, a.toNat_lt⟩
  let y : Fin 18446744073709551616 := ⟨b.toNat, b.toNat_lt⟩
  storeU64 (AccountView.dataPtr acc) 0 ((x + y).val.toUInt64)
  storeU64 (AccountView.dataPtr acc) 8 ((x * y).val.toUInt64)
  storeU64 (AccountView.dataPtr acc) 16 ((x - y).val.toUInt64)

/-- Bound close to the word limit, with non-power-of-two residue arithmetic. -/
def entryFinOdd (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let a ← loadU64 ix.ptr 0
  let b ← loadU64 ix.ptr 8
  let x : Fin 18446744073709551615 := ⟨a.toNat % 18446744073709551615, Nat.mod_lt _ (by decide)⟩
  let y : Fin 18446744073709551615 := ⟨b.toNat % 18446744073709551615, Nat.mod_lt _ (by decide)⟩
  storeU64 (AccountView.dataPtr acc) 0 ((x + y).val.toUInt64)
  storeU64 (AccountView.dataPtr acc) 8 ((x * y).val.toUInt64)
  storeU64 (AccountView.dataPtr acc) 16 ((x - y).val.toUInt64)

@[noinline] def natAddHelper (a b : Nat) : SolanaM Nat := fun s => .ok (a + b) s

@[noinline] def natMulHelper (a b : Nat) : SolanaM Nat := fun s => .ok (a * b) s

/-- A machine-representation failure must never enter this recovery branch. -/
def entryNatOverflow (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e t => .err e t
  | .ok (acc, ix, _) t =>
    match loadU64 ix.ptr 0 t with
    | .err e u => .err e u
    | .ok n u =>
      match natAddHelper n.toNat n.toNat u with
      | .err _ w => storeU64 (AccountView.dataPtr acc) 0 11 w
      | .ok v w => storeU64 (AccountView.dataPtr acc) 0 v.toUInt64 w

def entryNatMulOverflow (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e t => .err e t
  | .ok (acc, ix, _) t =>
    match loadU64 ix.ptr 0 t with
    | .err e u => .err e u
    | .ok n u =>
      match natMulHelper n.toNat n.toNat u with
      | .err _ w => storeU64 (AccountView.dataPtr acc) 0 11 w
      | .ok v w => storeU64 (AccountView.dataPtr acc) 0 v.toUInt64 w

theorem finAddResidue (a b n : Nat) (ha : a < n) (hb : b < n) :
    (if a ≥ n - b then a - (n - b) else a + b) = (a + b) % n := by
  by_cases h : a ≥ n - b
  · rw [ite_eq_left h, Nat.mod_eq_sub_mod (by omega)]
    rw [Nat.mod_eq_of_lt (show a + b - n < n by omega)]
    omega
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

theorem memset_null_fails (val len : UInt64) (s : SvmState) (h : len ≠ 0) :
    sysMemset 0 val len s = .err Err.invalidInstructionData s := by
  simp [sysMemset_eq_loop, bne_iff_ne.mpr h]

theorem memset_empty_succeeds (dst val : UInt64) (s : SvmState) :
    sysMemset dst val 0 s = .ok () s := by
  simp [sysMemset_eq_loop, sysMemset.loop]

theorem runEntry_fail (code : UInt64) (s : SvmState) :
    SolanaM.runEntry (SolanaM.fail code) s =
      (if code == 0 then Err.customBase else code, s) := rfl

theorem runEntry_ok (s : SvmState) : SolanaM.runEntry (pure ()) s = (0, s) := rfl

theorem create_on_curve_null_output (sp sl pid : UInt64) (s : SvmState) (seedBytes : List UInt8)
    (hProg : pid ≠ 0) (hLen : sl ≤ MAX_PDA_SEEDS)
    (hSp : sl = 0 ∨ (sp ≠ 0 ∧ sp.toNat % 8 = 0))
    (hDec : decodeSignerSeedGroup s.mem sp sl.toNat = some seedBytes)
    (hOn : Ed25519.isOffCurveBytes
      (Sha256.hash (seedBytes ++ s.readBytes pid 32 ++ pdaMarkerBytes)) = false) :
    sysCreateProgramAddress sp sl pid 0 s = .ok 1 s :=
  ((sysCreateProgramAddress_spec sp sl pid 0 s).2 seedBytes hProg hLen hSp hDec).1 hOn

theorem find_sixteen_seeds (sp pid addr bump : UInt64) (s : SvmState) (seedBytes : List UInt8)
    (hProg : pid ≠ 0) (hSp : sp ≠ 0 ∧ sp.toNat % 8 = 0)
    (hDec : decodeSignerSeedGroup s.mem sp 16 = some seedBytes) :
    sysTryFindProgramAddress sp 16 pid addr bump s = .ok 1 s := by
  exact ((sysTryFindProgramAddress_spec sp 16 pid addr bump s).2
    seedBytes hProg (by decide) (Or.inr hSp) hDec).1 (Or.inl rfl)

theorem create_malformed_seeds_fail (sp sl pid addr : UInt64) (s : SvmState)
    (h : decodeSignerSeedGroup s.mem sp sl.toNat = none) :
    sysCreateProgramAddress sp sl pid addr s = .err Err.invalidInstructionData s := by
  unfold sysCreateProgramAddress
  split
  · rfl
  · split
    · rfl
    · rw [h]

theorem find_malformed_seeds_fail (sp sl pid addr bump : UInt64) (s : SvmState)
    (h : decodeSignerSeedGroup s.mem sp sl.toNat = none) :
    sysTryFindProgramAddress sp sl pid addr bump s = .err Err.invalidInstructionData s := by
  unfold sysTryFindProgramAddress
  split
  · rfl
  · rw [h]

theorem decode_oversized_seed_fails (sp : UInt64) (n : Nat) (s : SvmState)
    (h : memReadU64 s.mem (sp + 8) > MAX_PDA_SEED_LEN) :
    decodeSignerSeedGroup s.mem sp (n + 1) = none := by
  simp [decodeSignerSeedGroup, decide_eq_true h]

theorem create_oversized_seed_fails (sp pid addr : UInt64) (s : SvmState)
    (h : memReadU64 s.mem (sp + 8) > MAX_PDA_SEED_LEN) :
    sysCreateProgramAddress sp 1 pid addr s = .err Err.invalidInstructionData s :=
  create_malformed_seeds_fail sp 1 pid addr s (decode_oversized_seed_fails sp 0 s h)

theorem find_oversized_seed_fails (sp pid addr bump : UInt64) (s : SvmState)
    (h : memReadU64 s.mem (sp + 8) > MAX_PDA_SEED_LEN) :
    sysTryFindProgramAddress sp 1 pid addr bump s = .err Err.invalidInstructionData s :=
  find_malformed_seeds_fail sp 1 pid addr bump s (decode_oversized_seed_fails sp 0 s h)

theorem create_unaligned_fails (sp sl pid addr : UInt64) (s : SvmState)
    (hLen : sl ≠ 0) (hAlign : sp.toNat % 8 ≠ 0) :
    sysCreateProgramAddress sp sl pid addr s = .err Err.invalidInstructionData s := by
  unfold sysCreateProgramAddress
  split
  · rfl
  · simp [bne_iff_ne.mpr hLen, bne_iff_ne.mpr hAlign]

theorem find_unaligned_fails (sp sl pid addr bump : UInt64) (s : SvmState)
    (hLen : sl ≠ 0) (hAlign : sp.toNat % 8 ≠ 0) :
    sysTryFindProgramAddress sp sl pid addr bump s = .err Err.invalidInstructionData s := by
  simp [sysTryFindProgramAddress, bne_iff_ne.mpr hLen, bne_iff_ne.mpr hAlign]

theorem find_overlap_fails (addr bump : UInt64) (s : SvmState) (digest : List UInt8) (b : UInt8)
    (hLo : addr.toNat ≤ bump.toNat) (hHi : bump.toNat < addr.toNat + 32) :
    applyPdaResult addr bump s (some (digest, b)) = .err Err.invalidInstructionData s := by
  simp [applyPdaResult, hLo, hHi]

/-- Direct monadic and raw runEntry forms must agree on errors and successful zero. -/
def entryExit (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  let code ← loadU64 ix.ptr 0
  SolanaM.fail code

def entryRunExit (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (entryExit input) s

def entryRunOk (_ : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (pure ()) s

def entryRawExit (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  match Input.parse1 input s with
  | .err code s' => (if code == 0 then Err.customBase else code, s')
  | .ok (_, ix, _) s' =>
    match loadU64 ix.ptr 0 s' with
    | .err code t => (if code == 0 then Err.customBase else code, t)
    | .ok code t => (code, t)

/-- Exercise the VM return-data length boundary with a sufficiently large buffer. -/
def entryReturnLength (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  let len ← loadU64 ix.ptr 0
  let buf ← stackAlloc 2048
  setReturnData buf (len &&& 2047)

/-! ## (b) User-defined `UInt64.ble` -/

/-- Withdraws `amount` from the balance in the first account data.
    Requires `UInt64.ble amount balance`, then stores the remainder. -/
def entryBle (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) <- Input.parse1 input
  let amount <- loadU64 ix.ptr 0
  let bal <- loadU64 (AccountView.dataPtr acc) 0
  if UInt64.ble amount bal then
    storeU64 (AccountView.dataPtr acc) 0 (bal - amount + 0x77)
  else
    SolanaM.fail 42

theorem ble_zero (b : UInt64) : UInt64.ble 0 b = false := by
  simp [UInt64.ble]

theorem entryBle_rejects_zero (input : Ptr) (s s1 s2 s3 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr) (bal : UInt64)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2)
    (h3 : loadU64 (AccountView.dataPtr acc) 0 s2 = .ok bal s3) :
    entryBle input s = .err 42 s3 := by
  simp [entryBle, bind, SolanaM.bind, h1, h2, h3, UInt64.ble, SolanaM.fail]

/-! ## (c) `@[implemented_by]` user function -/

/-- What the compiler would run natively. -/
def realImpl (x : UInt64) : UInt64 := x

/-- What the kernel sees: always 0. -/
@[implemented_by realImpl] def spec (x : UInt64) : UInt64 := 0

theorem spec_zero (x : UInt64) : spec x = 0 := rfl

/-- Stores `spec 5` into the first account data. -/
def entryImplBy (input : Ptr) : SolanaM Unit :=
  storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0 (spec 5)

theorem entryImplBy_stores_zero (input : Ptr) (s : SvmState) :
    entryImplBy input s =
      storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0 0 s := by
  simp [entryImplBy, spec_zero]

/-- PDD audit regression: spoofed `T.ctorIdx` on a `Prop` inductive with `_impl` suffix
    must NOT bypass `checkCompiledAsDefined`. -/
inductive SpoofProp : Prop where
  | mk

def SpoofProp.ctorIdx._impl (x : UInt64) : UInt64 := x + 7

@[implemented_by SpoofProp.ctorIdx._impl]
def SpoofProp.ctorIdx (_x : UInt64) : UInt64 := 0

def entrySpoofCtorIdx (input : Ptr) : SolanaM Unit :=
  storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0 (SpoofProp.ctorIdx 5)

/-- PDD audit regression: spoofed `T.ctorIdx` on a non-syntactic `Prop` inductive
    (`id Prop`) with extra dummy parameter and wildcarded `getObjTagNat Nat` must NOT
    bypass `checkCompiledAsDefined`. -/
inductive SpoofIdProp : id Prop where
  | mk

unsafe def SpoofIdProp.ctorIdx._impl (_dummy : UInt64) (x : Nat) : Nat :=
  @getObjTagNat Nat x

@[implemented_by SpoofIdProp.ctorIdx._impl]
def SpoofIdProp.ctorIdx (_dummy : UInt64) (_x : Nat) : Nat := 0

def entrySpoofIdPropCtorIdx (input : Ptr) : SolanaM Unit :=
  storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0
    (SpoofIdProp.ctorIdx 0 5).toUInt64

/-- PDD audit regression: `@[csimp]` redirecting a clean kernel definition to an
    `@[implemented_by]` target must be caught via LCNF dependency traversal. -/
def csEvilImpl (x : UInt64) : UInt64 := x + 99

@[implemented_by csEvilImpl]
def csTarget (x : UInt64) : UInt64 := x

def csClean (x : UInt64) : UInt64 := x

@[csimp] theorem csClean_eq_csTarget : @csClean = @csTarget := rfl

def entryCsimpImplBy (input : Ptr) : SolanaM Unit :=
  storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0 (csClean 5)

/-! ## Harness transactions -/

def txFee (a b : UInt64) : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 1000000,
                   data := bytesOfList (List.replicate 24 0), isWritable := true }]
    ixData := bytesOfList (u64LeBytes a ++ u64LeBytes b) }

def txOne (a : UInt64) : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 1000000,
                   data := bytesOfList (List.replicate 24 0), isWritable := true }]
    ixData := bytesOfList (u64LeBytes a) }

def txBle (amount bal : UInt64) : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 1000000,
                   data := bytesOfList (u64LeBytes bal), isWritable := true }]
    ixData := bytesOfList (u64LeBytes amount) }

def txImpl : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 1000000,
                   data := bytesOfList (List.replicate 8 0), isWritable := true }] }

/-! ## Build-time checks -/

section Checks
open Lean Elab Command LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
  LeanSVM.Compiler.CompileProofs

private def unreachProgram : Program :=
  { entry :=
      { name := "reachableUnreach"
        params := #[]
        blocks := #[{ id := 0, term := .jmp 1 #[] }, { id := 1 }] }
    rodata := ByteArray.empty }

example : checkProgramCFG unreachProgram = false := by cbv

example : LeanSVM.Compiler.OptimizeProofs.certifyLoweredProg unreachProgram = false := by cbv

private def unreachHelperProgram : Program :=
  { entry :=
      { name := "callsUnreachable"
        params := #[]
        blocks := #[{ id := 0, stmts := #[.call none "bad" #[], .constImm 0 0], term := .ret 0 }] }
    helpers := #[{ unreachProgram.entry with isEntry := false, labelPrefix := "bad" }]
    rodata := ByteArray.empty }

example : checkProgramCFG unreachHelperProgram = false := by cbv

example : LeanSVM.Compiler.OptimizeProofs.certifyLoweredProg unreachHelperProgram = false := by cbv

private def zeroJoinProgram (otherTag : UInt64) : Program :=
  { entry :=
      { name := "zeroJoin"
        params := #[0]
        blocks := #[
          { id := 0, term := .br 0 1 #[] 2 #[] },
          { id := 1, stmts := #[.constImm 1 0], term := .jmp 3 #[1] },
          { id := 2, stmts := #[.constImm 2 otherTag], term := .jmp 3 #[2] },
          { id := 3, params := #[3], term := .brCmpImm .eq 3 0 4 #[] 5 #[] },
          { id := 4, stmts := #[.constImm 4 0], term := .ret 4 },
          { id := 5 }] }
    rodata := ByteArray.empty }

run_cmd do
  for tag in [0, 1] do
    let p := zeroJoinProgram tag
    unless !checkProgramCFG p do
      throwError "reachable impossible branch passed the raw CFG gate"
    let folded := { p with entry := foldDecidedZeroTests p.entry }
    unless checkProgramCFG folded == (tag == 0) do
      throwError "join folding must require a literal zero on every incoming edge"

/-- Reference bounded closure for checking the worklist's path-length semantics. -/
private def referenceReach (blocks : List Block) : Nat → List BlockId → List BlockId
  | 0, seen => seen
  | n + 1, seen =>
    let next := blocks.foldl (fun acc blk =>
      if seen.contains blk.id then
        blk.term.edges.foldl (fun ids edge =>
          if ids.contains edge.1 then ids else edge.1 :: ids) acc
      else acc) seen
    referenceReach blocks n next

run_cmd do
  for mask in [0:512] do
    let blocks := (List.range 3).map fun id =>
      let targets := (List.range 3).filter fun target => mask / 2 ^ (id * 3 + target) % 2 == 1
      let term := match targets with
        | [] => Term.unreach
        | [a] => .jmp a #[]
        | a :: b :: _ => .br 0 a #[] b #[]
      ({ id := id, term := term } : Block)
    for fuel in [0:4] do
      let reached := reachableBlockIds blocks fuel [0]
      let expected := referenceReach blocks fuel [0]
      unless reached.all expected.contains && expected.all reached.contains do
        throwError s!"worklist reachability differs for graph {mask}, fuel {fuel}"

private def scratchEdge : Func :=
  { name := "scratchEdge"
    params := #[]
    blocks := #[{ id := 0, stmts := #[.constImm 0 4294967296], term := .jmp 1 #[0] },
      { id := 1, params := #[1], term := .ret 1 }] }

run_cmd do
  let locs := (({} : Std.HashMap VReg Loc).insert 0 (.imm 4294967296)).insert 1 (.stack (-8))
  unless funcUsesScratchR5 scratchEdge locs do
    throwError "edge moves must report scratch usage"
  unless funcUsesScratchR5 scratchEdge (locs.insert 0 (.stack (-16))) do
    throwError "stack-to-stack edge moves must report scratch usage"
  if funcUsesScratchR5 scratchEdge (locs.insert 0 (.imm 7)) then
    throwError "small immediate edge moves must not report scratch usage"

private def mentions (msg frag : String) : Bool :=
  (msg.splitOn frag).length > 1

private def stepRc : SvmStep Unit -> UInt64
  | .ok _ _ => 0
  | .err c _ => if c == 0 then Err.customBase else c

private def stepState : SvmStep Unit -> SvmState
  | .ok _ s => s
  | .err _ s => s

private def memU64 (mem : UInt64 -> UInt8) (ptr : UInt64) : UInt64 :=
  (List.range 8).foldl
    (fun acc i => acc + ((mem (ptr + i.toUInt64)).toUInt64 <<< (8 * i).toUInt64)) 0

private def irOutcome (prog : Program) (tx : HarnessTx) :
    Option (UInt64 × (UInt64 -> UInt8)) :=
  let (s0, inputPtr) := tx.build
  match evalIRProg prog solanaSyscallSem 100000 inputPtr s0.mem 0x200001000 0
      s0.toMeta with
  | .halted rv mem _ => some (rv, mem)
  | .haltedTagWord .. => none -- the entry cannot end with two words
  | .stuck => none

/-- The entrypoint must certify, keep at least `minHelpers` helpers, and its
    raw and optimized IR must match the pure model on every harness tx,
    in both the return code and the first account word. -/
private def expectExactTx (env : Environment) (nm : Name)
    (fn : Ptr -> SolanaM Unit) (txs : List HarnessTx) (minHelpers : Nat) :
    CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .error e =>
    throwError s!"lean-svm#60 REGRESSION: `{nm}` must certify, got: {e}"
  | .ok res =>
    unless res.lowerValid && res.optValid && res.refinementValid do
      throwError s!"lean-svm#60 REGRESSION: `{nm}` is missing a certificate"
    unless res.helperCount >= minHelpers do
      throwError
        s!"lean-svm#60 REGRESSION: `{nm}` has {res.helperCount} helpers, want {minHelpers}"
    for tx in txs do
      let wantStep := tx.run fn
      let wantRc := stepRc wantStep
      let accPtr := accPtrAt tx 0
      let wantWord := readAccDataU64 (stepState wantStep) accPtr 0
      for (what, prog) in [("raw", res.rawProg), ("opt", res.optProg)] do
        match irOutcome prog tx with
        | none =>
          throwError s!"lean-svm#60 REGRESSION: `{nm}` {what} IR got stuck"
        | some (rv, mem) =>
          unless rv == wantRc do
            throwError
              s!"lean-svm#60 REGRESSION: `{nm}` {what} IR returned {rv}, model {wantRc}"
          let dataPtr := AccountView.dataPtr accPtr
          for i in [0:(tx.accounts[0]!).data.size] do
            let addr := dataPtr + i.toUInt64
            unless mem addr == (stepState wantStep).mem addr do
              throwError s!"audit REGRESSION: `{nm}` {what} IR differs at data byte {i}"
          unless memU64 mem dataPtr == wantWord do
            throwError
              s!"lean-svm#60 REGRESSION: `{nm}` {what} IR word {memU64 mem dataPtr}, model {wantWord}"

/-- Both IR versions must fault before executing a caller recovery branch on Nat overflow. -/
private def expectNatOverflowFault (env : Environment) : CommandElabM Unit := do
  for nm in [``entryNatOverflow, ``entryNatMulOverflow] do
    check nm
where
  check (nm : Name) : CommandElabM Unit := do
    match compileEntrypointCertified env nm with
    | .error e =>
      match lowerEntrypoint env nm with
      | .error _ => throwError s!"Nat overflow regression failed to certify: {e}"
      | .ok p =>
        let dump := String.intercalate "\n" ((p.entry :: p.helpers.toList).map formatFunc)
        throwError s!"Nat overflow regression failed to certify: {e}\n{dump}"
    | .ok res =>
      unless res.helperCount > 0 do
        throwError "Nat overflow regression must exercise an outlined helper"
      for prog in [res.rawProg, res.optProg] do
        unless (irOutcome prog (txOne 18446744073709551615)).isNone do
          throwError "Nat overflow returned through a helper boundary"

/-- Strict certification (`lean-svm build --certify`) must refuse the entrypoint because it uses
    `Nat` arithmetic, and say so. -/
private def expectNatRefused (env : Environment) (nm : Name) : CommandElabM Unit := do
  let frag := "Nat arithmetic in compiled code is not supported; use UInt64"
  match compileEntrypointCertifiedStrict env nm with
  | .ok _ => throwError s!"lean-svm#255: `{nm}` passed strict certification despite using Nat"
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#255: `{nm}` refused without naming Nat arithmetic: {e}"

/-- Strict certification must refuse an entrypoint that passes a step to an out-of-line helper,
    and say what to write instead. -/
private def expectStepArgRefused (env : Environment) (nm : Name) : CommandElabM Unit := do
  let frag := "a step (tag and payload) passed to an out-of-line helper is not supported"
  match compileEntrypointCertifiedStrict env nm with
  | .ok _ => throwError s!"lean-svm#255: `{nm}` passed strict certification"
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#255: `{nm}` refused without naming the step argument: {e}"

/-- The entrypoint must be rejected, certified or not, mentioning `frag`. -/
private def expectReject (env : Environment) (nm : Name) (frag : String) :
    CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .ok _ =>
    throwError s!"lean-svm#60 REGRESSION: `{nm}` passed --certify but must be rejected"
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#60 REGRESSION: `{nm}` rejected unexpectedly: {e}"
  match compileEntrypoint env nm with
  | .ok _ =>
    throwError s!"lean-svm#60 REGRESSION: `{nm}` compiled but must be rejected"
  | .error _ => pure ()

run_cmd do
  let env ← getEnv
  for nm in [``entryExit, ``entryRunExit, ``entryRawExit, ``entryRunOk] do
    let res ← match compileEntrypointCertified env nm with
      | .ok r => pure r
      | .error e => throwError s!"exit normalization failed for {nm}: {e}"
    for code in [0, 1, 7, Err.customBase, 18446744073709551615] do
      let tx := txOne code
      let (state, input) := tx.build
      let want :=
        if nm == ``entryRunOk then 0
        else if nm == ``entryRawExit then code
        else (SolanaM.runEntry (entryExit input) state).1
      for prog in [res.rawProg, res.optProg] do
        unless (irOutcome prog tx).map Prod.fst == some want do
          throwError s!"exit normalization mismatch for {nm}, code {code}"

run_cmd do
  let env <- getEnv
  expectExactTx env ``entryErrorPayload entryErrorPayload
    [txOne 0, txOne Err.customBase, txOne 7, txOne 18446744073709551615] 1
  expectExactTx env ``entryErrorPacked entryErrorPacked
    [txOne 0, txOne Err.customBase, txOne 7, txOne 18446744073709551615] 1
  expectExactTx env ``entryUnitErrorPayload entryUnitErrorPayload
    [txOne 0, txOne Err.customBase, txOne 7, txOne 18446744073709551615] 1
  expectExactTx env ``entryPtrResult entryPtrResult [txOne 0, txOne 1, txOne 18446744073709551615] 1
  expectReject env ``cpiCatchTest "recovery"
  expectReject env ``memsetCatchTest "recovery"
  expectReject env ``findCatchTest "recovery"
  match compileEntrypointCertified env ``cpiPropagateTest with
  | .error e => throwError s!"standard CPI propagation must certify: {e}"
  | .ok _ => pure ()
  match compileEntrypointCertified env ``cpiRunEntryTest with
  | .error e => throwError s!"runEntry CPI propagation must certify: {e}"
  | .ok _ => pure ()
  match compileEntrypointCertified env ``cpiRunEntryInlineTest with
  | .error e => throwError s!"runEntry CPI join propagation must certify: {e}"
  | .ok _ => pure ()
  expectReject env ``cpiBadNormalizeTest "recovery"
  expectExactTx env ``entryFin entryFin
    [txFee 18446744073709551615 2, txFee 0 1, txFee 1 0] 0
  expectExactTx env ``entryFinOdd entryFinOdd
    [txFee 18446744073709551614 2, txFee 0 1, txFee 1 0] 0
  expectExactTx env ``entryFee entryFee
    [txFee 0 5000, txFee 5000 0, txFee 5000 7000, txFee 0 0, txFee 1 1] 1
  expectExactTx env ``entryLaunder entryLaunder [txOne 0, txOne 5, txOne 1] 1
  expectExactTx env ``entryMap entryMap [txOne 0, txOne 5, txOne 1] 1
  expectExactTx env ``entryUnit entryUnit [txOne 0, txOne 5, txOne 1] 1
  expectExactTx env ``entryBle entryBle
    [txBle 0 0, txBle 0 100, txBle 5 100, txBle 100 5, txBle 5 5] 0
  expectReject env ``entryImplBy "implemented_by"
  expectReject env ``entrySpoofCtorIdx "implemented_by"
  expectReject env ``entrySpoofIdPropCtorIdx "implemented_by"
  expectReject env ``entryCsimpImplBy "implemented_by"
  expectNatOverflowFault env
  for nm in [``entryFin, ``entryFinOdd, ``entryNatOverflow, ``entryNatMulOverflow] do
    expectNatRefused env nm
  for nm in [``entryFee, ``entryLaunder, ``entryMap, ``entryUnit, ``entryErrorPayload,
      ``entryErrorPacked, ``entryUnitErrorPayload] do
    expectStepArgRefused env nm

/-! Lean compiles what has the name `f._unsafe_rec` for `f`, and with `@[csimp]` the other side of an equation. Neither
may be something else than `f` (`lean-svm#251`). -/

/-- Compile `replacedEntry` with `replacedFee` as the commands define it. They leave nothing behind: the axioms would
    stay in the file, and Lean panics when it writes C code for a handwritten `_unsafe_rec`. -/
private def withReplaced (commands : CommandElabM (Array Syntax)) (check : Environment → CommandElabM Unit) :
    CommandElabM Unit := do
  let before ← get
  for c in ← commands do elabCommand c
  elabCommand (← `(command| def $(mkIdent `replacedEntry) (input : Ptr) : SolanaM Unit := do
    storeU64 input 0 ($(mkIdent `replacedFee) (← loadU64 input 8))))
  if (← get).messages.hasErrors then throwError "the definitions of the test do not elaborate"
  check (← getEnv)
  set before

private def replacedName : Name := `Examples.Issue60Regression.replacedEntry

private def refuseReplaced (why : String) (commands : CommandElabM (Array Syntax)) : CommandElabM Unit :=
  withReplaced commands fun env => expectReject env replacedName why

set_option hygiene false in
run_cmd do
  refuseReplaced "handwritten" do return #[
    ← `(command| def replacedFee._unsafe_rec (n : UInt64) : UInt64 := n + 100),
    ← `(command| def replacedFee (n : UInt64) : UInt64 := n)]
  refuseReplaced "handwritten" do return #[
    ← `(command| @[noinline] def replacedFee._unsafe_rec (n : UInt64) : UInt64 := n + 100),
    ← `(command| @[noinline] def replacedFee (n : UInt64) : UInt64 := n)]
  refuseReplaced "handwritten" do return #[
    ← `(command| partial def replacedFee._unsafe_rec (n : UInt64) : UInt64 := replacedFee._unsafe_rec (n + 1)),
    ← `(command| def replacedFee (n : UInt64) : UInt64 := n)]
  let fees := do return #[
    ← `(command| def otherFee (n : UInt64) : UInt64 := n + 100),
    ← `(command| def replacedFee (n : UInt64) : UInt64 := n)]
  refuseReplaced "not proved" do return (← fees) ++ #[
    ← `(command| axiom wish : @replacedFee = @otherFee),
    ← `(command| @[csimp] theorem replacedFee_eq : @replacedFee = @otherFee := wish)]
  refuseReplaced "not proved" do return (← fees) ++ #[
    ← `(command| axiom wish : @replacedFee = @otherFee),
    ← `(command| attribute [local csimp] wish)]
  refuseReplaced "not proved" do return (← fees) ++ #[
    ← `(command| unsafe def wish : @replacedFee = @otherFee := wish),
    ← `(command| attribute [csimp] wish)]
  -- The equation is proved, and `otherFee` is inlined: only the equation leads to the function that is replaced.
  let throughInlined (inner : Array Syntax) : CommandElabM (Array Syntax) := do return inner ++ #[
    ← `(command| @[inline] def otherFee (n : UInt64) : UInt64 := inner n),
    ← `(command| def replacedFee (n : UInt64) : UInt64 := n),
    ← `(command| theorem replacedFee_eq : @replacedFee = @otherFee := rfl),
    ← `(command| attribute [local csimp] replacedFee_eq)]
  refuseReplaced "implemented_by" do throughInlined #[
    ← `(command| def innerImpl (n : UInt64) : UInt64 := n + 100),
    ← `(command| @[inline, implemented_by innerImpl] def inner (n : UInt64) : UInt64 := n)]
  refuseReplaced "handwritten" do throughInlined #[
    ← `(command| @[inline] def inner._unsafe_rec (n : UInt64) : UInt64 := n + 100),
    ← `(command| @[inline] def inner (n : UInt64) : UInt64 := n)]
  withReplaced (do return #[
      ← `(command| def otherFee (n : UInt64) : UInt64 := n + 0),
      ← `(command| def replacedFee (n : UInt64) : UInt64 := n),
      ← `(command| @[csimp] theorem replacedFee_eq : @replacedFee = @otherFee := by
        funext n
        simp [replacedFee, otherFee])]) fun env => do
    if let .error e := compileEntrypointCertifiedStrict env replacedName then
      throwError "a proved equation is fine: {e}"

end Checks

open Lean Elab Command in
run_cmd do
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue60Regression.")

end Examples.Issue60Regression
