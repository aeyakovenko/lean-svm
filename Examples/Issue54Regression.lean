/-
  Examples.Issue54Regression
  Regression suite for lean-svm#54: `SvmState` single-use linearity.

  `SvmState` is erased in sBPF, so a program that passes a state to a computation and
  later continues from that same earlier state (e.g. a `try`/`catch` handler running
  from the pre-`try` state, as in Lean core's `StateT` instance) would silently roll
  back writes that already happened in the ELF, while `--certify` accepted it.

  The eight state-reusing entrypoints below (`entrypoint`, `entryAfterErr`,
  `entryAfterOk`, `entryProdWrap`, `entryAliasCopy`, `entryTypeAlias`,
  `entryJpCapture`, and `entryFabricate`) must be REJECTED by `lean-svm build`
  with the `SvmState` single-use error (lean-svm#54), while the valid linear
  `validLinear` entrypoint must succeed and certify.
-/
import LeanSVM

open LeanSVM

namespace Examples.Issue54Regression

/-- `try`/`catch` for `SolanaM`, defined like Lean core's `StateT` instance
    (`Init/Control/State.lean`): the handler runs from the state `x` started in. -/
@[inline] def tryCatch (x : SolanaM α) (h : UInt64 → SolanaM α) : SolanaM α := fun s =>
  match x s with
  | .ok a s' => .ok a s'
  | .err e _ => h e s

instance : MonadExceptOf UInt64 SolanaM where
  throw e := SolanaM.fail e
  tryCatch := tryCatch

/-- Writes `0xDEAD` at `p`, then throws. -/
@[noinline] def writeThenThrow (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0xDEAD
  throw (7 : UInt64)

/-- Calls `writeThenThrow` and catches its error. -/
def guardedWrite (p : Ptr) : SolanaM Unit := do
  try writeThenThrow p catch _ => pure ()

/-- In the model `guardedWrite` changes nothing, for every pointer and state. -/
theorem guardedWrite_noop (p : Ptr) (s : SvmState) : guardedWrite p s = .ok () s := rfl

/-- State-reusing repro 1: the `try`/`catch` handler continues from the pre-`try` state. -/
def entrypoint (input : Ptr) : SolanaM Unit :=
  guardedWrite (AccountView.dataPtr (Input.firstAccount input))

/-- The model: the entrypoint succeeds and changes nothing, for every input and state. -/
theorem entrypoint_noop (input : Ptr) (s : SvmState) : entrypoint input s = .ok () s :=
  guardedWrite_noop _ s

/-! Without `try`/`catch`: continuing from the earlier state after `.err`, and after `.ok`. -/

/-- Writes `0xDEAD` at `p`. -/
@[noinline] def writeOk (p : Ptr) : SolanaM Unit :=
  storeU64 p 0 0xDEAD

/-- State-reusing repro 2: after `.err`, reads the buffer from the state before the call. -/
def entryAfterErr (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s => match writeThenThrow buf s with
    | .err _ _ => (do
        let v ← loadU64 buf 0
        if v == 1 then SolanaM.fail 11 else SolanaM.fail 22) s
    | .ok () s' => SolanaM.fail 33 s'

/-- State-reusing repro 3: after `.ok`, reads the buffer from the state before the call. -/
def entryAfterOk (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s => match writeOk buf s with
    | .ok () _ => (do
        let v ← loadU64 buf 0
        if v == 1 then SolanaM.fail 11 else SolanaM.fail 22) s
    | .err c s' => .err c s'

/-- State-reusing repro 4: wraps the state in a product and extracts `p.1` twice,
    so the same `SvmState` value feeds two independent continuations. -/
def entryProdWrap (_input : Ptr) : SolanaM Unit := fun s =>
  let p : SvmState × Unit := (s, ())
  match writeOk _input p.1 with
  | .ok () _ => (do
      let v ← loadU64 _input 0
      if v == 0xDEAD then pure () else SolanaM.fail 22) p.1
  | .err c s' => .err c s'

/-- State-reusing repro 5: aliases the state with `let s1 := s` and then uses both
    `s` and `s1` as if they were independent states. -/
def entryAliasCopy (_input : Ptr) : SolanaM Unit := fun s =>
  let s1 := s
  match writeOk _input s with
  | .ok () _ => (do
      let v ← loadU64 _input 0
      if v == 0xDEAD then pure () else SolanaM.fail 22) s1
  | .err c s' => .err c s'

/-- Type alias for the state, used to disguise the state type from a naive
    syntactic check that only looks for the literal name `SvmState`. -/
abbrev MyState := SvmState

/-- Helper whose state parameter is spelled through the `MyState` alias. -/
@[noinline] def writeViaAlias (p : Ptr) (st : MyState) : SvmStep Unit :=
  writeOk p st

/-- State-reusing repro 6: threads the state through the `MyState` alias and then
    continues from the pre-call state, exactly like `entryAfterOk`. -/
def entryTypeAlias (_input : Ptr) : SolanaM Unit := fun s =>
  let st : MyState := s
  match writeViaAlias _input st with
  | .ok () _ => (do
      let v ← loadU64 _input 0
      if v == 0xDEAD then pure () else SolanaM.fail 22) s
  | .err c s' => .err c s'

/-- State-reusing repro 7: a join point captures the outer state `s` after `s` was
    already consumed by `writeOk`, and jumping to it resumes from the stale state. -/
def entryJpCapture (input : Ptr) : SolanaM Unit := fun s =>
  let finish (tag : UInt64) : SvmStep Unit :=
    (do
      let v ← loadU64 input 0
      if v == tag then pure () else SolanaM.fail 22) s
  match writeOk input s with
  | .ok () _ => finish 0xDEAD
  | .err c _ => if c == 1 then finish 0xBEEF else .err c s

/-- State-reusing repro 8: mutates the real state, then discards it and reads from
    a freshly fabricated `SvmState.empty`, silently rolling back the write. -/
def entryFabricate (_input : Ptr) : SolanaM Unit := do
  storeU64 _input 0 0xDEAD
  fun _s => (do
    let v ← loadU64 _input 0
    if v == 0xDEAD then pure () else SolanaM.fail 22) SvmState.empty

/-- Helper used by `entryCasesDiscrReuse` to consume a scrutinized `SvmStep` a second time. -/
@[noinline] def unwrapStepCheck (p : Ptr) (step : SvmStep Unit) : SvmStep Unit :=
  match step with
  | .ok () s => (do
      let v ← loadU64 p 0
      if v == 0xDEAD then pure () else SolanaM.fail 22) s
  | .err c s => .err c s

/-- Audit PDD repro 9 (Critical 1): scrutinizes `step : SvmStep Unit`, uses the unpacked
    state `s1`, AND passes the scrutinized `step` again inside the arm. -/
def entryCasesDiscrReuse (input : Ptr) : SolanaM Unit := fun s =>
  let step := writeOk input s
  match step with
  | .ok () s1 =>
    match storeU64 input 0 0xBEEF s1 with
    | .ok () _ => unwrapStepCheck input step
    | .err c s2 => .err c s2
  | .err c s1 => .err c s1

/-- Non-reducible 9-deep type alias chain to test fuel-exhaustion fail-closed handling. -/
def Alias1 := SvmState
def Alias2 := Alias1
def Alias3 := Alias2
def Alias4 := Alias3
def Alias5 := Alias4
def Alias6 := Alias5
def Alias7 := Alias6
def Alias8 := Alias7
def Alias9 := Alias8

/-- Helper reusing state disguised behind 9 non-reducible `def` aliases. -/
@[noinline] def reuseDeepAlias (p : Ptr) (st : Alias9) : SvmStep Unit :=
  match writeOk p st with
  | .ok () _ => (do
      let v ← loadU64 p 0
      if v == 0xDEAD then pure () else SolanaM.fail 22) st
  | .err c s' => .err c s'

/-- Audit PDD repro 10 (Critical 2): 9-deep non-reducible alias chain must not bypass linearity. -/
def entryDeepAlias9 (input : Ptr) : SolanaM Unit := fun s =>
  reuseDeepAlias input s

/-- Helper taking a single product parameter containing TWO `SvmState` copies. -/
@[noinline] def usePairTwoStates (p : Ptr) (pair : SvmState × SvmState) : SvmStep Unit :=
  match pair with
  | (s1, s2) =>
    match writeOk p s1 with
    | .ok () _ => (do
        let v ← loadU64 p 0
        if v == 0xDEAD then pure () else SolanaM.fail 22) s2
    | .err c s' => .err c s'

/-- Audit PDD repro 11 (High 3): a single `SvmState × SvmState` parameter has multiplicity 2
    and must be rejected. -/
def entryPairTwoStates (input : Ptr) : SolanaM Unit := fun s =>
  usePairTwoStates input (s, s)

/-- Valid linear entrypoint: threads the state returned by each operation into the next
    (ordinary `do` sequencing, no state reuse). Must compile and certify. -/
def validLinear (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  let v ← loadU64 buf 0
  if v == 1 then pure () else SolanaM.fail 22

/-! ## Build-time `--certify` checks (`compileEntrypointCertified`)

    Every attack shape above must be REJECTED, and the rejection must be the
    `SvmState` single-use / fabrication gate (lean-svm#54), not some unrelated
    failure. The valid linear entrypoint must be ACCEPTED and satisfy the full
    certificate chain. -/

section CertifyChecks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let attacks : List (Name × String) := [
    (``entrypoint, "try/catch handler resumes from the pre-try state"),
    (``entryAfterErr, "continuation after .err resumes from the pre-call state"),
    (``entryAfterOk, "continuation after .ok resumes from the pre-call state"),
    (``entryProdWrap, "state wrapped in a product and extracted twice"),
    (``entryAliasCopy, "state aliased with let s1 := s and used twice"),
    (``entryTypeAlias, "state disguised behind the MyState type alias"),
    (``entryJpCapture, "join point captures the outer state after it was used"),
    (``entryFabricate, "fresh SvmState.empty fabricated after mutating the real state"),
    (``entryCasesDiscrReuse, "cases arm reuses scrutinized SvmStep after unpacking its state"),
    (``entryDeepAlias9, "9-deep non-reducible def alias chain reuses SvmState"),
    (``entryPairTwoStates, "helper takes SvmState x SvmState parameter of multiplicity 2")]
  for (n, why) in attacks do
    match LeanSVM.Compiler.compileEntrypointCertified env n with
    | .ok _ =>
      throwError s!"REGRESSION (lean-svm#54, {why}): {n} unexpectedly passed --certify!"
    | .error e =>
      if (e.splitOn "SvmState").length <= 1 then
        throwError s!"REGRESSION (lean-svm#54, {why}): {n} rejected for the wrong reason: {e}"
  match LeanSVM.Compiler.compileEntrypointCertified env ``validLinear with
  | .error e =>
    throwError s!"REGRESSION (lean-svm#54): validLinear failed --certify: {e}"
  | .ok res =>
    unless res.lowerValid && res.optValid && res.refinementValid do
      throwError "REGRESSION (lean-svm#54): validLinear did not satisfy \
        lowerValid ∧ optValid ∧ refinementValid"

end CertifyChecks

end Examples.Issue54Regression
