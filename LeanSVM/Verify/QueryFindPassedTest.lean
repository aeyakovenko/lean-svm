import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.QueryFindPassed

/-!
`Query.findPassed` by owner and field, inside a lookup by address: for each of eight positions, its market, then the
price record of that market. Account 0 is the vault and names the oracle program, account 1 holds the positions.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.QueryFindPassedTest
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslLoop LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query (withPrefixTrailing findPassed TrailEntry findOwnedEval word check requireLamports)

@[inline, dsl_unroll] def positions {ι : Type} (acct : ι) : SlotTable ι := .mk' acct 64 128 8

def marketSpec : AccountSpec (Option (Fin 2)) := { owner := .program, minSize := 512 }

/-- The lookup compares the owner, so `spec` does not name it, and the handler asks for lamports itself. -/
def priceSpec : AccountSpec (Option (Option (Fin 2))) := { minSize := 128 }

/-- An open position was refreshed at slot 7, and so was the price of its market, which is at least the market's floor.
In the inner query the price record is `none` and the market `some none`. -/
@[inline] def fresh (i : Fin 8) : Query (Fin 2) 0 Unit := do
  let active ← (positions (1 : Fin 2)).byte i 40
  if active != 0 then
    check ((← (positions (1 : Fin 2)).word i 32) == 7) 20
    findPassed (.key ((positions (1 : Fin 2)).key i 0)) 21 22 marketSpec do
      let floor ← word none 96
      findPassed (.field (.field (some 0) 0) 8 (.field none 64) 128) 23 24 priceSpec do
        requireLamports none 26
        let price ← word none 48
        let slot ← word none 56
        check (slot == 7 && price >= floor) 25
  else Pure.pure ()

def freshEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat [fresh, marketSpec, priceSpec]
    (withPrefixTrailing 2 input 1 fun cur => ((positions (1 : Fin 2)).allSlots fresh).run cur)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``freshEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "freshEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] freshEntry: insns={res.insnCount}"
  | .error err => throwError "freshEntry does not certify: {err}"

/-! What the lookup returns: an account of another owner or with too few bytes is skipped, `23` if there is none, `24`
at a repeated account. -/

private def oracle : Pubkey := ⟨7, 0, 0, 0⟩
private def value : Pubkey := ⟨5, 0, 0, 0⟩

private def record (k : UInt64) (owner : Pubkey) (size : Nat) (first : UInt8 := 5) (dup : Bool := false) : TrailEntry :=
  let key : Pubkey := ⟨k, 0, 0, 0⟩
  ⟨key, { key, lamports := 1, owner, data := ⟨(Array.replicate size 0).set! 8 first⟩ }, false, false, dup⟩

/-- The number in the address found, or the error. -/
private def found (es : List TrailEntry) : UInt64 ⊕ UInt64 :=
  match findOwnedEval oracle value 8 128 23 24 es with
  | .ok e => .inl e.key.w0
  | .error err => .inr err

private def good : TrailEntry := record 1 oracle 128
private def otherOwner : TrailEntry := record 2 ⟨8, 0, 0, 0⟩ 128
private def short : TrailEntry := record 3 oracle 127
private def otherValue : TrailEntry := record 4 oracle 128 6
private def again : TrailEntry := record 1 oracle 128 5 true

theorem others_skipped : found [otherOwner, short, otherValue, good] = .inl 1 := by decide +kernel
theorem none_missing : found [otherOwner, short, otherValue] = .inr 23 := by decide +kernel
theorem first_of_two : found [good, record 9 oracle 128] = .inl 1 := by decide +kernel
theorem repeated_refused : found [again, good] = .inr 24 := by decide +kernel
theorem repeated_after : found [good, again] = .inl 1 := by decide +kernel

end LeanSVM.Verify.QueryFindPassedTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.QueryFindPassedTest."
