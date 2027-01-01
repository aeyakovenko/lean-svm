import LeanSVM.Verify.DslPdaAlsoRun
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaAlso

`PdaCheck.also`: two accounts, each at THE address of its own seeds (`lean-svm#301`). Use it when one address signs
and another one must be named in a record:

```
Handler.signedEntry (vaultAuthority.also voteRecord) startEpoch payOut (input := input)
```

It is a `PdaGate`, so it goes wherever one check goes, with the same conditions on the handler:
- **The first check signs.** The handler gets the bump of the first address, and `signer` can only sign for that one.
  To sign for the other, swap them: `voteRecord.also vaultAuthority`. Only the first must be an address of the running
  program.
- The two checks name two accounts of the handler. The same account twice does not compile. The same account of the
  transaction in both places is refused, as in every handler, before any search.
- Both checks fail with the same error. Two different errors do not compile.
- The bounds of all seeds are checked first. Then both searches run, and then both addresses are compared. So a wrong
  first address also costs both searches.

The cost is two searches, `1500 * (256 - bump)` compute units each (`DslPdaCanonical`). Both use the same 144 bytes of
stack. For a stored bump (`PdaCheck.storedBump`) there is no such form.
- `also_matches`, `also_says`: a run that is `bounded` accepts iff both keys are the canonical addresses.
- `also_same_seeds`: two checks with the same seeds and program never both accept two different keys.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

namespace PdaCheck
variable {ι : Type}

/-- Two addresses in front of one handler: `chk` and `other`, each found by its own search. The handler gets the bump
    of `chk`, and signs for that address only. -/
@[reducible, inline, dsl_unroll] def also (chk other : PdaCheck ι)
    (_apart : chk.account ≠ other.account := by decide) (_err : other.err = chk.err := by rfl) : PdaGate ι where
  run := chk.runAlso other
  matchesPda x := chk.matchesPda x && other.matchesPda x
  bump := chk.bump
  key := .account chk.account
  seeds := chk.toPdaSeeds
  sound x h := chk.gate.sound x (Bool.and_eq_true_iff.mp h).1
  err := chk.err
  bounded x := chk.bounded x ∧ other.bounded x
  ptrsAbove p sp := chk.ptrsAbove p sp ∧ other.ptrsAbove p sp
  exec := chk.runAlso_exec other
  oob_rejects := chk.runAlso_oob other
  fits := fun hBnd => ⟨hBnd.1, trivial⟩
  quiet := chk.runAlso_quiet other
  ptrsAbove_slots := fun b index full _ hSpHi rest entries hBnd =>
    ⟨chk.gate.ptrsAbove_slots b index full hSpHi rest entries hBnd.1,
      other.gate.ptrsAbove_slots b index full hSpHi rest entries hBnd.2⟩

/-- What `also` accepts: what both checks accept. -/
theorem also_matches (chk other : PdaCheck ι) (apart : chk.account ≠ other.account) (err : other.err = chk.err)
    (x : Query.Inputs ι) : (chk.also other apart err).matchesPda x = true ↔
      chk.matchesPda x = true ∧ other.matchesPda x = true :=
  Bool.and_eq_true_iff

/-- What an accepted check says: both keys are the canonical addresses of their seeds. -/
theorem also_says (chk other : PdaCheck ι) (apart : chk.account ≠ other.account) (err : other.err = chk.err)
    {x : Query.Inputs ι} (h : (chk.also other apart err).matchesPda x = true) :
    chk.canonical x = some (pubkeyToBytes (x.key chk.account), chk.bump x) ∧
      other.canonical x = some (pubkeyToBytes (x.key other.account), other.bump x) :=
  have both := (chk.also_matches other apart err x).mp h
  ⟨(chk.matchesPda_iff x).mp both.1, (other.matchesPda_iff x).mp both.2⟩

/-- Two checks of the same seeds and program ask for the same key twice. A handler refuses that: its accounts differ. -/
theorem also_same_seeds (chk other : PdaCheck ι) (apart : chk.account ≠ other.account) (err : other.err = chk.err)
    {x : Query.Inputs ι} (seeds : chk.flatBytes x = other.flatBytes x) (prog : chk.prog.get x = other.prog.get x)
    (h : (chk.also other apart err).matchesPda x = true) : x.key chk.account = x.key other.account :=
  have both := (chk.also_matches other apart err x).mp h
  chk.unique other seeds prog both.1 both.2

end PdaCheck

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
