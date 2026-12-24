import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslPdaGivenBump
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaStoredBump

`PdaCheck.storedBump`: the check for a hot path that cannot pay for the search (`lean-svm#137`). It takes the bump
from an account of the program:

```
Handler.entryPda (voteRecord.storedBump (holder := 1) (off := 8)) (fun _ => changeVote) (input := input)
```

**It proves less than `PdaCheck`.** The account is at a VALID address of the seeds, not at the one address: the same
seeds have a valid address for about half of all bumps, and the stored bump picks one of them. It is the one address
only if the search found the stored bump. The check cannot see that. The program must show it, as a fact about its
own accounts: it stores a bump only from `PdaCheck`, and no handler changes the byte later.

The theorems speak about `matchesPda`. A run accepts iff `matchesPda` holds AND the check is `bounded`: every seed and
the stored bump lie inside their account or the instruction. A run that is not `bounded` fails.
- `storedBump_matches_iff_valid`: what `matchesPda` means here.
- `matchesPda_of_storedBump`: if the search found the stored bump, the accepted account is at the canonical address,
  so `PdaCheck.unique` applies.
- `storedBump_of_matchesPda`: the account that `PdaCheck` accepts also matches here, once its bump is stored.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

namespace PdaCheck
variable {ι : Type}

/-- The account is at a valid address of the seeds, the one for `bump`. Other bumps can give other valid addresses. -/
def validFor (chk : PdaCheck ι) (bump : UInt8) (x : Query.Inputs ι) : Bool :=
  (chk.withBump (.const bump)).matchesPda x

/-- The bump stored in byte `off` of account `holder`. -/
def storedByte (holder : ι) (off : UInt64) (x : Query.Inputs ι) : UInt8 :=
  byteArrayRead (x.acct holder).data off.toNat

/-- Require `account` at a VALID address of the seeds, for the bump in byte `off` of `holder`, and `holder` to belong
    to the running program. This does not make the account unique for its seeds, see `matchesPda_of_storedBump`. -/
@[inline] def runStoredBump (chk : PdaCheck ι) (holder : ι) (off : UInt64) (p : Query.Cursor ι) : SolanaM UInt8 := do
  let bump ← (chk.withBump (.field holder off)).gate.run p
  let owned ← pubkeyEq (AccountView.ownerPtr (p.slot holder)) p.pid
  SolanaM.require owned chk.err
  return bump

private theorem runStoredBump_exec {l : Nat} (chk : PdaCheck ι) (holder : ι) (off : UInt64) {x : Query.Inputs ι}
    {p : Query.Cursor ι} {s : SvmState} (hDec : Query.Decodes l x p s)
    (hBnd : (chk.withBump (.field holder off)).bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : (chk.withBump (.field holder off)).ptrsAbove p s.stackSp)
    (hOwner : (PdaSeedItem.key (.owner holder)).ptrAbove p s.stackSp)
    (hPid : (PdaSeedItem.key .program).ptrAbove p s.stackSp) :
    ∃ s' : SvmState, chk.runStoredBump holder off p s =
        (if decide ((x.acct holder).owner = x.pid) && chk.validFor (storedByte holder off x) x
          then .ok (storedByte holder off x) s' else .err chk.err s') ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧ s'.stackSp = s.stackSp - 144 ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  obtain ⟨s', hRun, hFrame, hMeta, hSp, hAbove⟩ :=
    (chk.withBump (.field holder off)).gate.exec hDec hBnd hRoom hAlign hPtrs
  refine ⟨s', ?_, hFrame, hMeta, hSp, hAbove⟩
  have hKey : ∀ k : Query.Key ι, k.fits x → (PdaSeedItem.key k).ptrAbove p s.stackSp →
      readPubkey s' (k.ptr p) = k.get x := fun k hFit hAb =>
    (readPubkey_congr hAb.2 fun a ha _ => hAbove a (Nat.le_trans hAb.1 ha)).trans (hDec.key k hFit)
  have hEq : pubkeyEq (AccountView.ownerPtr (p.slot holder)) p.pid s' =
      .ok (decide ((x.acct holder).owner = x.pid)) s' := by
    refine (pubkeyEq_ok_iff ..).mpr ⟨?_, rfl⟩
    have h1 := hKey (.owner holder) trivial hOwner
    have h2 := hKey .program trivial hPid
    dsimp only [Query.Key.ptr, Query.Key.get] at h1 h2
    rw [h1, h2]
  have hRun' : (chk.withBump (.field holder off)).gate.run p s =
      if chk.validFor (storedByte holder off x) x then .ok (storedByte holder off x) s' else .err chk.err s' := hRun
  change SolanaM.bind ((chk.withBump (.field holder off)).gate.run p) (fun bump => do
    let owned ← pubkeyEq (AccountView.ownerPtr (p.slot holder)) p.pid
    SolanaM.require owned chk.err
    return bump) s = _
  unfold SolanaM.bind
  rw [hRun']
  cases chk.validFor (storedByte holder off x) x with
  | false =>
    rw [Bool.and_false]
    rfl
  | true =>
    simp only [↓reduceIte, Bind.bind, SolanaM.bind, hEq, Bool.and_true]
    cases decide ((x.acct holder).owner = x.pid) with
    | false => rfl
    | true => rfl

/-- Hot path only: the check with the bump in byte `off` of account `holder`, without the search. It accepts a VALID
    address, not the one address of the seeds. The program must show that it stores only bumps that `PdaCheck`
    found, then `matchesPda_of_storedBump` gives the one address. It rejects a `holder` of another program. -/
@[reducible, inline, dsl_unroll] def storedBump (chk : PdaCheck ι) (holder : ι) (off : UInt64) : PdaGate ι where
  run := chk.runStoredBump holder off
  matchesPda x := decide ((x.acct holder).owner = x.pid) && chk.validFor (storedByte holder off x) x
  bump := storedByte holder off
  key := .account chk.account
  seeds := chk.toPdaSeeds
  sound x h := (chk.withBump (.const (storedByte holder off x))).gate.sound x (Bool.and_eq_true_iff.mp h).2
  err := chk.err
  bounded := (chk.withBump (.field holder off)).bounded
  ptrsAbove p sp := (chk.withBump (.field holder off)).ptrsAbove p sp ∧
    (PdaSeedItem.key (.owner holder)).ptrAbove p sp ∧ (PdaSeedItem.key (ι := ι) .program).ptrAbove p sp
  exec := fun hDec hBnd hRoom hAlign hPtrs =>
    chk.runStoredBump_exec holder off hDec hBnd hRoom hAlign hPtrs.1 hPtrs.2.1 hPtrs.2.2
  oob_rejects := fun hDec hOob => by
    change SolanaM.bind ((chk.withBump (.field holder off)).gate.run _) _ _ = _
    unfold SolanaM.bind
    rw [(chk.withBump (.field holder off)).gate.oob_rejects hDec hOob]
  fits := (chk.withBump (.field holder off)).gate.fits
  quiet p := .step ((chk.withBump (.field holder off)).gate.quiet p) fun _ => .step (.pubkeyEq _ _) fun _ =>
    .step (.require _ _) fun _ => .pure _
  ptrsAbove_slots := fun b index full _ hSpHi _ _ hBnd => by
    have hKey := fun (k : Query.Key ι) hFit => slotCursor_keyPtr_above b index full k hFit
    exact ⟨(chk.withBump (.field holder off)).ptrsAbove_slotCursor b index full hSpHi hBnd,
      ⟨Nat.le_trans hSpHi (hKey (.owner holder) trivial).1, (hKey (.owner holder) trivial).2⟩,
      ⟨Nat.le_trans hSpHi (hKey .program trivial).1, (hKey .program trivial).2⟩⟩

/-- `validFor` in terms of the hash: the account key is the address that the runtime derives from the seeds, the bump
    and the program id, and that address is valid. -/
theorem validFor_iff (chk : PdaCheck ι) (bump : UInt8) (x : Query.Inputs ι) :
    chk.validFor bump x = true ↔
      Sha256.hash (chk.flatBytes x ++ [bump] ++ pubkeyToBytes (chk.prog.get x) ++ pdaMarkerBytes) =
        pubkeyToBytes (x.key chk.account) ∧
      Ed25519.isOffCurveBytes (pubkeyToBytes (x.key chk.account)) = true := by
  have hFlat : (chk.withBump (.const bump)).spec.flatBytes x = chk.flatBytes x ++ [bump] := rfl
  unfold validFor VerifiedPdaCheckExt.matchesPda
  rw [pdaMatchesBytes_eq_true_iff, PdaSeedSpecExt.flattenSeedBytes_seedList, hFlat]
  exact Iff.rfl

/-- What an accepted check says, without the search: the bump is stored in an account of the program, and `account` is a
    valid address for these seeds and this bump. It need not be the one address of the seeds. -/
theorem storedBump_says (chk : PdaCheck ι) (holder : ι) (off : UInt64) {x : Query.Inputs ι}
    (h : (chk.storedBump holder off).matchesPda x = true) :
    (x.acct holder).owner = x.pid ∧ IsProgramAddress (chk.flatBytes x) (byteArrayRead (x.acct holder).data off.toNat)
      (chk.prog.get x) (x.key chk.account) :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (chk.storedBump holder off).sound x h⟩

/-- What the check accepts, if it is `bounded`: `holder` belongs to the program, and `account` is at a valid address of
    the seeds, the one for the stored bump. -/
theorem storedBump_matches_iff_valid (chk : PdaCheck ι) (holder : ι) (off : UInt64) (x : Query.Inputs ι) :
    (chk.storedBump holder off).matchesPda x = true ↔
      (x.acct holder).owner = x.pid ∧ chk.validFor (storedByte holder off x) x = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- If the search finds `bump`, the valid address for `bump` is the canonical address, and only that. -/
theorem validFor_iff_matchesPda (chk : PdaCheck ι) {bump : UInt8} {x : Query.Inputs ι}
    (hFound : (chk.canonical x).map Prod.snd = some bump) :
    chk.validFor bump x = true ↔ chk.matchesPda x = true := by
  rw [validFor_iff, matchesPda_iff]
  unfold PdaCheck.bump
  rw [hFound]
  unfold PdaSeeds.canonical at hFound ⊢
  cases hF : tryFindPda (chk.flatBytes x) (pubkeyToBytes (chk.prog.get x)) with
  | none =>
    rw [hF] at hFound
    cases hFound
  | some found =>
    obtain ⟨address, b⟩ := found
    rw [hF] at hFound
    obtain rfl : b = bump := Option.some.inj hFound
    have hSpec := tryFindPda_some_spec _ _ hF
    rw [← hSpec.2.2.1]
    exact ⟨fun h => congrArg (fun a => some (a, b)) h.1, fun h =>
      have hKey : address = pubkeyToBytes (x.key chk.account) := congrArg Prod.fst (Option.some.inj h)
      ⟨hKey, hKey ▸ hSpec.2.2.2.2.1⟩⟩

/-- **From valid to canonical.** If the search finds the stored bump, the account that the check accepts is at the
    canonical address. -/
theorem matchesPda_of_storedBump (chk : PdaCheck ι) {holder : ι} {off : UInt64} {x : Query.Inputs ι}
    (hFound : (chk.canonical x).map Prod.snd = some (storedByte holder off x))
    (h : (chk.storedBump holder off).matchesPda x = true) : chk.matchesPda x = true :=
  (chk.validFor_iff_matchesPda hFound).mp ((chk.storedBump_matches_iff_valid holder off x).mp h).2

/-- The account that `PdaCheck` accepts also matches with its bump stored in an account of the program. The run needs
    `bounded` in addition: the stored byte must exist. -/
theorem storedBump_of_matchesPda (chk : PdaCheck ι) {holder : ι} {off : UInt64} {x : Query.Inputs ι}
    (hOwner : (x.acct holder).owner = x.pid) (hStored : storedByte holder off x = chk.bump x)
    (h : chk.matchesPda x = true) : (chk.storedBump holder off).matchesPda x = true := by
  refine (chk.storedBump_matches_iff_valid holder off x).mpr ⟨hOwner, ?_⟩
  have hFound := congrArg (Option.map Prod.snd) (chk.matchesPda_iff x |>.mp h)
  rw [hStored]
  exact (chk.validFor_iff_matchesPda hFound).mpr h

end PdaCheck

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
