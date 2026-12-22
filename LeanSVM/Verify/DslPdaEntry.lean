import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslPdaExt
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaEntry

Entry point for a handler behind an address check (`lean-svm#137`):

```
def castVoteEntry (input : Ptr) : SolanaM Unit :=
  pda_entry voteRecord (fun bump => (castVote bump).run noClock) input
```

`pda_entry` unrolls `entryWithPda` for the compiler, like `dsl_entry` does for a handler alone. The check must be a
named definition, a `PdaCheck` or a `VerifiedPdaCheckExt`, that spells out its fields: a check built from the fields
of another definition is not unrolled, and the compiler rejects it.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslGenericEntry

/-- Parse the first `n` accounts, run the check, then the handler with the bump of the checked address. -/
@[inline] def entryWithPda {n : Nat} (chk : PdaGate (Fin n)) (body : UInt8 → Query.Cursor (Fin n) → SolanaM Unit)
    (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  runWithPda chk body cur

/-- On a serialized transaction, `entryWithPda` is the check and the handler on its account slots. This is the
    `route` argument of `verifySlots_withPdaExt`. -/
theorem entryWithPda_route {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (chk : PdaGate (Fin n)) (body : UInt8 → Query.Cursor (Fin n) → SolanaM Unit) (dupErr sp : UInt64)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) :
    entryWithPda chk body ACC_MEM_LO dupErr { b.sPre with stackSp := sp } =
      runWithPda chk body (Query.slotCursor b (prefixIndex n hLen)) { b.sPre with stackSp := sp } := by
  unfold entryWithPda
  rw [CheckedDispatch.bind_ok
    (parsePrefixStrict_valid_mem (s := { b.sPre with stackSp := sp }) n dupErr b hLen hNd rfl)]

/-- `pda_entry check handler input`: `entryWithPda` as straight-line code. -/
macro "pda_entry " chk:ident body:term:max input:term:max : term =>
  `(unroll_entry [$chk, entryWithPda, runWithPda, PdaCheck.gate, PdaCheck.run, VerifiedPdaCheckExt.gate,
      VerifiedPdaCheckExt.run, requirePdaMatchesExt, PdaSeeds.requireFits, PdaSeeds.findUnchecked,
      PdaSeeds.writeTable,
      PdaSeedItem.account, PdaSeedItem.requireFits, PdaSeedItem.pair, PdaSeedItem.constVal, PdaBump.requireFits,
      PdaBump.ptr, PdaBump.constVal, PdaBump.read, requireKeyFits, requireSpanFits]
    (entryWithPda ($chk).gate $body $input))

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
