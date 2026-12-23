import LeanSVM.Verify.HandlerReads
import LeanSVM.Verify.Simd0460Test
import LeanSVM.Verify.StepHandler
import LeanSVM.Verify.TransactionHandlerSignedTest

/-!
`Handler.behind_ignored` on real transactions, for a handler that wants the second word of an account. `careful` asks
for 16 bytes first. It refuses an account of 8 bytes and goes on with one of 16, whatever is behind the data.
`careless` does not ask. On 8 bytes it decides by bytes that are not the account's, so it has no `Bounded` theorem.

At the end: the handlers that `signedEntry`, `entryPda` and a loop run, for every transaction.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerReadsTest
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Svm.WitnessKit LeanSVM.Verify.Simd0460 LeanSVM.Verify.Simd0460Test

def wants : AccountSpec (Fin 1) :=
  { writable := true, owner := .program, minSize := 16, errSize := Err.accountDataTooSmall }

/-- Clears the second word if it is below 1000, else refuses with 7. -/
def careful : Handler 1 (Fin 1) 0 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, wants)]
  read := word 0 8
  compute := fun v _ => Scalar.require (decide (v < 1000)) 7
  fields := fun _ _ _ _ => Writes.put 8 0 Writes.nil
  event := fun v slot _ => ⟨1, v, slot, 0, 0⟩

/-- The same without a look at the account. -/
def careless : Handler 1 (Fin 1) 0 UInt64 Unit := { careful with specs := [] }

theorem bounded : careful.toUpdateN.Bounded := by
  refine careful.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · cases List.mem_singleton.mp hp
    exact ⟨trivial, trivial⟩
  · exact (sat _ (List.Mem.head _)).fits (off := 8) (w := 8) (by decide) (by decide)

abbrev Tx : Type := TxSlotBundle shortChain writableMetas [] ByteArray.empty testProgId writableMetas.length
def tx : Tx := shortBundle

private theorem one : 1 ≤ writableMetas.length := Nat.le_refl 1

/-- The account in the transaction. -/
def cursor : Query.Cursor (Fin 1) := trailingCursor tx (prefixIndex 1 one) 1

private theorem size8 : shortData8.size = 8 := by decide

private theorem acct : shortChain.acctOrEmpty testAccKey = mkAcct testProgId shortData8 := by
  unfold Chain.acctOrEmpty shortChain mkSingleChain
  rw [mkChain_lookup]
  simp [mkAcct]

private theorem decided (slot : UInt64) :
    careful.decision (trailingInputs shortChain writableMetas [] ByteArray.empty testProgId
      (prefixIndex 1 one) 1) slot = .error Err.accountDataTooSmall := by
  have wr : metaIsWritable [{ key := testAccKey, isWritable := true }] testAccKey = true := by decide
  have pos : (16 : UInt64) > 0 := by decide
  unfold Handler.decision
  simp only [VerifiedHandlerN.toUpdateN, guardedRead, checkSpecs, checkDistinct, AccountSpec.check, careful, wants,
    Bind.bind, Query.bind, Query.writable, Query.same, Query.size, Query.check, Query.pure, Query.requireLamports,
    Query.lamports, Query.Key.get, trailingInputs, Query.inputs, prefixIndex, writableMetas, Except.bind, Pure.pure]
  simp [wr, pos, acct, mkAcct, size8]

/-- Refused for its size, whatever is behind the 8 bytes. -/
theorem careful_refuses (slot : UInt64) {t : SvmState}
    (same : MemStackOr tx.sPre t (BehindData shortChain writableMetas [])) :
    careful.run (pure slot) cursor t = .err Err.accountDataTooSmall t := by
  have run := (careful.behind_ignored bounded) tx one (fun _ => rfl) slot same
  rw [decided] at run
  exact run

abbrev LongTx : Type := TxSlotBundle fullChain writableMetas [] ByteArray.empty testProgId writableMetas.length
def longTx : LongTx := fullBundle

/-- The account of 16 bytes in its transaction. -/
def longCursor : Query.Cursor (Fin 1) := trailingCursor longTx (prefixIndex 1 one) 1

private theorem accepted (slot : UInt64) :
    careful.decision (trailingInputs fullChain writableMetas [] ByteArray.empty testProgId
      (prefixIndex 1 one) 1) slot = .ok (42, ()) := by
  have acct : fullChain.acctOrEmpty testAccKey = mkAcct testProgId fullData16 := by
    unfold Chain.acctOrEmpty fullChain mkSingleChain
    rw [mkChain_lookup]
    simp [mkAcct]
  have size : fullData16.size = 16 := by decide
  have word_ : byteArrayReadU64 fullData16 8 = 42 := by decide
  have wr : metaIsWritable [{ key := testAccKey, isWritable := true }] testAccKey = true := by decide
  have pos : (16 : UInt64) > 0 := by decide
  unfold Handler.decision
  simp only [VerifiedHandlerN.toUpdateN, guardedRead, checkSpecs, checkDistinct, AccountSpec.check, careful, wants,
    Bind.bind, Query.bind, Query.writable, Query.same, Query.size, Query.check, Query.pure, Query.requireLamports,
    Query.lamports, Query.Key.get, trailingInputs, Query.inputs, prefixIndex, writableMetas, Except.bind, Pure.pure]
  simp [wr, pos, acct, mkAcct, size, word_, Query.word, Scalar.require, Except.pure]

/-- Carried out with the 42 of the account, whatever is behind the 16 bytes. -/
theorem careful_goes_on (slot : UInt64) {t : SvmState}
    (same : MemStackOr longTx.sPre t (BehindData fullChain writableMetas [])) :
    careful.run (pure slot) longCursor t = careful.carryOut slot longCursor (42, ()) t := by
  have run := (careful.behind_ignored bounded) longTx one (fun _ => rfl) slot same
  rw [accepted] at run
  exact run

/-- The transaction with `0xAA` behind the 8 bytes. -/
def rubbish : SvmState := poisonSlotGrowthReserve tx.sPre (tx.dataPtr 0) 8 (fun _ => 0xAA)

theorem rubbish_same : MemStackOr tx.sPre rubbish (BehindData shortChain writableMetas []) := by
  intro a clean
  refine poisonSlotGrowthReserve_eq_outside _ _ _ _ fun inside => clean (.inr ⟨⟨0, by decide⟩, rfl, ?_⟩)
  have size : (shortChain.acctOrEmpty
      (writableMetas[(⟨0, by decide⟩ : Fin writableMetas.length)]).key).data.size = 8 := by
    change (shortChain.acctOrEmpty testAccKey).data.size = 8
    rw [acct, mkAcct, size8]
  have at_ : (tx.dataPtr 0).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs shortChain writableMetas []) 0).toNat + 88 := by
    change (AccountView.dataPtr (accPtr ACC_MEM_LO _ 0)).toNat = _
    unfold AccountView.dataPtr accPtr
    decide
  rw [size, ← at_]
  exact inside

private theorem goes_on (slot : UInt64) (found : UInt64 × Unit) (t : SvmState) :
    ∃ u, careless.carryOut slot cursor found t = .ok () u := ⟨_, rfl⟩

private theorem careless_run (slot v : UInt64) {t : SvmState}
    (load : loadU64 (AccountView.dataPtr (cursor.slot 0)) 8 t = .ok v t) :
    careless.run (pure slot) cursor t =
      if decide (v < 1000) then careless.carryOut slot cursor (v, ()) t else .err 7 t := by
  have enough : decide (cursor.ix.len ≥ 0) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  have read : careless.toUpdateN.read.run cursor t = .ok v t := by
    simp only [VerifiedHandlerN.toUpdateN, careless, careful, guardedRead, checkSpecs, checkDistinct, Bind.bind,
      Query.bind, Pure.pure, Query.pure, SolanaM.bind, SolanaM.pure, word]
    exact load
  have computed : (careless.compute v slot).run = SolanaM.require (decide (v < 1000)) 7 := rfl
  unfold Handler.run
  change SolanaM.bind _ _ t = _
  simp only [SolanaM.bind, SolanaM.require, enough, ite_true, Bind.bind, Pure.pure, SolanaM.pure, read, computed]
  cases same : decide (v < 1000) with
  | true => rfl
  | false => rfl

/-- `careless` goes on with zeros behind the data and refuses with `0xAA` there. -/
theorem careless_differs (slot : UInt64) :
    (∃ s, careless.run (pure slot) cursor tx.sPre = .ok () s) ∧
      careless.run (pure slot) cursor rubbish = .err 7 rubbish := by
  obtain ⟨_, _, clean, dirty⟩ := poison_growth_reserve_distinguishes_guarded_vs_raw
  constructor
  · rw [careless_run slot 0 (t := tx.sPre) clean]
    exact goes_on ..
  · rw [careless_run slot 0xAAAAAAAAAAAAAAAA (t := rubbish) dirty]
    rfl

/-- So `behind_ignored` needs its premise, and `careless` cannot have it. -/
theorem careless_not_bounded : ¬ careless.toUpdateN.Bounded := by
  intro bounded
  obtain ⟨⟨s, clean⟩, dirty⟩ := careless_differs 0
  have zeros := (careless.behind_ignored bounded) tx one (fun _ => rfl) 0 (MemStackOr.refl tx.sPre _)
  have others := (careless.behind_ignored bounded) tx one (fun _ => rfl) 0 rubbish_same
  change careless.run (pure 0) cursor _ = _ at zeros others
  rw [dirty] at others
  split at others
  · next refused =>
    rw [refused, clean] at zeros
    cases zeros
  · next found _ =>
    obtain ⟨_, done⟩ := goes_on 0 found rubbish
    cases others.trans done

section Forms
open LeanSVM.Verify.TransactionHandlerSignedTest LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt

/-- What `signedEntry` runs for `startEpoch`: the reward pool of `TransactionHandlerSignedTest` with its signed call.
The theorem `bounded` of the handler without the call is enough. -/
def startEpochRun (signer : PdaSigner (Fin 5)) (now : UInt64) : Handler 1 (Fin 5) 1 UInt64 Unit :=
  { startEpoch now with
    after := fun a slot b p => if a != 0 then sendRewards.toAfterSigned signer a slot b p else pure () }

theorem startEpoch_runs (input : Ptr) :
    Handler.signedEntry authority startEpoch sendRewards (fun due _ _ => due != 0) (input := input) =
      Handler.entryPda authority startEpochRun (input := input) := rfl

theorem startEpoch_ignores (signer : PdaSigner (Fin 5)) (now : UInt64) :
    (startEpochRun signer now).IgnoresBehind :=
  (startEpoch now).behind_ignored (TransactionHandlerSignedTest.bounded now) _

/-- A handler with a loop is a `Handler`: its checks, not the steps of the loop. -/
example {n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler 1 (Fin n) len α β) (l : StepHandler.Loop n α)
    (slot : UInt64) (bounded : (StepHandler.withLoop h l slot).toUpdateN.Bounded) :
    (StepHandler.withLoop h l slot).IgnoresBehind :=
  (StepHandler.withLoop h l slot).behind_ignored bounded

end Forms

end LeanSVM.Verify.HandlerReadsTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerReadsTest."
