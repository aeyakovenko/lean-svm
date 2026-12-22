import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.QueryTrailingDecode

/-!
`Query.withTrailing` compiles and certifies (lean-svm#188): a table account names a market key, the market is
one of the trailing accounts.
-/

open LeanSVM LeanSVM.Input
open LeanSVM.Verify (Query)
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent (slot2)
open LeanSVM.Verify.VerifiedHandler (AccountSpec prefixIndex)

namespace LeanSVM.Verify.QueryTrailingTest

/-- The market named at `table[0]` belongs to the program and has 16 bytes. -/
def marketSpec : AccountSpec (Option (Fin 2)) := { owner := .program, minSize := 16, errOwner := 9, errSize := 10 }

/-- Its price is at least the number at `table[64]`. -/
@[inline] def priceQ : Query (Fin 2) 0 UInt64 :=
  findTrailing (.field 0 0) 7 8 marketSpec (do
    let price ← word none 8
    let floor ← word (some 0) 64
    check (price >= floor) 11
    return price)

/-- A second market, named at `table[32]`: its walk starts from the first trailing account again. -/
@[inline] def twoQ : Query (Fin 2) 0 (UInt64 × UInt64) := do
  let a ← priceQ
  let b ← withTrailing (.field 0 32) 7 8 (word none 8)
  return (a, b)

def trailingEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat [priceQ, twoQ, withPrefixTrailing, findTrailing, withTrailing, Cursor.extend,
    AccountSpec.check, marketSpec]
    (withPrefixTrailing 2 input 1 fun cur => do
      let (a, b) ← twoQ.run cur
      log64 a b 0 0 0)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``trailingEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "trailingEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] trailingEntry: insns={res.insnCount}"
  | .error err => throwError "trailingEntry does not certify: {err}"

/-! What the lookup returns: the account with the key, `7` if there is none, `8` at a repeated account. -/

private def kA : Pubkey := ⟨1, 0, 0, 0⟩
private def kB : Pubkey := ⟨2, 0, 0, 0⟩
private def kC : Pubkey := ⟨3, 0, 0, 0⟩

/-- Two declared accounts, then `kC`, then `kA` again. -/
private def metas : List TxAccMeta := [⟨kA, false⟩, ⟨kB, false⟩, ⟨kC, true⟩, ⟨kA, false⟩]

private def found (k : Pubkey) (ms : List TxAccMeta) : Except UInt64 (Pubkey × Bool) :=
  (findEval k 7 8 (trailingEntries { accts := fun _ => none } ms [] 2)).map fun e => (e.key, e.writable)

theorem found_hit : found kC metas = .ok (kC, true) := rfl
theorem found_missing : found kB (metas.take 3) = .error 7 := rfl
theorem found_repeated : found kB metas = .error 8 := rfl
theorem found_declared_again : found kA metas = .error 8 := rfl

/-! A staged handler: read a trailing market, write its price into the declared table. -/

@[inline] def record : Update (Fin 2) 0 UInt64 Unit where
  target := 0
  read := do
    check (← writable 0) 12
    check (← same (.owner 0) .program) 13
    check ((← size 0) >= 72) 14
    findTrailing (.field 0 0) 7 8 marketSpec (word none 8)
  compute _ _ := pure ()
  fields price _ _ := Writes.put 64 price Writes.nil
  event _ _ _ := ⟨0, 0, 0, 0, 0⟩

theorem record_safe : record.Safe := by
  intro x slot fs ok
  rw [Update.eval_ok] at ok
  obtain ⟨_, price, read, _, _, rfl⟩ := ok
  svm_query_ok [record] at read
  obtain ⟨wr, own, size, _⟩ := read
  refine ⟨wr, of_decide_eq_true own, fun f hf => ?_⟩
  simp only [record, Writes.put, Writes.nil, List.mem_singleton] at hf
  subst hf
  change 72 ≤ (x.acct 0).data.size
  exact u64_le_ofNat_le size

theorem record_bounded : record.Bounded := by
  intro x _
  have market (y : Inputs (Option (Fin 2))) :
      (marketSpec.check (l := 0) none >>= fun _ => word none 8).bounded y :=
    ⟨AccountSpec.check_bounded none marketSpec ⟨trivial, trivial⟩ y, fun _ ok =>
      ((AccountSpec.check_eval_ok_iff none marketSpec y).mp ok).fits (by decide) (by decide)⟩
  svm_query_bounds [record, findTrailing, withTrailing]
  exact (market _).2 _ (by assumption)

def recordEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat [record, Update.run, withPrefixTrailing, findTrailing, withTrailing, Cursor.extend,
      AccountSpec.check, marketSpec, Writes.put, Writes.nil]
    (withPrefixTrailing 2 input 1 fun cur => record.run (Pure.pure 0) cur)

theorem recordEntry_eq (input : Ptr) :
    recordEntry input = withPrefixTrailing 2 input 1 fun cur => record.run (Pure.pure 0) cur := rfl

/-- On every serialized transaction whose first two accounts are not repeats, the compiled entry does what
`record.model` says, on the accounts as they were: including the lookup among all further accounts. -/
theorem recordEntry_verified {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length) (hn : 2 ≤ ms.length)
    (full : ∀ j : Fin 2, b.nonDup (prefixIndex 2 hn j) = true) (sp : UInt64) :
    let index := prefixIndex 2 hn
    let x := trailingInputs c ms sg ix pid index 2
    HandlerContract.Verified (record.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      (recordEntry ACC_MEM_LO) (TxCommitFrame.dirtyData b [index 0])
      (record.Written x 0 (b.dataPtr (index 0)) b.sPre) :=
  record.verifyTrailing record_safe record_bounded b _ full 2 hn sp 0 (prog := recordEntry ACC_MEM_LO)
    (TxForward.fwd_of_eq rfl)
    (by
      rw [recordEntry_eq]
      exact withPrefixTrailing_run 2 1 (fun cur => record.run (Pure.pure 0) cur) b (b.validInput.atStack sp) hn full)

end LeanSVM.Verify.QueryTrailingTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.QueryTrailingTest."
