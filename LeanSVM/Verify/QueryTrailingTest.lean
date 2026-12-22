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
open LeanSVM.Verify.VerifiedHandler (VerifiedHandler AccountSpec prefixIndex guardedRead checkSpecs checkDistinct)

namespace LeanSVM.Verify.QueryTrailingTest

/-- The market named at `table[0]` belongs to the program and has at least 16 bytes. -/
def marketSpec : AccountSpec (Option (Fin 2)) :=
  { owner := .program, minSize := 16, errOwner := 9, errSize := 10, errLamports := 12 }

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
  let b ← findTrailing (.field 0 32) 7 8 marketSpec (word none 8)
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

/-! A whole handler: the price of the market named in the table is written into the table. -/

@[inline] def record : VerifiedHandler (Fin 2) 0 UInt64 Unit where
  target := 0
  specs := [(0, { writable := true, owner := .program, minSize := 80 })]
  read := priceQ
  compute _ _ := pure ()
  fields price _ _ := Writes.put 72 price Writes.nil
  event _ _ _ := ⟨0, 0, 0, 0, 0⟩

theorem record_safe : record.toUpdate.Safe := by
  refine record.safe (.head _) rfl rfl fun x price _ _ _ _ _ _ _ f hf => ?_
  simp only [record, Writes.put, Writes.nil, List.mem_singleton] at hf
  subst hf
  change 72 + 8 ≤ 80
  decide

theorem record_bounded : record.toUpdate.Bounded := by
  refine record.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [record, List.mem_singleton] at hp
    subst hp
    exact ⟨trivial, trivial⟩
  have table := sat _ (.head _)
  refine ⟨table.fits (by decide) (by decide), fun e _ => ?_⟩
  refine ⟨AccountSpec.check_bounded none marketSpec ⟨trivial, trivial⟩ _, fun _ ok => ?_⟩
  have market := (AccountSpec.check_eval_ok_iff none marketSpec _).mp ok
  exact ⟨market.fits (by decide) (by decide), fun _ _ =>
    ⟨table.fits (off := 64) (w := 8) (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

def recordEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat [record, priceQ, marketSpec, VerifiedHandler.entryTrailing, VerifiedHandler.run,
      VerifiedHandler.toUpdate, guardedRead, checkSpecs, checkDistinct, Update.run, withPrefixTrailing,
      findTrailing, withTrailing, Cursor.extend, AccountSpec.check, Writes.put, Writes.nil]
    (record.entryTrailing (Pure.pure 0) 1 input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``recordEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "recordEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] recordEntry: insns={res.insnCount}"
  | .error err => throwError "recordEntry does not certify: {err}"

theorem recordEntry_eq (input : Ptr) : recordEntry input = record.entryTrailing (Pure.pure 0) 1 input := rfl

section Chain

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (b : TxSlotBundle c ms sg ix pid ms.length) (hn : 2 ≤ ms.length)
  (full : ∀ j : Fin 2, b.nonDup (prefixIndex 2 hn j) = true) (sp : UInt64)
include full

theorem recordEntry_verified :
    let x := trailingInputs c ms sg ix pid (prefixIndex 2 hn) 2
    HandlerContract.Verified (record.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      (recordEntry ACC_MEM_LO) (TxCommitFrame.dirtyData b [prefixIndex 2 hn 0])
      (record.toUpdate.Written x 0 (b.dataPtr (prefixIndex 2 hn 0)) b.sPre) := by
  rw [show recordEntry ACC_MEM_LO = record.entryTrailing (Pure.pure 0) 1 ACC_MEM_LO from funext
    fun _ => congrFun (recordEntry_eq _) _]
  exact record.verify_trailing record_safe record_bounded b hn full 1 sp 0 (TxForward.fwd_of_eq rfl)

/-- The key the table names. -/
def named (c : Chain) (table : Pubkey) : Pubkey := byteArrayReadPubkey (c.acctOrEmpty table).data 0

/-- After a successful run: an account after the two declared ones has the key named in the table, belongs to
the program, holds lamports, and its price is at least the floor in the table. All facts are about the accounts
before. -/
theorem recordEntry_sound {t : SvmState} (ok : recordEntry ACC_MEM_LO { b.sPre with stackSp := sp } = .ok () t) :
    let table := ms[0].key
    ∃ j : Fin ms.length, 2 ≤ j.val ∧ ms[j].key = named c table ∧
      (c.acctOrEmpty ms[j].key).owner = pid ∧ (c.acctOrEmpty ms[j].key).lamports ≠ 0 ∧
      16 ≤ (c.acctOrEmpty ms[j].key).data.size ∧
      byteArrayReadU64 (c.acctOrEmpty table).data 64 ≤ byteArrayReadU64 (c.acctOrEmpty ms[j].key).data 8 := by
  intro table
  obtain ⟨_, _, price, read⟩ := record.accepted (recordEntry_verified b hn full sp) ok
  change (findEval _ 7 8 _).bind _ = .ok price at read
  obtain ⟨e, found, read⟩ := succeeds_bind.mp read
  obtain ⟨mem, key, _⟩ := findEval_ok found
  change e ∈ trailingEntries c ms sg 2 at mem
  obtain ⟨j, after, rfl⟩ := mem_trailingEntries mem
  obtain ⟨⟨⟩, checked, read⟩ := query_bind.mp read
  have market := (AccountSpec.check_eval_ok_iff none marketSpec _).mp checked
  obtain ⟨p, hp, read⟩ := query_bind.mp read
  obtain ⟨floor, hf, read⟩ := query_bind.mp read
  obtain ⟨⟨⟩, enough, _⟩ := query_bind.mp read
  cases hp
  cases hf
  refine ⟨j, after, key, market.owner, market.lamports rfl, u64_le_ofNat_le (a := 16) (market.minSize (by decide)), ?_⟩
  change (if decide (_ ≥ _) = true then Except.ok () else Except.error (11 : UInt64)) = .ok () at enough
  exact of_decide_eq_true (succeeds_test.mp enough).1

/-- Without such an account after the declared two, the run fails. -/
theorem recordEntry_refuses (absent : ∀ j : Fin ms.length, 2 ≤ j.val → ms[j].key ≠ named c ms[0].key) :
    ∃ e t, recordEntry ACC_MEM_LO { b.sPre with stackSp := sp } = .err e t := by
  cases run : recordEntry ACC_MEM_LO { b.sPre with stackSp := sp } with
  | err e t => exact ⟨e, t, rfl⟩
  | ok _ t =>
    obtain ⟨j, after, key, _⟩ := recordEntry_sound b hn full sp run
    exact absurd key (absent j after)

end Chain

/-! One successful and one refused run on concrete accounts. -/

private def kP : Pubkey := ⟨9, 0, 0, 0⟩

private def bytes (size : Nat) (words : List (Nat × UInt64)) : ByteArray :=
  words.foldl (fun b p => (List.range 8).foldl (fun b i => b.set! (p.1 + i) (p.2 >>> (8 * i).toUInt64).toUInt8) b)
    ⟨Array.replicate size 0⟩

/-- `kA` is the table and names `kC` with floor 3; `kC` has the price 5; `kB` is any other account. -/
private def chain (marketLamports : UInt64 := 1) : Chain :=
  { accts := fun k =>
      if k = kA then some { key := k, lamports := 1, owner := kP, data := bytes 80 [(0, 3), (64, 3)] }
      else if k = kC then some { key := k, lamports := marketLamports, owner := kP, data := bytes 16 [(8, 5)] }
      else none
    keysConsistent := fun k a found => by
      split at found
      · cases found; rfl
      · split at found
        · cases found; rfl
        · cases found }

private def tx (market : Pubkey) : List TxAccMeta := [⟨kA, true⟩, ⟨kB, false⟩, ⟨market, false⟩]

/-- The error of a run, `none` if it succeeded. -/
private def ran (market : Pubkey) (marketLamports : UInt64 := 1) : Option UInt64 :=
  match recordEntry ACC_MEM_LO (serializeTx (chain marketLamports) (tx market) [] ⟨#[]⟩ kP) with
  | .ok _ _ => none
  | .err e _ => some e

/-- The run succeeds and the table holds the price where it held zero. -/
theorem record_runs :
    ran kC = none ∧ byteArrayReadU64 (chain.acctOrEmpty kA).data 72 = 0 ∧
    byteArrayReadU64 ((executeChainTxn chain kP (fun p s => recordEntry p s) (tx kC) []
      ⟨#[]⟩).acctOrEmpty kA).data 72 = 5 := by
  decide +kernel

/-- With another account in the market's place it is refused. -/
theorem record_refused_run : ran ⟨4, 0, 0, 0⟩ = some 7 := by decide +kernel

/-- The market with everything right but no lamports is refused by the account check. -/
theorem record_refused_empty : ran kC 0 = some 12 := by decide +kernel

end LeanSVM.Verify.QueryTrailingTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.QueryTrailingTest."
