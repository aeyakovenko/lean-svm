import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.Hygiene

/-!
A functional transaction model for fixed-size accounts. A handler builds a contract from
its decoded inputs. Guards concern the entry snapshot. Sequential effects and child
contracts share a working database. Only the outer commit removes drained accounts.
-/
namespace LeanSVM.Verify.HandlerContract

abbrev AccountDb := Pubkey → ChainAcct

structure Scope where
  program : Pubkey
  metas : List TxAccMeta
  signers : List Pubkey

/-- Each child signer must either be inherited or authorized by the invoking program.
    The call site proves the latter from its actual signer seeds. -/
def Scope.grants (parent child : Scope) (pda : Pubkey → Pubkey → Prop) : Prop :=
  (∀ k, metaIsWritable child.metas k = true → metaIsWritable parent.metas k = true) ∧
  ∀ k ∈ child.signers, k ∈ parent.signers ∨ pda parent.program k

inductive Contract where
  | require (condition : Bool)
  | signed (key : Pubkey)
  | store (key : Pubkey) (offset : Nat) (bytes : List UInt8)
  | transfer (src dst : Pubkey) (amount : UInt64)
  | seq (first second : Contract)
  | invoke (child : Scope) (body : Contract)

def patch (data : ByteArray) (offset : Nat) (bytes : List UInt8) : ByteArray :=
  ⟨Array.ofFn fun i : Fin data.size =>
    if offset ≤ i.val then bytes[i.val - offset]?.getD data[i.val] else data[i.val]⟩

@[simp] theorem patch_size (a : ByteArray) (i : Nat) (v : List UInt8) :
    (patch a i v).size = a.size := by simp only [patch, ByteArray.size, Array.size_ofFn]

theorem patch_byte {a : ByteArray} {i j : Nat} {v : List UInt8} (h : j < a.size) :
    byteArrayRead (patch a i v) j =
      if i ≤ j then v[j - i]?.getD a[j] else a[j] := by
  rw [byteArrayRead, dite_eq_left (by simpa using h)]
  change (Array.ofFn _)[j]'_ = _
  exact Array.getElem_ofFn _

namespace Contract

/-- The effects are evaluated only on a successful transaction. -/
def apply : Contract → AccountDb → AccountDb
  | .require _, db | .signed _, db => db
  | .store k i bytes, db => fun x =>
    if x = k then { db x with data := patch (db x).data i bytes } else db x
  | .transfer src dst amount, db => fun x =>
    if x = src then { db x with lamports := (db x).lamports - amount }
    else if x = dst then { db x with lamports := (db x).lamports + amount } else db x
  | .seq a b, db => b.apply (a.apply db)
  | .invoke _ body, db => body.apply db

def Enabled (pda : Pubkey → Pubkey → Prop) : Contract → Scope → AccountDb → Prop
  | .require b, _, _ => b = true
  | .signed k, s, _ => k ∈ s.signers
  | .store k i bytes, s, db =>
    metaIsWritable s.metas k = true ∧ (db k).owner = s.program ∧ i + bytes.length ≤ (db k).data.size
  | .transfer src dst amount, s, db =>
    src ≠ dst ∧ metaIsWritable s.metas src = true ∧ metaIsWritable s.metas dst = true ∧
    (db src).owner = s.program ∧ amount ≤ (db src).lamports ∧
    (db dst).lamports.toNat + amount.toNat < 2 ^ 64
  | .seq a b, s, db => a.Enabled pda s db ∧ b.Enabled pda s (a.apply db)
  | .invoke child body, s, db => s.grants child pda ∧ body.Enabled pda child db

variable {a b : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb} {k : Pubkey}

theorem metadata (a : Contract) (db : AccountDb) (k : Pubkey) :
    (a.apply db k).key = (db k).key ∧ (a.apply db k).owner = (db k).owner ∧
    (a.apply db k).executable = (db k).executable ∧ (a.apply db k).data.size = (db k).data.size := by
  induction a generalizing db with
  | seq a b ha hb =>
    obtain ⟨ka, oa, ea, da⟩ := ha db
    obtain ⟨kb, ob, eb, db'⟩ := hb (a.apply db)
    exact ⟨kb.trans ka, ob.trans oa, eb.trans ea, db'.trans da⟩
  | invoke _ _ h => exact h db
  | store | transfer =>
    simp only [apply]
    repeat' first | split | simp
  | _ => simp [apply]

theorem readOnly (ok : a.Enabled pda s db) (ro : metaIsWritable s.metas k = false) :
    a.apply db k = db k := by
  induction a generalizing s db with
  | store x i v =>
    have ne : k ≠ x := fun e => Bool.noConfusion (ro.symm.trans (e.symm ▸ ok.1))
    simp [apply, ne]
  | transfer x y n =>
    have nx : k ≠ x := fun e => Bool.noConfusion (ro.symm.trans (e.symm ▸ ok.2.1))
    have ny : k ≠ y := fun e => Bool.noConfusion (ro.symm.trans (e.symm ▸ ok.2.2.1))
    simp [apply, nx, ny]
  | seq _ _ ha hb => exact (hb ok.2 ro).trans (ha ok.1 ro)
  | invoke child _ h =>
    exact h ok.2 (Bool.eq_false_iff.mpr fun hw => Bool.noConfusion (ro.symm.trans (ok.1.1 k hw)))
  | _ => rfl

/-- No contract in this subtree runs as the protected program. Recursive invocations
    of the protected program require their own proof. -/
def Foreign (owner : Pubkey) : Contract → Pubkey → Prop
  | .seq a b, pid => a.Foreign owner pid ∧ b.Foreign owner pid
  | .invoke child body, _ => body.Foreign owner child.program
  | _, pid => pid ≠ owner

/-- A foreign call can credit a protected account. Its data stays fixed and its balance
    cannot decrease. This includes every descendant call, subject to non-reentry. -/
theorem foreign_frame (ok : a.Enabled pda s db) (other : a.Foreign (db k).owner s.program) :
    (a.apply db k).data = (db k).data ∧ (db k).lamports.toNat ≤ (a.apply db k).lamports.toNat := by
  induction a generalizing s db with
  | store x i v =>
    have ne : k ≠ x := fun e => other ((e.symm ▸ ok.2.1 : (db k).owner = s.program).symm)
    simp [apply, ne]
  | transfer src dst amount =>
    have ne : k ≠ src := fun e => other ((e.symm ▸ ok.2.2.2.1 : (db k).owner = s.program).symm)
    by_cases dest : k = dst
    · subst dst
      simp [apply, ne, UInt64.toNat_add, Nat.mod_eq_of_lt ok.2.2.2.2.2]
    · simp [apply, ne, dest]
  | seq a b ha hb =>
    have far : b.Foreign (a.apply db k).owner s.program := (a.metadata db k).2.1.symm ▸ other.2
    obtain ⟨data, lam⟩ := ha ok.1 other.1
    obtain ⟨data', lam'⟩ := hb ok.2 far
    exact ⟨data'.trans data, Nat.le_trans lam lam'⟩
  | invoke _ _ h => exact h ok.2 other
  | _ => exact ⟨rfl, Nat.le_refl _⟩

theorem foreign_data (ok : a.Enabled pda s db) (other : a.Foreign (db k).owner s.program) :
    (a.apply db k).data = (db k).data := (foreign_frame ok other).1

/-- The byte footprint includes writes in nested calls. -/
def Writes (k : Pubkey) (j : Nat) : Contract → Prop
  | .store x i v => k = x ∧ i ≤ j ∧ j < i + v.length
  | .seq a b => a.Writes k j ∨ b.Writes k j
  | .invoke _ body => body.Writes k j
  | _ => False

theorem frame {j : Nat} (clean : ¬ a.Writes k j) (db : AccountDb) :
    byteArrayRead (a.apply db k).data j = byteArrayRead (db k).data j := by
  induction a generalizing db with
  | seq _ _ ha hb =>
    exact (hb (fun w => clean (.inr w)) _).trans (ha (fun w => clean (.inl w)) _)
  | invoke _ _ h => exact h clean db
  | transfer =>
    simp only [apply]
    repeat' first | split | rfl
  | store x i v =>
    by_cases e : k = x
    · simp only [apply, ite_eq_left e]
      by_cases hj : j < (db k).data.size
      · rw [patch_byte hj, byteArrayRead, dite_eq_left hj]
        split
        · have miss : v.length ≤ j - i := by
            have : i + v.length ≤ j := Nat.le_of_not_lt fun h => clean ⟨e, ‹i ≤ j›, h⟩
            omega
          rw [List.getElem?_eq_none miss]
          rfl
        · rfl
      · simp [byteArrayRead, hj]
    · simp [apply, e]
  | _ => rfl

/-- Closing an account moves its entire balance without intermediate deletion. -/
def close (db : AccountDb) (src dst : Pubkey) : Contract :=
  .transfer src dst (db src).lamports

theorem close_balance {dst : Pubkey} (ok : (close db k dst).Enabled pda s db) :
    ((close db k dst).apply db k).lamports = 0 ∧
    ((close db k dst).apply db dst).lamports.toNat = (db dst).lamports.toNat + (db k).lamports.toNat := by
  simp [close, apply, Ne.symm ok.1, UInt64.toNat_add, Nat.mod_eq_of_lt ok.2.2.2.2.2]

/-- Only the outermost transaction performs reaping. Read-only accounts keep their
    exact database entry, including absence. -/
def commit (a : Contract) (s : Scope) (c : Chain) (key : Pubkey) : Option ChainAcct :=
  let result := a.apply c.acctOrEmpty key
  if metaIsWritable s.metas key then
    if result.lamports == 0 then none else some result
  else c.accts key

theorem close_reaped {c : Chain} {dst : Pubkey} (ok : (close c.acctOrEmpty k dst).Enabled pda s c.acctOrEmpty) :
    (close c.acctOrEmpty k dst).commit s c k = none := by
  simp only [commit, ok.2.1, ite_true, (close_balance ok).1, BEq.rfl]

/-- Compare raw canonical slots with the working database *before* rent reaping.
    A duplicate can grant writability but cannot supply a second writeback. -/
def Encodes (c : Chain) (s : Scope) (db : AccountDb) (t : SvmState) : Prop :=
  let specs := txAccSpecs c s.metas s.signers
  ∀ j (hj : j < s.metas.length),
    let key := s.metas[j].key
    metaIsWritable s.metas key = true →
    (specs[j]'(txAccSpecs_length c s.metas s.signers ▸ hj)).isDup = false →
    readChainAcctFromSlot t key (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty key).executable = db key

variable {c : Chain} {t : SvmState}

/-- The serializer's canonical slot selection, privilege merging and deletion rule
    agree with the functional commit for every key, even for an absent account. -/
theorem commit_eq (bytes : Encodes c s (a.apply c.acctOrEmpty) t) :
    (commitTx c s.metas s.signers t).accts = a.commit s c := by
  funext k
  cases w : metaIsWritable s.metas k with
  | false => simpa [commit, w] using commitTx_readOnly_eq c s.metas s.signers t w
  | true =>
    obtain ⟨j, hj, rfl, nd, eq⟩ := commitTx_writable_slot c s.metas s.signers t w
    dsimp only at eq
    rw [bytes j hj w nd] at eq
    simpa only [commit, w, ite_true] using eq

/-- Local validation checks both outcomes. Success must realize all effects in raw
    memory. Failure is permitted only if the contract is disabled. -/
inductive Validates (a : Contract) (pda : Pubkey → Pubkey → Prop) (s : Scope) (c : Chain) :
    SvmStep Unit → Prop where
  | ok {t : SvmState} :
      a.Enabled pda s c.acctOrEmpty → Encodes c s (a.apply c.acctOrEmpty) t → Validates a pda s c (.ok () t)
  | err {e : UInt64} {t : SvmState} : ¬ a.Enabled pda s c.acctOrEmpty → Validates a pda s c (.err e t)

/-- Assemble a validator from guard necessity and a constructive execution proof. -/
theorem Validates.of_runs {r : SvmStep Unit}
    (required : ∀ t, r = .ok () t → a.Enabled pda s c.acctOrEmpty)
    (forward : a.Enabled pda s c.acctOrEmpty →
      ∃ t, r = .ok () t ∧ Encodes c s (a.apply c.acctOrEmpty) t) :
    a.Validates pda s c r := by
  cases r with
  | ok _ t =>
    have ok := required t rfl
    obtain ⟨_, eq, bytes⟩ := forward ok
    cases eq
    exact .ok ok bytes
  | err _ _ =>
    refine .err fun enabled => ?_
    obtain ⟨_, eq, _⟩ := forward enabled
    cases eq

/-- A validated enabled child cannot fail. The same lemma applies to a top-level handler. -/
theorem Validates.success {r : SvmStep Unit} (v : a.Validates pda s c r)
    (enabled : a.Enabled pda s c.acctOrEmpty) :
    ∃ t, r = .ok () t ∧ Encodes c s (a.apply c.acctOrEmpty) t := by
  cases v with
  | ok _ bytes => exact ⟨_, rfl, bytes⟩
  | err h => exact False.elim (h enabled)

/-- Observable transaction result including rollback. No successful execution or
    post-state property is assumed by the application contract. -/
def Outcome (a : Contract) (pda : Pubkey → Pubkey → Prop) (s : Scope) (c : Chain)
    (success : Bool) (accounts : Pubkey → Option ChainAcct) : Prop :=
  (success = true ↔ a.Enabled pda s c.acctOrEmpty) ∧
  accounts = if success then a.commit s c else c.accts

def succeeded : SvmStep Unit → Bool
  | .ok _ _ => true
  | .err _ _ => false

theorem refines {prog : Ptr → SolanaM Unit} {ix : ByteArray}
    (v : a.Validates pda s c (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program))) :
    a.Outcome pda s c (succeeded (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program)))
      (executeChainTxn c s.program prog s.metas s.signers ix).accts := by
  dsimp only [executeChainTxn]
  generalize prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program) = result at v ⊢
  cases v with
  | ok en bytes => exact ⟨iff_of_true rfl en, commit_eq bytes⟩
  | err h => exact ⟨iff_of_false Bool.false_ne_true h, rfl⟩

/-- Committed ownership boundary. A foreign program can neither erase a live account
    of the protected owner nor create a nonempty account in that owner's name. -/
structure Protects (owner : Pubkey) (c : Chain) (result : Pubkey → Option ChainAcct) : Prop where
  keep : ∀ k old, c.accts k = some old → old.owner = owner →
    ∃ balance, result k = some { old with lamports := balance }
  source : ∀ k new, result k = some new → new.owner = owner → new.data ≠ ByteArray.empty →
    ∃ old balance, c.accts k = some old ∧ new = { old with lamports := balance }

private theorem protected_lookup {owner : Pubkey} (ok : a.Enabled pda s c.acctOrEmpty)
    (other : a.Foreign owner s.program) (owns : (c.acctOrEmpty k).owner = owner) :
    let result := a.apply c.acctOrEmpty k
    result = { c.acctOrEmpty k with lamports := result.lamports } ∧
    (c.acctOrEmpty k).lamports.toNat ≤ result.lamports.toNat := by
  obtain ⟨data, credit⟩ := foreign_frame ok (owns.symm ▸ other)
  obtain ⟨key, own, exe, _⟩ := a.metadata c.acctOrEmpty k
  refine ⟨?_, credit⟩
  dsimp only
  rw [← data, ← key, ← own, ← exe]

variable {success : Bool} {result : Pubkey → Option ChainAcct}

/-- A key is unchanged or it is a writable slot of an enabled transaction. -/
theorem Outcome.lookup (step : a.Outcome pda s c success result) (k : Pubkey) :
    result k = c.accts k ∨
    (a.Enabled pda s c.acctOrEmpty ∧ metaIsWritable s.metas k = true ∧
      let r := a.apply c.acctOrEmpty k
      result k = if r.lamports == 0 then none else some r) := by
  obtain ⟨enabled, rfl⟩ := step
  by_cases write : success = true ∧ metaIsWritable s.metas k = true
  · exact .inr ⟨enabled.mp write.1, write.2, by simp only [commit, write.1, write.2, ite_true]⟩
  left
  unfold commit
  split
  · exact ite_eq_right (fun h => write ⟨‹_›, h⟩)
  · rfl

theorem Outcome.keep_credit {owner : Pubkey} (step : a.Outcome pda s c success result)
    (other : a.Foreign owner s.program)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (k : Pubkey) (old : ChainAcct) (found : c.accts k = some old) (owns : old.owner = owner) :
    ∃ lam, old.lamports.toNat ≤ lam.toNat ∧ result k = some { old with lamports := lam } := by
  rcases step.lookup k with keep | ⟨ok, wr, write⟩
  · exact ⟨old.lamports, Nat.le_refl _, keep.trans found⟩
  have pre : c.acctOrEmpty k = old := by simp [Chain.acctOrEmpty, found]
  obtain ⟨same, credit⟩ := protected_lookup (k := k) ok other (pre ▸ owns)
  rw [pre] at same credit
  have nz : (a.apply c.acctOrEmpty k).lamports ≠ 0 := by
    intro zero
    rw [zero] at credit
    exact live k wr _ found (UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero credit))
  simp only [beq_iff_eq, ite_eq_right nz] at write
  exact ⟨_, credit, write.trans (congrArg some same)⟩

theorem Outcome.protects {owner : Pubkey} (step : a.Outcome pda s c success result)
    (other : a.Foreign owner s.program)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Protects owner c result := by
  constructor
  · intro k old found owns
    obtain ⟨lam, _, keep⟩ := step.keep_credit other live k old found owns
    exact ⟨lam, keep⟩
  · intro k new found owns nonempty
    rcases step.lookup k with keep | ⟨ok, _, write⟩
    · exact ⟨new, new.lamports, keep.symm.trans found, rfl⟩
    rw [write] at found
    split at found
    · contradiction
    cases found
    have before := (a.metadata c.acctOrEmpty k).2.1.symm.trans owns
    have same := (protected_lookup ok other before).1
    cases h : c.accts k with
    | some old => exact ⟨old, _, rfl, by simpa [Chain.acctOrEmpty, h] using same⟩
    | none => exact False.elim (nonempty (by simpa [Chain.acctOrEmpty, h] using congrArg ChainAcct.data same))

end Contract
end LeanSVM.Verify.HandlerContract

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract."
