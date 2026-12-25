import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.TransactionDsl

/-!
# Records that every transaction keeps (`lean-svm#196`)

A `Record` is an account of the program with a given size, lamports, and a property `P` of its data. An entry point
`EntryKeeps` it if every successful run does. Then all transactions keep it (`Transactions.keeps_record`): other
programs, the removal of empty accounts and the passing of time are dealt with here. An entry point with several
handlers is put together by `dispatchRows_keeps`, and for a DSL handler only the step about the program is left.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

variable {d : Deployment} {c c' : Chain} {pid key : Pubkey} {size : Nat} {P : Nat → ByteArray → Prop}
  {allowed : List TxAccMeta → List Pubkey → ByteArray → Prop}

/-- `key` is an account of `pid` with this size, with lamports, whose data satisfies `P` at the current slot.
    `P` sees the data and the slot only: a promise about the number of lamports needs something else. -/
def Record (pid key : Pubkey) (size : Nat) (P : Nat → ByteArray → Prop) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = size ∧ a.lamports ≠ 0 ∧ P c.slot.toNat a.data

/-- Every successful run of the entry point `run` of `pid`, on accounts, signers and data that are `allowed`,
    keeps the record. -/
def EntryKeeps (pid key : Pubkey) (size : Nat) (P : Nat → ByteArray → Prop) (run : Ptr → SolanaM Unit)
    (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop := fun _ _ _ => True) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (st post : SvmState),
    Record pid key size P c → allowed ms sg ix → AgaveTxBounds c ms sg ix →
    st.mem = (serializeTx c ms sg ix pid).mem → st.stackSp = STACK_MEM_HI → st.slot = c.slot →
    st.cpiCalls = [] → run ACC_MEM_LO st = .ok () post → Record pid key size P (commitIx c ms sg post)

/-- `EntryKeeps` while something else is `known` of the chain before the instruction. -/
def EntryKeepsGiven (known : Chain → Prop) (pid key : Pubkey) (size : Nat) (P : Nat → ByteArray → Prop)
    (run : Ptr → SolanaM Unit)
    (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop := fun _ _ _ => True) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (st post : SvmState),
    known c → Record pid key size P c → allowed ms sg ix → AgaveTxBounds c ms sg ix →
    st.mem = (serializeTx c ms sg ix pid).mem → st.stackSp = STACK_MEM_HI → st.slot = c.slot →
    st.cpiCalls = [] → run ACC_MEM_LO st = .ok () post → Record pid key size P (commitIx c ms sg post)

theorem EntryKeepsGiven.entryKeeps {run : Ptr → SolanaM Unit}
    (keeps : EntryKeepsGiven (fun _ => True) pid key size P run allowed) : EntryKeeps pid key size P run allowed :=
  fun c ms sg ix st post => keeps c ms sg ix st post trivial

/-- What a handler step may use of `known`: the chain its accounts were read from has it. -/
def Known {ι : Type} (known : Chain → Prop) (x : Query.Inputs ι) (slot : UInt64) : Prop :=
  ∃ c, known c ∧ c.slot = slot ∧ ∀ i, x.acct i = c.acctOrEmpty (x.key i)

/-- An instruction of this program is `allowed`. Entries of other programs always are. -/
def TxEntry.Allowed (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop) : TxEntry → Prop
  | .ours ms sg ix _ => allowed ms sg ix
  | .other _ => True

theorem TxEntry.all_allowed (e : TxEntry) : e.Allowed (fun _ _ _ => True) := by
  cases e
  all_goals exact True.intro

/-- One entry keeps the record. -/
theorem EntryStep.keeps_record (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (keeps : EntryKeeps d.progId key size P d.entrypoint allowed) {e : TxEntry} (step : EntryStep d c e c')
    (ok : e.Allowed allowed) (record : Record d.progId key size P c) : Record d.progId key size P c' := by
  cases step with
  | ours _ _ bounds _ run _ _ =>
    exact keeps c _ _ _ _ _ record ok bounds (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl) run
  | other notOurs rules _ =>
    obtain ⟨a, get, own, sized, lam, holds⟩ := record
    obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
      rw [own]
      exact fun h => notOurs h.symm)
    refine ⟨_, get', own, sized, fun z => lam (UInt64.toNat_inj.mp ?_), later _ _ _ rules.slotMono holds⟩
    change lam' = 0 at z
    rw [z] at more
    exact Nat.le_zero.mp more

/-- If the entry point keeps the record, then so does every history in which each instruction of the program is
    `allowed`. `P` has to stay true as time passes. -/
theorem Transactions.keeps_record (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (keeps : EntryKeeps d.progId key size P d.entrypoint allowed) {history : List (List TxEntry)}
    (run : Transactions d c c' history) (start : Record d.progId key size P c)
    (ok : ∀ e ∈ history.flatten, e.Allowed allowed := by exact fun e _ => TxEntry.all_allowed e) :
    Record d.progId key size P c' := by
  refine Transactions.induct (d := d)
    (fun done x => (∀ e ∈ done, e.Allowed allowed) → Record d.progId key size P x)
    ?_ ?_ ?_ run (fun _ => start) ok
  · intro done s e s' kept step all
    exact step.keeps_record later keeps (all e (List.mem_append_right _ List.mem_cons_self))
      (kept fun x member => all x (List.mem_append_left _ member))
  · intro _ _ kept all
    obtain ⟨a, get, own, sized, lam, holds⟩ := kept all
    exact ⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, sized, lam, holds⟩
  · intro _ _ _ slot accts kept all
    obtain ⟨a, get, own, sized, lam, holds⟩ := kept all
    exact ⟨a, accts ▸ get, own, sized, lam, later _ _ _ slot holds⟩

/-! ### Several handlers -/

/-- Nothing to show for a handler that `allowed` never lets run. -/
theorem EntryKeeps.excluded {run : Ptr → SolanaM Unit} (never : ∀ ms sg ix, allowed ms sg ix → False) :
    EntryKeeps pid key size P run allowed :=
  fun _ ms sg ix _ _ _ ok => (never ms sg ix ok).elim

/-- When a dispatch table succeeds on an instruction with a first data byte, the row with that tag ran. -/
theorem dispatchRows_row {rows : CheckedDispatch.OpcodeRows} {bad : UInt64} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (run : CheckedDispatch.dispatchRows rows bad ACC_MEM_LO st = .ok () post)
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    0 < ix.size ∧ ∃ handler, (byteArrayRead ix 0, handler) ∈ rows ∧ handler ACC_MEM_LO st = .ok () post := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  obtain ⟨long, chosen⟩ := DispatchFrameTactic.dispatch_opcode_peel
    (body := fun _ _ _ _ op => CheckedDispatch.selectOp rows bad op ACC_MEM_LO) valid run
  have short := bounds.2.2
  have nonEmpty : 0 < ix.size := by
    refine Nat.pos_of_ne_zero fun none => ?_
    rw [none] at long
    exact absurd long (by decide)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) = byteArrayRead ix 0 := by
    have h := serializeTx_ix_byte c ms sg ix pid short nonEmpty
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at h
    exact (congrFun same _).trans h
  rw [byte] at chosen
  exact ⟨nonEmpty, (CheckedDispatch.selectOp_iff unique).mp chosen⟩

/-- An entry point that routes on the first data byte keeps the record if every handler does. Each handler may
    use that the first byte is its tag. -/
theorem dispatchRows_keeps (rows : CheckedDispatch.OpcodeRows) (bad : UInt64)
    (each : ∀ row ∈ rows, EntryKeeps pid key size P row.2
      (fun ms sg ix => allowed ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = row.1))
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    EntryKeeps pid key size P (CheckedDispatch.dispatchRows rows bad) allowed := by
  intro c ms sg ix st post record ok bounds same stack now none run
  obtain ⟨nonEmpty, handler, member, done⟩ := dispatchRows_row bounds same run unique
  exact each _ member c ms sg ix st post record ⟨ok, nonEmpty, rfl⟩ bounds same stack now none done

/-! ### What the DSL handlers leave to the author -/

/-- The data of `a` after the words `fields` are written into it. -/
def afterWrites (a : ChainAcct) (fields : Contract.Words) : ByteArray :=
  ((Contract.words Pubkey.zero fields).apply (fun _ => a) Pubkey.zero).data

theorem words_apply_at (k k' : Pubkey) (fs : Contract.Words) (db db' : AccountDb) (same : db k = db' k') :
    (Contract.words k fs).apply db k = (Contract.words k' fs).apply db' k' := by
  induction fs generalizing db db' with
  | nil => exact same
  | cons f rest ih =>
    refine ih _ _ ?_
    simp only [Contract.apply, ↓reduceIte, same]

/-! ### Handlers with `k` written accounts -/

theorem contractNGo_data :
    ∀ (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) (acc : Contract) (db : AccountDb),
    (∀ i j : Fin k, i ≠ j → ks i ≠ ks j) → ∀ i : Fin k,
    ((DslMultiWrite.contractNGo k ks fs acc).apply db (ks i)).data = afterWrites (acc.apply db (ks i)) (fs i)
  | 0, _, _, _, _, _, i => i.elim0
  | k + 1, ks, fs, acc, db, distinct, i => by
    dsimp only [DslMultiWrite.contractNGo]
    induction i using Fin.cases with
    | zero =>
      rw [DslMultiWrite.contractNGo_other k (fun i => ks i.succ) (fun i => fs i.succ) _ db
        fun j => distinct 0 j.succ (Fin.succ_ne_zero j).symm]
      exact congrArg ChainAcct.data (words_apply_at (ks 0) Pubkey.zero (fs 0) (acc.apply db)
        (fun _ => acc.apply db (ks 0)) rfl)
    | succ i =>
      rw [contractNGo_data k (fun i => ks i.succ) (fun i => fs i.succ) _ db
        (fun a b ne => distinct a.succ b.succ fun e => ne (Fin.succ_inj.mp e)) i]
      exact congrArg (fun a => afterWrites a (fs i.succ))
        (Contract.words_other (ks 0) (ks i.succ) (fs 0) (acc.apply db) (distinct i.succ 0 (Fin.succ_ne_zero i)))

theorem contractNGo_lamports (x : Pubkey) :
    ∀ (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) (acc : Contract) (db : AccountDb),
    ((DslMultiWrite.contractNGo k ks fs acc).apply db x).lamports = (acc.apply db x).lamports
  | 0, _, _, _, _ => rfl
  | k + 1, ks, fs, acc, db => by
    dsimp only [DslMultiWrite.contractNGo]
    rw [contractNGo_lamports x k]
    exact Contract.words_lamports _ _ _ _

end LeanSVM.Verify
