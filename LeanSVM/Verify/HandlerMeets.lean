import LeanSVM.Verify.HandlerCloses
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.TransactionHandlerSignedWorks
import LeanSVM.Verify.TypedRecord

/-!
# What a declared handler asks, in the words of an attempt

`Attempt.met`: a successful call of a declared handler had the declared number of different accounts, met every spec,
and its reads and calculation succeeded on `d.inputs`. `Attempt.meets` is the converse, for a handler with no effects
after its writes. `met_closes` and `meets_closes` are the same for a handler that then closes an account. `d.inputs`
reads straight from the attempt, so `d.key i` and `d.c.acctOrEmpty (d.key i)` need no rewriting.

Each theorem about an entry point also has a form ending in `_routed`, which takes `Attempt.Routes` in place of the
dispatch table, for an entry point written by hand (`HandlerRouteTest`).

`spec_facts` turns the `specs` into `writable`, signature and `IsRecord`. `query_ok` turns `read.eval d.inputs = .ok v`
into the conditions of the handler's `check`s, in their order.

## How to use it, for a handler `H` with entry `h`, record `R`, and your sentence `Allowed`
1. Prove `theorem h_iff (d) : d.Meets (H d.c.slot) ↔ Allowed-without-the-run d`, from three equivalences.
2. Specs: `spec_facts [H, R.account, R.accountOf]` leaves writable, signature and `IsRecord`, one spec after another.
3. Reads: `simp only [H]`, then `query_ok [R.eval_q.f, R.q.k]`: `eval_q` for a field that is read, `R.q.k` for a key
   that is compared. Never `R.get_q.k`: a lemma proved by `rfl` rewrites inside `decide` and leaves its instance, and
   then no `decide` lemma applies.
4. The calculation: `Scalar.eval_ok_require` and the like. `ix_size_iff` reads a check of `ixLen`.
5. `ok → Allowed` is `d.met` and then `h_iff`; the converse is `h_iff` and then `d.meets`. For a handler that closes
   an account use `met_closes` and `meets_closes`, which also speak of the two balances.
6. For a call that hands further accounts on (`passed`) the row is `upTo n call.more`, and the theorems are
   `met_passed`, `meets_passed` and their `_signed` forms, stated on `MeetsPassed` and `Handler.PassedFits`.
   For a handler with one declared call use `met_calls` and `meets_calls`, or `met_signed` and `meets_signed` if the
   program signs it. `met_*` also gives `CallMade`: the call and the words written. `meets_*` asks for `CanCall` (what
   the instruction must grant) and `CalleeAccepts` (the called program accepts it), which stay premises of your theorem.
   `CalleeAccepts` includes that Solana itself would not fail the call, which the model does not check (see `Accepts`).
   Give `spec` and `when_` to the unsigned pair: an unconditional call does not fix `when_`. For a signed handler
   `Meets` is stated on `{ g now with }`; write the dispatch row out in full in `table`, as
   `exactly n (Handler.signedEntry ..)`, since matching it against a named row list times out; `authority.bounded`
   goes by `simp` with `Query.Key.fits`.
7. To say what the called program did, give `d.ran_with` to `accepted_call` or `accepted_signed`. Give them `n` as the
   handler has it: if the authority counts its accounts as `Fin 8` and the handler as `Claim.count`, the elaborator
   takes `8` and then times out comparing the two entry points.
8. A converse for a call always needs: the called program's account holds its address, what the call writes is passed
   writable and is no program, and `LamportsFit` if a record is closed after the call. None of these is a check of your
   handler, so none follows from `Allowed`: state each as a premise. `Examples/VaultWithdraw.lean` has all of them.
9. A handler that creates an account (`Handler.createEntry`) has `met_create` and `meets_create`: `HandlerMeetsCreate`.
10. A handler that ends with a token transfer (`SplTransferCall.run`) has `met_transfer` and `meets_transfer`:
   `HandlerMeetsTransfer`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslPdaExt

theorem Query.check_ok {ι : Type} {l : Nat} {x : Query.Inputs ι} {b : Bool} {e : UInt64} {u : Unit} :
    (Query.check b e : Query ι l Unit).eval x = .ok u ↔ b = true := by
  change (if b then Except.ok () else Except.error e) = .ok u ↔ _
  cases b <;> simp

-- Proved by `by exact`, not `:= rfl`: `simp` must rewrite inside `decide` together with its instance.
theorem Query.key_program {ι : Type} (x : Query.Inputs ι) : (Query.Key.program : Query.Key ι).get x = x.pid := by
  exact rfl
theorem Query.key_account {ι : Type} (x : Query.Inputs ι) (i : ι) : (Query.Key.account i).get x = x.key i := by
  exact rfl
theorem Query.key_owner {ι : Type} (x : Query.Inputs ι) (i : ι) : (Query.Key.owner i).get x = (x.acct i).owner := by
  exact rfl
theorem Query.key_field {ι : Type} (x : Query.Inputs ι) (i : ι) (o : UInt64) :
    (Query.Key.field i o).get x = byteArrayReadPubkey (x.acct i).data o.toNat := by
  exact rfl

/-- Take `read.eval x = .ok v` apart into the handler's conditions. Add the handler and its record getters.
    `Query.exists_unit` and not `exists_const`: for that one `simp` stores a theorem that the audit refuses. -/
macro "query_ok" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.ixLen, Query.lamports, Query.same,
    Query.byte, Query.u16, Query.tag, Query.word, Query.argByteAt, Query.argAt, Query.key_program,
    Query.key_account, Query.key_owner, Query.key_field, Except.ok.injEq, exists_eq_left,
    exists_eq_left', exists_and_left, Query.exists_unit, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    Bool.and_eq_true, bne_iff_ne, $defs,*] $(loc)?)

namespace Attempt
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n)

/-- What a handler reads of this attempt. -/
def inputs : Query.Inputs (Fin n) :=
  trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n

/-- What the declared handler `H` asks of the attempt. -/
structure Meets {k : Nat} {len : UInt64} {α β : Type} (H : Handler k (Fin n) len α β) : Prop where
  count : d.metas.length = n
  distinct : d.Distinct
  specs : ∀ p ∈ H.specs, p.2.Sat d.inputs p.1
  reads : ∃ v new, H.read.eval d.inputs = .ok v ∧ (H.compute v d.c.slot).eval = .ok new

theorem distinct_of_apart (count : d.metas.length = n) (apart : ∀ i j : Fin n, i ≠ j → d.key i ≠ d.key j) :
    d.Distinct := by
  unfold Attempt.Distinct
  refine List.pairwise_iff_getElem.mpr fun i j hi hj less same => ?_
  rw [List.length_map] at hi hj
  refine apart ⟨i, count ▸ hi⟩ ⟨j, count ▸ hj⟩ (fun e => Nat.ne_of_lt less (Fin.mk.inj e)) ?_
  rw [List.getElem_map, List.getElem_map] at same
  exact same

theorem apart_of_distinct (count : d.metas.length = n) (distinct : d.Distinct) {i j : Fin n} (ne : i ≠ j) :
    d.key i ≠ d.key j := by
  intro same
  have il : i.val < (d.metas.map (·.key)).length := by
    rw [List.length_map, count]
    exact i.isLt
  have jl : j.val < (d.metas.map (·.key)).length := by
    rw [List.length_map, count]
    exact j.isLt
  refine ne (Fin.ext ((List.Nodup.getElem_inj distinct (hi := il) (hj := jl)).mp ?_))
  rw [List.getElem_map, List.getElem_map]
  exact same

/-! ### How a call reaches its handler -/

/-- On every instruction whose first data byte is `op`, `entryPoint` does what `run` does. The theorems below that end
in `_routed` take this fact, so the entry point may be written in any way. A dispatch table gives it
(`Routes.of_rows`). -/
def Routes (entryPoint : Ptr → SolanaM Unit) (op : UInt8) (run : Ptr → SolanaM Unit) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (st : SvmState),
    AgaveTxBounds c ms sg ix → st.mem = (serializeTx c ms sg ix pid).mem → 0 < ix.size → byteArrayRead ix 0 = op →
      entryPoint ACC_MEM_LO st = run ACC_MEM_LO st

theorem Routes.of_rows {entryPoint run : Ptr → SolanaM Unit} {op : UInt8} {rows : CheckedDispatch.OpcodeRows}
    {bad : UInt64} (table : entryPoint = CheckedDispatch.dispatchRows rows bad) (member : (op, run) ∈ rows)
    (unique : (rows.map Prod.fst).Nodup := by decide) : Routes entryPoint op run :=
  fun _ _ _ _ _ st bounds same nonEmpty byte =>
    (congrFun (congrFun table ACC_MEM_LO) st).trans
      (Handler.dispatchRows_run_at bounds same nonEmpty (byte ▸ member) unique)

/-- A successful attempt ran what its first data byte routes to. -/
theorem ran_routed {run : Ptr → SolanaM Unit} (routed : Routes entryPoint op run) (ok : d.ok) :
    RanCalling run d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done, after,
    recorded⟩ := d.ran ok
  exact ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked,
    (routed _ _ _ _ _ st d.fits same d.opcode.1 d.opcode.2).symm.trans done, after, recorded⟩

/-- The same where the program starts. -/
theorem at_start {run : Ptr → SolanaM Unit} (routed : Routes entryPoint op run) :
    entryPoint ACC_MEM_LO d.start = run ACC_MEM_LO d.start :=
  routed _ _ _ _ _ d.start d.fits rfl d.opcode.1 d.opcode.2

variable {k : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
  {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}

/-- **A successful call met the handler.** -/
theorem met_routed (routed : Routes entryPoint op
      (CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (ok : d.ok)
    (fits : n < 2 ^ 64 := by decide) :
    d.Meets (h d.c.slot) := by
  have ran := d.ran_routed routed ok
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits ran fits
  obtain ⟨_, v, new, b, _, _, _, sat, read, computed, _, slots, _⟩ := Handler.ran h safe bound d.fits ran fits
  refine ⟨count, d.distinct_of_apart count fun i j ne same => ne ?_, sat, v, new, read, computed⟩
  have ni := (slots i).1
  have nj := (slots j).1
  exact Fin.ext (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex n d.enough i).isLt
    (prefixIndex n d.enough j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) same)

/-- `met_routed` behind a dispatch table. -/
theorem met (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (ok : d.ok)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.Meets (h d.c.slot)  :=
  d.met_routed h (Routes.of_rows table member unique) safe bound ok fits

/-- **A call that meets a handler without effects after its writes succeeds.** -/
theorem meets_routed (routed : Routes entryPoint op
      (CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ v new p, (h d.c.slot).after v d.c.slot new p = Pure.pure ())
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size) (met : d.Meets (h d.c.slot))
    (fits : n < 2 ^ 64 := by decide) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have prefixUnique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry h getClockSlot dupErr, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works h safe bound (dupErr := dupErr) dep (ms := d.metas) (sg := d.sg) (ix := d.ix)
    (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough prefixUnique long sat
    (fun p listed => d.apart_of_distinct count distinct (apart p listed)) read computed
    (fun s at_ => ⟨s, by rw [quiet]; rfl, at_.synced.1.endAccepted⟩)
  obtain ⟨_, _, _, post, _, _, _, run, -, -, -, -, -, accepted⟩ := works
  refine ⟨post, ?_, accepted⟩
  rw [d.at_start routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

/-- `meets_routed` behind a dispatch table. -/
theorem meets (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ v new p, (h d.c.slot).after v d.c.slot new p = Pure.pure ())
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size) (met : d.Meets (h d.c.slot))
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok  :=
  d.meets_routed h (Routes.of_rows table member unique) safe bound quiet apart long met fits

/-! ### A handler without a call -/

section Quiet
variable (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
  (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
  (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
  (quiet : ∀ v slot new p, (h d.c.slot).after v slot new p = Pure.pure ())

include table member safe bound quiet in
/-- What a successful call of a handler without a call did: the declared words, nothing else, and no call. The
instruction data has the declared length. -/
theorem quiet_did (ok : d.ok) (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    len.toNat ≤ d.ix.size ∧ d.calls = [] ∧ ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v →
      ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      WroteBut d.c d.committed d.pid
        (List.ofFn fun i => (d.key ((h d.c.slot).targets i), ((h d.c.slot).fields i v d.c.slot new).words)) [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Routes.of_rows table member unique) ok) fits
  obtain ⟨_, v, new, _, _, read, computed, _, none, wrote⟩ := Handler.ran_quiet h safe bound quiet d.fits ran fits
  refine ⟨?_, none, fun v' new' read' computed' => ?_⟩
  · obtain ⟨_, _, same, stack, now, _, silent, _, _, _, _, _, _, run, _, _⟩ := ran
    obtain ⟨_, _, _, long, _⟩ := Handler.ran_no_call h safe bound (fun v => quiet v _) d.fits same stack now
      silent run fits
    exact long
  · obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
    obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
    exact wrote

include table member safe bound quiet in
/-- **A call of a handler without a call succeeds exactly when it meets the handler** and its instruction data has the
declared length. -/
theorem quiet_iff (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (fits : n < 2 ^ 64 := by decide)
    (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok ↔ len.toNat ≤ d.ix.size ∧ d.Meets (h d.c.slot) :=
  ⟨fun ok => ⟨(d.quiet_did h table member safe bound quiet ok fits unique).1,
    d.met h table member safe bound ok fits unique⟩,
   fun ⟨long, met⟩ => d.meets h table member safe bound (fun v => quiet v _) apart long met fits unique⟩

end Quiet

/-- The handler's `check ((← ixLen) == k)`, as the length of the instruction data. -/
theorem ix_size_iff (k : Nat) (small : k < 2 ^ 64) : UInt64.ofNat d.ix.size = UInt64.ofNat k ↔ d.ix.size = k := by
  have bound : d.ix.size < 2 ^ 64 := by
    have := d.fits.2.2
    omega
  constructor
  · intro e
    have := congrArg UInt64.toNat e
    rwa [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt small] at this
  · rintro rfl
    rfl

/-- The spec of an account that only has to be writable or signed. -/
theorem sat_plain (i : Fin n) (spec : AccountSpec (Fin n)) (owner : spec.owner = .any) (magic : spec.magic = none)
    (tag : spec.tag = none) (exact_ : spec.exactSize = none) (least : spec.minSize = 0) :
    spec.Sat d.inputs i ↔
      (spec.writable = true → metaIsWritable d.metas (d.key i) = true) ∧ (spec.signer = true → d.key i ∈ d.sg) := by
  constructor
  · intro s
    exact ⟨s.writable, fun f => of_decide_eq_true (s.signer f)⟩
  · rintro ⟨writes, signs⟩
    refine ⟨writes, fun f => decide_eq_true (signs f), ?_, fun more => ?_, fun off v e => ?_, fun off v e => ?_,
      fun need => ?_, fun m e => ?_⟩
    · rw [owner]
      trivial
    · rw [least] at more
      exact absurd more (by decide)
    · rw [magic] at e
      cases e
    · rw [tag] at e
      cases e
    · rw [owner] at need
      cases need
    · rw [exact_] at e
      cases e

/-- The spec of an account of any owner that has at least this size and this tag. Its lamports are not checked. -/
theorem sat_sized (i : Fin n) (spec : AccountSpec (Fin n)) {marker : UInt32} (owner : spec.owner = .any)
    (magic : spec.magic = none) (tag : spec.tag = some (0, marker)) (exact_ : spec.exactSize = none) :
    spec.Sat d.inputs i ↔
      (spec.writable = true → metaIsWritable d.metas (d.key i) = true) ∧ (spec.signer = true → d.key i ∈ d.sg) ∧
      spec.minSize.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size ∧
      byteArrayReadU32 (d.c.acctOrEmpty (d.key i)).data 0 = marker := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : spec.minSize ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size ↔
      spec.minSize.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  constructor
  · intro s
    refine ⟨s.writable, fun f => of_decide_eq_true (s.signer f), ?_, s.tag 0 marker tag⟩
    by_cases more : 0 < spec.minSize
    · exact sized.mp (s.minSize more)
    · rw [UInt64.lt_iff_toNat_lt] at more
      exact Nat.le_trans (Nat.not_lt.mp more) (Nat.zero_le _)
  · rintro ⟨writes, signs, long, tagged⟩
    refine ⟨writes, fun f => decide_eq_true (signs f), ?_, fun _ => sized.mpr long, fun off v e => ?_,
      fun off v e => ?_, fun need => ?_, fun m e => ?_⟩
    · rw [owner]
      trivial
    · rw [magic] at e
      cases e
    · rw [tag] at e
      cases e
      exact tagged
    · rw [owner] at need
      cases need
    · rw [exact_] at e
      cases e

/-- The spec of a record of the program `core`, one of the accounts: at least this size, and this tag. -/
theorem sat_foreign (i core : Fin n) (w : Bool) (size : UInt64) (mark : UInt32) (e : UInt64) (some_ : 0 < size) :
    AccountSpec.Sat d.inputs i
      { writable := w, owner := .account core, minSize := size, tag := some (0, mark), errTag := e } ↔
      (w = true → metaIsWritable d.metas (d.key i) = true) ∧ (d.c.acctOrEmpty (d.key i)).lamports ≠ 0 ∧
      (d.c.acctOrEmpty (d.key i)).owner = d.key core ∧ size.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size ∧
      byteArrayReadU32 (d.c.acctOrEmpty (d.key i)).data 0 = mark := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size ↔
      size.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  constructor
  · exact fun s => ⟨s.writable, s.lamports rfl, s.owner, sized.mp (s.minSize some_), s.tag 0 mark rfl⟩
  · rintro ⟨writes, live, owned, long, tagged⟩
    refine ⟨writes, nofun, owned, fun _ => sized.mpr long, fun off v same => (nomatch same), fun off v same => ?_,
      fun _ => live, fun m same => (nomatch same)⟩
    cases same
    exact tagged

/-- The spec of a record: owned by the program, with lamports, this size and this tag. -/
theorem sat_record (i : Fin n) (spec : AccountSpec (Fin n)) {size : UInt64} {marker : UInt32}
    (owner : spec.owner = .program) (magic : spec.magic = none) (tag : spec.tag = some (0, marker))
    (exact_ : spec.exactSize = some size) (least : spec.minSize ≤ size) :
    spec.Sat d.inputs i ↔
      (spec.writable = true → metaIsWritable d.metas (d.key i) = true) ∧ (spec.signer = true → d.key i ∈ d.sg) ∧
      IsRecord (d.c.acctOrEmpty (d.key i)) d.pid size marker := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size = size ↔
      (d.c.acctOrEmpty (d.key i)).data.size = size.toNat := by
    constructor
    · intro e
      rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    · intro e
      rw [e, UInt64.ofNat_toNat]
  constructor
  · intro s
    have live := s.lamports (by rw [owner]; rfl)
    have owned := s.owner
    rw [owner] at owned
    refine ⟨s.writable, fun f => of_decide_eq_true (s.signer f), live, owned, sized.mp (s.exactSize size exact_), ?_⟩
    exact s.tag 0 marker tag
  · rintro ⟨writes, signs, live, owned, len, tagged⟩
    refine ⟨writes, fun f => decide_eq_true (signs f), ?_, fun _ => ?_, fun off v e => ?_, fun off v e => ?_,
      fun _ => live, fun m e => ?_⟩
    · rw [owner]
      exact owned
    · change spec.minSize ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size
      rw [sized.mpr len]
      exact least
    · rw [magic] at e
      cases e
    · rw [tag] at e
      cases e
      exact tagged
    · rw [exact_] at e
      cases e
      exact sized.mpr len

/-- Writing data changes no balance. -/
private theorem lamports_kept {c' : Chain} {writes : List (Pubkey × HandlerContract.Contract.Words)}
    (wrote : Wrote d.c c' d.pid writes) (there : ∀ p ∈ writes, ∃ a, d.c.accts p.1 = some a) (q : Pubkey) :
    (c'.acctOrEmpty q).lamports = (d.c.acctOrEmpty q).lamports := by
  by_cases listed : q ∈ writes.map Prod.fst
  · obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨a, get⟩ := there p member
    unfold Chain.acctOrEmpty
    rw [wrote.written p member a get, get]
  · rw [wrote.others q listed]

/-- The written accounts exist: the handler asks the program to own them. -/
private theorem targets_exist (owned : ∀ i, ∃ p ∈ (h d.c.slot).specs,
      p.1 = (h d.c.slot).targets i ∧ p.2.owner = .program)
    (sat : ∀ p ∈ (h d.c.slot).specs, p.2.Sat d.inputs p.1) {words : Fin k → HandlerContract.Contract.Words} :
    ∀ q ∈ List.ofFn fun i => (d.inputs.key ((h d.c.slot).targets i), words i), ∃ a, d.c.accts q.1 = some a := by
  intro q member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  obtain ⟨p, listed, is, program⟩ := owned i
  have s := sat p listed
  have live := s.lamports (by rw [program]; rfl)
  rw [is] at live
  change (d.c.acctOrEmpty (d.inputs.key ((h d.c.slot).targets i))).lamports ≠ 0 at live
  cases get : d.c.accts (d.inputs.key ((h d.c.slot).targets i)) with
  | none => exact absurd (by simp only [Chain.acctOrEmpty, get]) live
  | some a => exact ⟨a, rfl⟩

/-- **A successful call of a handler that then closes an account met the handler**, and the two balances fit. -/
theorem met_closes_routed (target : Fin k) (dest : Fin n) (routed : Routes entryPoint op
      (CheckedDispatch.exactly n
      (Handler.entry (fun now => (h now).closes target dest) getClockSlot dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (writableTarget : (h d.c.slot).Writable ((h d.c.slot).targets target))
    (writableDest : (h d.c.slot).Writable dest) (separate : (h d.c.slot).targets target ≠ dest)
    (quiet : ∀ v new p, (h d.c.slot).after v d.c.slot new p = Pure.pure ())
    (owned : ∀ i, ∃ p ∈ (h d.c.slot).specs, p.1 = (h d.c.slot).targets i ∧ p.2.owner = .program) (ok : d.ok)
    (fits : n < 2 ^ 64 := by decide) :
    d.Meets (h d.c.slot) ∧ (d.c.acctOrEmpty (d.key dest)).lamports.toNat +
      (d.c.acctOrEmpty (d.key ((h d.c.slot).targets target))).lamports.toNat < 2 ^ 64 := by
  have ran := d.ran_routed routed ok
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits ran fits
  obtain ⟨c₁, _, first, shut⟩ := Handler.ran_closes h target dest safe bound writableTarget writableDest separate
    d.fits ran fits
  obtain ⟨_, v, new, b, _, _, _, sat, read, computed, _, slots, _⟩ := Handler.ran h safe bound d.fits first fits
  refine ⟨⟨count, d.distinct_of_apart count fun i j ne same => ne ?_, sat, v, new, read, computed⟩, ?_⟩
  · have ni := (slots i).1
    have nj := (slots j).1
    exact Fin.ext (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex n d.enough i).isLt
      (prefixIndex n d.enough j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) same)
  · obtain ⟨_, v', new', _, before, done, _, sat', _, _, _, _, _, _, _, _, _, _, _, _, _, wrote, stepped, agree,
      _, _⟩ := Handler.ran h safe bound d.fits first fits
    rw [quiet] at stepped
    have unmoved : done = before := by
      cases stepped
      rfl
    have kept (q : Pubkey) : (c₁.acctOrEmpty q).lamports = (d.c.acctOrEmpty q).lamports := by
      have here : c₁.acctOrEmpty q = (commitIx d.c d.metas d.sg before).acctOrEmpty q := by
        unfold Chain.acctOrEmpty
        rw [agree q, unmoved]
      rw [here]
      exact d.lamports_kept wrote (d.targets_exist h owned sat') q
    have sum := shut.lamports
    rw [kept, kept] at sum
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq sum.symm) (UInt64.toNat_lt _)

/-- `met_closes_routed` behind a dispatch table. -/
theorem met_closes (target : Fin k) (dest : Fin n) (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.entry (fun now => (h now).closes target dest) getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (writableTarget : (h d.c.slot).Writable ((h d.c.slot).targets target))
    (writableDest : (h d.c.slot).Writable dest) (separate : (h d.c.slot).targets target ≠ dest)
    (quiet : ∀ v new p, (h d.c.slot).after v d.c.slot new p = Pure.pure ())
    (owned : ∀ i, ∃ p ∈ (h d.c.slot).specs, p.1 = (h d.c.slot).targets i ∧ p.2.owner = .program) (ok : d.ok)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.Meets (h d.c.slot) ∧ (d.c.acctOrEmpty (d.key dest)).lamports.toNat +
      (d.c.acctOrEmpty (d.key ((h d.c.slot).targets target))).lamports.toNat < 2 ^ 64  :=
  d.met_closes_routed h target dest (Routes.of_rows table member unique) safe bound writableTarget writableDest
    separate quiet owned ok fits

/-- **A call that meets the handler, with balances that fit, closes the account.** -/
theorem meets_closes_routed (target : Fin k) (dest : Fin n) (routed : Routes entryPoint op
      (CheckedDispatch.exactly n
      (Handler.entry (fun now => (h now).closes target dest) getClockSlot dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (writableTarget : (h d.c.slot).Writable ((h d.c.slot).targets target))
    (writableDest : (h d.c.slot).Writable dest) (separate : (h d.c.slot).targets target ≠ dest)
    (quiet : ∀ v new p, (h d.c.slot).after v d.c.slot new p = Pure.pure ())
    (owned : ∀ i, ∃ p ∈ (h d.c.slot).specs, p.1 = (h d.c.slot).targets i ∧ p.2.owner = .program)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size) (met : d.Meets (h d.c.slot))
    (room : (d.c.acctOrEmpty (d.key dest)).lamports.toNat +
      (d.c.acctOrEmpty (d.key ((h d.c.slot).targets target))).lamports.toNat < 2 ^ 64)
    (fits : n < 2 ^ 64 := by decide) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have prefixUnique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry h getClockSlot dupErr, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works h safe bound (dupErr := dupErr) dep (ms := d.metas) (sg := d.sg) (ix := d.ix)
    (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough prefixUnique long sat
    (fun p listed => d.apart_of_distinct count distinct (apart p listed)) read computed
    (fun s at_ => ⟨s, by rw [quiet]; rfl, at_.synced.1.endAccepted⟩)
  obtain ⟨before, done, _, post, atCall, after, _, run, rfl, _, agree, _, calls, accepted⟩ := works
  rw [quiet] at after
  have unmoved : done = before := by
    cases after
    rfl
  have kept (q : Pubkey) : ((commitIx d.c d.metas d.sg post).acctOrEmpty q).lamports =
      (d.c.acctOrEmpty q).lamports := by
    have here : (commitIx d.c d.metas d.sg post).acctOrEmpty q =
        (commitIx d.c d.metas d.sg before).acctOrEmpty q := by
      unfold Chain.acctOrEmpty
      rw [agree q, unmoved]
    rw [here]
    exact d.lamports_kept atCall.wrote (d.targets_exist h owned sat) q
  obtain ⟨post', run', -, accepted', -⟩ := Handler.works_closes (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix)
    (pid := d.pid) h target dest safe bound writableTarget writableDest separate (dupErr := dupErr) d.fits d.policy
    d.unlinked run d.enough (.inl ⟨calls.trans (unmoved ▸ atCall.calls), accepted⟩) (by
      intro x
      change ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key dest)).lamports.toNat +
        ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key ((h d.c.slot).targets target))).lamports.toNat < 2 ^ 64
      rw [kept, kept]
      exact room) fits
  refine ⟨post', ?_, accepted'⟩
  rw [d.at_start routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run'

/-- `meets_closes_routed` behind a dispatch table. -/
theorem meets_closes (target : Fin k) (dest : Fin n) (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.entry (fun now => (h now).closes target dest) getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (writableTarget : (h d.c.slot).Writable ((h d.c.slot).targets target))
    (writableDest : (h d.c.slot).Writable dest) (separate : (h d.c.slot).targets target ≠ dest)
    (quiet : ∀ v new p, (h d.c.slot).after v d.c.slot new p = Pure.pure ())
    (owned : ∀ i, ∃ p ∈ (h d.c.slot).specs, p.1 = (h d.c.slot).targets i ∧ p.2.owner = .program)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size) (met : d.Meets (h d.c.slot))
    (room : (d.c.acctOrEmpty (d.key dest)).lamports.toNat +
      (d.c.acctOrEmpty (d.key ((h d.c.slot).targets target))).lamports.toNat < 2 ^ 64)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok  :=
  d.meets_closes_routed h target dest (Routes.of_rows table member unique) safe bound writableTarget writableDest
    separate quiet owned apart long met room fits

/-! ### A handler that makes one declared call -/

section Call
variable (H : Handler k (Fin n) len α β) (spec : BoundCpiSpecExt (Fin n) α β) (when_ : α → UInt64 → β → Bool)

/-- The words the handler writes, account by account. -/
def writes (v : α) (new : β) : List (Pubkey × HandlerContract.Contract.Words) :=
  List.ofFn fun i => (d.inputs.key (H.targets i), (H.fields i v d.c.slot new).words)

/-- The called program, as this attempt has it, accepts the declared call on the accounts as the writes leave them. -/
def CalleeAccepts (v : α) (new : β) : Prop :=
  ∀ c₁, Wrote d.c c₁ d.pid (d.writes H v new) →
    Accepts d.cpi (spec.target.eval d.inputs) (spec.data v d.c.slot new).toBytes
      (Handler.calledWith d.inputs spec v d.c.slot new) c₁

/-- What a successful instruction did: the call, when `when_` holds, and the writes. -/
structure CallMade (v : α) (new : β) : Prop where
  called : Handler.Called d.inputs (if when_ v d.c.slot new then some spec else none) v d.c.slot new d.calls
  wrote : WroteBut d.c d.committed d.pid (d.writes H v new)
    (Handler.passedTo d.inputs (if when_ v d.c.slot new then some spec else none) v d.c.slot new)
  program : when_ v d.c.slot new = true → ∀ key, spec.target = .const key → d.inputs.key spec.progSlot = key

end Call

/-- A successful attempt ran its row under the attempt's own handler of calls, on the declared number of accounts.
`accepted_call` and `accepted_signed` take this form, to say what the success says about the called program. -/
theorem ran_with_routed {handler : Ptr → SolanaM Unit} (routed : Routes entryPoint op
      (CheckedDispatch.exactly n handler tooMany)) (ok : d.ok)
    (fits : n < 2 ^ 64 := by decide) :
    d.metas.length = n ∧ RanWith d.cpi handler d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [d.result_of_run run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [d.result_of_run run accepted]
  rw [d.at_start routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits] at run
  by_cases few : d.metas.length < n
  · rw [ite_eq_left few] at run
    cases run
  by_cases many : n < d.metas.length
  · rw [ite_eq_right few, ite_eq_left many] at run
    cases run
  rw [ite_eq_right few, ite_eq_right many] at run
  exact ⟨by omega, d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run,
    committed, calls.symm⟩

/-- `ran_with_routed` behind a dispatch table. -/
theorem ran_with {handler : Ptr → SolanaM Unit} (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n handler tooMany) ∈ rows) (ok : d.ok)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.metas.length = n ∧ RanWith d.cpi handler d.c d.metas d.sg d.ix d.pid d.committed d.calls  :=
  d.ran_with_routed (Routes.of_rows table member unique) ok fits

/-- `met` for a handler whose `after` is one declared call that the program does not sign. -/
theorem met_calls_routed {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (routed : Routes entryPoint op
      (CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) :
    d.Meets (h d.c.slot) ∧ ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v →
      ((h d.c.slot).compute v d.c.slot).eval = .ok new → d.CallMade (h d.c.slot) spec when_ v new := by
  have ran := d.ran_routed routed ok
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits ran fits
  have distinct : d.Distinct := by
    obtain ⟨_, _, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := ran
    obtain ⟨_, parsed⟩ := HandlerContract.StrictInput.Prefix.of_ok dupErr d.fits same fits run
    have u := parsed.unique
    rwa [List.take_of_length_le (Nat.le_of_eq count)] at u
  obtain ⟨_, v, new, _, sat, read, computed, _, called, wrote, program, -⟩ :=
    Handler.ran_call h safe bound sized declared d.fits ran fits
  refine ⟨⟨count, distinct, sat, v, new, read, computed⟩, fun v' new' read' computed' => ?_⟩
  obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
  obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
  exact ⟨called, wrote, program⟩

/-- `met_calls_routed` behind a dispatch table. -/
theorem met_calls {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.Meets (h d.c.slot) ∧ ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v →
      ((h d.c.slot).compute v d.c.slot).eval = .ok new → d.CallMade (h d.c.slot) spec when_ v new  :=
  d.met_calls_routed h (Routes.of_rows table member unique) safe bound sized declared ok fits

/-- What `met_calls` does not say: the instruction data has at least the `len` bytes that the handler declares. -/
theorem entry_long (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (ok : d.ok)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) : len.toNat ≤ d.ix.size := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Routes.of_rows table member unique) ok) fits
  obtain ⟨_, _, same, stack, now, _, silent, _, _, _, _, _, _, run, _, _⟩ := ran
  obtain ⟨_, _, _, _, _, _, long, _⟩ := Handler.ran_from h safe bound d.fits same stack now silent run fits
  exact long

/-- `meets` for a handler whose `after` is one declared call that the program does not sign. The call must be one the
instruction may make (`CanCall`), and the called program must accept it. -/
theorem meets_calls_routed {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (routed : Routes entryPoint op
      (CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (unsigned : ∀ a slot new, spec.signer a slot new = none)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size) (met : d.Meets (h d.c.slot))
    (calls : ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs d.sg (spec.target.eval d.inputs) spec v d.c.slot new ∧
        d.CalleeAccepts (h d.c.slot) spec v new)
    (inside : spec.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot new, spec.target.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot new).words.map Prod.fst) = true := by seeds_apart)
    (fits : n < 2 ^ 64 := by decide)
    (plain : spec.passed = none := by rfl) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have prefixUnique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry h getClockSlot dupErr, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works_call h safe bound sized declared unsigned (dupErr := dupErr) dep (ms := d.metas)
    (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough prefixUnique long sat
    (fun p listed => d.apart_of_distinct count distinct (apart p listed)) read computed
    (fun yes => (calls v new read computed yes).1)
    (fun yes => (calls v new read computed yes).2) inside kept fits
  obtain ⟨_, _, _, _, _, post, run, -, -, accepted⟩ := works
  refine ⟨post, ?_, accepted⟩
  rw [d.at_start routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

/-- `meets_calls_routed` behind a dispatch table. -/
theorem meets_calls {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (unsigned : ∀ a slot new, spec.signer a slot new = none)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size) (met : d.Meets (h d.c.slot))
    (calls : ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs d.sg (spec.target.eval d.inputs) spec v d.c.slot new ∧
        d.CalleeAccepts (h d.c.slot) spec v new)
    (inside : spec.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot new, spec.target.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot new).words.map Prod.fst) = true := by seeds_apart)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide)
    (plain : spec.passed = none := by rfl) : d.ok  :=
  d.meets_calls_routed h (Routes.of_rows table member unique) safe bound sized declared unsigned apart long met calls
    inside kept fits plain

/-! ### A handler whose call hands further accounts on -/

/-- What the declared handler `H` asks of an attempt that may name up to `more` accounts after the handler's own. What
is asked of those is `Handler.PassedFits`, and only when the call is made: they are handed on to the called program
read-only and never as signers, none twice, and this program does not check them. With no call made they are
ignored. -/
structure MeetsPassed (H : Handler k (Fin n) len α β) (more : Nat) : Prop where
  count : d.metas.length ≤ n + more
  distinct : ((d.metas.take n).map (·.key)).Nodup
  specs : ∀ p ∈ H.specs, p.2.Sat d.inputs p.1
  reads : ∃ v new, H.read.eval d.inputs = .ok v ∧ (H.compute v d.c.slot).eval = .ok new

theorem apart_of_first {i j : Fin n} (distinct : ((d.metas.take n).map (·.key)).Nodup) (ne : i ≠ j) :
    d.key i ≠ d.key j := by
  intro same
  have len : ((d.metas.take n).map (·.key)).length = n := by
    rw [List.length_map, List.length_take, Nat.min_eq_left d.enough]
  refine ne (Fin.ext ((List.Nodup.getElem_inj distinct (hi := len.symm ▸ i.isLt) (hj := len.symm ▸ j.isLt)).mp ?_))
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
  exact same

/-- No account is passed twice: the first `n` are distinct, and the call that passed the rest on ran. -/
theorem distinct_of_passed {β' : Type} {spec : BoundCpiSpecExt (Fin n) β' β} {max : Nat}
    (first : ((d.metas.take n).map (·.key)).Nodup) (passing : spec.passed = some max)
    (fits : Handler.PassedFits d.inputs spec) : d.Distinct := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj less => ?_
  rw [List.length_map] at hi hj
  rw [List.getElem_map, List.getElem_map]
  intro same
  have enough := d.enough
  by_cases early : j < n
  · have wide : ((d.metas.take n).map (·.key)).length = n := by
      rw [List.length_map, List.length_take, Nat.min_eq_left d.enough]
    have := (List.Nodup.getElem_inj first (i := i) (j := j) (hi := by omega) (hj := by omega)).mp (by
      rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
      exact same)
    omega
  have listed : trailingEntry d.c d.metas d.sg ⟨j, hj⟩ ∈ d.inputs.rest := by
    change _ ∈ trailingEntries d.c d.metas d.sg n
    refine List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_iff_getElem.mpr ⟨j - n, ?_, ?_⟩, rfl⟩
    · rw [List.length_drop, List.length_finRange]
      omega
    · rw [List.getElem_drop, List.getElem_finRange]
      exact Fin.ext (by
        change n + (j - n) = j
        omega)
  refine of_decide_eq_false ((fits max passing).2 _ listed) (List.mem_map.mpr ?_)
  exact ⟨d.metas[i], List.mem_iff_getElem.mpr ⟨i, by
    change i < (d.metas.take j).length
    rw [List.length_take]
    omega, List.getElem_take⟩, same⟩

/-- The accounts after the first `n`, as a call that passes them on names them. -/
theorem rest_named : d.inputs.rest.map (fun e => (e.key, false, false)) =
    (d.metas.drop n).map fun m => (m.key, false, false) := by
  change (trailingEntries d.c d.metas d.sg n).map _ = _
  unfold trailingEntries
  rw [List.map_map]
  refine List.ext_getElem (by simp) fun i left right => ?_
  simp [trailingEntry]

/-- **A successful call of a handler with a call that hands further accounts on met the handler.** -/
theorem met_passed_routed {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (routed : Routes entryPoint op
      (CheckedDispatch.upTo n spec.more (Handler.entry h getClockSlot dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (ok : d.ok) (fits : n + spec.more < 2 ^ 64 := by decide) :
    d.MeetsPassed (h d.c.slot) spec.more ∧ ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v →
      ((h d.c.slot).compute v d.c.slot).eval = .ok new →
        d.CallMade (h d.c.slot) spec when_ v new ∧
        (when_ v d.c.slot new = true → Handler.PassedFits d.inputs spec) := by
  have small : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
  obtain ⟨count, ran⟩ := RanCalling.upTo d.fits (d.ran_routed routed ok) fits
  have distinct : ((d.metas.take n).map (·.key)).Nodup := by
    obtain ⟨_, _, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := ran
    obtain ⟨_, parsed⟩ := HandlerContract.StrictInput.Prefix.of_ok dupErr d.fits same small run
    exact parsed.unique
  obtain ⟨_, v, new, _, sat, read, computed, _, called, wrote, program, further⟩ :=
    Handler.ran_call h safe bound sized declared d.fits ran small
  refine ⟨⟨count.2, distinct, sat, v, new, read, computed⟩, fun v' new' read' computed' => ?_⟩
  obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
  obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
  exact ⟨⟨called, wrote, program⟩, further⟩

/-- `met_passed_routed` behind a dispatch table. -/
theorem met_passed {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.upTo n spec.more (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (ok : d.ok) (fits : n + spec.more < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.MeetsPassed (h d.c.slot) spec.more ∧ ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v →
      ((h d.c.slot).compute v d.c.slot).eval = .ok new →
        d.CallMade (h d.c.slot) spec when_ v new ∧
        (when_ v d.c.slot new = true → Handler.PassedFits d.inputs spec) :=
  d.met_passed_routed h (Routes.of_rows table member unique) safe bound sized declared ok fits

/-- **A call that meets a handler with a call that hands further accounts on succeeds.** The call must be one the
instruction may make (`CanCall`, `PassedFits`), and the called program must accept it. -/
theorem meets_passed_routed {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (routed : Routes entryPoint op
      (CheckedDispatch.upTo n spec.more (Handler.entry h getClockSlot dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (unsigned : ∀ a slot new, spec.signer a slot new = none)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.MeetsPassed (h d.c.slot) spec.more)
    (calls : ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs d.sg (spec.target.eval d.inputs) spec v d.c.slot new ∧
        Handler.PassedFits d.inputs spec ∧ d.CalleeAccepts (h d.c.slot) spec v new)
    (inside : spec.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot new, spec.target.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot new).words.map Prod.fst) = true := by seeds_apart)
    (fits : n + spec.more < 2 ^ 64 := by decide) : d.ok := by
  have small : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
  obtain ⟨few, distinct, sat, v, new, read, computed⟩ := met
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry h getClockSlot dupErr, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works_call h safe bound sized declared unsigned (dupErr := dupErr) dep (ms := d.metas)
    (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough distinct long sat
    (fun p listed => d.apart_of_first distinct (apart p listed)) read computed
    (fun yes => (calls v new read computed yes).1) (fun yes => (calls v new read computed yes).2.2) inside kept small
    (fun yes => (calls v new read computed yes).2.1)
  obtain ⟨_, _, _, _, _, post, run, -, -, accepted⟩ := works
  refine ⟨post, ?_, accepted⟩
  have enough := d.enough
  rw [d.at_start routed, CheckedDispatch.upTo_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

/-- `meets_passed_routed` behind a dispatch table. -/
theorem meets_passed {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.upTo n spec.more (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (unsigned : ∀ a slot new, spec.signer a slot new = none)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.MeetsPassed (h d.c.slot) spec.more)
    (calls : ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs d.sg (spec.target.eval d.inputs) spec v d.c.slot new ∧
        Handler.PassedFits d.inputs spec ∧ d.CalleeAccepts (h d.c.slot) spec v new)
    (inside : spec.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot new, spec.target.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot new).words.map Prod.fst) = true := by seeds_apart)
    (fits : n + spec.more < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok :=
  d.meets_passed_routed h (Routes.of_rows table member unique) safe bound sized declared unsigned apart long met calls
    inside kept fits

/-! ### A handler that gets the signer, with a call that the program signs -/

section SignedWith
variable (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) {authority : PdaGate (Fin n)}
  {call : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool} {owned : authority.seeds.prog = .program}
  {unsigned : ∀ a slot b, call.signer a slot b = none}

/-- `met_signed_routed` for `Handler.signedEntryWith`: the handler is `h` with the signer of the check. -/
theorem met_signed_with_routed (routed : Routes entryPoint op
      (CheckedDispatch.exactly n
      (Handler.signedEntryWith authority h call when_ dupErr owned unsigned) tooMany))
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
      (sized : Handler.WellSized call)
    (ok : d.ok)
    (apart : ∀ signer i a slot b, authority.seeds.apartFrom ((h signer d.c.slot).targets i)
      (((h signer d.c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    d.Meets { h (authority.signer d.inputs) d.c.slot with } ∧ authority.matchesPda d.inputs = true ∧
      ∀ v new, (h (authority.signer d.inputs) d.c.slot).read.eval d.inputs = .ok v →
        ((h (authority.signer d.inputs) d.c.slot).compute v d.c.slot).eval = .ok new →
        d.CallMade { h (authority.signer d.inputs) d.c.slot with } call when_ v new ∧
        ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true →
          key ∈ d.sg ∨ key = authority.key.get d.inputs := by
  have ran := d.ran_routed routed ok
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits ran fits
  have distinct : d.Distinct := by
    obtain ⟨_, _, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := ran
    unfold Handler.signedEntryWith Handler.entryPda at run
    obtain ⟨_, parsed⟩ := HandlerContract.StrictInput.Prefix.of_ok dupErr d.fits same fits run
    have u := parsed.unique
    rwa [List.take_of_length_le (Nat.le_of_eq count)] at u
  obtain ⟨_, v, new, _, pda, sat, read, computed, _, called, signers, wrote, program, -⟩ :=
    Handler.ran_signed_with h safe bound sized d.fits ran apart room fits
  refine ⟨⟨count, distinct, sat, v, new, read, computed⟩, pda, fun v' new' read' computed' => ?_⟩
  obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
  obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
  exact ⟨⟨called, wrote, program⟩, signers⟩

/-- `met_signed` for `Handler.signedEntryWith`: the handler is `h` with the signer of the check. -/
theorem met_signed_with (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.signedEntryWith authority h call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
      (sized : Handler.WellSized call)
    (ok : d.ok)
    (apart : ∀ signer i a slot b, authority.seeds.apartFrom ((h signer d.c.slot).targets i)
      (((h signer d.c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.Meets { h (authority.signer d.inputs) d.c.slot with } ∧ authority.matchesPda d.inputs = true ∧
      ∀ v new, (h (authority.signer d.inputs) d.c.slot).read.eval d.inputs = .ok v →
        ((h (authority.signer d.inputs) d.c.slot).compute v d.c.slot).eval = .ok new →
        d.CallMade { h (authority.signer d.inputs) d.c.slot with } call when_ v new ∧
        ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true →
          key ∈ d.sg ∨ key = authority.key.get d.inputs  :=
  d.met_signed_with_routed h (Routes.of_rows table member unique) safe bound sized ok apart room fits

/-- `meets_signed_routed` for `Handler.signedEntryWith`: the handler is `h` with the signer of the check. -/
theorem meets_signed_with_routed (routed : Routes entryPoint op
      (CheckedDispatch.exactly n
      (Handler.signedEntryWith authority h call when_ dupErr owned unsigned) tooMany))
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
      (sized : Handler.WellSized call)
    (distinctSpec : ∀ p ∈ (h (authority.signer d.inputs) d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets { h (authority.signer d.inputs) d.c.slot with }) (bounded : authority.bounded d.inputs)
    (pda : authority.matchesPda d.inputs = true)
    (calls : ∀ v new, (h (authority.signer d.inputs) d.c.slot).read.eval d.inputs = .ok v →
      ((h (authority.signer d.inputs) d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs (authority.key.get d.inputs :: d.sg) (call.target.eval d.inputs) call v d.c.slot new ∧
        d.CalleeAccepts { h (authority.signer d.inputs) d.c.slot with } call v new)
    (apart : ∀ signer i a slot b, authority.seeds.apartFrom ((h signer d.c.slot).targets i)
      (((h signer d.c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits d.inputs := by trivial)
    (kept : ∀ signer i a slot b, call.target.apartFrom ((h signer d.c.slot).targets i)
      (((h signer d.c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (fits : n < 2 ^ 64 := by decide)
    (plain : call.passed = none := by rfl) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have prefixUnique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid,
      entrypoint := Handler.signedEntryWith authority h call when_ dupErr owned unsigned,
      isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
      pdaSigns := fun _ => True }
  have works := Handler.works_signed_with h (dupErr := dupErr) (owned := owned)
    (unsigned := unsigned) safe bound sized dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough prefixUnique long rfl bounded pda sat
    (fun p listed => d.apart_of_distinct count distinct (distinctSpec p listed)) read computed
    (fun yes => (calls v new read computed yes).1)
    (fun yes => (calls v new read computed yes).2) apart room inside kept fits
  obtain ⟨_, _, _, _, _, post, run, -, -, synced, -⟩ := works
  refine ⟨post, ?_, synced.endAccepted⟩
  rw [d.at_start routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

/-- `meets_signed` for `Handler.signedEntryWith`: the handler is `h` with the signer of the check. -/
theorem meets_signed_with (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.signedEntryWith authority h call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
      (sized : Handler.WellSized call)
    (distinctSpec : ∀ p ∈ (h (authority.signer d.inputs) d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets { h (authority.signer d.inputs) d.c.slot with }) (bounded : authority.bounded d.inputs)
    (pda : authority.matchesPda d.inputs = true)
    (calls : ∀ v new, (h (authority.signer d.inputs) d.c.slot).read.eval d.inputs = .ok v →
      ((h (authority.signer d.inputs) d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs (authority.key.get d.inputs :: d.sg) (call.target.eval d.inputs) call v d.c.slot new ∧
        d.CalleeAccepts { h (authority.signer d.inputs) d.c.slot with } call v new)
    (apart : ∀ signer i a slot b, authority.seeds.apartFrom ((h signer d.c.slot).targets i)
      (((h signer d.c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits d.inputs := by trivial)
    (kept : ∀ signer i a slot b, call.target.apartFrom ((h signer d.c.slot).targets i)
      (((h signer d.c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide)
    (plain : call.passed = none := by rfl) : d.ok  :=
  d.meets_signed_with_routed h (Routes.of_rows table member unique) safe bound sized distinctSpec long met bounded pda
    calls apart room inside kept fits plain

end SignedWith

/-! ### A handler whose declared call the program signs -/

section Signed
variable (g : UInt64 → VerifiedHandlerN k (Fin n) len α β) {authority : PdaGate (Fin n)}
  {call : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool} {owned : authority.seeds.prog = .program}
  {unsigned : ∀ a slot b, call.signer a slot b = none}

/-- `met` for `Handler.signedEntry`: the authority was the address its seeds give, and no other key was made to sign
than those that signed the instruction. -/
theorem met_signed_routed (routed : Routes entryPoint op
      (CheckedDispatch.exactly n
      (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany))
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (ok : d.ok)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    d.Meets { g d.c.slot with } ∧ authority.matchesPda d.inputs = true ∧
      ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
        d.CallMade { g d.c.slot with } call when_ v new ∧
        ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true →
          key ∈ d.sg ∨ key = authority.key.get d.inputs :=
  d.met_signed_with_routed (fun _ => g) (unsigned := unsigned) routed (fun _ => safe)
    (fun _ => bound) sized ok (fun _ => apart) room fits

/-- `met_signed_routed` behind a dispatch table. -/
theorem met_signed (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (ok : d.ok)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.Meets { g d.c.slot with } ∧ authority.matchesPda d.inputs = true ∧
      ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
        d.CallMade { g d.c.slot with } call when_ v new ∧
        ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true →
          key ∈ d.sg ∨ key = authority.key.get d.inputs :=
  d.met_signed_with (fun _ => g) (unsigned := unsigned) table member (fun _ => safe)
    (fun _ => bound) sized ok (fun _ => apart) room fits
    unique

/-- What `met_signed` does not say: the instruction data has at least the `len` bytes that the handler declares. -/
theorem signed_long (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    len.toNat ≤ d.ix.size := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Routes.of_rows table member unique) ok) fits
  unfold Handler.signedEntry at ran
  exact Handler.entryPda_long d.fits ran fits

/-- `meets` for `Handler.signedEntry`. -/
theorem meets_signed_routed (routed : Routes entryPoint op
      (CheckedDispatch.exactly n
      (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany))
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (distinctSpec : ∀ p ∈ (g d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets { g d.c.slot with }) (bounded : authority.bounded d.inputs)
    (pda : authority.matchesPda d.inputs = true)
    (calls : ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs (authority.key.get d.inputs :: d.sg) (call.target.eval d.inputs) call v d.c.slot new ∧
        d.CalleeAccepts { g d.c.slot with } call v new)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot b, call.target.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (fits : n < 2 ^ 64 := by decide)
    (plain : call.passed = none := by rfl) : d.ok :=
  d.meets_signed_with_routed (fun _ => g) (unsigned := unsigned) routed (fun _ => safe)
    (fun _ => bound) sized distinctSpec long met bounded
    pda calls (fun _ => apart) room inside (fun _ => kept) fits plain

/-- `meets_signed_routed` behind a dispatch table. -/
theorem meets_signed (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (distinctSpec : ∀ p ∈ (g d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets { g d.c.slot with }) (bounded : authority.bounded d.inputs)
    (pda : authority.matchesPda d.inputs = true)
    (calls : ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs (authority.key.get d.inputs :: d.sg) (call.target.eval d.inputs) call v d.c.slot new ∧
        d.CalleeAccepts { g d.c.slot with } call v new)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot b, call.target.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide)
    (plain : call.passed = none := by rfl) : d.ok :=
  d.meets_signed_with (fun _ => g) (unsigned := unsigned) table member (fun _ => safe)
    (fun _ => bound) sized distinctSpec long met bounded
    pda calls (fun _ => apart) room inside (fun _ => kept) fits unique plain

/-- `met` for `Handler.signedEntry` with a call that hands further accounts on. -/
theorem met_passed_signed_routed (routed : Routes entryPoint op
      (CheckedDispatch.upTo n call.more (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany))
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (ok : d.ok)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n + call.more < 2 ^ 64 := by decide) :
    d.MeetsPassed { g d.c.slot with } call.more ∧ authority.matchesPda d.inputs = true ∧
      ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
        d.CallMade { g d.c.slot with } call when_ v new ∧
        (when_ v d.c.slot new = true → Handler.PassedFits d.inputs call) ∧
        ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true →
          key ∈ d.sg ∨ key = authority.key.get d.inputs := by
  have small : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
  obtain ⟨count, ran⟩ := RanCalling.upTo d.fits (d.ran_routed routed ok) fits
  have distinct : ((d.metas.take n).map (·.key)).Nodup := by
    obtain ⟨_, _, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := ran
    unfold Handler.signedEntry Handler.entryPda at run
    obtain ⟨_, parsed⟩ := HandlerContract.StrictInput.Prefix.of_ok dupErr d.fits same small run
    exact parsed.unique
  obtain ⟨_, v, new, _, pda, sat, read, computed, _, called, signers, wrote, program, further⟩ :=
    Handler.ran_signed g safe bound sized d.fits ran apart room small
  refine ⟨⟨count.2, distinct, sat, v, new, read, computed⟩, pda, fun v' new' read' computed' => ?_⟩
  obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
  obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
  exact ⟨⟨called, wrote, program⟩, further, signers⟩

/-- `met_passed_signed_routed` behind a dispatch table. -/
theorem met_passed_signed (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.upTo n call.more
      (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (ok : d.ok)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n + call.more < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.MeetsPassed { g d.c.slot with } call.more ∧ authority.matchesPda d.inputs = true ∧
      ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
        d.CallMade { g d.c.slot with } call when_ v new ∧
        (when_ v d.c.slot new = true → Handler.PassedFits d.inputs call) ∧
        ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true →
          key ∈ d.sg ∨ key = authority.key.get d.inputs :=
  d.met_passed_signed_routed g (Routes.of_rows table member unique) safe bound sized ok apart room fits

/-- `meets` for `Handler.signedEntry` with a call that hands further accounts on. -/
theorem meets_passed_signed_routed (routed : Routes entryPoint op
      (CheckedDispatch.upTo n call.more (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany))
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (distinctSpec : ∀ p ∈ (g d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.MeetsPassed { g d.c.slot with } call.more) (bounded : authority.bounded d.inputs)
    (pda : authority.matchesPda d.inputs = true)
    (calls : ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs (authority.key.get d.inputs :: d.sg) (call.target.eval d.inputs) call v d.c.slot new ∧
        Handler.PassedFits d.inputs call ∧ d.CalleeAccepts { g d.c.slot with } call v new)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot b, call.target.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (fits : n + call.more < 2 ^ 64 := by decide) : d.ok := by
  have small : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
  obtain ⟨few, distinct, sat, v, new, read, computed⟩ := met
  let dep : Deployment :=
    { progId := d.pid,
      entrypoint := Handler.signedEntry authority g call when_ dupErr owned unsigned,
      isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
      pdaSigns := fun _ => True }
  have works := Handler.works_signed g (dupErr := dupErr) (owned := owned) (unsigned := unsigned) safe bound sized dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough distinct long bounded pda sat
    (fun p listed => d.apart_of_first distinct (distinctSpec p listed)) read computed
    (fun yes => (calls v new read computed yes).1) (fun yes => (calls v new read computed yes).2.2) apart room inside
    kept small (fun yes => (calls v new read computed yes).2.1)
  obtain ⟨_, _, _, _, _, post, run, -, -, synced, -⟩ := works
  refine ⟨post, ?_, synced.endAccepted⟩
  have enough := d.enough
  rw [d.at_start routed, CheckedDispatch.upTo_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

/-- `meets_passed_signed_routed` behind a dispatch table. -/
theorem meets_passed_signed (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.upTo n call.more
      (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (distinctSpec : ∀ p ∈ (g d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.MeetsPassed { g d.c.slot with } call.more) (bounded : authority.bounded d.inputs)
    (pda : authority.matchesPda d.inputs = true)
    (calls : ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs (authority.key.get d.inputs :: d.sg) (call.target.eval d.inputs) call v d.c.slot new ∧
        Handler.PassedFits d.inputs call ∧ d.CalleeAccepts { g d.c.slot with } call v new)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot b, call.target.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (fits : n + call.more < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok :=
  d.meets_passed_signed_routed g (Routes.of_rows table member unique) safe bound sized distinctSpec long met bounded
    pda calls apart room inside kept fits

end Signed

end Attempt

/-- The `specs` of a handler as facts of the attempt: `spec_facts [myHandler, Rec.account, Rec.accountOf]`. -/
macro "spec_facts" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := first | rfl | decide) only [List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, true_and, true_implies, reduceCtorEq, Bool.false_eq_true,
    Attempt.sat_record, Attempt.sat_plain,
    $defs,*] $(loc)?)
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."

end LeanSVM.Verify
