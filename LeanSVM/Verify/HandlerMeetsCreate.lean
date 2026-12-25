import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseCreate

/-!
# What a handler that creates an account asks, in the words of an attempt (`lean-svm#140`)

`met_create` and `meets_create` are `Attempt.met` and `Attempt.meets` for `Handler.createEntry`. How to use them:

1. `d.Meets (H d.c.slot)` is turned into your words as for every handler (`HandlerMeets`, steps 1 to 4).
2. A success also gives `AccountMade`: the address, the payer's signature, the new account (`Created`), the calls and
   the words written. `Attempt.created` turns `Created` into `New` and `Paid`.
3. For the converse, `can_create` makes `CanCreate` from the words of a promise: `AtCanonical`, `Unused`, `CanPay`.
4. `address_iff` reads the check of the address as `AtCanonical`, and `address_bump` also names the bump. The seeds are
   `create.address.flatBytes d.inputs`. That is your own row of seeds, by `rfl` or by `List.append_nil`.

The two directions do not have the same conditions. A success does not say that the rent settings are usual, or that the
payer and the new account are no programs. `can_create` asks for both. Example: `HandlerMeetsCreateTest`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt

namespace Attempt
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n)

/-- What the check compares, for a check of this program's own addresses. -/
private theorem canonical_eq {check : PdaCheck (Fin n)} (own : check.prog = .program) :
    check.canonical d.inputs = tryFindPda (check.flatBytes d.inputs) (pubkeyToBytes d.pid) := by
  unfold PdaSeeds.canonical
  rw [own]
  rfl

/-- An address that the check accepts is the one of its seeds, with the bump that the check gives. For a creation,
`own` is `create.owned`. -/
theorem address_bump {check : PdaCheck (Fin n)} (own : check.prog = .program)
    (ok : check.matchesPda d.inputs = true) :
    CanonicalBump (check.flatBytes d.inputs) d.pid (d.key check.account) (check.bump d.inputs) := by
  rw [PdaCheck.matchesPda_iff, d.canonical_eq own] at ok
  exact ok

/-- The check accepts exactly the program's address for the seeds. -/
theorem address_iff {check : PdaCheck (Fin n)} (own : check.prog = .program) : check.matchesPda d.inputs = true ↔
    AtCanonical (check.flatBytes d.inputs) d.pid (d.key check.account) := by
  refine ⟨fun ok => ⟨_, d.address_bump own ok⟩, fun ⟨bump, found⟩ => ?_⟩
  unfold CanonicalBump at found
  have same : check.bump d.inputs = bump := by
    unfold PdaCheck.bump
    rw [d.canonical_eq own, found]
    rfl
  rw [PdaCheck.matchesPda_iff, d.canonical_eq own, same]
  exact found

variable {k : Nat} {len : UInt64} {α β : Type}

/-- What a successful instruction with this creation did, besides the checks of the handler `H`. -/
structure AccountMade (H : Handler k (Fin n) len α β) (create : CreateCall (Fin n) α β) (v : α) (new : β) :
    Prop where
  /-- The instruction data has at least the bytes that the handler declares. -/
  long : len.toNat ≤ d.ix.size
  address : create.address.matchesPda d.inputs = true
  signed : d.key create.payer ∈ d.sg
  system : d.key create.system = systemProgId
  /-- The new account holds the declared contents, with the bump of its address. -/
  created : Created d.c d.committed d.pid (d.key create.payer) (d.key create.address.account) create.size
    (create.contents v d.c.slot new (create.address.bump d.inputs)).words
  calls : ∀ call ∈ d.calls, call.programIs systemProgId
  wrote : WroteBut d.c d.committed d.pid
    (List.ofFn fun i => (d.key (H.targets i), (H.fields i v d.c.slot new).words))
    [d.key create.payer, d.key create.address.account]

/-- `CanCreate`, from the words of a promise. The accounts are read as any record. -/
theorem can_create {create : CreateCall (Fin n) α β} {P R S : Type} {readPayer : ByteArray → P}
    {readRecord : ByteArray → R} {readSystem : ByteArray → S}
    (address : AtCanonical (create.address.flatBytes d.inputs) d.pid (d.key create.address.account))
    (inside : create.address.bounded d.inputs) (system : (d.account create.system readSystem).key = systemProgId)
    (different : d.key create.payer ≠ d.key create.address.account)
    (unused : Unused (d.account create.address.account readRecord))
    (writable : (d.account create.address.account readRecord).writable)
    (pays : CanPay (d.account create.payer readPayer)
      (missing d.c.rent (d.account create.address.account readRecord) create.size))
    (plain : (d.account create.address.account readRecord).old.executable = false)
    (plainPayer : (d.account create.payer readPayer).old.executable = false) (rent : UsualRent d.c.rent) :
    create.CanCreate d.inputs d.sg d.c.rent where
  atItsAddress := (d.address_iff create.owned).mpr address
  seedsInside := inside
  system := system
  signs := pays.1
  different := different
  writable := ⟨pays.2.1, writable⟩
  unused := ⟨unused.1, unused.2, plain⟩
  pays := fun less => by
    have need := pays.2.2 (Nat.sub_pos_of_lt less)
    exact ⟨need.1.1, need.1.2, plainPayer, Nat.sub_le_iff_le_add'.mp need.2⟩
  rent := rent

variable (h : UInt64 → Handler k (Fin n) len α β) {rows : CheckedDispatch.OpcodeRows}
  {bad dupErr tooMany : UInt64}

/-- **A successful call of a handler that creates an account met the handler, and made the account.** `nothing`: the
handler has no `after`. -/
theorem met_create_routed {create : CreateCall (Fin n) α β} (routed : Routes entryPoint op
      (CheckedDispatch.exactly n (Handler.createEntry create h dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (apart : ∀ i, (h d.c.slot).targets i ≠ create.payer ∧ (h d.c.slot).targets i ≠ create.address.account)
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide)
    (nothing : (h d.c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    d.Meets (h d.c.slot) ∧
      ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
        d.AccountMade (h d.c.slot) create v new := by
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits (d.ran_routed routed ok) fits
  obtain ⟨_, v, new, long, _, differ, address, signed, system, sat, read, computed, _, created, calls, wrote⟩ :=
    Handler.ran_create h safe bound d.fits ran apart fits nothing
  refine ⟨⟨count, d.distinct_of_apart count differ, sat, v, new, read, computed⟩, fun v' new' read' computed' => ?_⟩
  obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
  obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
  exact ⟨long, address, signed, system, created, calls, wrote⟩

/-- `met_create_routed` behind a dispatch table. -/
theorem met_create {create : CreateCall (Fin n) α β} (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.createEntry create h dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (apart : ∀ i, (h d.c.slot).targets i ≠ create.payer ∧ (h d.c.slot).targets i ≠ create.address.account)
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide)
    (nothing : (h d.c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    d.Meets (h d.c.slot) ∧
      ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
        d.AccountMade (h d.c.slot) create v new :=
  d.met_create_routed h (Routes.of_rows table member unique) safe bound apart ok fits nothing

/-- **A call that meets the handler succeeds, if the account can be created** (`can_create`). -/
theorem meets_create_routed {create : CreateCall (Fin n) α β} (routed : Routes entryPoint op
      (CheckedDispatch.exactly n (Handler.createEntry create h dupErr) tooMany))
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets (h d.c.slot))
    (can : create.CanCreate d.inputs d.sg d.c.rent)
    (seedsApart : ∀ i a slot b, create.address.toPdaSeeds.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (fits : n < 2 ^ 64 := by decide)
    (nothing : (h d.c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have prefixUnique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  obtain ⟨post, run, accepted⟩ := Handler.createEntry_runs h (create := create) (dupErr := dupErr) safe bound
    (returns := d.returns) d.policy d.unlinked d.fits d.enough prefixUnique long sat
    (fun p listed => d.apart_of_distinct count distinct (apart p listed)) read computed can seedsApart
    nothing
  refine ⟨post, ?_, accepted⟩
  rw [d.at_start routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

/-- `meets_create_routed` behind a dispatch table. -/
theorem meets_create {create : CreateCall (Fin n) α β} (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.createEntry create h dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets (h d.c.slot))
    (can : create.CanCreate d.inputs d.sg d.c.rent)
    (seedsApart : ∀ i a slot b, create.address.toPdaSeeds.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide)
    (nothing : (h d.c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) : d.ok :=
  d.meets_create_routed h (Routes.of_rows table member unique) safe bound apart long met can seedsApart fits
    nothing

end Attempt
end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."
