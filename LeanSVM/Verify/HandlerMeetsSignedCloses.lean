import LeanSVM.Verify.CallOurs
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.SignedCloses
import LeanSVM.Verify.TransactionHandlerAccepted

/-!
# `met` and `meets` for `Handler.signedClosesEntry`

A signed call and then the close of a record, in the words of an attempt. The row is `upTo n call.more`: the call may
hand further accounts on (`passed`); without `passed`, `call.more` is 0 and the row is `exactly n`.

The close comes after the call, so what is said about the call and the writes is said about the chain `c₁` between the
two, which `ClosedInto` relates to what the instruction leaves.

`meets` asks that the called program is not this one (`other`): a call of the program to itself could give the record
away before the close.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Attempt
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslPdaExt

variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n)
variable {k : Nat} {len : UInt64} {α β : Type} (g : UInt64 → VerifiedHandlerN k (Fin n) len α β)
  {authority : PdaGate (Fin n)} {call : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
  {dupErr : UInt64} {owned : authority.seeds.prog = .program} {unsigned : ∀ a slot b, call.signer a slot b = none}
  {rows : CheckedDispatch.OpcodeRows} {bad tooMany : UInt64}

/-- Before the instruction, its accounts, each counted once however often it was passed, held less than `2 ^ 63`
lamports together. True on Solana, where about `2 ^ 59` lamports exist. The factor two below `2 ^ 64` is slack for
the model, not for Solana: its writeback can drop a debit and keep the credit (lean-svm#220). With that repaired the
bound becomes `2 ^ 64` or the premise goes away. -/
def LamportsFit : Prop :=
  ∀ keys : List Pubkey, keys.Nodup → (∀ k ∈ keys, k ∈ d.metas.map (·.key)) →
    (keys.map fun k => (d.c.acctOrEmpty k).lamports.toNat).sum < 2 ^ 63

/-- **A successful call met the handler**, and the call and the writes were made before the close. -/
theorem met_signed_closes_routed (target : Fin k) (dest : Fin n) (routed : Routes entryPoint op
      (CheckedDispatch.upTo n call.more
        (Handler.signedClosesEntry authority g target dest call when_ dupErr owned unsigned) tooMany))
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (writableTarget : ({ g d.c.slot with } : Handler k (Fin n) len α β).Writable ((g d.c.slot).targets target))
    (writableDest : ({ g d.c.slot with } : Handler k (Fin n) len α β).Writable dest)
    (separate : (g d.c.slot).targets target ≠ dest) (ok : d.ok)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n + call.more < 2 ^ 64 := by decide) :
    d.MeetsPassed { g d.c.slot with } call.more ∧ authority.matchesPda d.inputs = true ∧
      ∃ c₁, Handler.ClosedInto d.c c₁ d.committed (d.key ((g d.c.slot).targets target)) (d.key dest) ∧
        ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
          Handler.Called d.inputs (if when_ v d.c.slot new then some call else none) v d.c.slot new d.calls ∧
          WroteBut d.c c₁ d.pid (d.writes { g d.c.slot with } v new)
            (Handler.passedTo d.inputs (if when_ v d.c.slot new then some call else none) v d.c.slot new) ∧
          (when_ v d.c.slot new = true → ∀ key, call.target = .const key → d.inputs.key call.progSlot = key) ∧
          (when_ v d.c.slot new = true → Handler.PassedFits d.inputs call) ∧
          ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true →
            key ∈ d.sg ∨ key = authority.key.get d.inputs := by
  have small : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
  obtain ⟨count, ran⟩ := RanCalling.upTo d.fits (d.ran_routed routed ok) fits
  obtain ⟨c₁, _, first, shut⟩ := Handler.ran_signed_closes g target dest safe bound writableTarget writableDest
    separate d.fits ran small
  have distinct : ((d.metas.take n).map (·.key)).Nodup := by
    obtain ⟨_, _, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := first
    unfold Handler.signedEntry at run
    obtain ⟨_, parsed⟩ := HandlerContract.StrictInput.Prefix.of_ok dupErr d.fits same small run
    exact parsed.unique
  obtain ⟨_, v, new, saw, pda, sat, read, computed, _, called, signers, wrote, program, further⟩ :=
    Handler.ran_signed g safe bound sized d.fits first apart room small
  have keys (i : Fin n) := d.key_eq saw i
  refine ⟨⟨count.2, distinct, sat, v, new, read, computed⟩, pda, c₁, ?_, fun v' new' read' computed' => ?_⟩
  · rw [keys, keys]
    exact shut
  obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
  obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
  exact ⟨called, wrote, program, further, signers⟩

/-- `met_signed_closes_routed` behind a dispatch table. -/
theorem met_signed_closes (target : Fin k) (dest : Fin n) (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.upTo n call.more
      (Handler.signedClosesEntry authority g target dest call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (writableTarget : ({ g d.c.slot with } : Handler k (Fin n) len α β).Writable ((g d.c.slot).targets target))
    (writableDest : ({ g d.c.slot with } : Handler k (Fin n) len α β).Writable dest)
    (separate : (g d.c.slot).targets target ≠ dest) (ok : d.ok)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n + call.more < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.MeetsPassed { g d.c.slot with } call.more ∧ authority.matchesPda d.inputs = true ∧
      ∃ c₁, Handler.ClosedInto d.c c₁ d.committed (d.key ((g d.c.slot).targets target)) (d.key dest) ∧
        ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
          Handler.Called d.inputs (if when_ v d.c.slot new then some call else none) v d.c.slot new d.calls ∧
          WroteBut d.c c₁ d.pid (d.writes { g d.c.slot with } v new)
            (Handler.passedTo d.inputs (if when_ v d.c.slot new then some call else none) v d.c.slot new) ∧
          (when_ v d.c.slot new = true → ∀ key, call.target = .const key → d.inputs.key call.progSlot = key) ∧
          (when_ v d.c.slot new = true → Handler.PassedFits d.inputs call) ∧
          ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true →
            key ∈ d.sg ∨ key = authority.key.get d.inputs :=
  d.met_signed_closes_routed g target dest (Routes.of_rows table member unique) safe bound sized writableTarget
    writableDest separate ok apart room fits

/-- **A call that meets the handler succeeds.** `funds` keeps the sum that the close adds up in 64 bits, whatever the
call did with the lamports. -/
theorem meets_signed_closes_routed (target : Fin k) (dest : Fin n) (routed : Routes entryPoint op
      (CheckedDispatch.upTo n call.more
        (Handler.signedClosesEntry authority g target dest call when_ dupErr owned unsigned) tooMany))
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (writableTarget : ({ g d.c.slot with } : Handler k (Fin n) len α β).Writable ((g d.c.slot).targets target))
    (writableDest : ({ g d.c.slot with } : Handler k (Fin n) len α β).Writable dest)
    (separate : (g d.c.slot).targets target ≠ dest)
    (distinctSpec : ∀ p ∈ (g d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.MeetsPassed { g d.c.slot with } call.more) (bounded : authority.bounded d.inputs)
    (pda : authority.matchesPda d.inputs = true)
    (calls : ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs (authority.key.get d.inputs :: d.sg) (call.target.eval d.inputs) call v d.c.slot new ∧
        Handler.PassedFits d.inputs call ∧ d.CalleeAccepts { g d.c.slot with } call v new)
    (other : d.inputs.key call.progSlot ≠ d.pid) (funds : d.LamportsFit)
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
  obtain ⟨_, _, _, _, _, post, run, _, _, synced, lengths⟩ := works
  have keys (i : Fin n) : d.key i = (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n).key i := rfl
  -- the call leaves the record the program's
  have still : ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key ((g d.c.slot).targets target))).owner = d.pid := by
    have ran : RanCalling (Handler.signedEntry authority g call when_ dupErr owned unsigned) d.c d.metas d.sg d.ix d.pid
        (commitIx d.c d.metas d.sg post) post.cpiCalls :=
      ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run, rfl, rfl⟩
    obtain ⟨_, v', new', -, -, ours⟩ := Handler.ran_signed_ours (dupErr := dupErr) (owned := owned)
      (unsigned := unsigned)
      (fun _ => g) (fun _ => safe) (fun _ => bound) sized
      d.fits ran room small
    exact (ours other).2 _
  obtain ⟨post', closed, -, accepted, -⟩ := Handler.works_signed_closes (c := d.c) (ms := d.metas) (sg := d.sg)
    (ix := d.ix)
    (pid := d.pid) g target dest safe bound writableTarget writableDest separate d.fits run d.enough
    ⟨synced, lengths, still⟩
    (by
      intro x
      change _ + _ < _
      have listed (i : Fin n) : d.key i ∈ d.metas.map (·.key) :=
        List.mem_map.mpr ⟨_, List.getElem_mem (Nat.lt_of_lt_of_le i.isLt d.enough), rfl⟩
      exact Handler.signed_funds g (dupErr := dupErr) (owned := owned) (unsigned := unsigned) safe bound sized
        (st := d.start) d.fits rfl rfl rfl rfl rfl rfl rfl run room d.enough read computed
        (fun yes => ⟨(calls v new read computed yes).1.program, (calls v new read computed yes).2.2⟩) small
        (2 ^ 63) funds _ (listed dest) _ (listed _) (d.apart_of_first distinct (Ne.symm separate))) small
  refine ⟨post', ?_, accepted⟩
  have enough := d.enough
  rw [d.at_start routed, CheckedDispatch.upTo_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact closed

/-- `meets_signed_closes_routed` behind a dispatch table. -/
theorem meets_signed_closes (target : Fin k) (dest : Fin n) (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.upTo n call.more
      (Handler.signedClosesEntry authority g target dest call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : (g d.c.slot).toUpdateN.Safe) (bound : (g d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized call)
    (writableTarget : ({ g d.c.slot with } : Handler k (Fin n) len α β).Writable ((g d.c.slot).targets target))
    (writableDest : ({ g d.c.slot with } : Handler k (Fin n) len α β).Writable dest)
    (separate : (g d.c.slot).targets target ≠ dest)
    (distinctSpec : ∀ p ∈ (g d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.MeetsPassed { g d.c.slot with } call.more) (bounded : authority.bounded d.inputs)
    (pda : authority.matchesPda d.inputs = true)
    (calls : ∀ v new, (g d.c.slot).read.eval d.inputs = .ok v → ((g d.c.slot).compute v d.c.slot).eval = .ok new →
      when_ v d.c.slot new = true →
        Handler.CanCall d.inputs (authority.key.get d.inputs :: d.sg) (call.target.eval d.inputs) call v d.c.slot new ∧
        Handler.PassedFits d.inputs call ∧ d.CalleeAccepts { g d.c.slot with } call v new)
    (other : d.inputs.key call.progSlot ≠ d.pid) (funds : d.LamportsFit)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits d.inputs := by trivial)
    (kept : ∀ i a slot b, call.target.apartFrom ((g d.c.slot).targets i)
      (((g d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (fits : n + call.more < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok :=
  d.meets_signed_closes_routed g target dest (Routes.of_rows table member unique) safe bound sized writableTarget
    writableDest separate distinctSpec long met bounded pda calls other funds apart room inside kept fits

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."

end LeanSVM.Verify.Attempt
