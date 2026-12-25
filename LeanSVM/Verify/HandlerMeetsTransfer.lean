import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.TransactionHandlerTransfer

/-!
# `Attempt.met` and `Attempt.meets` for a handler that ends with a token transfer

`met_transfer`: a successful call met the handler `h`, made exactly the declared transfer by the classic SPL Token
program, and wrote the declared words. `meets_transfer` is the converse: a call that meets `h`, and whose accounts
SPL Token accepts (`Handler.CanSend`), succeeds. Both are for `programs := .classic`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Attempt
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.HandlerContract

variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n)
  {k : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β) {spl : SplTransferCall (Fin n) α β}
  {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}

/-- What a handler that ends with the transfer `spl` did, for the values that it read and calculated. -/
structure Sent (H : Handler k (Fin n) len α β) (spl : SplTransferCall (Fin n) α β) (v : α) (new : β) : Prop where
  long : len.toNat ≤ d.ix.size
  read : H.read.eval d.inputs = .ok v
  computed : (H.compute v d.c.slot).eval = .ok new
  token : d.key spl.tokProg = splTokenProgId
  call : ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
    [(d.key spl.src, true, false), (d.key spl.mint, false, false), (d.key spl.dst, true, false),
      (d.key spl.authAcct, false, true)] (CallRecord.transferCheckedData (spl.amount v new) (spl.decimals v))
  authority : spl.auth.AuthOk d.inputs d.sg v
  moved : Transferred d.c d.committed (d.key spl.mint) (d.key spl.src) (d.key spl.dst) (d.key spl.authAcct)
    (spl.amount v new)
  wrote : WroteBut d.c d.committed d.pid
    (List.ofFn fun i => (d.key (H.targets i), (H.fields i v d.c.slot new).words)) [d.key spl.src, d.key spl.dst]

/-- **A successful call met the handler and made its transfer.** -/
theorem met_transfer (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (declared : ∀ a slot new p, (h d.c.slot).after a slot new p = spl.run a new p)
    (classic : spl.programs = .classic) (distinct : spl.src ≠ spl.dst)
    (clean : ∀ i, (h d.c.slot).targets i ≠ spl.src ∧ (h d.c.slot).targets i ≠ spl.dst) (ok : d.ok)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.Meets (h d.c.slot) ∧ ∃ v new, d.Sent (h d.c.slot) spl v new := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (.of_rows table member unique) ok) fits
  obtain ⟨_, v, new, _, _, read, computed, _, allowed, call, sent⟩ := Handler.ran_transfer h safe bound (spl := spl)
    (when_ := fun _ _ _ => true) declared d.fits ran distinct clean fits
  obtain ⟨_, _, same, stack, now, _, none_, _, _, _, _, _, _, run, _⟩ := ran
  obtain ⟨_, _, _, _, _, _, long, _⟩ := Handler.ran_from h safe bound d.fits same stack now none_ run fits
  rw [classic] at allowed
  have token : d.key spl.tokProg = splTokenProgId := eq_of_beq allowed
  obtain ⟨authority, moved, wrote⟩ := sent token
  exact ⟨d.met h table member safe bound ok fits unique, v, new, long, read, computed, token, token ▸ call, authority, moved,
    wrote⟩

/-- **A call that meets the handler, and whose accounts SPL Token accepts, succeeds.** -/
theorem meets_transfer (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (declared : ∀ a slot new p, (h d.c.slot).after a slot new p = spl.run a new p)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2)
    (four : [spl.src, spl.mint, spl.dst, spl.authAcct].Nodup)
    (clean : ∀ i, (h d.c.slot).targets i ≠ spl.src ∧ (h d.c.slot).targets i ≠ spl.mint ∧
      (h d.c.slot).targets i ≠ spl.dst)
    (long : len.toNat ≤ d.ix.size) (met : d.Meets (h d.c.slot))
    (can : ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      Handler.CanSend spl d.inputs d.sg v new)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have prefixUnique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry h getClockSlot dupErr, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  obtain ⟨_, _, _, _, post, run, -, -, shown⟩ := Handler.works_transfer h safe bound (dupErr := dupErr) (spl := spl)
    (when_ := fun _ _ _ => true) declared dep (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi)
    (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩)
    d.fits d.enough prefixUnique long sat (fun p listed => d.apart_of_distinct count distinct (apart p listed)) read
    computed four clean (fun _ => can v new read computed) fits
  refine ⟨post, ?_, shown.1.endAccepted⟩
  rw [d.at_start (.of_rows table member unique), CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  exact run

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."

end LeanSVM.Verify.Attempt
