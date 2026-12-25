import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.TransactionHandlerPdaWorks

/-!
# What a handler behind an address check asks, in the words of an attempt

`met_pda` and `meets_pda` are `Attempt.met` and `Attempt.meets` for `Handler.entryPda` (`lean-svm#137`). The handler is
the one with the signer of the check, so its `signer.bump` is `check.bump d.inputs`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt

namespace Attempt
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n)
  {k : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
  (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {owned : check.seeds.prog = .program}
  {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}

/-- **A successful call met the handler, and the checked account was at the address of its seeds.** -/
theorem met_pda_routed (routed : Routes entryPoint op
      (CheckedDispatch.exactly n (Handler.entryPda check h dupErr owned) tooMany))
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) :
    d.Meets (h (check.signer d.inputs) d.c.slot) ∧ check.matchesPda d.inputs = true := by
  have ran := d.ran_routed routed ok
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits ran fits
  obtain ⟨_, v, new, b, _, _, _, pda, sat, read, computed, _, slots, _⟩ := Handler.ran_pda h safe bound d.fits ran fits
  refine ⟨⟨count, d.distinct_of_apart count fun i j ne same => ne ?_, sat, v, new, read, computed⟩, pda⟩
  have ni := (slots i).1
  have nj := (slots j).1
  exact Fin.ext (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex n d.enough i).isLt
    (prefixIndex n d.enough j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) same)

/-- `met_pda_routed` behind a dispatch table. -/
theorem met_pda (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entryPda check h dupErr owned) tooMany) ∈ rows)
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.Meets (h (check.signer d.inputs) d.c.slot) ∧ check.matchesPda d.inputs = true :=
  d.met_pda_routed h (Routes.of_rows table member unique) safe bound ok fits

/-- **A call that meets a handler without effects after its writes succeeds, if the address check accepts.** `bounded`:
the seeds lie within their accounts. -/
theorem meets_pda_routed (routed : Routes entryPoint op
      (CheckedDispatch.exactly n (Handler.entryPda check h dupErr owned) tooMany))
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer d.c.slot).after v d.c.slot new p = Pure.pure ())
    (apart : ∀ signer, ∀ p ∈ (h signer d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets (h (check.signer d.inputs) d.c.slot)) (bounded : check.bounded d.inputs)
    (pda : check.matchesPda d.inputs = true) (fits : n < 2 ^ 64 := by decide) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have prefixUnique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entryPda check h dupErr owned, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  obtain ⟨_, _, _, post, run, -, -, accepted⟩ := Handler.works_pda_no_call h (dupErr := dupErr) (owned := owned) safe
    bound quiet dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough prefixUnique long bounded pda sat
    (fun p listed => d.apart_of_distinct count distinct (apart _ p listed)) read computed
  refine ⟨post, ?_, accepted⟩
  rw [d.at_start routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

/-- `meets_pda_routed` behind a dispatch table. -/
theorem meets_pda (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entryPda check h dupErr owned) tooMany) ∈ rows)
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer d.c.slot).after v d.c.slot new p = Pure.pure ())
    (apart : ∀ signer, ∀ p ∈ (h signer d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets (h (check.signer d.inputs) d.c.slot)) (bounded : check.bounded d.inputs)
    (pda : check.matchesPda d.inputs = true) (fits : n < 2 ^ 64 := by decide)
    (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok :=
  d.meets_pda_routed h (Routes.of_rows table member unique) safe bound quiet apart long met bounded pda fits

end Attempt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."

end LeanSVM.Verify
