import LeanSVM.Verify.CalleeAnswersTransfer
import LeanSVM.Verify.StepHandler

/-!
# `Runs` for a handler that answers in a loop

`runs_of_loop` is `runs_of_quiet` for a handler made with `withLoop`: the loop makes no call and stores into one
account, the program's own. All that is left to prove about the handler is that the instruction succeeds.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepHandler

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract LeanSVM.Verify.PassedWalk

variable {c : Chain} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `whole`: every account that is passed is one of the handler's. -/
theorem runs_of_loop {n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α)
    (safe : ∀ slot, (withLoop h l slot).toUpdateN.Safe) (bound : ∀ slot, (withLoop h l slot).toUpdateN.Bounded)
    (refines : l.Refines) (checked : Checked h l) {accounts : List (Pubkey × Bool × Bool)}
    (whole : accounts.length = n) (caller : Pubkey) {dupErr : UInt64} {data : List UInt8}
    (dataIs : ix.data.toList = data) (signers : ∀ key, key ∈ sg ↔ ∃ w, (key, w, true) ∈ accounts)
    (unique : (accounts.map (·.1)).Nodup) (bounds : AgaveTxBounds c (metasOf accounts) sg ix)
    (succeeds : ∀ inner linked returns, CpiPolicyNested pid inner → PinnedUnlinked linked →
      ∃ post, Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO
        { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    Runs caller pid (Handler.entry (withLoop h l) getClockSlot dupErr) data accounts c := by
  refine VerifiedCpiHandler.runs_of_data caller dataIs signers unique bounds fun inner linked returns policy unlinked =>
    ?_
  obtain ⟨post, run⟩ := succeeds inner linked returns policy unlinked
  obtain ⟨count, a, new, table, -, -, -, -, silent, -, writable, owned, memory⟩ :=
    ran_at h l safe bound refines checked (st := { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns }) bounds rfl rfl rfl rfl run fits
  refine ⟨post, run, silent, ?_, fun j => ?_⟩
  · refine memory.rest.weaken fun x inside => ?_
    obtain ⟨i, unique_, span⟩ := inside
    refine ⟨i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, unique_, span.1, ?_⟩
    have := span.2
    omega
  · have listed : (metasOf accounts).length = n := by
      rw [metasOf, List.length_map]
      exact whole
    have full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true := by
      have keys : ((metasOf accounts).map TxAccMeta.key).Nodup := by
        simp only [metasOf, List.map_map]
        exact unique
      exact (⟨bounds, by rw [List.take_length]; exact keys⟩ :
        StrictInput.Prefix (metasOf accounts).length c (metasOf accounts) sg ix pid).full j j.isLt
    by_cases table_ : j = prefixIndex n count l.table
    · subst table_
      refine .inl ⟨?_, owned⟩
      obtain ⟨m, among, hit⟩ := List.any_eq_true.mp writable
      simp only [Bool.and_eq_true, beq_iff_eq] at hit
      obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp among
      have keys : ((metasOf accounts).map TxAccMeta.key).Nodup := by
        simp only [metasOf, List.map_map]
        exact unique
      have same : i = (prefixIndex n count l.table).val :=
        (List.Nodup.getElem_inj keys (hi := by simpa only [List.length_map] using inside)
          (hj := by simp only [List.length_map, (prefixIndex n count l.table).isLt])).mp (by
            simp only [List.getElem_map]
            exact hit.1)
      subst same
      exact hit.2
    · refine .inr ((memory.data j full).trans ?_)
      exact ite_eq_right table_

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.StepHandler.runs_of_loop"

end LeanSVM.Verify.StepHandler
