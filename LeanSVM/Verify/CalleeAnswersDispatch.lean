import LeanSVM.Verify.CalleeAnswers
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TransactionHandlerWorks

/-! `Runs` across `CheckedDispatch.dispatchRows` and `CheckedDispatch.exactly` (lean-svm#235). -/
set_option autoImplicit false

namespace LeanSVM.Verify.CheckedDispatch
open LeanSVM LeanSVM.Verify

/-- Non-emptiness and first opcode byte of an instruction whose byte list is `op :: rest`. -/
theorem opcode_head_of_data {ix : ByteArray} {op : UInt8} {rest : List UInt8}
    (dataIs : ix.data.toList = op :: rest) : 0 < ix.size /\ byteArrayRead ix 0 = op := by
  have nonEmpty : 0 < ix.size := by
    have hLen : ix.data.size = rest.length + 1 := by
      rw [<- Array.length_toList, dataIs]
      rfl
    change 0 < ix.data.size
    omega
  refine And.intro nonEmpty ?_
  unfold byteArrayRead
  rw [dite_eq_left nonEmpty]
  change ix.data[0]'nonEmpty = op
  have h0 : ix.data.toList[0]'(Array.length_toList ▸ nonEmpty) = op := by
    simp only [dataIs, List.getElem_cons_zero]
  simpa [Array.getElem_toList] using h0

/-- Lift `Runs` across `CheckedDispatch.dispatchRows` and `CheckedDispatch.exactly`, reusing the original
`Runs` witnesses (`signers`, `ix`) and post-state (`post`). -/
theorem runs_of_dispatchRows_exactly {rows : OpcodeRows} {bad tooMany : UInt64} {n : Nat}
    {rowEntry : Ptr -> SolanaM Unit} {caller pid : Pubkey} {op : UInt8} {rest : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {c : Chain}
    (member : (op, exactly n rowEntry tooMany) ∈ rows) (uniqueRows : (rows.map Prod.fst).Nodup)
    (whole : accounts.length = n) (runs : Runs caller pid rowEntry (op :: rest) accounts c)
    (fits : n < 2 ^ 64 := by decide) :
    Runs caller pid (dispatchRows rows bad) (op :: rest) accounts c := by
  obtain ⟨sg, ix, dataIs, signers, unique, bounds, body⟩ := runs
  refine ⟨sg, ix, dataIs, signers, unique, bounds, fun inner linked returns policy unlinked => ?_⟩
  obtain ⟨post, run, own, lamports, noCaller⟩ := body inner linked returns policy unlinked
  obtain ⟨nonEmpty, headOp⟩ := opcode_head_of_data dataIs
  let st := { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
    linkedCalleeProgs := linked, cpiReturnDataHandler := returns }
  have hDisp : dispatchRows rows bad ACC_MEM_LO st = exactly n rowEntry tooMany ACC_MEM_LO st :=
    Handler.dispatchRows_run_at bounds rfl nonEmpty (headOp ▸ member) uniqueRows
  have lenMs : (metasOf accounts).length = n := by
    simp only [metasOf, List.length_map]
    exact whole
  have hEx : exactly n rowEntry tooMany ACC_MEM_LO st = rowEntry ACC_MEM_LO st := by
    rw [exactly_run (st := st) bounds rfl fits, lenMs]
    simp only [Nat.lt_irrefl, ↓reduceIte]
  exact ⟨post, hDisp.trans (hEx.trans run), own, lamports, noCaller⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CheckedDispatch.opcode_head_of_data"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CheckedDispatch.runs_of_dispatchRows_exactly"

end LeanSVM.Verify.CheckedDispatch
