import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.TransactionHandlerPdaTest

/-!
The set-up of `TransactionHandlerPdaTest` behind a dispatch table, in the words of an attempt (`lean-svm#137`): exactly
when it succeeds, and one call that does.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerMeetsPdaTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TransactionHandlerSignedTest LeanSVM.Verify.TransactionHandlerPdaTest

def program : Ptr → SolanaM Unit :=
  dispatchRows [(1, exactly 5 (Handler.entryPda authority setUp) Err.invalidAccountData)] Err.invalidInstructionData

/-- The set-up succeeds exactly for five different accounts, of which the first is a writable pool of this program with
lamports that signs, and the second is at the one address of that pool. -/
theorem ok_iff (d : Attempt program 1 5) :
    d.ok ↔ d.metas.length = 5 ∧ d.Distinct ∧
      (d.inputs.key 0 ∈ d.sg ∧ d.inputs.writable 0 = true ∧ (d.inputs.acct 0).owner = d.pid ∧
        (d.inputs.acct 0).lamports ≠ 0 ∧ 32 ≤ UInt64.ofNat (d.inputs.acct 0).data.size) ∧
      authority.matchesPda d.inputs = true := by
  constructor
  · intro ok
    obtain ⟨met, pda⟩ := d.met_pda setUp rfl (List.mem_singleton.mpr rfl) (fun _ => setUp_safe _ _)
      (fun _ => setUp_bounded _ _) ok
    have s := met.specs _ (List.mem_singleton.mpr rfl)
    exact ⟨met.count, met.distinct, ⟨of_decide_eq_true (s.signer rfl), s.writable rfl, s.owner, s.lamports rfl,
      s.minSize (by decide)⟩, pda⟩
  · rintro ⟨count, distinct, ⟨signs, writes, owned, live, sized⟩, pda⟩
    refine d.meets_pda setUp rfl (List.mem_singleton.mpr rfl) (fun _ => setUp_safe _ _) (fun _ => setUp_bounded _ _)
      (fun _ _ _ _ => rfl) (fun _ _ no => nomatch no) d.opcode.1
      ⟨count, distinct, fun p member => ?_, (), (), rfl, rfl⟩ ⟨trivial, trivial, ?_, trivial⟩ pda
    · obtain rfl := List.mem_singleton.mp member
      exact ⟨fun _ => writes, fun _ => decide_eq_true signs, owned, fun _ => sized, fun _ _ no => (nomatch no),
        fun _ _ no => (nomatch no), fun _ => live, fun _ no => (nomatch no)⟩
    · change AccountRegion.fits (UInt64.ofNat (d.inputs.acct 0).data.size).toNat 0 8
      have := UInt64.le_iff_toNat_le.mp sized
      exact Nat.le_trans (by decide) this

/-! ### One call that succeeds -/

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def pool : Pubkey := ⟨11, 0, 0, 0⟩

/-- The address of `pool` with number 5. -/
private def address : Pubkey := ⟨5734459557553534251, 5184284971611924122, 13982338523880286995, 17409046322433086968⟩

private def account (key owner : Pubkey) (data : List UInt8) : ChainAcct :=
  { key, owner, lamports := 1, data := ByteArray.mk data.toArray }

private def holdings : List ChainAcct :=
  [account pool programId (u64ToLeBytes 5 ++ List.replicate 24 0), account address ⟨0, 0, 0, 0⟩ [],
   account ⟨13, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ [], account ⟨14, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ [], account ⟨15, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ []]

private def call : Attempt program 1 5 where
  c :=
    { slot := 77
      accts := fun k => holdings.find? (·.key == k)
      keysConsistent := fun k a found => by
        have := List.find?_some found
        exact beq_iff_eq.mp this }
  pid := programId
  sg := [pool]
  ix := ByteArray.mk #[1]
  metas := holdings.map fun a => { key := a.key, isWritable := a.key == pool }
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested programId
  unlinked := unlinked_nil

/-- The conditions of `ok_iff` can hold: the pool signs, and account 1 is its address. -/
theorem succeeds : call.ok := by
  refine (ok_iff call).mpr ⟨rfl, ?_, ?_, ?_⟩
  · unfold Attempt.Distinct
    decide
  · decide +kernel
  · decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerMeetsPdaTest."

end LeanSVM.Verify.HandlerMeetsPdaTest
