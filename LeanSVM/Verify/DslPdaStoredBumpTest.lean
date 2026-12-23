import LeanSVM.Verify.DslPdaCanonicalTest

/-!
# LeanSVM.Verify.DslPdaStoredBumpTest

The hot path of the vote program of `DslPdaCanonicalTest` (`lean-svm#137`): change a vote with the stored bump. The
kernel runs `changeVoteEntry` on whole transactions:
1. `change_vote_accepted`: it changes the choice in the record that `castVoteEntry` wrote, and keeps the bump.
2. `second_record_passes`: **what the check does not prove.** A record at the second valid address, with that bump in
   it, passes, although `PdaCheck` rejects it. So the program must store only bumps that the search found.
3. `foreign_record_rejected`: a record of another program is rejected, also with the right bump in it.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaStoredBumpTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslEvent LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaCanonicalTest

/-- Store a new choice. The bump in byte 8 stays. -/
def changeVote : VerifiedHandler (Fin 3) 8 UInt64 Unit where
  target  := 1
  specs   := [(1, { writable := true, owner := .program, minSize := 16 }), (2, { signer := true })]
  read    := Query.arg 0
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun choice _ _ => Writes.put 0 choice Writes.nil
  event   := fun choice _ _ => ⟨2, choice, 0, 0, 0⟩

def changeVoteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (entryWithPda 3 (voteRecord.storedBump (holder := 1) (off := 8)) (fun _ => changeVote.run noClock) input)

theorem changeVoteEntry_eq (input : Ptr) : changeVoteEntry input =
    entryWithPda 3 (voteRecord.storedBump (holder := 1) (off := 8)) (fun _ => changeVote.run noClock) input :=
  verifiedBody_eq _ _

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``changeVoteEntry with
  | .ok res =>
    if !res.lowerValid then throwError "lowerValid=false"
    if res.heapBytes != 0 then throwError "{res.heapBytes}B heap"
    IO.println s!"[STRICT-CERT OK] changeVoteEntry: insns={res.insns.size} heap={res.heapBytes}B"
  | .error err => throwError "compileEntrypointCertifiedStrict failed: {err}"

/-! ### Whole transactions -/

/-- The data of a vote record. -/
private def vote (choice bump : UInt64) : ByteArray := ByteArray.mk (u64ToLeBytes choice ++ u64ToLeBytes bump).toArray

deriving instance DecidableEq for Except

/-- One vote record `rec` that belongs to `owner`. -/
private def accounts (rec owner : Pubkey) (data : ByteArray) (k : Pubkey) : Option ChainAcct :=
  if k = proposal then some ⟨proposal, progId, 1000, ByteArray.empty, false⟩
  else if k = rec then some ⟨rec, owner, 1000, data, false⟩
  else if k = voter then some ⟨voter, systemProgId, 500, ByteArray.empty, false⟩
  else none

private theorem accounts_key (rec owner : Pubkey) (data : ByteArray) (k : Pubkey) (a : ChainAcct)
    (h : accounts rec owner data k = some a) : a.key = k := by
  unfold accounts at h
  repeat' split at h
  all_goals first | (rename_i hEq
                     cases h
                     exact hEq.symm) | cases h

private def bank (rec owner : Pubkey) (data : ByteArray) : Chain :=
  { accts := accounts rec owner data, keysConsistent := accounts_key rec owner data }

private def metas (rec : Pubkey) : List TxAccMeta := [⟨proposal, false⟩, ⟨rec, true⟩, ⟨voter, false⟩]

/-- Change the choice to 9. -/
private def nine : ByteArray := ByteArray.mk (u64ToLeBytes 9).toArray

private def run (rec owner : Pubkey) (data : ByteArray) : SvmStep Unit :=
  changeVoteEntry ACC_MEM_LO (serializeTx (bank rec owner data) (metas rec) [voter] nine progId)

/-- The bytes of the record after the transaction, or the error code. -/
private def result (rec owner : Pubkey) (data : ByteArray) : Except UInt64 (Option (List UInt8)) :=
  match run rec owner data with
  | .ok _ s => .ok (((commitStep (bank rec owner data) ⟨progId, metas rec, [voter]⟩ (.ok () s)).accts rec).map
      fun a => a.data.data.toList)
  | .err e _ => .error e

/-- The record that `castVoteEntry` wrote (`canonical_record_accepted`: choice 7, found bump 255) gets the new choice,
    and keeps the bump. -/
theorem change_vote_accepted :
    result record progId (vote 7 255) = .ok (some (vote 9 255).data.toList) := by decide +kernel

/-- **What the check does not prove.** A record at the second valid address passes if it holds the bump of that
    address. `PdaCheck` rejects the same account (`second_record_rejected`). So the program must never store a bump
    that the search did not find. -/
theorem second_record_passes :
    result secondRecord progId (vote 7 254) = .ok (some (vote 9 254).data.toList) := by decide +kernel

/-- An account of another program is rejected, even with the found bump in it. The owner is compared after the address,
    so that a call that succeeds costs the least. -/
theorem foreign_record_rejected :
    result record systemProgId (vote 7 255) = .error Err.invalidSeeds := by decide +kernel

end LeanSVM.Verify.DslPdaStoredBumpTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaStoredBumpTest."
