import LeanSVM.Verify.TransferAccepted
import LeanSVM.Verify.TransactionHandlerSignedWorksTest

/-!
`Handler.works_signed` and `Handler.accepted_signed` with the classic token program's `Transfer`, as
`defaultCpiHandler` models it: the pool of `TransactionHandlerSignedTest` pays its rewards out of a token account of its
own address. All premises hold on a concrete chain: the instruction is a step of the transaction model, it made the
transfer, and the tokens arrived.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerTransferWorksTest

open LeanSVM LeanSVM.CPI LeanSVM.Verify ConstructiveChainAuto TxForward HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.TransactionHandlerSignedTest LeanSVM.Verify.TransactionHandlerSignedWorksTest
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def pool : Pubkey := ⟨11, 0, 0, 0⟩
private def mint : Pubkey := ⟨13, 0, 0, 0⟩
private def vault : Pubkey := ⟨15, 0, 0, 0⟩
private def dst : Pubkey := ⟨14, 0, 0, 0⟩

/-- The address of `pool` with number 5, at bump 255. -/
private def pda : Pubkey := ⟨5734459557553534251, 5184284971611924122, 13982338523880286995, 17409046322433086968⟩

private def account (key holder : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner := holder, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- A token account of `mint` that `holder` owns, with `amount` tokens. -/
private def tokens (holder : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes mint ++ pubkeyToBytes holder ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0

private def holdings : List ChainAcct :=
  [account pool programId (u64ToLeBytes 5 ++ u64ToLeBytes 40 ++ u64ToLeBytes 0 ++ [255] ++ List.replicate 7 0),
   account pda ⟨0, 0, 0, 0⟩ [], account vault splTokenProgId (tokens pda 100),
    account dst splTokenProgId (tokens pool 3),
   account splTokenProgId ⟨2, 0, 0, 0⟩ [] true]

private def chain : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [{ key := pool, isWritable := true }, { key := pda, isWritable := false }, { key := vault, isWritable := true },
   { key := dst, isWritable := true }, { key := splTokenProgId, isWritable := false }]

private def packet : ByteArray := ByteArray.mk #[2]

private def entrypoint : Ptr → SolanaM Unit :=
  Handler.signedEntry gate startEpoch sendRewards (fun due _ _ => due != 0)

private def deployment : Deployment :=
  { progId := programId, entrypoint, isOffCurve := fun _ => False, isProgPda := fun _ => False,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

private theorem sized : Handler.WellSized sendRewards := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ is => nomatch is⟩
  · change 9 ≤ 16
    decide
  all_goals
    simp only [sendRewards, BoundCpiSpecExt.unsigned]
    decide

/-- The token program accepts the `Transfer` of the rewards on any chain that has the two accounts as here. -/
private theorem token_accepts (c : Chain) (vaultSame : c.acctOrEmpty vault = chain.acctOrEmpty vault)
    (dstSame : c.acctOrEmpty dst = chain.acctOrEmpty dst) :
    Accepts defaultCpiHandler splTokenProgId (SplTransfer.data 40) (SplTransfer.accounts vault dst pda) c := by
  have mintIs : (c.acctOrEmpty vault).splMint = mint := by
    rw [vaultSame]
    decide +kernel
  have ready : SplTransfer.TransferReady c vault dst pda 40 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsTokenAccount
      rw [vaultSame]
      decide +kernel
    · unfold IsTokenAccount
      rw [mintIs, dstSame]
      decide +kernel
    all_goals
      simp only [vaultSame, dstSame]
      decide +kernel
  refine SplTransfer.accepts_of_ready (defaultCpiHandler_satisfies_cpiPolicyNested programId) (by decide) ready ?_
  rw [vaultSame]
  decide +kernel

/-- The same run as `pays`, keeping the handler of the calls. -/
private theorem pays_ran : ∃ made c', EntryStep deployment chain (.ours metas [] packet [made]) c' ∧
    RanWith defaultCpiHandler entrypoint chain metas [] packet programId c' [made] := by
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
    fun _ no => nomatch no
  have bounds : AgaveTxBounds chain metas [] packet := by
    unfold AgaveTxBounds
    decide +kernel
  have key : gate.key.get (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5) = pda := by
    decide +kernel
  have signerKey : (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5).key 1 = pda := by
    decide +kernel
  have done := Handler.works_signed (c := chain) (ms := metas) (sg := []) (ix := packet) (authority := gate)
    startEpoch (call := sendRewards) (when_ := fun due _ _ => due != 0) (dupErr := Err.invalidAccountData)
    (owned := rfl) (unsigned := fun _ _ _ => rfl) (safe _) (bounded _) sized deployment
    (cpi := defaultCpiHandler) (linked := []) (returns := fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested _) unlinked_nil rfl signed bounds
    (by decide) (by decide) (by decide) (v := (40 : UInt64)) (new := ())
    (bounded_pool _ (by decide +kernel)) (by decide +kernel)
    (sat_pool _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (fun _ no => nomatch no) rfl rfl
    (fun _ => by
      change Handler.CanCall (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5)
        [gate.key.get (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5)]
        splTokenProgId sendRewards 40 100 ()
      rw [key]
      refine ⟨by decide +kernel, by decide +kernel, fun e member wants => ?_, fun e member wants => ?_⟩
      all_goals
        change e ∈ [(2, true, false), (3, true, false), (1, false, true)] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
      all_goals
        first
          | exact absurd wants (by decide)
          | decide +kernel)
    (fun _ c₁ wrote => by
      have accounts : Handler.calledWith (trailingInputs chain metas [] packet deployment.progId
          (prefixIndex 5 (by decide)) 5) sendRewards 40 chain.slot () =
            SplTransfer.accounts vault dst pda := by decide +kernel
      rw [accounts]
      have kept : ∀ k, k ≠ pool → c₁.acctOrEmpty k = chain.acctOrEmpty k := fun k other =>
        wrote.others k fun listed => other (by
          have same : (List.ofFn fun i => ((trailingInputs chain metas [] packet deployment.progId
              (prefixIndex 5 (by decide)) 5).key ((startEpoch chain.slot).targets i),
              ((startEpoch chain.slot).fields i 40 chain.slot ()).words)).map Prod.fst = [pool] := by decide +kernel
          rw [same] at listed
          exact List.mem_singleton.mp listed)
      exact token_accepts c₁ (kept _ (by decide)) (kept _ (by decide)))
  obtain ⟨calls, c', step, called, -, post, run, recorded, held, -⟩ := done
  obtain ⟨made, one, -⟩ := called
  subst one
  refine ⟨made, c', step, _, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, run, held, recorded⟩

/-- Rewards are due: the instruction is a step of the transaction model, and it made the `Transfer`, signed for the
pool's address, under `defaultCpiHandler`. -/
theorem pays_step : ∃ made c', EntryStep deployment chain (.ours metas [] packet [made]) c' := by
  obtain ⟨made, c', step, -⟩ := pays_ran
  exact ⟨made, c', step⟩

/-- The pool's rewards arrive: the instruction is a step of the transaction model, under `defaultCpiHandler`, and after
it 40 tokens have left the pool's token account and are in the other one. -/
theorem pays : ∃ made c', EntryStep deployment chain (.ours metas [] packet [made]) c' ∧
    Transferred chain c' mint vault dst pda 40 := by
  obtain ⟨made, c', step, ran⟩ := pays_ran
  refine ⟨made, c', step, ?_⟩
  obtain ⟨_, v, new, -, -, -, read, computed, -, -, -, -, -, took⟩ :=
    Handler.accepted_signed (c := chain) (ms := metas) (sg := []) (ix := packet) (authority := gate)
      startEpoch (call := sendRewards) (when_ := fun due _ _ => due != 0) (dupErr := Err.invalidAccountData)
      (owned := rfl) (unsigned := fun _ _ _ => rfl) (safe _) (bounded _) sized
      (by
        unfold AgaveTxBounds
        decide +kernel)
      ran
  have due : v = 40 := by
    have held : (startEpoch chain.slot).read.eval
        (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5) = .ok 40 := by rfl
    exact Except.ok.inj (read.symm.trans held)
  subst due
  cases new
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := took (by decide)
  have accounts : Handler.calledWith (trailingInputs chain metas [] packet programId
      (prefixIndex 5 (by decide)) 5) sendRewards 40 chain.slot () =
        SplTransfer.accounts vault dst pda := by decide +kernel
  have program : (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5).key
      sendRewards.progSlot = splTokenProgId := by decide +kernel
  have bytes : (sendRewards.data 40 chain.slot ()).toBytes = SplTransfer.data 40 := by decide +kernel
  rw [accounts, program] at answered
  rw [accounts, program, bytes] at presents
  have kept : ∀ k, k ≠ pool → c₁.acctOrEmpty k = chain.acctOrEmpty k := fun k other =>
    wrote.others k fun listed => other (by
      have same : (List.ofFn fun i => ((trailingInputs chain metas [] packet programId
          (prefixIndex 5 (by decide)) 5).key ((startEpoch chain.slot).targets i),
          ((startEpoch chain.slot).fields i 40 chain.slot ()).words)).map Prod.fst = [pool] := by decide +kernel
      rw [same] at listed
      exact List.mem_singleton.mp listed)
  have moved := SplTransfer.transferred presents (by decide) (by decide) accepted answered
  have vaultSame := kept vault (by decide)
  have dstSame := kept dst (by decide)
  have mintIs : (c₁.acctOrEmpty vault).splMint = mint := by
    rw [vaultSame]
    decide +kernel
  rw [mintIs] at moved
  obtain ⟨source, destination, allowed, left, arrived, sourceBytes, sourceByOwner, destinationBytes, wrapped, unwrapped⟩ := moved
  unfold IsTokenAccount at source destination
  rw [vaultSame] at source allowed left sourceBytes sourceByOwner wrapped unwrapped
  rw [dstSame] at destination arrived destinationBytes wrapped unwrapped
  exact ⟨source, destination, allowed, left, arrived, sourceBytes, sourceByOwner, destinationBytes, wrapped, unwrapped⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerTransferWorksTest."

end LeanSVM.Verify.TransactionHandlerTransferWorksTest
