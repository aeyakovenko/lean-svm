import LeanSVM.Verify.BurnAccepted
import LeanSVM.Verify.TransactionHandlerSignedWorksTest

/-!
`Handler.works_signed` and `Handler.accepted_signed` with the classic token program's `Burn`, as
`defaultCpiHandler` models it: the pool of `TransactionHandlerSignedTest` burns its due rewards from a token
account of its own address. All premises hold on a concrete chain: the instruction is a step of the modeled
transaction (`EntryStep` and `TransactionStep`), it made the `Burn`, and the source balance and mint supply
decreased by 40 via `SplBurn.burned`. When the vault holds only 39 tokens, no `EntryStep` (or single-entry
`TransactionStep`) can succeed under any `CpiPolicyNested` handler.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerBurnWorksTest

open LeanSVM LeanSVM.CPI LeanSVM.Verify ConstructiveChainAuto TxForward HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.TransactionHandlerSignedTest LeanSVM.Verify.TransactionHandlerSignedWorksTest
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def pool : Pubkey := ⟨11, 0, 0, 0⟩
private def vault : Pubkey := ⟨15, 0, 0, 0⟩
private def mint : Pubkey := ⟨13, 0, 0, 0⟩

/-- The address of `pool` with number 5, at bump 255. -/
private def pda : Pubkey :=
  ⟨5734459557553534251, 5184284971611924122, 13982338523880286995, 17409046322433086968⟩

/-- The amount due, burned from the vault (2) against its mint (3), signed for account 1. -/
def burnRewards : BoundCpiSpecExt (Fin 5) UInt64 Unit :=
  .unsigned (.const splTokenProgId) 4 256 16
    (fun due _ _ => IxBytes.u8 8 (IxBytes.u64 due IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 2 true false (BoundEntries.cons 3 true false
      (BoundEntries.cons 1 false true BoundEntries.nil)))

private def account (key holder : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner := holder, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- An initialized non-native token account of `mint` that `holder` owns, with `amount` tokens. -/
private def tokens (holder : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes mint ++ pubkeyToBytes holder ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0

/-- An initialized classic mint with supply 500 and 6 decimals. -/
private def mintData : List UInt8 :=
  List.replicate 36 0 ++ u64ToLeBytes 500 ++ [6, 1] ++ List.replicate 36 0

private def holdings (bal : UInt64) : List ChainAcct :=
  [account pool programId (u64ToLeBytes 5 ++ u64ToLeBytes 40 ++ u64ToLeBytes 0 ++ [255] ++ List.replicate 7 0),
   account pda ⟨0, 0, 0, 0⟩ [], account vault splTokenProgId (tokens pda bal),
   account mint splTokenProgId mintData, account splTokenProgId ⟨2, 0, 0, 0⟩ [] true]

private def chain (bal : UInt64) : Chain :=
  { slot := 100
    accts := fun k => (holdings bal).find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [{ key := pool, isWritable := true }, { key := pda, isWritable := false }, { key := vault, isWritable := true },
   { key := mint, isWritable := true }, { key := splTokenProgId, isWritable := false }]

private def packet : ByteArray := ByteArray.mk #[2]

private def entrypoint : Ptr → SolanaM Unit :=
  Handler.signedEntry gate startEpoch burnRewards (fun due _ _ => due != 0)

private def deployment : Deployment :=
  { progId := programId, entrypoint, isOffCurve := fun _ => False, isProgPda := fun _ => False,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

private theorem sized : Handler.WellSized burnRewards := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ is => nomatch is⟩
  · change 9 ≤ 16
    decide
  all_goals
    simp only [burnRewards, BoundCpiSpecExt.unsigned]
    decide

private theorem reap_acctOrEmpty_eq {c : Chain} {k : Pubkey} (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty at live ⊢
  cases h : c.accts k with
  | none =>
    rw [h] at live
    exact absurd rfl live
  | some a =>
    rw [h] at live
    have kept : (reapZeroLamportAccounts c).accts k = some a :=
      reapZeroLamportAccounts_accts_some.mpr ⟨h, live⟩
    rw [kept]

/-- The token program accepts the `Burn` of 40 tokens on any chain that matches `chain 100` on `vault` and `mint`. -/
private theorem token_accepts (c : Chain) (vaultSame : c.acctOrEmpty vault = (chain 100).acctOrEmpty vault)
    (mintSame : c.acctOrEmpty mint = (chain 100).acctOrEmpty mint) :
    Accepts defaultCpiHandler splTokenProgId (SplBurn.data 40) (SplBurn.accounts vault mint pda) c := by
  have ready : SplBurn.BurnReady c vault mint pda 40 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsTokenAccount
      rw [vaultSame]
      decide +kernel
    all_goals
      simp only [vaultSame, mintSame]
      decide +kernel
  exact SplBurn.accepts_of_ready (defaultCpiHandler_satisfies_cpiPolicyNested programId) (by decide) ready

/-- The same run as `burns`, keeping the CPI handler for `Handler.accepted_signed`. -/
private theorem burns_ran : ∃ made c', EntryStep deployment (chain 100) (.ours metas [] packet [made]) c' ∧
    RanWith defaultCpiHandler entrypoint (chain 100) metas [] packet programId c' [made] := by
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
    fun _ no => nomatch no
  have bounds : AgaveTxBounds (chain 100) metas [] packet := by
    unfold AgaveTxBounds
    decide +kernel
  have key :
      gate.key.get (trailingInputs (chain 100) metas [] packet programId (prefixIndex 5 (by decide)) 5) = pda := by
    decide +kernel
  have done := Handler.works_signed (c := chain 100) (ms := metas) (sg := []) (ix := packet) (authority := gate)
    startEpoch (call := burnRewards) (when_ := fun due _ _ => due != 0) (dupErr := Err.invalidAccountData)
    (owned := rfl) (unsigned := fun _ _ _ => rfl) (safe _) (bounded _) sized deployment
    (cpi := defaultCpiHandler) (linked := []) (returns := fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested _) unlinked_nil rfl signed bounds
    (by decide) (by decide) (by decide) (v := (40 : UInt64)) (new := ())
    (bounded_pool _ (by decide +kernel)) (by decide +kernel)
    (sat_pool _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (fun _ no => nomatch no) rfl rfl
    (fun _ => by
      change Handler.CanCall (trailingInputs (chain 100) metas [] packet programId (prefixIndex 5 (by decide)) 5)
        [gate.key.get (trailingInputs (chain 100) metas [] packet programId (prefixIndex 5 (by decide)) 5)]
        splTokenProgId burnRewards 40 100 ()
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
      have accounts : Handler.calledWith (trailingInputs (chain 100) metas [] packet deployment.progId
          (prefixIndex 5 (by decide)) 5) burnRewards 40 (chain 100).slot () =
            SplBurn.accounts vault mint pda := by decide +kernel
      rw [accounts]
      have kept : ∀ k, k ≠ pool → c₁.acctOrEmpty k = (chain 100).acctOrEmpty k := fun k other =>
        wrote.others k fun listed => other (by
          have same : (List.ofFn fun i => ((trailingInputs (chain 100) metas [] packet deployment.progId
              (prefixIndex 5 (by decide)) 5).key ((startEpoch (chain 100).slot).targets i),
              ((startEpoch (chain 100).slot).fields i 40 (chain 100).slot ()).words)).map Prod.fst = [pool] := by
            decide +kernel
          rw [same] at listed
          exact List.mem_singleton.mp listed)
      exact token_accepts c₁ (kept _ (by decide)) (kept _ (by decide)))
  obtain ⟨calls, c', step, called, -, post, run, recorded, held⟩ := done
  obtain ⟨made, one, -⟩ := called
  subst one
  refine ⟨made, c', step, _, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, run, held, recorded⟩

/-- Rewards are due: the instruction is a step of the transaction model, and it made the `Burn`, signed for the
pool's address, under `defaultCpiHandler`. -/
theorem burns_step : ∃ made c', EntryStep deployment (chain 100) (.ours metas [] packet [made]) c' := by
  obtain ⟨made, c', step, -⟩ := burns_ran
  exact ⟨made, c', step⟩

/-- End-to-end classic `Burn` at the `EntryStep` level: the instruction succeeds under `defaultCpiHandler`, and via
`SplBurn.burned` 40 tokens leave the vault and the mint supply drops by 40. -/
theorem burns : ∃ made c', EntryStep deployment (chain 100) (.ours metas [] packet [made]) c' ∧
    Burned (chain 100) c' mint vault pda 40 := by
  obtain ⟨made, c', step, ran⟩ := burns_ran
  refine ⟨made, c', step, ?_⟩
  obtain ⟨_, v, new, -, -, -, read, computed, -, -, -, -, -, took⟩ :=
    Handler.accepted_signed (c := chain 100) (ms := metas) (sg := []) (ix := packet) (authority := gate)
      startEpoch (call := burnRewards) (when_ := fun due _ _ => due != 0) (dupErr := Err.invalidAccountData)
      (owned := rfl) (unsigned := fun _ _ _ => rfl) (safe _) (bounded _) sized
      (by
        unfold AgaveTxBounds
        decide +kernel)
      ran
  have due : v = 40 := by
    have held : (startEpoch (chain 100).slot).read.eval
        (trailingInputs (chain 100) metas [] packet programId (prefixIndex 5 (by decide)) 5) = .ok 40 := by rfl
    exact Except.ok.inj (read.symm.trans held)
  subst due
  cases new
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := took (by decide)
  have accounts : Handler.calledWith (trailingInputs (chain 100) metas [] packet programId
      (prefixIndex 5 (by decide)) 5) burnRewards 40 (chain 100).slot () =
        SplBurn.accounts vault mint pda := by decide +kernel
  have program : (trailingInputs (chain 100) metas [] packet programId (prefixIndex 5 (by decide)) 5).key
      burnRewards.progSlot = splTokenProgId := by decide +kernel
  have bytes : (burnRewards.data 40 (chain 100).slot ()).toBytes = SplBurn.data 40 := by decide +kernel
  rw [accounts, program] at answered
  rw [accounts, program, bytes] at presents
  have kept : ∀ k, k ≠ pool → c₁.acctOrEmpty k = (chain 100).acctOrEmpty k := fun k other =>
    wrote.others k fun listed => other (by
      have same : (List.ofFn fun i => ((trailingInputs (chain 100) metas [] packet programId
          (prefixIndex 5 (by decide)) 5).key ((startEpoch (chain 100).slot).targets i),
          ((startEpoch (chain 100).slot).fields i 40 (chain 100).slot ()).words)).map Prod.fst = [pool] := by
        decide +kernel
      rw [same] at listed
      exact List.mem_singleton.mp listed)
  have gone := SplBurn.burned presents (by decide) (by decide) accepted answered
  have vaultSame := kept vault (by decide)
  have mintSame := kept mint (by decide)
  obtain ⟨source, mintAccount, allowed, left, supply, sourceBytes, sourceKept,
      sourceByOwner, mintBytes, lamports⟩ := gone
  unfold IsTokenAccount at source
  rw [vaultSame] at source allowed left sourceBytes sourceKept sourceByOwner lamports
  rw [mintSame] at mintAccount supply mintBytes lamports
  exact ⟨source, mintAccount, allowed, left, supply, sourceBytes, sourceKept, sourceByOwner, mintBytes, lamports⟩

/-- Complete modeled transaction (`TransactionStep`, including end-of-tx reaping) with explicit post-tx source and
mint deltas via `SplBurn.burned`: vault drops from 100 to 60 and mint supply drops from 500 to 460. -/
theorem burns_transaction :
    ∃ made c', TransactionStep deployment (chain 100) [.ours metas [] packet [made]] c' ∧
      Burned (chain 100) c' mint vault pda 40 ∧
      (c'.acctOrEmpty vault).splAmount = 60 ∧ (c'.acctOrEmpty mint).splSupply = 460 := by
  obtain ⟨made, mid, step, gone⟩ := burns
  have tx : TransactionStep deployment (chain 100) [.ours metas [] packet [made]] (reapZeroLamportAccounts mid) :=
    TransactionStep.transaction (.cons step (.nil mid))
  have vaultLive : (mid.acctOrEmpty vault).lamports ≠ 0 := by
    rw [gone.lamports.1]
    decide +kernel
  have mintLive : (mid.acctOrEmpty mint).lamports ≠ 0 := by
    rw [gone.lamports.2]
    decide +kernel
  have vaultReap : (reapZeroLamportAccounts mid).acctOrEmpty vault = mid.acctOrEmpty vault :=
    reap_acctOrEmpty_eq vaultLive
  have mintReap : (reapZeroLamportAccounts mid).acctOrEmpty mint = mid.acctOrEmpty mint :=
    reap_acctOrEmpty_eq mintLive
  have goneReap : Burned (chain 100) (reapZeroLamportAccounts mid) mint vault pda 40 := by
    obtain ⟨source, mintAccount, allowed, left, supply, sourceBytes, sourceKept,
        sourceByOwner, mintBytes, lamports⟩ := gone
    rw [← vaultReap] at left sourceBytes sourceKept sourceByOwner lamports
    rw [← mintReap] at supply mintBytes lamports
    exact ⟨source, mintAccount, allowed, left, supply, sourceBytes, sourceKept, sourceByOwner, mintBytes, lamports⟩
  have srcBal : ((reapZeroLamportAccounts mid).acctOrEmpty vault).splAmount = 60 := by
    have hLeft := goneReap.left
    have hInit : ((chain 100).acctOrEmpty vault).splAmount.toNat = 100 := by decide +kernel
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h60 : (60 : UInt64).toNat = 60 := rfl
    exact UInt64.toNat_inj.mp (by omega)
  have mintSup : ((reapZeroLamportAccounts mid).acctOrEmpty mint).splSupply = 460 := by
    have hSup := goneReap.supply
    have hInit : ((chain 100).acctOrEmpty mint).splSupply.toNat = 500 := by decide +kernel
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h460 : (460 : UInt64).toNat = 460 := rfl
    exact UInt64.toNat_inj.mp (by omega)
  exact ⟨made, reapZeroLamportAccounts mid, tx, goneReap, srcBal, mintSup⟩

/-- Insufficient-balance negative witness: when the vault holds only 39 tokens and 40 are due, no `EntryStep`
(under any `CpiPolicyNested` handler) can succeed. -/
theorem short_balance_rejected {calls : List CpiCall} {c' : Chain} :
    ¬ EntryStep deployment (chain 39) (.ours metas [] packet calls) c' := by
  intro step
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ bounds unlinked ok recorded =>
    let s0 : SvmState :=
      { serializeTxWithCpi (chain 39) metas [] packet programId cpi with
        linkedCalleeProgs := linked, cpiReturnDataHandler := returns }
    have ran : RanWith cpi entrypoint (chain 39) metas [] packet programId
        (commitIx (chain 39) metas [] post) calls :=
      ⟨s0, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, ok, rfl, recorded⟩
    obtain ⟨_, v, new, -, -, -, read, -, -, -, -, -, -, took⟩ :=
      Handler.accepted_signed (c := chain 39) (ms := metas) (sg := []) (ix := packet) (authority := gate)
        startEpoch (call := burnRewards) (when_ := fun due _ _ => due != 0) (dupErr := Err.invalidAccountData)
        (owned := rfl) (unsigned := fun _ _ _ => rfl) (safe _) (bounded _) sized bounds ran
    have due : v = 40 := by
      have held : (startEpoch (chain 39).slot).read.eval
          (trailingInputs (chain 39) metas [] packet programId (prefixIndex 5 (by decide)) 5) = .ok 40 := by rfl
      exact Except.ok.inj (read.symm.trans held)
    subst due
    cases new
    obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, -⟩ := took (by decide)
    have accounts : Handler.calledWith (trailingInputs (chain 39) metas [] packet programId
        (prefixIndex 5 (by decide)) 5) burnRewards 40 (chain 39).slot () =
          SplBurn.accounts vault mint pda := by decide +kernel
    have program : (trailingInputs (chain 39) metas [] packet programId (prefixIndex 5 (by decide)) 5).key
        burnRewards.progSlot = splTokenProgId := by decide +kernel
    have bytes : (burnRewards.data 40 (chain 39).slot ()).toBytes = SplBurn.data 40 := by decide +kernel
    rw [accounts, program, bytes] at presents
    obtain ⟨_, _, _, h⟩ := SplBurn.shown presents
    have acceptedDefault : defaultCpiHandler mem inv = (0, mem') := by
      have same := policy.token_call presents.program (h.op ▸ by decide)
      exact same.symm.trans accepted
    have ready := SplBurn.ready_of_accepted presents (by decide) (by decide) acceptedDefault
    have kept : c₁.acctOrEmpty vault = (chain 39).acctOrEmpty vault :=
      wrote.others vault fun listed => (by decide : vault ≠ pool) (by
        have same : (List.ofFn fun i => ((trailingInputs (chain 39) metas [] packet programId
            (prefixIndex 5 (by decide)) 5).key ((startEpoch (chain 39).slot).targets i),
            ((startEpoch (chain 39).slot).fields i 40 (chain 39).slot ()).words)).map Prod.fst = [pool] := by
          decide +kernel
        rw [same] at listed
        exact List.mem_singleton.mp listed)
    have enough : (40 : UInt64) ≤ ((chain 39).acctOrEmpty vault).splAmount := kept ▸ ready.balance
    exact absurd enough (by decide +kernel)

/-- Insufficient balance also prevents a complete single-entry `TransactionStep` from succeeding. -/
theorem short_balance_no_transaction {calls : List CpiCall} {c' : Chain} :
    ¬ TransactionStep deployment (chain 39) [.ours metas [] packet calls] c' := by
  intro tx
  cases tx with
  | transaction run =>
    cases run with
    | cons step _ => exact short_balance_rejected step

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerBurnWorksTest."

#print axioms LeanSVM.Verify.TransactionHandlerBurnWorksTest.burns_step
#print axioms LeanSVM.Verify.TransactionHandlerBurnWorksTest.burns
#print axioms LeanSVM.Verify.TransactionHandlerBurnWorksTest.burns_transaction
#print axioms LeanSVM.Verify.TransactionHandlerBurnWorksTest.short_balance_rejected
#print axioms LeanSVM.Verify.TransactionHandlerBurnWorksTest.short_balance_no_transaction

end LeanSVM.Verify.TransactionHandlerBurnWorksTest
