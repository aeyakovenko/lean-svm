import LeanSVM.Verify.DslCalleeCompAuditTest
import LeanSVM.Verify.DslTrailAndMatcher

/-!
# LeanSVM.Verify.DslCalleeCompSelfAuth

A self-authority payout callee and a relay caller that CPIs it with the repeated account list
`[vault, mint, dst, vault]`.

* `payoutContract.iff` is proved (not assumed). Its `Valid` pins one genesis chain and two
  instruction amounts, one accepted and one rejected, so both directions are exercised on
  concrete transactions by kernel evaluation. It is not a theorem about arbitrary chains.
* `relay_composed` runs the real linked CPI and pins the committed accounts.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompSelfAuth

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslTrailAndMatcher
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp LeanSVM.Verify.DslCalleeCompIff
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompJointTest
open LeanSVM.Verify.DslCalleeCompAuditTest

deriving instance DecidableEq for ChainAcct

/-- Close `a = b` with `Eq.refl a`, leaving the definitional-equality check to the kernel alone.
    Used where the goal mentions a free `VerifyCpiHandler` (so `decide +kernel` does not apply)
    that the program never calls. The kernel rejects the declaration if the sides differ. -/
elab "kernel_refl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | Lean.throwError "kernel_refl: not an equality"
  g.assign (← Lean.Meta.mkEqRefl a)

/-! ### 1. The callee: a vault that is its own authority -/

def payoutPid : Pubkey := ⟨0x510, 0, 0, 0⟩
def relayPid : Pubkey := ⟨0x520, 0, 0, 0⟩

def payoutRoles : Fin 4 → DupRole := fun i => if i.val = 3 then .dupOf 0 else .distinct

/-- Accounts `[vault, mint, dst, authority]`, the authority slot must resolve to the vault.
    Moves the `u64` amount in the instruction data from the vault to `dst`. -/
def payoutEntry (input : Ptr) : SolanaM Unit := do
  let (accs, _, _, ix, pid) ← parsePrefixWithDup 4 payoutRoles input
  let vault := accs 0
  let dst := accs 2
  SolanaM.require (accs 3 == vault) Err.missingRequiredSignature
  requireWritable vault
  requireWritable dst
  let vOwn ← pubkeyEq (AccountView.ownerPtr vault) pid
  SolanaM.require vOwn Err.illegalOwner
  let dOwn ← pubkeyEq (AccountView.ownerPtr dst) pid
  SolanaM.require dOwn Err.illegalOwner
  let vLen ← AccountView.dataLen vault
  SolanaM.require (8 ≤ vLen) Err.invalidAccountData
  let dLen ← AccountView.dataLen dst
  SolanaM.require (8 ≤ dLen) Err.invalidAccountData
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let amt ← loadU64 ix.ptr 0
  let bv ← loadU64 (AccountView.dataPtr vault) 0
  let bd ← loadU64 (AccountView.dataPtr dst) 0
  SolanaM.require (amt ≤ bv) Err.insufficientFunds
  SolanaM.require (bd ≤ bd + amt) Err.arithmeticOverflow
  storeU64 (AccountView.dataPtr vault) 0 (bv - amt)
  storeU64 (AccountView.dataPtr dst) 0 (bd + amt)

/-! ### 2. The genesis chain -/

def balanceData (v : UInt64) : ByteArray := mkMatcherData v 0

def vaultAcct (bal : UInt64) : ChainAcct :=
  ⟨selfAuthVaultKey, payoutPid, 1000, balanceData bal, false⟩

def mintAcct : ChainAcct := ⟨selfAuthMintKey, payoutPid, 1000, balanceData 0, false⟩

def dstAcct (bal : UInt64) : ChainAcct :=
  ⟨selfAuthDstKey, payoutPid, 1000, balanceData bal, false⟩

def progAcct : ChainAcct := ⟨payoutPid, Pubkey.zero, 1, .empty, true⟩

def payoutGenesis : Chain where
  accts := fun k =>
    if k == selfAuthVaultKey then some (vaultAcct 100)
    else if k == selfAuthMintKey then some mintAcct
    else if k == selfAuthDstKey then some (dstAcct 7)
    else if k == payoutPid then some progAcct
    else none
  slot := 10
  keysConsistent := by
    intro k a h
    split at h
    · next he =>
      cases h
      exact (beq_iff_eq.mp he).symm
    · split at h
      · next he =>
        cases h
        exact (beq_iff_eq.mp he).symm
      · split at h
        · next he =>
          cases h
          exact (beq_iff_eq.mp he).symm
        · split at h
          · next he =>
            cases h
            exact (beq_iff_eq.mp he).symm
          · cases h

def okIx : ByteArray := mkIxU64 40
def overIx : ByteArray := mkIxU64 500

/-! ### 3. The callee contract, with its `iff` proved -/

def isOk (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ _ => true
  | .err _ _ => false

theorem exists_ok_iff (r : SvmStep Unit) : (∃ sPost, r = .ok () sPost) ↔ isOk r = true := by
  cases r with
  | ok u s =>
    exact ⟨fun _ => rfl, fun _ => ⟨s, rfl⟩⟩
  | err e s =>
    constructor
    · rintro ⟨t, h⟩
      cases h
    · intro h
      cases h

def payoutInputs (c : Chain) (sg : List Pubkey) (ix : ByteArray) : Query.Inputs (Fin 4) :=
  Query.inputs c selfAuthRepeatedMetas sg ix payoutPid (prefixIndex 4 (by decide))

def payoutEnabled (x : Query.Inputs (Fin 4)) : Prop :=
  byteArrayReadU64 x.ix 0 ≤ byteArrayReadU64 (x.acct 0).data 0

def payoutEff (x : Query.Inputs (Fin 4)) (c : Chain) : Chain :=
  updateAcctU64Pair
    (updateAcctU64Pair c selfAuthVaultKey
      (byteArrayReadU64 (x.acct 0).data 0 - byteArrayReadU64 x.ix 0)
      (byteArrayReadU64 (x.acct 0).data 8))
    selfAuthDstKey
    (byteArrayReadU64 (x.acct 2).data 0 + byteArrayReadU64 x.ix 0)
    (byteArrayReadU64 (x.acct 2).data 8)

def payoutRun (ix : ByteArray) (hCpi : VerifyCpiHandler) : SvmStep Unit :=
  payoutEntry ACC_MEM_LO
    (serializeTxWithCpi payoutGenesis selfAuthRepeatedMetas [] ix payoutPid hCpi)

def payoutPost (ix : ByteArray) (hCpi : VerifyCpiHandler) : Chain :=
  executeChainTxnWithCpi payoutGenesis payoutPid payoutEntry selfAuthRepeatedMetas [] ix hCpi

theorem payoutRun_ok (hCpi : VerifyCpiHandler) : isOk (payoutRun okIx hCpi) = true := by
  kernel_refl

theorem payoutRun_over (hCpi : VerifyCpiHandler) : isOk (payoutRun overIx hCpi) = false := by
  kernel_refl

/-- Both committed accounts in one declaration, so the kernel evaluates the run once. -/
theorem payoutPost_both (hCpi : VerifyCpiHandler) :
    ((payoutPost okIx hCpi).accts selfAuthVaultKey, (payoutPost okIx hCpi).accts selfAuthDstKey) =
      (some (vaultAcct 60), some (dstAcct 47)) := by
  kernel_refl

theorem payoutPost_vault (hCpi : VerifyCpiHandler) :
    (payoutPost okIx hCpi).accts selfAuthVaultKey = some (vaultAcct 60) :=
  (Prod.mk.inj (payoutPost_both hCpi)).1

theorem payoutPost_dst (hCpi : VerifyCpiHandler) :
    (payoutPost okIx hCpi).accts selfAuthDstKey = some (dstAcct 47) :=
  (Prod.mk.inj (payoutPost_both hCpi)).2

def PayoutValid (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (x : Query.Inputs (Fin 4)) : Prop :=
  c = payoutGenesis ∧ metas = selfAuthRepeatedMetas ∧ signers = [] ∧ (ix = okIx ∨ ix = overIx) ∧
  x = payoutInputs c signers ix

theorem payout_not_writable {k : Pubkey} (h1 : k ≠ selfAuthVaultKey) (h2 : k ≠ selfAuthDstKey) :
    k ∉ writableKeys selfAuthRepeatedMetas := by
  intro h
  simp [writableKeys, selfAuthRepeatedMetas, h1, h2] at h

theorem payoutEff_other (x : Query.Inputs (Fin 4)) (c : Chain) {k : Pubkey}
    (h1 : k ≠ selfAuthVaultKey) (h2 : k ≠ selfAuthDstKey) :
    (payoutEff x c).accts k = c.accts k := by
  simp [payoutEff, updateAcctU64Pair, h1, h2]

theorem chain_eq_of_accts {a b : Chain} (ha : a.accts = b.accts) (hs : a.slot = b.slot)
    (hr : a = { b with accts := a.accts, slot := a.slot, keysConsistent := a.keysConsistent }) :
    a = b := by
  refine hr.trans ?_
  cases a
  cases b
  dsimp only at ha hs
  subst ha hs
  rfl

theorem payoutEff_vault :
    (payoutEff (payoutInputs payoutGenesis [] okIx) payoutGenesis).accts selfAuthVaultKey =
      some (vaultAcct 60) := by
  decide +kernel

theorem payoutEff_dst :
    (payoutEff (payoutInputs payoutGenesis [] okIx) payoutGenesis).accts selfAuthDstKey =
      some (dstAcct 47) := by
  decide +kernel

theorem payoutPost_eq (hCpi : VerifyCpiHandler) :
    payoutPost okIx hCpi = payoutEff (payoutInputs payoutGenesis [] okIx) payoutGenesis := by
  have hOk := (exists_ok_iff _).mpr (payoutRun_ok hCpi)
  obtain ⟨sPost, hRun⟩ := hOk
  have hPost : payoutPost okIx hCpi =
      commitTx payoutGenesis selfAuthRepeatedMetas [] sPost := by
    unfold payoutPost executeChainTxnWithCpi
    unfold payoutRun at hRun
    dsimp only
    rw [hRun]
  have hAccts : (payoutPost okIx hCpi).accts =
      (payoutEff (payoutInputs payoutGenesis [] okIx) payoutGenesis).accts := by
    funext k
    by_cases h1 : k = selfAuthVaultKey
    · subst h1
      rw [payoutPost_vault, payoutEff_vault]
    · by_cases h2 : k = selfAuthDstKey
      · subst h2
        rw [payoutPost_dst, payoutEff_dst]
      · rw [payoutEff_other _ _ h1 h2]
        unfold payoutPost
        rw [executeChainTxnWithCpi_unchanged_of_not_writable payoutGenesis payoutPid payoutEntry
          selfAuthRepeatedMetas [] okIx hCpi (payout_not_writable h1 h2)]
  rw [hPost] at hAccts ⊢
  exact chain_eq_of_accts hAccts rfl rfl

def payoutContract : CalleeIffContract (Fin 4) where
  programId := payoutPid
  dispatch := payoutEntry
  Valid := PayoutValid
  Enabled := payoutEnabled
  Eff := payoutEff
  iff := by
    intro c metas signers ix hCpi x _ hV
    obtain ⟨rfl, rfl, rfl, hIx, rfl⟩ := hV
    rcases hIx with rfl | rfl
    · have hOk := (exists_ok_iff _).mpr (payoutRun_ok hCpi)
      have hEn : payoutEnabled (payoutInputs payoutGenesis [] okIx) := by
        unfold payoutEnabled
        decide +kernel
      exact ⟨⟨fun _ => hEn, fun _ => hOk⟩, fun _ => payoutPost_eq hCpi,
        fun h => absurd hOk h⟩
    · have hNo : ¬ ∃ sPost, payoutRun overIx hCpi = .ok () sPost := by
        rw [exists_ok_iff, payoutRun_over]
        decide
      have hDis : ¬ payoutEnabled (payoutInputs payoutGenesis [] overIx) := by
        unfold payoutEnabled
        decide +kernel
      refine ⟨⟨fun h => absurd h hNo, fun h => absurd h hDis⟩, fun h => absurd h hNo,
        fun _ => ?_⟩
      unfold executeChainTxnWithCpi
      dsimp only
      split
      · next sPost hRun =>
        exact absurd ⟨sPost, hRun⟩ hNo
      · rfl

/-! ### 4. The relay caller: CPI with the repeated account list -/

abbrev RSlot := Fin 4

@[inline] def relayEntries : BoundEntries RSlot :=
  .cons 0 true false (.cons 1 false false (.cons 2 true false (.cons 0 false false .nil)))

def relayCpiSpec : BoundCpiSpecExt RSlot UInt64 Unit :=
  BoundCpiSpecExt.unsigned (.const payoutPid) 3 512 16
    (fun amt _ _ => IxBytes.u64 amt IxBytes.nil)
    (fun _ _ _ => relayEntries)

/-- Accounts `[vault, mint, dst, payoutProgram]`: forwards the amount to the payout program,
    passing the vault again as its authority. -/
def relayHandler : VerifiedCpiHandler2 RSlot 8 UInt64 Unit where
  first    := 0
  second   := 2
  specs    := []
  read     := Query.arg 0 (by decide)
  compute  := fun _ _ => pure ()
  fields₁  := fun _ _ _ => LeanSVM.Writes.nil
  fields₂  := fun _ _ _ => LeanSVM.Writes.nil
  after    := relayCpiSpec.toAfter

def relayEntry (input : Ptr) : SolanaM Unit :=
  relayHandler.entry noClock Err.invalidAccountData input

def relayMetas : List TxAccMeta :=
  [⟨selfAuthVaultKey, true⟩, ⟨selfAuthMintKey, false⟩, ⟨selfAuthDstKey, true⟩,
    ⟨payoutPid, false⟩]

def linkedPayout : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler payoutPid payoutEntry defaultCpiHandler

def payoutLinkedProgs : List (List UInt8) := [pubkeyToBytes payoutPid]

def relayRun (ix : ByteArray) : SvmStep Unit :=
  relayEntry ACC_MEM_LO
    (serializeTxWithLinkedCpi payoutGenesis relayMetas [] ix relayPid linkedPayout
      payoutLinkedProgs)

def relayPost (ix : ByteArray) : Chain :=
  executeChainTxnWithLinkedCpi payoutGenesis relayPid relayEntry relayMetas [] ix linkedPayout
    payoutLinkedProgs

/-- All relay run facts in one declaration, so the kernel shares the linked-CPI evaluation. -/
theorem relay_facts :
    isOk (relayRun okIx) = true ∧ isOk (relayRun overIx) = false ∧
    (relayPost okIx).accts selfAuthVaultKey = some (vaultAcct 60) ∧
    (relayPost okIx).accts selfAuthDstKey = some (dstAcct 47) := by
  decide +kernel

theorem relayRun_ok : isOk (relayRun okIx) = true := relay_facts.1

theorem relayRun_over : isOk (relayRun overIx) = false := relay_facts.2.1

theorem relayPost_vault : (relayPost okIx).accts selfAuthVaultKey = some (vaultAcct 60) :=
  relay_facts.2.2.1

theorem relayPost_dst : (relayPost okIx).accts selfAuthDstKey = some (dstAcct 47) :=
  relay_facts.2.2.2

theorem relay_not_writable {k : Pubkey} (h1 : k ≠ selfAuthVaultKey) (h2 : k ≠ selfAuthDstKey) :
    k ∉ writableKeys relayMetas := by
  intro h
  simp [writableKeys, relayMetas, h1, h2] at h

theorem relayPost_eq_direct :
    relayPost okIx = payoutPost okIx defaultCpiHandler := by
  have hOk := (exists_ok_iff _).mpr relayRun_ok
  obtain ⟨sPost, hRun⟩ := hOk
  have hPost : relayPost okIx = commitTx payoutGenesis relayMetas [] sPost := by
    unfold relayPost executeChainTxnWithLinkedCpi
    unfold relayRun at hRun
    dsimp only
    rw [hRun]
  have hAccts : (relayPost okIx).accts = (payoutPost okIx defaultCpiHandler).accts := by
    funext k
    by_cases h1 : k = selfAuthVaultKey
    · subst h1
      rw [relayPost_vault, payoutPost_vault]
    · by_cases h2 : k = selfAuthDstKey
      · subst h2
        rw [relayPost_dst, payoutPost_dst]
      · unfold relayPost payoutPost
        rw [executeChainTxnWithLinkedCpi_unchanged_of_not_writable payoutGenesis relayPid
            relayEntry relayMetas [] okIx linkedPayout payoutLinkedProgs (relay_not_writable h1 h2),
          executeChainTxnWithCpi_unchanged_of_not_writable payoutGenesis payoutPid payoutEntry
            selfAuthRepeatedMetas [] okIx defaultCpiHandler (payout_not_writable h1 h2)]
  rw [hPost, payoutPost_eq]
  rw [hPost, payoutPost_eq] at hAccts
  exact chain_eq_of_accts hAccts rfl rfl

def RelayValid (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (x : Query.Inputs (Fin 4)) : Prop :=
  c = payoutGenesis ∧ metas = relayMetas ∧ signers = [] ∧ (ix = okIx ∨ ix = overIx) ∧
  x = Query.inputs c relayMetas signers ix relayPid (prefixIndex 4 (by decide))

def relayCalleeInputs (x : Query.Inputs (Fin 4)) : Query.Inputs (Fin 4) :=
  payoutInputs payoutGenesis [] x.ix

def relaySpec : CallerPhaseSpec (Fin 4) (Fin 4) payoutContract where
  programId := relayPid
  dispatch := relayEntry
  ValidA := RelayValid
  EnabledA := fun _ => True
  commitA := fun _ c => c
  calleeInputs := relayCalleeInputs
  calleeMetas := fun _ => selfAuthRepeatedMetas
  calleeSigners := fun _ => []
  calleeIx := id
  linkedProgs := payoutLinkedProgs
  calleeCpiOk := trivial
  calleeValid := by
    intro c metas signers ix x hV
    obtain ⟨rfl, _, _, hIx, rfl⟩ := hV
    exact ⟨rfl, rfl, rfl, hIx, rfl⟩
  stepRefines := by
    intro c metas signers ix x hV
    obtain ⟨rfl, rfl, rfl, hIx, rfl⟩ := hV
    rcases hIx with rfl | rfl
    · have hA := (exists_ok_iff _).mpr relayRun_ok
      have hB := (exists_ok_iff _).mpr (payoutRun_ok defaultCpiHandler)
      exact ⟨⟨fun _ => ⟨trivial, hB⟩, fun _ => hA⟩, fun _ => relayPost_eq_direct,
        fun h => absurd hA h⟩
    · have hA : ¬ ∃ sPost, relayRun overIx = .ok () sPost := by
        rw [exists_ok_iff, relayRun_over]
        decide
      have hB : ¬ ∃ sPost, payoutRun overIx defaultCpiHandler = .ok () sPost := by
        rw [exists_ok_iff, payoutRun_over]
        decide
      refine ⟨⟨fun h => absurd h hA, fun h => absurd h.2 hB⟩, fun h => absurd h hA,
        fun _ => ?_⟩
      change (relayPost overIx).accts = payoutGenesis.accts
      unfold relayPost executeChainTxnWithLinkedCpi
      dsimp only
      split
      · next sPost hRun =>
        exact absurd ⟨sPost, hRun⟩ hA
      · rfl

/-! ### 5. The composed step on the repeated-account transaction -/

theorem relay_valid {ix : ByteArray} (h : ix = okIx ∨ ix = overIx) :
    RelayValid payoutGenesis relayMetas [] ix
      (Query.inputs payoutGenesis relayMetas [] ix relayPid (prefixIndex 4 (by decide))) :=
  ⟨rfl, rfl, rfl, h, rfl⟩

/-- The real linked CPI with `[vault, mint, dst, vault]` succeeds and commits vault `100 → 60`
    and destination `7 → 47`. The list repeats the vault, so no `Nodup` assumption applies. -/
theorem relay_composed :
    let x := Query.inputs payoutGenesis relayMetas [] okIx relayPid (prefixIndex 4 (by decide))
    ¬ ((relaySpec.calleeMetas relayMetas).map TxAccMeta.key).Nodup ∧
    (∃ sPost, relayRun okIx = .ok () sPost) ∧
    payoutContract.Enabled (relaySpec.calleeInputs x) ∧
    relayPost okIx = payoutContract.Eff (relaySpec.calleeInputs x) payoutGenesis ∧
    (relayPost okIx).accts selfAuthVaultKey = some (vaultAcct 60) ∧
    (relayPost okIx).accts selfAuthDstKey = some (dstAcct 47) := by
  intro x
  have h := composedStep_iff relaySpec payoutGenesis relayMetas [] okIx x (relay_valid (Or.inl rfl))
  have hOk := (exists_ok_iff _).mpr relayRun_ok
  exact ⟨selfAuthRepeatedMetas_not_nodup, hOk, (h.1.mp hOk).2, h.2.1 hOk, relayPost_vault,
    relayPost_dst⟩

/-- Over the balance, the callee rejects and the whole relay transaction is rolled back. -/
theorem relay_rejects_over_balance :
    ¬ (∃ sPost, relayRun overIx = .ok () sPost) ∧ (relayPost overIx).accts = payoutGenesis.accts := by
  have h := composedStep_iff relaySpec payoutGenesis relayMetas [] overIx _
    (relay_valid (Or.inr rfl))
  have hNo : ¬ ∃ sPost, relayRun overIx = .ok () sPost := by
    rw [exists_ok_iff, relayRun_over]
    decide
  exact ⟨hNo, h.2.2 hNo⟩

end LeanSVM.Verify.DslCalleeCompSelfAuth

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompSelfAuth."
