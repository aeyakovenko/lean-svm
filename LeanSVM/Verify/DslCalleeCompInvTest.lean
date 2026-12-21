import LeanSVM.Verify.DslCalleeCompIff
import LeanSVM.Verify.DslCalleeCompTest
import LeanSVM.Verify.DslCalleeCompRejectTest
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.ChainExt

/-!
# LeanSVM.Verify.DslCalleeCompInvTest

Ledger invariants for the Router × Matcher composition tests, their account-equality preservers,
and the memory / commit helper lemmas used by the matcher proofs.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompInvTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp LeanSVM.Verify.DslCalleeCompIff
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompRejectTest

/-! ### 1. Ledger Invariants & Account-Equality Preservers -/

/-- Ledger invariant for Program B (Matcher): `matcherAcct` is live, owned by `matcherProgId`,
    ≥ 16B, and `fills ≤ volume`. -/
def MatcherLedgerInv (c : Chain) : Prop :=
  ∃ a, c.accts matcherAcctKey = some a ∧
    a.owner = matcherProgId ∧ a.lamports ≠ 0 ∧ 16 ≤ a.data.size ∧
    (matcherFills c).toNat ≤ (matcherVolume c).toNat

/-- Ledger invariant for Program A (Router): `routerState` is live, owned by `routerProgId`,
    ≥ 64B, and `count ≤ total`. -/
def RouterLedgerInv (c : Chain) : Prop :=
  ∃ a, c.accts routerStateKey = some a ∧
    a.owner = routerProgId ∧ a.lamports ≠ 0 ∧ 64 ≤ a.data.size ∧
    (routerCount c).toNat ≤ (routerTotal c).toNat

/-- Cross-program joint invariant: both ledgers valid AND `routerTotal ≤ matcherVolume`. -/
def JointRouterMatcherInv (c : Chain) : Prop :=
  RouterLedgerInv c ∧ MatcherLedgerInv c ∧ (routerTotal c).toNat ≤ (matcherVolume c).toNat

/-- Uniqueness of Matcher-owned account in the system for universal `routerEntry` tracing. -/
def UniqueMatcherAcct (c : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = matcherProgId → k = matcherAcctKey

/-- Uniqueness of the Router-owned account: `routerEntry` accepts any router-owned state
    account, so only `routerStateKey` may be one. -/
def UniqueRouterAcct (c : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = routerProgId → k = routerStateKey

/-- The CPI target pubkey stored at offset 32 of `routerState`. -/
def routerStoredTarget (c : Chain) : Pubkey :=
  ⟨readAcctU64 c routerStateKey 32, readAcctU64 c routerStateKey 40,
   readAcctU64 c routerStateKey 48, readAcctU64 c routerStateKey 56⟩

theorem routerStoredTarget_congr {c c' : Chain}
    (h : c'.accts routerStateKey = c.accts routerStateKey) :
    routerStoredTarget c' = routerStoredTarget c := by
  have hAcct : c'.acctOrEmpty routerStateKey = c.acctOrEmpty routerStateKey := by
    unfold Chain.acctOrEmpty
    rw [h]
  unfold routerStoredTarget readAcctU64
  rw [hAcct]

def StrictJointInv (c : Chain) : Prop :=
  JointRouterMatcherInv c ∧ UniqueMatcherAcct c ∧ UniqueRouterAcct c ∧
    routerStoredTarget c = matcherProgId

/-- Audit postcondition for Matcher: monotonic fills and volume. -/
def MatcherPostRel (c c' : Chain) : Prop :=
  (matcherFills c).toNat ≤ (matcherFills c').toNat ∧
  (matcherVolume c).toNat ≤ (matcherVolume c').toNat

theorem MatcherLedgerInv.of_accts_eq {c c' : Chain} (hEq : c'.accts = c.accts)
    (h : MatcherLedgerInv c) : MatcherLedgerInv c' := by
  obtain ⟨a, hA, hOwn, hLam, hSz, hLe⟩ := h
  refine ⟨a, ?_, hOwn, hLam, hSz, ?_⟩
  · rw [hEq]
    exact hA
  · unfold matcherFills matcherVolume readAcctU64 Chain.acctOrEmpty at hLe ⊢
    rw [hEq]
    exact hLe

theorem RouterLedgerInv.of_accts_eq {c c' : Chain} (hEq : c'.accts = c.accts)
    (h : RouterLedgerInv c) : RouterLedgerInv c' := by
  obtain ⟨a, hA, hOwn, hLam, hSz, hLe⟩ := h
  refine ⟨a, ?_, hOwn, hLam, hSz, ?_⟩
  · rw [hEq]
    exact hA
  · unfold routerCount routerTotal readAcctU64 Chain.acctOrEmpty at hLe ⊢
    rw [hEq]
    exact hLe

theorem JointRouterMatcherInv.of_accts_eq {c c' : Chain} (hEq : c'.accts = c.accts)
    (h : JointRouterMatcherInv c) : JointRouterMatcherInv c' := by
  refine ⟨h.1.of_accts_eq hEq, h.2.1.of_accts_eq hEq, ?_⟩
  have hLe := h.2.2
  unfold routerTotal matcherVolume readAcctU64 Chain.acctOrEmpty at hLe ⊢
  rw [hEq]
  exact hLe

theorem StrictJointInv.of_accts_eq {c c' : Chain} (hEq : c'.accts = c.accts)
    (h : StrictJointInv c) : StrictJointInv c' := by
  refine ⟨h.1.of_accts_eq hEq, fun k a hk ho => h.2.1 k a (hEq ▸ hk) ho,
    fun k a hk ho => h.2.2.1 k a (hEq ▸ hk) ho, ?_⟩
  exact (routerStoredTarget_congr (congrFun hEq routerStateKey)).trans h.2.2.2

theorem txAccSpecs_zero_isDup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (hLen : 0 < metas.length) :
    ((txAccSpecs c metas signers)[0]'(by
      rw [txAccSpecs_length]
      exact hLen)).isDup = false := by
  cases metas with
  | nil => cases hLen
  | cons m rest => rfl

theorem byteArrayReadU64_eq_of_readU64 {ba : ByteArray} {s : SvmState} {d : Ptr} {off : Nat}
    (hLen : off + 8 ≤ ba.size) (hNW : d.toNat + off + 8 < 2 ^ 64)
    (hByte : ∀ i : Nat, i < ba.size → s.mem (d + UInt64.ofNat i) = byteArrayRead ba i) :
    s.readU64 (d + UInt64.ofNat off) = byteArrayReadU64 ba off := by
  have hb : ∀ k : Nat, k < 8 →
      s.mem (d + UInt64.ofNat off + UInt64.ofNat k) = byteArrayRead ba (off + k) := by
    intro k hk
    have hPtr : d + UInt64.ofNat off + UInt64.ofNat k = d + UInt64.ofNat (off + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega),
          u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hPtr]
    exact hByte (off + k) (by omega)
  have h0 : s.mem (d + UInt64.ofNat off) = byteArrayRead ba off := by
    simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (d + UInt64.ofNat off + 1) = byteArrayRead ba (off + 1) := hb 1 (by decide)
  have h2 : s.mem (d + UInt64.ofNat off + 2) = byteArrayRead ba (off + 2) := hb 2 (by decide)
  have h3 : s.mem (d + UInt64.ofNat off + 3) = byteArrayRead ba (off + 3) := hb 3 (by decide)
  have h4 : s.mem (d + UInt64.ofNat off + 4) = byteArrayRead ba (off + 4) := hb 4 (by decide)
  have h5 : s.mem (d + UInt64.ofNat off + 4 + 1) = byteArrayRead ba (off + 5) := by
    simpa [UInt64.add_assoc] using hb 5 (by decide)
  have h6 : s.mem (d + UInt64.ofNat off + 4 + 2) = byteArrayRead ba (off + 6) := by
    simpa [UInt64.add_assoc] using hb 6 (by decide)
  have h7 : s.mem (d + UInt64.ofNat off + 4 + 3) = byteArrayRead ba (off + 7) := by
    simpa [UInt64.add_assoc] using hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

theorem readChainAcctFromSlot_readU64_eq_of_writeU64 {sPost : SvmState} {k : Pubkey} {p : Ptr}
    {exec : Bool} {off : Nat} {v : UInt64}
    (hLen : off + 8 ≤ (sPost.readU64 (p + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr p).toNat + off + 8 ≤ 2 ^ 64)
    (hRead : sPost.readU64 (AccountView.dataPtr p + UInt64.ofNat off) = v) :
    byteArrayReadU64 (readChainAcctFromSlot sPost k p exec).data off = v := by
  rw [readChainAcctFromSlot_readU64 sPost k p exec off hLen hNW, hRead]

theorem readPubkey_eq_of_bytes32 {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p := by
  have h8 : ∀ off : Nat, off + 8 ≤ 32 →
      s1.readU64 (p + UInt64.ofNat off) = s2.readU64 (p + UInt64.ofNat off) := by
    intro off hOff
    have hPO : (p + UInt64.ofNat off).toNat = p.toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by
      rw [hPO]
      omega) fun x ⟨hx1, hx2⟩ => by
      rw [hPO] at hx1 hx2
      have h8n : (8 : UInt64).toNat = 8 := rfl
      exact hEq x (by omega) (by omega)
  unfold readPubkey
  have h0 := h8 0 (by decide)
  rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at h0
  have h1 := h8 8 (by decide)
  have h2 := h8 16 (by decide)
  have h3 := h8 24 (by decide)
  change Pubkey.mk (s1.readU64 p) (s1.readU64 (p + UInt64.ofNat 8))
      (s1.readU64 (p + UInt64.ofNat 16)) (s1.readU64 (p + UInt64.ofNat 24)) =
    Pubkey.mk (s2.readU64 p) (s2.readU64 (p + UInt64.ofNat 8))
      (s2.readU64 (p + UInt64.ofNat 16)) (s2.readU64 (p + UInt64.ofNat 24))
  rw [h0, h1, h2, h3]

theorem commitTx_writeU64_slot0_other_unchanged
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hLen : 0 < metas.length)
    (hSz0 : 16 ≤ (c.acctOrEmpty (metas[0]'hLen).key).data.size)
    {k : Pubkey} (hNe : k ≠ (metas[0]'hLen).key)
    {oldAcct : ChainAcct} (hOld : c.accts k = some oldAcct)
    (hLive : metaIsWritable metas k = true → oldAcct.lamports ≠ 0)
    (hMem : ∀ x : UInt64,
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat + 16 ≤
        x.toNat ∨
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    (commitTx c metas signers sPost).accts k = some oldAcct := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k oldAcct hB hOld hLive
  intro j hj hkj hnd p x hx
  have hjNe : j ≠ 0 := by
    intro hj0
    subst hj0
    exact hNe hkj.symm
  have hnd0 := txAccSpecs_zero_isDup c metas signers hLen
  have hDisj := serializeTx_nonDup_disj_slots c metas signers ix progId hB hLen hj hjNe.symm hnd0 hnd
  have hI0 := serializeTx_slot_info c metas signers ix progId hB hLen hnd0
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    (by
      have := hI0.2.1
      omega)
  have hOrK : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by
    rw [hkj]
    unfold Chain.acctOrEmpty
    rw [hOld]
  have hP_eq : p.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat := rfl
  have hIj_lt := hIj.2.1
  rw [hOrK] at hIj_lt
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hI0_lt := hI0.2.1
  unfold inSpanNat at hx
  rw [hP40, hP_eq] at hx
  apply hMem x
  rw [hOrK] at hDisj
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases hDisj with h0LtJ | hJLt0
  · left
    omega
  · right
    omega

end LeanSVM.Verify.DslCalleeCompInvTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompInvTest."
