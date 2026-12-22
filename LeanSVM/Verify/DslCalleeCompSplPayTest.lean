import LeanSVM.Verify.DslCalleeCompSelfAuth
import LeanSVM.Verify.DslSplForwardExecTest

/-!
# LeanSVM.Verify.DslCalleeCompSplPayTest

A `CalleeIffContract` for a callee that pays through an SPL Token CPI (`lean-svm#174`). The callee is
`depositV1Handler`, and the contract's `iff` is its symbolic `depositV1_iff`. `CpiOk` restricts the
contract to the CPI handlers that execute SPL Token, so `Enabled` can hold.

Nothing here runs a linked (nested) CPI: the contract is stated on the callee's own transaction.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompSplPayTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplForwardTest
open LeanSVM.Verify.DslSplForwardExecTest
open LeanSVM.Verify.DslCalleeCompIff LeanSVM.Verify.DslCalleeCompSelfAuth

/-- The paying callee's program entry. -/
def payEntry (input : Ptr) : SolanaM Unit :=
  depositV1Handler.entry noClock Err.invalidAccountData input

/-- The handlers under which the callee's SPL CPI is the real token transfer. -/
def SplCpiOk (hCpi : VerifyCpiHandler) : Prop :=
  hCpi = defaultCpiHandler ∨ hCpi = token2022CpiHandler

/-- `c` with its account map replaced by `f` when `f` stores each account under its own key. -/
noncomputable def withAccts (c : Chain) (f : Pubkey → Option ChainAcct) : Chain :=
  open Classical in
  if h : ∀ k a, f k = some a → a.key = k then { c with accts := f, keysConsistent := h } else c

theorem eq_withAccts {a c : Chain} {f : Pubkey → Option ChainAcct} (hf : a.accts = f)
    (hr : a = { c with accts := a.accts, slot := c.slot, keysConsistent := a.keysConsistent })
    : a = withAccts c f := by
  subst hf
  unfold withAccts
  rw [dite_eq_left a.keysConsistent]
  exact hr

/-- The callee's promise for a fixed program ID and account list, over any chain and instruction. -/
noncomputable def depositContract (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (hLen : 7 ≤ ms.length) :
    CalleeIffContract (Fin 7) where
  programId := pid
  dispatch := payEntry
  Valid := fun c metas signers ix x =>
    metas = ms ∧ signers = sg ∧ Nonempty (StrictInput.Prefix 7 c ms sg ix pid) ∧
    x = Query.inputs c ms sg ix pid (prefixIndex 7 hLen) ∧
    ∀ v res fs₁ fs₂, depositV1Handler.eval x 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1 depositCall x v pid
  Enabled := fun x =>
    SplModelPred depositV1Handler depositCall x 0 ⟨pid, ms, sg⟩ (fun _ _ => False)
  Eff := fun x c => withAccts c ((depositV1Handler.splModel depositCall x 0 c.acctOrEmpty).commit
    ⟨pid, ms, sg⟩ c)
  CpiOk := SplCpiOk
  iff := by
    intro c metas signers ix hCpi x hHand hV
    obtain ⟨rfl, rfl, ⟨S⟩, rfl, hChain⟩ := hV
    have hIff := depositV1_iff S (st := serializeTxWithCpi c metas signers ix pid hCpi)
      (w := serializeTxWithCpi c metas signers ix pid hCpi) rfl Err.invalidAccountData 0 hLen
      (noClock_exec _) hHand rfl rfl rfl (Nat.zero_le _) rfl List.not_mem_nil
      (by
        change depositCall.auth.minStack + 1 ≤ STACK_MEM_HI.toNat
        decide) (Nat.le_refl _) hChain
    intro sPre okB
    have hOk : okB ↔ Contract.succeeded (payEntry ACC_MEM_LO sPre) = true :=
      exists_ok_iff _
    refine ⟨hOk.trans hIff.1, fun h => ?_, fun h => ?_⟩
    · have hAccts := hIff.2.2.2 (hIff.1.mp (hOk.mp h))
      unfold executeChainTxnWithCpi
      obtain ⟨sPost, hRun⟩ := h
      change payEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) =
        .ok () sPost at hRun
      change (commitStep c ⟨pid, metas, signers⟩
        (payEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi))).accts = _ at hAccts
      dsimp only
      rw [hRun] at hAccts ⊢
      exact eq_withAccts hAccts rfl
    · unfold executeChainTxnWithCpi
      dsimp only
      split
      · next sPost hRun => exact absurd ⟨sPost, hRun⟩ h
      · rfl

/-! ### The contract is not vacuous -/

noncomputable def depContract : CalleeIffContract (Fin 7) :=
  depositContract kPid metasV1Dep [kAuth] (by decide)

def depInputs (amt : UInt64) : Query.Inputs (Fin 7) :=
  Query.inputs chainV1Dep metasV1Dep [kAuth] (u64Ix amt) kPid (prefixIndex 7 (by decide))

theorem dep_valid (amt : UInt64) :
    depContract.Valid chainV1Dep metasV1Dep [kAuth] (u64Ix amt) (depInputs amt) :=
  ⟨rfl, rfl, ⟨StrictInput.Prefix.ofLocal 7 (mkSetupV1Dep amt)⟩, rfl,
    fun v _ _ _ _ => preV1_dep amt v⟩

theorem dep_enabled : depContract.Enabled (depInputs 25) := by
  have hEv : depositV1Handler.eval (depInputs 25) 0 =
      .ok ((100, 200, 25), (125, 225), [(8, 125), (16, 0)], [(8, 225), (16, 0)]) := by
    rfl
  exact mkSplPred25 (h := depositV1Handler) (spl := depositCall)
    (s := ⟨kPid, metasV1Dep, [kAuth]⟩) (pda := fun _ _ => False) hEv rfl (by decide) (by decide)
    (Or.inl (List.mem_singleton.mpr rfl)) tok165_all_facts.1.1 tok165_all_facts.2.1.1

/-- Under every handler the contract covers, the paying callee accepts an enabled input. -/
theorem dep_accepts (hCpi : VerifyCpiHandler) (h : depContract.CpiOk hCpi) :
    ∃ sPost, payEntry ACC_MEM_LO
      (serializeTxWithCpi chainV1Dep metasV1Dep [kAuth] (u64Ix 25) kPid hCpi) = .ok () sPost :=
  (depContract.iff _ _ _ _ hCpi _ h (dep_valid 25)).1.mpr dep_enabled

/-! ### `CpiOk` is needed: a rejecting handler fails the same enabled input -/

def rejectAllCpi : VerifyCpiHandler := fun mem _ => (1, mem)

def depRunOk (hCpi : VerifyCpiHandler) : Bool :=
  isOk (payEntry ACC_MEM_LO
    (serializeTxWithCpi chainV1Dep metasV1Dep [kAuth] (u64Ix 25) kPid hCpi))

#guard depRunOk defaultCpiHandler
#guard !depRunOk rejectAllCpi

end LeanSVM.Verify.DslCalleeCompSplPayTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompSplPayTest."
