import LeanSVM.Verify.DslSplForward
import LeanSVM.Verify.DslArith
import LeanSVM.Svm.WitnessKit

/-!
# LeanSVM.Verify.DslSplForwardTest

End-to-end tests of a classic SPL transfer after the writes of a `VerifiedCpiHandler2`: a deposit that the user signs
and a withdraw that the program signs, as `iff` promises (`verifiedCpiHandler2_spl_iff`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForwardTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslArith LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit

private def ERR_ZERO : UInt64 := 6001
private def ERR_UNDERFLOW : UInt64 := 6002
private def VAULT_MAGIC : UInt64 := 0x5641554C54000001
private def POOL_MAGIC : UInt64 := 0x504F4F4C00000002
private def PDA_TAG : UInt32 := 0x5641554C

private def vaultSpec : AccountSpec (Fin 7) :=
  { writable := true, owner := .program, minSize := 24, magic := some (0, VAULT_MAGIC) }

private def poolSpec : AccountSpec (Fin 7) :=
  { writable := true, owner := .program, minSize := 24, magic := some (0, POOL_MAGIC) }

private def wrSpec : AccountSpec (Fin 7) := { writable := true }
private def sigSpec : AccountSpec (Fin 7) := { signer := true }

/-! ### 1. Four Handlers (ALL with `distinct := []` — Item `#24` `SafeDistinct`!) -/

/-- Classic / Token-2022 deposit SPL transfer call (`src = 3 -> dst = 5`, `.signer 6`). -/
def depositCall : SplTransferCall (Fin 7) (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  tokProg := 2
  src := 3
  mint := 4
  dst := 5
  auth := .signer 6
  amount := fun r _ => r.2.2
  decimals := fun _ => 6

/-- Classic / Token-2022 PDA-signed withdraw call (`src = 3 -> dst = 5`, 3-seed PDA `6` seeded by `0`). -/
def withdrawCall : SplTransferCall (Fin 7) (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64) where
  tokProg := 2
  src := 3
  mint := 4
  dst := 5
  auth := .pda 6 PDA_TAG 0 (fun r => r.2.2.2)
  amount := fun r _ => r.2.2.1
  decimals := fun _ => 6

/-- 1. Classic SPL v1 deposit handler (`VerifiedCpiHandler2`, `distinct := []`). -/
def depositV1Handler :
    VerifiedCpiHandler2 (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [(0, vaultSpec), (1, poolSpec), (3, wrSpec), (5, wrSpec), (6, sigSpec)]
  distinct := []
  read := do
    let vBal ← Query.word 0 8
    let pBal ← Query.word 1 8
    let amt ← Query.arg 0
    return (vBal, pBal, amt)
  compute := fun r _ => do
    requirePos r.2.2 ERR_ZERO
    let vNew ← checkedAdd r.1 r.2.2
    let pNew ← checkedAdd r.2.1 r.2.2
    return (vNew, pNew)
  fields₁ := fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil)
  fields₂ := fun _ slot o => Writes.put 8 o.2 (Writes.put 16 slot Writes.nil)
  after := splAfter depositCall

/-- 2. Classic SPL v1 PDA-signed withdraw handler (`VerifiedCpiHandler2`, `distinct := []`). -/
def withdrawV1Handler :
    VerifiedCpiHandler2 (Fin 7) 16 (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [(0, vaultSpec), (1, poolSpec), (3, wrSpec), (5, wrSpec)]
  distinct := []
  read := do
    let vBal ← Query.word 0 8
    let pBal ← Query.word 1 8
    let amt ← Query.arg 0
    let bumpW ← Query.arg 8
    return (vBal, pBal, amt, bumpW.toUInt8)
  compute := fun r _ => do
    requirePos r.2.2.1 ERR_ZERO
    let vNew ← checkedSub r.1 r.2.2.1 ERR_UNDERFLOW
    let pNew ← checkedSub r.2.1 r.2.2.1 ERR_UNDERFLOW
    return (vNew, pNew)
  fields₁ := fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil)
  fields₂ := fun _ slot o => Writes.put 8 o.2 (Writes.put 16 slot Writes.nil)
  after := splAfter withdrawCall

/-! ### 2. `Bounded` & `SafeDistinct` (NO dead runtime alias checks!) -/

private theorem fits24 (a b : UInt64) :
    Contract.Fits 24 (Writes.put 8 a (Writes.put 16 b Writes.nil)).words := by
  intro w hw
  simp only [Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · dsimp only
    decide
  · dsimp only
    decide

theorem depositV1_bounded : depositV1Handler.toCpiUpdate2.Bounded :=
  depositV1Handler.bounded (fun p hp => by
    simp only [depositV1Handler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by
        unfold vaultSpec
        decide, trivial⟩
    · exact ⟨by
        unfold poolSpec
        decide, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩)
    (fun x _ hSat _ => by
      have h0 := hSat (0, vaultSpec) (by simp [depositV1Handler])
      have h1 := hSat (1, poolSpec) (by simp [depositV1Handler])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

theorem depositV1_safeDistinct : SafeDistinct depositV1Handler.toCpiUpdate2 :=
  VerifiedCpiHandler2.safeDistinct depositV1Handler (spec₁ := vaultSpec) (spec₂ := poolSpec)
    (by simp [depositV1Handler]) rfl rfl (by simp [depositV1Handler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨fits24 _ _, fits24 _ _⟩)

theorem withdrawV1_bounded : withdrawV1Handler.toCpiUpdate2.Bounded :=
  withdrawV1Handler.bounded (fun p hp => by
    simp only [withdrawV1Handler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by
        unfold vaultSpec
        decide, trivial⟩
    · exact ⟨by
        unfold poolSpec
        decide, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩)
    (fun x _ hSat _ => by
      have h0 := hSat (0, vaultSpec) (by simp [withdrawV1Handler])
      have h1 := hSat (1, poolSpec) (by simp [withdrawV1Handler])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
          ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩)

theorem withdrawV1_safeDistinct : SafeDistinct withdrawV1Handler.toCpiUpdate2 :=
  VerifiedCpiHandler2.safeDistinct withdrawV1Handler (spec₁ := vaultSpec) (spec₂ := poolSpec)
    (by simp [withdrawV1Handler]) rfl rfl (by simp [withdrawV1Handler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨fits24 _ _, fits24 _ _⟩)

/-! ### 3. Four 5-Line Full `iff` Promises (Classic SPL v1 & Token-2022 170B ATA, Deposit & PDA Withdraw!) -/

theorem depositV1_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 7 c ms sg ix pid) {st w : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (dupErr slot : UInt64) (hLen : 7 ≤ ms.length) {clock : SolanaM UInt64}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = defaultCpiHandler ∨ w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hSpLo : depositCall.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hChain : ∀ v res fs₁ fs₂,
      depositV1Handler.eval (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1 depositCall (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) v pid) :
    let idx := prefixIndex 7 hLen
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := depositV1Handler.entry clock dupErr ACC_MEM_LO st
    let P := SplModelPred depositV1Handler depositCall x slot s (fun _ _ => False)
    (Contract.succeeded r = true ↔ P) ∧ (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (depositV1Handler.splModel depositCall x slot c.acctOrEmpty).commit s c) :=
  verifiedCpiHandler2_spl_iff depositV1Handler depositCall rfl depositV1_safeDistinct depositV1_bounded
    S hMem dupErr slot hLen time hHand hCaller hPriv hOrig hTxOk hBaseNone hUnlinked hSpLo hSpHi
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ h => False.elim h) (fun h => h) hChain

theorem withdrawV1_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 7 c ms sg ix pid) {st w : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (dupErr slot : UInt64) (hLen : 7 ≤ ms.length) {clock : SolanaM UInt64} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = defaultCpiHandler ∨ w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hSpLo : withdrawCall.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPda : ∀ a k, withdrawCall.auth.pdaPred (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) a pid k → pda pid k)
    (hChain : ∀ v res fs₁ fs₂,
      withdrawV1Handler.eval (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1 withdrawCall (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) v pid) :
    let idx := prefixIndex 7 hLen
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := withdrawV1Handler.entry clock dupErr ACC_MEM_LO st
    let P := SplModelPred withdrawV1Handler withdrawCall x slot s pda
    (Contract.succeeded r = true ↔ P) ∧ (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (withdrawV1Handler.splModel withdrawCall x slot c.acctOrEmpty).commit s c) :=
  verifiedCpiHandler2_spl_iff withdrawV1Handler withdrawCall rfl withdrawV1_safeDistinct withdrawV1_bounded
    S hMem dupErr slot hLen time hHand hCaller hPriv hOrig hTxOk hBaseNone hUnlinked hSpLo hSpHi
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hPda trivial hChain

end LeanSVM.Verify.DslSplForwardTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSplForwardTest."
