import LeanSVM.Svm.DeclExt
import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerPosFixtures.DeployedCounter
import LeanSVM.Verify.CpiKeepsOwned
import LeanSVM.Verify.MemBytes

/-!
# `LeanSVM.Svm.CheckerTxTest` (`lean-svm#185`)

A promise stated with `Transactions` about a deployed program passes the audit: its counter never goes down,
over any transactions of this and other programs. A promise that names a constant outside the audited surface
is refused.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerTxTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLiveness LeanSVM.Svm.Decl LeanSVM.Svm.DeclExt
open LeanSVM.Svm.CheckerPosFixtures.DeployedCounter

namespace CounterProg

namespace Audit

/-- The account `key` is a counter of the program, holds lamports, and counts at least `n`. -/
def Counter (c : Chain) (key : Pubkey) (n : Nat) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = programId ∧ a.data.size = 8 ∧ a.lamports ≠ 0 ∧
    n ≤ (byteArrayReadU64 a.data 0).toNat

abbrev Run := Pubkey × Nat × Chain × Chain × List (List TxEntry)

def Pre (x : Run) : Prop :=
  Counter x.2.2.1 x.1 x.2.1 ∧ Transactions deployment x.2.2.1 x.2.2.2.1 x.2.2.2.2

def Post (x : Run) : Prop := Counter x.2.2.2.1 x.1 x.2.1

/-- A counter never goes down. -/
def NeverDown : Prop := ∀ x, Pre x → Post x

/-- The count at the end is above the count at the start. -/
def Rose (x : Run) : Prop :=
  ∃ a a', x.2.2.1.accts x.1 = some a ∧ x.2.2.2.1.accts x.1 = some a' ∧
    (byteArrayReadU64 a.data 0).toNat < (byteArrayReadU64 a'.data 0).toNat

/-- Not vacuous: some history raises a counter. -/
def NeverDownNV : Prop := Witnessed Pre Post Rose

def AllPromises : Prop := NeverDown ∧ NeverDownNV

end Audit

namespace Proofs

open Audit LeanSVM.Verify.MemBytes

/-- One accepted instruction keeps every counter. -/
private theorem instruction_keeps {c : Chain} {key : Pubkey} {n : Nat} (before : Counter c key n)
    (metas : List TxAccMeta) (signers : List Pubkey) (data : ByteArray) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (bounds : AgaveTxBounds c metas signers data) (post : SvmState)
    (run : entry ACC_MEM_LO { serializeTxWithCpi c metas signers data programId cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post) :
    Counter (commitIx c metas signers post) key n := by
  have valid := (serializeTx_valid_input_of_bounds c metas signers data programId bounds).numAccsEq
  rw [txAccSpecs_length] at valid
  have info := fun (hj : 0 < metas.length) nd =>
    serializeTx_slot_info c metas signers data programId bounds (j := 0) hj nd
  have word := fun (hj : 0 < metas.length) nd =>
    serializeTx_slot_readU64 c metas signers data programId bounds (j := 0) hj nd
  rw [show ({ serializeTxWithCpi c metas signers data programId cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } : SvmState) =
    { serializeTx c metas signers data programId with
      cpiHandler := cpi, linkedCalleeProgs := linked, cpiReturnDataHandler := returns } from rfl] at run
  dsimp only at info
  generalize serializeTx c metas signers data programId = t at run valid info word
  let s : SvmState := { t with cpiHandler := cpi, linkedCalleeProgs := linked, cpiReturnDataHandler := returns }
  change entry ACC_MEM_LO s = .ok () post at run
  unfold entry at run
  dsimp only at run
  split at run
  case isFalse => cases run
  case isTrue guard =>
    cases run
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at guard
    obtain ⟨⟨⟨⟨one, wr⟩, own⟩, len⟩, small⟩ := guard
    have one : metas.length = 1 := by
      have valid : s.readU64 ACC_MEM_LO = UInt64.ofNat metas.length := valid
      have h := congrArg UInt64.toNat (valid.symm.trans one)
      have h255 := bounds.1
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
    obtain ⟨m, rfl⟩ := List.length_eq_one_iff.mp one
    have nd : ((txAccSpecs c [m] signers)[0]'(by simp [txAccSpecs_length])).isDup = false := rfl
    have p0 : accPtr ACC_MEM_LO (txAccSpecs c [m] signers) 0 = ACC_MEM_LO + 8 := by
      unfold accPtr
      rw [show accOffsetNat (txAccSpecs c [m] signers) 0 = 0 by
        cases txAccSpecs c [m] signers
        all_goals rfl]
      exact u64_add_0 _
    specialize info (by simp) nd
    specialize word (by simp) nd
    rw [p0] at info word
    obtain ⟨_, hi, _, _, ownerEq, lamEq, lenEq, _, writable, _⟩ := info
    simp only [List.getElem_cons_zero] at hi ownerEq lamEq lenEq writable word
    have ownerEq : readPubkey s (AccountView.ownerPtr (ACC_MEM_LO + 8)) = (c.acctOrEmpty m.key).owner := ownerEq
    have lamEq : s.readU64 (ACC_MEM_LO + 8 + ABI.accLamportsOffset) = (c.acctOrEmpty m.key).lamports := lamEq
    have lenEq : s.readU64 (ACC_MEM_LO + 8 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty m.key).data.size := lenEq
    have h88 : (AccountView.dataPtr (ACC_MEM_LO + 8)).toNat = (ACC_MEM_LO + 8 : Ptr).toNat + 88 := rfl
    have header : ∀ x : UInt64, (ACC_MEM_LO + 8 : Ptr).toNat ≤ x.toNat → x.toNat < (ACC_MEM_LO + 8 : Ptr).toNat + 88 →
        (s.writeU64 (AccountView.dataPtr (ACC_MEM_LO + 8))
          (s.readU64 (AccountView.dataPtr (ACC_MEM_LO + 8)) + 1)).mem x = s.mem x := fun x h1 h2 =>
      writeU64_mem_outside s _ x _ (by
        rw [h88]
        decide) (by omega)
    obtain ⟨a, get, own0, size0, lam0, le⟩ := before
    by_cases same : key = m.key
    · subst same
      have acct : c.acctOrEmpty m.key = a := by simp [Chain.acctOrEmpty, get]
      rw [acct] at hi ownerEq lamEq lenEq word
      have isWritable : metaIsWritable [m] m.key = true := writable.mp wr
      have sizeEq : (s.readU64 (ACC_MEM_LO + 8 + ABI.accDataLenOffset)).toNat = 8 := by
        rw [len]
        rfl
      let post' := s.writeU64 (AccountView.dataPtr (ACC_MEM_LO + 8))
        (s.readU64 (AccountView.dataPtr (ACC_MEM_LO + 8)) + 1)
      have h40 : (AccountView.ownerPtr (ACC_MEM_LO + 8)).toNat = (ACC_MEM_LO + 8 : Ptr).toNat + 40 := rfl
      have h72 : (ACC_MEM_LO + 8 + ABI.accLamportsOffset : Ptr).toNat = (ACC_MEM_LO + 8 : Ptr).toNat + 72 := rfl
      have h80 : (ACC_MEM_LO + 8 + ABI.accDataLenOffset : Ptr).toNat = (ACC_MEM_LO + 8 : Ptr).toNat + 80 := rfl
      have at8 : (ACC_MEM_LO + 8 : Ptr).toNat + 88 < 2 ^ 64 := by decide
      have owner : readPubkey post' (AccountView.ownerPtr (ACC_MEM_LO + 8)) =
          readPubkey s (AccountView.ownerPtr (ACC_MEM_LO + 8)) :=
        readPubkey_of_mem_eq (by omega) (fun x h1 h2 => header x (by omega) (by omega))
      have lam : post'.readU64 (ACC_MEM_LO + 8 + ABI.accLamportsOffset) =
          s.readU64 (ACC_MEM_LO + 8 + ABI.accLamportsOffset) :=
        readU64_of_mem_eq (by omega) (fun x h1 h2 => header x (by omega) (by omega))
      have len' : post'.readU64 (ACC_MEM_LO + 8 + ABI.accDataLenOffset) =
          s.readU64 (ACC_MEM_LO + 8 + ABI.accDataLenOffset) :=
        readU64_of_mem_eq (by omega) (fun x h1 h2 => header x (by omega) (by omega))
      have old : s.readU64 (AccountView.dataPtr (ACC_MEM_LO + 8)) = byteArrayReadU64 a.data 0 := by
        have h := word 0 (by omega)
        rwa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      have new : byteArrayReadU64 (readChainAcctFromSlot post' m.key (ACC_MEM_LO + 8)
          (((txAccSpecs c [m] signers)[0]'(by simp [txAccSpecs_length])).isExecutable != 0)).data 0 =
          byteArrayReadU64 a.data 0 + 1 := by
        rw [readChainAcctFromSlot_readU64 post' m.key _ _ 0 (by
          rw [len', sizeEq]
          omega) (by
          rw [h88]
          omega)]
        rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, ← old]
        exact readU64_writeU64_self _ _ _
      refine ⟨readChainAcctFromSlot post' m.key (ACC_MEM_LO + 8)
        (((txAccSpecs c [m] signers)[0]'(by simp [txAccSpecs_length])).isExecutable != 0), ?_, ?_, ?_, ?_, ?_⟩
      · unfold commitIx txAccSpecs txAccSpecsAux
        simp [commitIxAcctsGo, txAccSpecsAux, isWritable, findKeyIdx, accPtr, accOffsetNat, post', s]
      · rw [readChainAcctFromSlot_owner, owner, ownerEq, own0]
      · rw [readChainAcctFromSlot_size, len', sizeEq]
      · rw [readChainAcctFromSlot_lamports, lam, lamEq]
        exact lam0
      · rw [new]
        rw [old] at small
        have small : (byteArrayReadU64 a.data 0).toNat < 18446744073709551615 := small
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
    · have other : (key == m.key) = false := beq_false_of_ne same
      have untouched : ∀ (p : Prop) [Decidable p] (v : ChainAcct),
          (if p then fun k => if k == m.key then some v else c.accts k else c.accts) key = c.accts key := by
        intro p _ v
        split
        all_goals simp only [other, Bool.false_eq_true, ↓reduceIte]
      refine ⟨a, ?_, own0, size0, lam0, le⟩
      rw [← get]
      unfold commitIx txAccSpecs
      simp only [commitIxAcctsGo, txAccSpecsAux]
      exact untouched _ _

private theorem never_down : Audit.NeverDown := by
  intro ⟨key, n, c, c', history⟩ ⟨before, run⟩
  refine Transactions.induct (fun _ x => Counter x key n) ?_ ?_ ?_ run before
  · intro _ s _ s' inv step
    cases step with
    | ours _ _ bounds _ ok _ => exact instruction_keeps inv _ _ _ _ _ _ bounds _ ok
    | other notOurs rules _ =>
      obtain ⟨a, get, own, size, lam, le⟩ := inv
      obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
        rw [own]
        exact fun h => notOurs h.symm)
      refine ⟨_, get', own, size, fun z => lam (UInt64.toNat_inj.mp ?_), le⟩
      change lam' = 0 at z
      rw [z] at more
      exact Nat.le_zero.mp more
  · intro _ _ ⟨a, get, own, size, lam, le⟩
    exact ⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, size, lam, le⟩
  · intro _ _ _ _ accts ⟨a, get, facts⟩
    exact ⟨a, accts ▸ get, facts⟩

private def counterKey : Pubkey := ⟨2, 0, 0, 0⟩

private def account : ChainAcct :=
  { key := counterKey, owner := programId, lamports := 1, data := ByteArray.mk (Array.replicate 8 0),
    executable := false }

private def start : Chain :=
  { accts := fun k => if k = counterKey then some account else none
    keysConsistent := fun _ _ h => by
      split at h
      · cases h
        simp [account, *]
      · cases h }

private def metas : List TxAccMeta := [{ key := counterKey, isWritable := true }]

private def before : SvmState :=
  { serializeTxWithCpi start metas [] ByteArray.empty programId defaultCpiHandler with
    linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }

/-- Owner, size, lamports and count of the account after one transaction of one increment. -/
private def after : Option (Pubkey × Nat × UInt64 × Nat) :=
  match entry ACC_MEM_LO before with
  | .ok _ post => ((reapZeroLamportAccounts (commitIx start metas [] post)).accts counterKey).map
      fun a => (a.owner, a.data.size, a.lamports, (byteArrayReadU64 a.data 0).toNat)
  | .err _ _ => none

private theorem increment_runs :
    ∃ c' calls, Transactions deployment start c' [[.ours metas [] ByteArray.empty calls]] ∧
      Counter c' counterKey 1 := by
  have result : after = some (programId, 8, 1, 1) := by decide +kernel
  unfold after at result
  split at result
  case h_2 => cases result
  case h_1 post run =>
    have bounds : AgaveTxBounds start metas [] ByteArray.empty := by
      refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
      simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      decide +kernel
    have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
      fun _ member => absurd member List.not_mem_nil
    have step : EntryStep deployment start (.ours metas [] ByteArray.empty post.cpiCalls)
        (commitIx start metas [] post) :=
      .ours (linked := []) (returns := fun _ _ => none) (defaultCpiHandler_satisfies_cpiPolicyNested programId)
        signed bounds unlinked_nil run rfl
    refine ⟨_, _, .cons (.transaction (.cons step (.nil _))) (.nil _), ?_⟩
    obtain ⟨a, get, facts⟩ := Option.map_eq_some_iff.mp result
    simp only [Prod.mk.injEq] at facts
    obtain ⟨own, size, lam, count⟩ := facts
    have kept : a.lamports ≠ 0 := by
      rw [lam]
      decide
    exact ⟨a, get, own, size, kept, Nat.le_of_eq count.symm⟩

theorem audit_complete : Audit.AllPromises := by
  refine ⟨never_down, ?_⟩
  obtain ⟨c', calls, run, more⟩ := increment_runs
  have pre : Pre (counterKey, 0, start, c', [[.ours metas [] ByteArray.empty calls]]) :=
    ⟨⟨account, by simp [start], rfl, rfl, by decide, Nat.zero_le _⟩, run⟩
  obtain ⟨a', get, _, _, _, one⟩ := more
  exact ⟨_, pre, ⟨account, a', by simp [start], get, Nat.lt_of_lt_of_le (by decide +kernel) one⟩,
    never_down _ pre⟩

end Proofs

end CounterProg

namespace BadSurfaceProg

namespace Audit

def UsesProofLemma : Prop := ∀ info : CpiAccountInfo, CpiNoWrap info → info.dataLen.toNat < 2 ^ 64

def UsesProofLemmaNV : Prop :=
  Witnessed (fun _ : CpiAccountInfo => True) (fun i => CpiNoWrap i → i.dataLen.toNat < 2 ^ 64) (fun _ => True)

def AllPromises : Prop := UsesProofLemma ∧ UsesProofLemmaNV

end Audit

end BadSurfaceProg

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let deployed := [`LeanSVM.Svm.CheckerPosFixtures.DeployedCounter]
  let rep ← LeanSVM.Svm.Checker.collectAuditReport `LeanSVM.Svm.CheckerTxTest.CounterProg true deployed true
  unless rep.errors.isEmpty && rep.deadImpl.isEmpty && rep.deadProofs.isEmpty &&
         rep.numPromises == 1 && rep.numWitnesses == 1 do
    throwError s!"CounterProg FAILED: errs={rep.errors} deadImpl={rep.deadImpl} summary={rep.summary}"
  let bad ← LeanSVM.Svm.Checker.collectAuditErrors `LeanSVM.Svm.CheckerTxTest.BadSurfaceProg true
  unless bad.any (fun e => (e.splitOn "REACH RULE").length > 1 && (e.splitOn "CpiNoWrap").length > 1) do
    throwError s!"BadSurfaceProg FAILED to name the refused constant: {bad}"

end LeanSVM.Svm.CheckerTxTest
