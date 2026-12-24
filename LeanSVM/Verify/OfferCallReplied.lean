import LeanSVM.Verify.OfferCallFrame
import LeanSVM.Verify.AskHandlerRan
import LeanSVM.Verify.OfferCallWorks

/-!
# The end of an `OfferCall`, on the chain (`lean-svm#188`)

`replied`: if the accounts of `out` hold the listed data at the end, and nothing else in the accounts differs from what
the call left, then the chain is as `Replied` says.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.PassedWalk (Window)
open LeanSVM.Verify.OfferCall.OfferCall

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `t` is the state after the call, `last` the state at the end. -/
theorem replied (bounds : AgaveTxBounds c ms sg ix) (t last : SvmState) (out : List (Pubkey × ByteArray))
    (there : ∀ p ∈ out, ∃ j : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true ∧
      (canonical (ix := ix) (sg := sg) bounds pid).key j = p.1 ∧
      p.2.size = ((canonical (ix := ix) (sg := sg) bounds pid).acct j).data.size ∧
      Window last ((canonical (ix := ix) (sg := sg) bounds pid).dataPtr j) p.2)
    (writable : ∀ p ∈ out, metaIsWritable ms p.1 = true)
    (owned : ∀ p ∈ out, ((commitIx c ms sg t).acctOrEmpty p.1).owner = pid)
    (size : ∀ p ∈ out, ((commitIx c ms sg t).acctOrEmpty p.1).data.size = p.2.size)
    (outside : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ j : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true →
        (canonical (ix := ix) (sg := sg) bounds pid).key j ∈ out.map Prod.fst →
        x.toNat < ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val).toNat + 88 ∨
        ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val).toNat + 88 +
          ((canonical (ix := ix) (sg := sg) bounds pid).acct j).data.size + 10240 ≤ x.toNat) →
      last.mem x = t.mem x) :
    Replied c (commitIx c ms sg t) (commitIx c ms sg last) pid out := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have slotOf (j : Fin ms.length) (nd : b.nonDup j = true) : ACC_MEM_LO.toNat ≤ (b.slotPtr j.val).toNat ∧
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 := by
    have info := b.slot_info nd
    have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨info.1, by
      have := info.2.1
      omega⟩
  /- One full record does not reach into another, as far as the data may have grown. -/
  have other (i j : Fin ms.length) (ni : b.nonDup i = true) (nj : b.nonDup j = true) (ne : i.val ≠ j.val) (x : Ptr)
      (lo : (b.slotPtr j.val).toNat ≤ x.toNat)
      (top : x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240) :
      x.toNat < (b.slotPtr i.val).toNat + 88 ∨
        (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤ x.toNat := by
    have dup (e : Fin ms.length) (full_ : b.nonDup e = true) :
        ((txAccSpecs c ms sg)[e.val]'((txAccSpecs_length c ms sg).symm ▸ e.isLt)).isDup = false := by
      simpa [b, canonical] using full_
    have apart_ := inSlotFull_disjoint_of_ne c ms sg ix pid bounds i.isLt j.isLt ne (dup _ ni) (dup j nj) (x := x) (by
        change (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat +
          (88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat)
        have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega)
    change ¬ ((b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat +
      (88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)) at apart_
    have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have field (j : Fin ms.length) (nd : b.nonDup j = true) (off w : UInt64) (le : off.toNat + w.toNat ≤ 88)
      (x : Ptr) (inside : inSpan (b.slotPtr j.val + off) w x) : last.mem x = t.mem x := by
    have fit := slotOf j nd
    have at_ := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := off) (by omega)
    unfold inSpan at inside
    refine outside x (by omega) fun i ni _ => ?_
    by_cases same : i.val = j.val
    · obtain rfl : i = j := Fin.ext same
      exact Or.inl (by
        change x.toNat < (b.slotPtr i.val).toNat + 88
        omega)
    · exact other i j ni nd same x (by omega) (by omega)
  refine ⟨owned, fun p member a get => ?_, fun key absent bound => ?_, rfl⟩
  · obtain ⟨j, nd, keyIs, sameSize, held⟩ := there p member
    have before := AskHandler.commit_record bounds t nd keyIs (writable p member)
    have after := AskHandler.commit_record bounds last nd keyIs (writable p member)
    obtain rfl : a = readChainAcctFromSlot t p.1 (b.slotPtr j.val) (c.acctOrEmpty p.1).executable :=
      Option.some.inj (get.symm.trans before)
    refine after.trans (congrArg some ?_)
    have fit := slotOf j nd
    have hdr : SpanValid (b.slotPtr j.val) 88 := by
      refine ⟨Nat.le_trans hi fit.1, ?_⟩
      change (b.slotPtr j.val).toNat + 88 < 2 ^ 64
      omega
    have frame : MemStackOr t last (fun x => ¬ ((b.slotPtr j.val).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr j.val).toNat + 88)) := fun x out => by
      have inside : (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 88 :=
        Classical.byContradiction fun no => out (Or.inr no)
      refine field j nd 0 88 (by decide) x ?_
      unfold inSpan
      rw [u64_add_0]
      exact ⟨inside.1, inside.2⟩
    have disjoint (off w : UInt64) (le : off.toNat + w.toNat ≤ 88) :
        ∀ x, inSpan (b.slotPtr j.val + off) w x →
          ¬ ¬ ((b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 88) := by
      intro x inside no
      have at_ := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := off) (by omega)
      unfold inSpan at inside
      exact no (by omega)
    have owner : readPubkey last (AccountView.ownerPtr (b.slotPtr j.val)) =
        readPubkey t (AccountView.ownerPtr (b.slotPtr j.val)) :=
      frame.readPubkey_outside hdr (off := ABI.accOwnerOffset) (by decide) (disjoint _ _ (by decide))
    have lamports : last.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) =
        t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) :=
      frame.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (disjoint _ _ (by decide))
    have len : last.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
        t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) :=
      frame.readU64_outside hdr (off := ABI.accDataLenOffset) (by decide) (disjoint _ _ (by decide))
    have now : (t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = p.2.size := by
      have was := size p member
      unfold Chain.acctOrEmpty at was
      rw [before] at was
      change (readByteArray t _ _).size = _ at was
      rwa [readByteArray_size] at was
    have data : readByteArray last (b.dataPtr j) p.2.size = p.2 := held.held
    unfold readChainAcctFromSlot
    simp only [b] at owner lamports len now data ⊢
    simp only [owner, lamports, len, now]
    congr 1
  · cases writes : metaIsWritable ms key with
    | false =>
      have same (u : SvmState) : (commitIx c ms sg u).accts key = c.accts key := by
        rcases commitIx_accts_cases c ms sg u key with same | ⟨_, _, _, w, _⟩
        · exact same
        · rw [writes] at w
          cases w
      unfold Chain.acctOrEmpty
      rw [same, same]
    | true =>
      obtain ⟨j, hj, keyJ, nodup, _⟩ := commitTx_writable_slot c ms sg t writes
      have nd : b.nonDup ⟨j, hj⟩ = true := by simp [b, canonical, nodup]
      have keyB : b.key ⟨j, hj⟩ = key := keyJ
      have one := AskHandler.commit_record bounds t nd keyB writes
      have two := AskHandler.commit_record bounds last nd keyB writes
      have now : (t.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat ≤ (b.acct ⟨j, hj⟩).data.size + 10240 := by
        have held := bound
        unfold Chain.acctOrEmpty at held
        rw [one] at held
        change (readByteArray t _ _).size ≤ (c.acctOrEmpty key).data.size + 10240 at held
        rw [readByteArray_size] at held
        rwa [show b.acct ⟨j, hj⟩ = c.acctOrEmpty key from congrArg c.acctOrEmpty keyB]
      have same : readChainAcctFromSlot last key (b.slotPtr j) (c.acctOrEmpty key).executable =
          readChainAcctFromSlot t key (b.slotPtr j) (c.acctOrEmpty key).executable := by
        have fit : (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + 10240 < 2 ^ 64 :=
          (slotOf ⟨j, hj⟩ nd).2
        have high : ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := (slotOf ⟨j, hj⟩ nd).1
        refine HandlerCpiWriteback.readChainAcctFromSlot_eq_of_mem (by omega) (fun x lo top => ?_)
        refine outside x (by omega) fun i ni listed => other i ⟨j, hj⟩ ni nd (fun eq => absent ?_) x lo (by
          change x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + 10240
          omega)
        rw [← keyB, ← show i = ⟨j, hj⟩ from Fin.ext eq]
        exact listed
      unfold Chain.acctOrEmpty
      rw [one, two, same]

end LeanSVM.Verify.OfferCall.Join
