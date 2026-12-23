import LeanSVM.Verify.AskHandlerCall

/-!
# What the accounts of an `AskHandler` are around its call (`lean-svm#191`)

`owner_size_kept`: the writes before the call keep owner and size. `program_named`: the call went to the program that
the declaration names. `size_after`: lengths after the call fit into 64 bits, so a checked length is the exact one.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.AskHandler

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CpiInvokeAuto (MetaEntry SignedCpiCallSpec CpiInvokeSpec)
open LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslSplForward

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A writable account is read from its record. -/
theorem commit_record (bounds : AgaveTxBounds c ms sg ix) (t : SvmState) {j : Fin ms.length}
    (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true) {key : Pubkey}
    (keyIs : (canonical (ix := ix) (sg := sg) bounds pid).key j = key)
    (writable : metaIsWritable ms key = true) :
    (commitIx c ms sg t).accts key = some (readChainAcctFromSlot t key
      ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val) (c.acctOrEmpty key).executable) := by
  refine commitIx_slot (c := c) (ms := ms) (sg := sg) t key writable _ (fun i hi ikey inodup => ?_)
  have nodup : ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false := by
    simpa [canonical] using full
  have one : i = j.val := Classical.byContradiction fun ne =>
    absurd (ikey.trans keyIs.symm) (txAccSpecs_nonDup_key_ne c ms sg hi j.isLt ne inodup nodup)
  subst one
  rfl

/-- The writes before the call keep the owner and the size of an account. -/
theorem owner_size_kept (bounds : AgaveTxBounds c ms sg ix) {before : SvmState} {dirty : List (Fin ms.length)}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty)) {j : Fin ms.length}
    (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true) {key : Pubkey}
    (keyIs : (canonical (ix := ix) (sg := sg) bounds pid).key j = key) (writable : metaIsWritable ms key = true) :
    ((commitIx c ms sg before).acctOrEmpty key).owner = (c.acctOrEmpty key).owner ∧
      ((commitIx c ms sg before).acctOrEmpty key).data.size = (c.acctOrEmpty key).data.size := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  obtain ⟨-, owner, len, -, -⟩ := b.slot_hdr_info_of_unchanged full (b.hdr_unchanged_of_inDirtyDataSlots memory full)
  have same : b.acct j = c.acctOrEmpty key := congrArg c.acctOrEmpty keyIs
  have small : (b.acct j).data.size < 2 ^ 64 := by
    have := (b.slot_info full).2.1
    omega
  rw [same] at owner len small
  have get := commit_record bounds before full keyIs writable
  have is : (commitIx c ms sg before).acctOrEmpty key = readChainAcctFromSlot before key (b.slotPtr j.val)
      (c.acctOrEmpty key).executable := by
    unfold Chain.acctOrEmpty at get ⊢
    rw [get]
  rw [is]
  refine ⟨owner, ?_⟩
  change (readByteArray before _ (before.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat).size = _
  rw [readByteArray_size, len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

/-- A call that succeeded went to the program that the declaration names, as the accounts are when the call is made. -/
theorem program_named {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} {v : α} {new : β} {slot : UInt64}
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    (dirtyOk : ∀ i ∈ dirty, Touched bounds pid n i) {before after : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (inside : spec.target.fits (trailingInputs c ms sg ix pid (prefixIndex n count) n))
    (called : spec.toAfter v slot new
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) before = .ok () after) :
    (trailingInputs c ms sg ix pid (prefixIndex n count) n).key spec.progSlot =
      spec.target.eval (trailingInputs (commitIx c ms sg before) ms sg ix pid (prefixIndex n count) n) := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let p : Query.Cursor (Fin n) := trailingCursor b idx n
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have decodes := decode_after_call (l := 0) bounds (kept_of_writes bounds dirtyOk memory) idx full (Nat.zero_le _)
    count
  have wanted : accKey before (p.slot spec.progSlot) = spec.target.read before p := by
    unfold BoundCpiSpecExt.toAfter at called
    cases passing : spec.passed with
    | none =>
      simp only [passing] at called
      exact program_wanted called
    | some max =>
      simp only [passing] at called
      unfold invokeBoundPassed at called
      obtain ⟨⟨⟩, _, pin, _⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp called
      exact ((requireProgTarget_ok_iff ..).mp pin).2
  have size (i : Fin n) : ((trailingInputs (commitIx c ms sg before) ms sg ix pid idx n).acct i).data.size =
      ((trailingInputs c ms sg ix pid idx n).acct i).data.size := by
    change ((commitIx c ms sg before).acctOrEmpty (b.key (idx i))).data.size =
      (c.acctOrEmpty (b.key (idx i))).data.size
    cases writable : metaIsWritable ms (b.key (idx i)) with
    | true => exact (owner_size_kept bounds memory (full i) rfl writable).2
    | false =>
      have same : (commitIx c ms sg before).accts (b.key (idx i)) = c.accts (b.key (idx i)) := by
        rcases commitIx_accts_cases c ms sg before (b.key (idx i)) with same | ⟨_, _, _, writes, _⟩
        · exact same
        · rw [writable] at writes
          cases writes
      unfold Chain.acctOrEmpty
      rw [same]
  refine ((decodes.key (.account spec.progSlot) trivial).symm.trans wanted).trans ?_
  cases is : spec.target with
  | const _ => rfl
  | key key =>
    rw [is] at inside
    exact decodes.key key (Query.Key.fits_congr key size inside)

/-- An account that the instruction left on the chain is not longer than a 64-bit length can say. -/
theorem size_after (bounds : AgaveTxBounds c ms sg ix) (t : SvmState) {j : Fin ms.length}
    (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true) :
    ((commitIx c ms sg t).acctOrEmpty ((canonical (ix := ix) (sg := sg) bounds pid).key j)).data.size < 2 ^ 64 := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  cases writable : metaIsWritable ms (b.key j) with
  | true =>
    have get := commit_record bounds t full rfl writable
    unfold Chain.acctOrEmpty
    rw [get]
    change (readByteArray t _ _).size < 2 ^ 64
    rw [readByteArray_size]
    exact UInt64.toNat_lt _
  | false =>
    have same : (commitIx c ms sg t).accts (b.key j) = c.accts (b.key j) := by
      rcases commitIx_accts_cases c ms sg t (b.key j) with same | ⟨_, _, _, writes, _⟩
      · exact same
      · rw [writable] at writes
        cases writes
    have : (b.acct j).data.size < 2 ^ 64 := by
      have := (b.slot_info full).2.1
      omega
    have is : (commitIx c ms sg t).acctOrEmpty (b.key j) = b.acct j := by
      change _ = c.acctOrEmpty (b.key j)
      unfold Chain.acctOrEmpty
      rw [same]
    change ((commitIx c ms sg t).acctOrEmpty (b.key j)).data.size < 2 ^ 64
    rw [is]
    exact this

/-- The declared accounts are different ones. -/
theorem first_apart {n : Nat} (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) {i j : Fin n}
    (ne : i ≠ j) : (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i ≠
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key j := by
  intro same
  have len : ((ms.take n).map TxAccMeta.key).length = n := by
    rw [List.length_map, List.length_take, Nat.min_eq_left count]
  refine ne (Fin.ext ((List.Nodup.getElem_inj unique (hi := len.symm ▸ i.isLt) (hj := len.symm ▸ j.isLt)).mp ?_))
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
  exact same

end LeanSVM.Verify.AskHandler

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AskHandler."
