import LeanSVM.Verify.AskHandler
import LeanSVM.Verify.DslCreateRecordChain
import LeanSVM.Verify.QueryAfterCall

/-!
# What a successful instruction of an `AskHandler` did (`lean-svm#191`)

`AskHandler.Statement`, for a call that the program does not sign.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.AskHandler

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CpiInvokeAuto (MetaEntry SignedCpiCallSpec CpiInvokeSpec)
open LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslSplForward

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- An account that the instruction can write: a first occurrence among the first `n`, writable in the transaction. -/
private def Touched (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (n : Nat) (i : Fin ms.length) : Prop :=
  (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true ∧ i.val < n ∧
    metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true

/-- `x` is in no part of the record of `i` that the instruction can change: everything from its owner to the end of
the space it can grow into. -/
private def Outside (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (i : Fin ms.length) (x : Ptr) : Prop :=
  x.toNat < ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val).toNat + 40 ∨
    ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val).toNat + 88 +
      ((canonical (ix := ix) (sg := sg) bounds pid).acct i).data.size + 10240 ≤ x.toNat

private theorem kept_of_outside (bounds : AgaveTxBounds c ms sg ix) {n : Nat} {t : SvmState}
    (same : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → (∀ i, Touched bounds pid n i → Outside bounds pid i x) →
      t.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x) : KeptAfterCall bounds pid n t := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have specLt (j : Fin ms.length) : j.val < b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]; exact j.isLt
  have at_ (j : Fin ms.length) : (b.slotPtr j.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs j.val :=
    b.validInput.accPtr_toNat (Nat.le_of_lt (specLt j))
  have apart (j i : Fin ms.length) (ne : j.val ≠ i.val) :
      accOffsetNat b.specs j.val + (b.specs[j.val]'(specLt j)).stride.toNat ≤ accOffsetNat b.specs i.val ∨
        accOffsetNat b.specs i.val + (b.specs[i.val]'(specLt i)).stride.toNat ≤ accOffsetNat b.specs j.val := by
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · left
      rw [← accOffsetNat_succ (specLt j)]
      exact accOffsetNat_mono lt (Nat.le_of_lt (specLt i))
    · right
      rw [← accOffsetNat_succ (specLt i)]
      exact accOffsetNat_mono gt (Nat.le_of_lt (specLt j))
  have full (j : Fin ms.length) (nd : b.nonDup j = true) :
      88 + (b.acct j).data.size + 10240 ≤ (b.specs[j.val]'(specLt j)).stride.toNat := by
    have dup : (b.specs[j.val]'(specLt j)).isDup = false := by
      simpa [b, canonical, TxSlotBundle.specs] using nd
    have valid := b.validInput.slotsValid j.val (specLt j)
    unfold ValidAccSlot at valid
    simp only [dup, Bool.false_eq_true, ite_false] at valid
    obtain ⟨-, -, -, -, -, -, -, len, small⟩ := valid
    have fact := slotFacts b j.isLt nd
    have fits : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
      fact.fits
    have size : (b.specs[j.val]'(specLt j)).dataLen.toNat = (b.acct j).data.size := by
      have held : (b.specs[j.val]'(specLt j)).dataLen = UInt64.ofNat (b.acct j).data.size :=
        len.symm.trans fact.dataLen
      rw [held, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have stride := (accStride_bounds _ small).1
    have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have is : (b.specs[j.val]'(specLt j)).stride =
        ((b.specs[j.val]'(specLt j)).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, dup]
    rw [is]
    omega
  have short (j : Fin ms.length) : 8 ≤ (b.specs[j.val]'(specLt j)).stride.toNat := by
    cases nd : b.nonDup j with
    | true => have := full j nd; omega
    | false =>
      have dup : (b.specs[j.val]'(specLt j)).isDup = true := by
        simpa [b, canonical, TxSlotBundle.specs] using nd
      have is : (b.specs[j.val]'(specLt j)).stride = 8 := by simp [SerializedAccSpec.stride, dup]
      rw [is]
      decide
  /- A byte of record `j` is outside of what `i` can change. -/
  have inRecord (j : Fin ms.length) (x : Ptr) (lo : (b.slotPtr j.val).toNat ≤ x.toNat)
      (hi : x.toNat < (b.slotPtr j.val).toNat + (b.specs[j.val]'(specLt j)).stride.toNat)
      (mine : ∀ i : Fin ms.length, i.val = j.val → Touched bounds pid n i → Outside bounds pid i x) :
      t.mem x = b.sPre.mem x := by
    refine same x ?_ (fun i touched => ?_)
    · have := at_ j
      omega
    by_cases here : i.val = j.val
    · exact mine i here touched
    have wide := full i touched.1
    have := at_ j
    have := at_ i
    change x.toNat < (b.slotPtr i.val).toNat + 40 ∨
      (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤ x.toNat
    rcases apart j i (fun eq => here eq.symm) with first | later <;> omega
  refine ⟨fun j nd x lo hi => ?_, fun j dup => ?_, fun j nd free x lo hi => ?_, fun x far => ?_⟩
  · have := full j nd
    refine inRecord j x lo (by change x.toNat < (b.slotPtr j.val).toNat + 40 at hi; omega) (fun i here _ => ?_)
    obtain rfl : i = j := Fin.ext here
    exact Or.inl hi
  · have := short j
    refine inRecord j _ (Nat.le_refl _) (by
      change (b.slotPtr j.val).toNat < (b.slotPtr j.val).toNat + _
      omega) (fun i here touched => ?_)
    obtain rfl : i = j := Fin.ext here
    exact absurd (touched.1.symm.trans dup) (by decide)
  · have := full j nd
    refine inRecord j x lo (by
      change x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size at hi
      omega) (fun i here touched => ?_)
    obtain rfl : i = j := Fin.ext here
    rcases free with readonly | later
    · exact absurd (touched.2.2.symm.trans readonly) (by decide)
    · exact absurd touched.2.1 (Nat.not_lt.mpr later)
  · have after : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
      b.validInput.accPtr_toNat (Nat.le_refl _)
    change (afterAccsPtr ACC_MEM_LO b.specs).toNat ≤ x.toNat at far
    refine same x (by omega) (fun i touched => Or.inr ?_)
    have wide := full i touched.1
    have total := accOffsetNat_add_stride_le_total (specLt i)
    have := at_ i
    change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤ x.toNat
    omega

/-- A call that the program does not sign writes only into what `Touched` records can change. `before` is the state
in which `after` started. -/
private theorem unchanged_after_call (bounds : AgaveTxBounds c ms sg ix) {n : Nat}
    {entries : List (Fin ms.length × Bool × Bool)}
    (full : ∀ e ∈ entries, (canonical (ix := ix) (sg := sg) bounds pid).nonDup e.1 = true)
    (first : ∀ e ∈ entries, e.2.1 = true → e.1.val < n) {dirty : List (Fin ms.length)}
    (dirtyOk : ∀ i ∈ dirty, Touched bounds pid n i) {before w u done : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wPriv : w.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice}
    (wire : CpiInvokeSpec w u call program data
      (entries.map fun e => ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr e.1.val,
        if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
      (entries.map fun e => (canonical (ix := ix) (sg := sg) bounds pid).slotPtr e.1.val))
    (signed : SignedCpiCallSpec call u done) (x : Ptr) (high : ACC_MEM_LO.toNat ≤ x.toNat)
    (outside : ∀ i, Touched bounds pid n i → Outside bounds pid i x) :
    done.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have at_ (i : Fin ms.length) (nd : b.nonDup i = true) : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat ∧
      (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 := by
    have info := b.slot_info nd
    exact ⟨info.1, by
      have := info.2.1
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega⟩
  have len (i : Fin ms.length) (nd : b.nonDup i = true) :
      (w.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    have same : MemStackOr b.sPre w (dirtyData b dirty) := fun y out =>
      (keep y (Nat.le_of_not_lt fun small => out (Or.inl small))).trans (memory y out)
    rw [(b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots same nd)).2.2.1,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := at_ i nd
    omega
  have named (i : Fin ms.length) (nd : b.nonDup i = true) : accKey w (b.slotPtr i.val) = b.key i := by
    have same : MemStackOr b.sPre w (dirtyData b dirty) := fun y out =>
      (keep y (Nat.le_of_not_lt fun small => out (Or.inl small))).trans (memory y out)
    exact (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots same nd)).1
  have room : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have start : before.mem x = b.sPre.mem x := by
    refine memory x (fun h => h.elim (fun small => by omega) ?_)
    rintro ⟨i, listed, nd, inside⟩
    obtain ⟨d, inDirty, eq⟩ := List.mem_map.mp listed
    obtain rfl : d = i := Fin.ext eq
    have data : (b.dataPtr d.val).toNat = (b.slotPtr d.val).toNat + 88 :=
      u64_add_toNat_noWrap (a := b.slotPtr d.val) (b := 88) (by
        have := at_ d nd
        change (b.slotPtr d.val).toNat + 88 < 2 ^ 64
        omega)
    have far : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have lo : (b.dataPtr d.val).toNat ≤ x.toNat := inside.1
    have hi : x.toNat < (b.dataPtr d.val).toNat + ((b.acct d).data.size + ABI.maxPermittedDataIncrease.toNat) := inside.2
    have : x.toNat < (b.slotPtr d.val).toNat + 40 ∨
        (b.slotPtr d.val).toNat + 88 + (b.acct d).data.size + 10240 ≤ x.toNat := outside d (dirtyOk d inDirty)
    omega
  refine Eq.trans ?_ start
  have over : w.stackSp.toNat ≤ x.toNat := by omega
  refine (CallRecord.unwritten wire signed ?_ (Or.inr ?_) ?_).trans
    ((wire.above x over).trans (keep x (by omega)))
  · intro a member
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
    have nd := full e listed
    rw [len e.1 nd, room]
    exact (at_ e.1 nd).2
  · have := wire.infosEnd
    omega
  · intro a member q allows
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
    have nd := full e listed
    rw [len e.1 nd, room]
    have keys (e' : Fin ms.length × Bool × Bool) (member' : e' ∈ entries) :
        readPubkey u (AccountView.keyPtr (b.slotPtr e'.1.val)) = b.key e'.1 := by
      have nd' := full e' member'
      have here := at_ e'.1 nd'
      have at8 : (AccountView.keyPtr (b.slotPtr e'.1.val)).toNat = (b.slotPtr e'.1.val).toNat + 8 :=
        keyPtr_toNat_of_lt (by omega)
      have kept : memEqRange u.mem w.mem (AccountView.keyPtr (b.slotPtr e'.1.val)) 32 := fun y hy => by
        have := hy.1
        exact wire.above y (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) kept).trans (named e'.1 nd')
    have privileged := allows
    unfold cpiMetaAllowsWrite at allows privileged
    split at allows
    · cases allows
    rename_i granted
    obtain ⟨m, listedMeta, both⟩ := List.any_eq_true.mp allows
    obtain ⟨writable, equal⟩ := Bool.and_eq_true_iff.mp both
    have byMeta : ∀ es : List (Fin ms.length × Bool × Bool), m ∈ expectedCpiMetasList
          (es.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0)) →
        ∃ e' ∈ es, m = expectedCpiMeta (b.slotPtr e'.1.val) (if e'.2.1 then 1 else 0) (if e'.2.2 then 1 else 0) := by
      intro es
      induction es with
      | nil => exact fun none => nomatch none
      | cons head tail ih =>
        intro found
        rcases List.mem_cons.mp found with first_ | later
        · exact ⟨head, List.mem_cons_self, first_⟩
        · obtain ⟨e', member', is⟩ := ih later
          exact ⟨e', List.mem_cons_of_mem _ member', is⟩
    obtain ⟨e', member', rfl⟩ := byMeta _ (wire.metas ▸ listedMeta)
    have flag : e'.2.1 = true := by
      cases flag : e'.2.1 with
      | true => rfl
      | false =>
        rw [flag] at writable
        cases writable
    have alias : b.key e'.1 = b.key e.1 :=
      (keys e' member').symm.trans (((memEq32_iff_readPubkey u _ _).mp equal).symm.trans (keys e listed))
    have nd' := full e' member'
    have one : e'.1 = e.1 := by
      refine Fin.ext (Classical.byContradiction fun ne => ?_)
      refine txAccSpecs_nonDup_key_ne c ms sg e'.1.isLt e.1.isLt ne ?_ ?_ alias
      · simpa [b, canonical] using nd'
      · simpa [b, canonical] using nd
    have metaWritable : metaIsWritable ms (b.key e.1) = true := by
      have privilege : u.callerSlotPrivileges (b.slotPtr e.1.val + ABI.accLamportsOffset) =
          some (decide (b.key e.1 ∈ sg), metaIsWritable ms (b.key e.1)) := by
        rw [wire.privileges, wPriv]
        exact b.bundle_callerSlotPrivileges_at nd
      cases is : metaIsWritable ms (b.key e.1) with
      | true => rfl
      | false =>
        refine absurd ?_ granted
        have caller : cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem
            (expectedCpiInfo w q (b.slotPtr e.1.val)) =
              (decide (b.key e.1 ∈ sg), metaIsWritable ms (b.key e.1)) := by
          have held : (call.inv u).callerSlotPrivileges
              (expectedCpiInfo w q (b.slotPtr e.1.val)).lamportsPtr =
                some (decide (b.key e.1 ∈ sg), metaIsWritable ms (b.key e.1)) := privilege
          unfold cpiCallerPrivileges
          rw [held]
        rw [caller, is]
        rfl
    have inFirst : e.1.val < n := one ▸ first e' member' flag
    exact outside e.1 ⟨nd, inFirst, metaWritable⟩

/-- Each of the records written after the call holds its own writes. -/
private theorem read_written {n : Nat} {bounds : AgaveTxBounds c ms sg ix} :
    ∀ (m : Nat) (idx : Fin m → Fin ms.length) (fs : Fin m → Contract.Words) (s : SvmState),
      (∀ i, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (idx i) = true) →
      (∀ i j, i ≠ j → (idx i).val ≠ (idx j).val) →
      (∀ i, Contract.Fits ((canonical (ix := ix) (sg := sg) bounds pid).acct (idx i)).data.size (fs i)) →
      ∀ (i : Fin m) (ba : ByteArray),
        ba.size = ((canonical (ix := ix) (sg := sg) bounds pid).acct (idx i)).data.size →
        readByteArray s ((canonical (ix := ix) (sg := sg) bounds pid).dataPtr (idx i)) ba.size = ba →
        readByteArray (writeWordsN m (fun i => (canonical (ix := ix) (sg := sg) bounds pid).dataPtr (idx i)) fs s)
          ((canonical (ix := ix) (sg := sg) bounds pid).dataPtr (idx i)) ba.size =
            DslLifecycle.applyWordsBytes ba (fs i)
  | 0, _, _, _, _, _, _, i, _, _, _ => i.elim0
  | m + 1, idx, fs, s, full, apart, fits, i, ba, size, held => by
    let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
    have data (j : Fin (m + 1)) : (b.dataPtr (idx j)).toNat = (b.slotPtr (idx j).val).toNat + 88 ∧
        (b.slotPtr (idx j).val).toNat + 88 + (b.acct (idx j)).data.size + 10240 < 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ (b.slotPtr (idx j).val).toNat := by
      have info := b.slot_info (full j)
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have fit : (b.slotPtr (idx j).val).toNat + 88 + (b.acct (idx j)).data.size + 10240 < 2 ^ 64 := by
        have := info.2.1
        omega
      refine ⟨u64_add_toNat_noWrap (a := b.slotPtr (idx j).val) (b := 88) ?_, fit, info.1⟩
      change (b.slotPtr (idx j).val).toNat + 88 < 2 ^ 64
      omega
    /- A write to one record leaves the data of another. -/
    have other (j j' : Fin (m + 1)) (ne : (idx j).val ≠ (idx j').val) (u v : SvmState)
        (wrote : MemStackOr u v (dirtyData b [idx j'])) :
        ∀ k, k < (b.acct (idx j)).data.size →
          v.mem (b.dataPtr (idx j) + UInt64.ofNat k) = u.mem (b.dataPtr (idx j) + UInt64.ofNat k) := by
      intro k small
      obtain ⟨at_, fit, high⟩ := data j
      have at' := data j'
      have addr : (b.dataPtr (idx j) + UInt64.ofNat k).toNat = (b.slotPtr (idx j).val).toNat + 88 + k := by
        have nat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), at_, nat]
      refine wrote _ (fun h => h.elim (fun low => ?_) ?_)
      · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
      rintro ⟨d, listed, nd, inside⟩
      obtain rfl : d = idx j' := Fin.ext (by simpa using listed)
      have lo : (b.dataPtr (idx j')).toNat ≤ (b.dataPtr (idx j) + UInt64.ofNat k).toNat := inside.1
      have hi : (b.dataPtr (idx j) + UInt64.ofNat k).toNat < (b.dataPtr (idx j')).toNat +
          ((b.acct (idx j')).data.size + ABI.maxPermittedDataIncrease.toNat) := inside.2
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have dup (x : Fin (m + 1)) : ((txAccSpecs c ms sg)[(idx x).val]'(by
          rw [txAccSpecs_length]; exact (idx x).isLt)).isDup = false := by
        simpa [b, canonical] using full x
      have one := at'.2.1
      have this := inSlotFull_disjoint_of_ne c ms sg ix pid bounds (idx j').isLt (idx j).isLt (Ne.symm ne)
        (dup j') (dup j) (x := b.dataPtr (idx j) + UInt64.ofNat k)
      refine this ?_ ?_
      · change (b.slotPtr (idx j).val).toNat ≤ _ ∧ _ < (b.slotPtr (idx j).val).toNat +
          (88 + (b.acct (idx j)).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega
      · change (b.slotPtr (idx j').val).toNat ≤ _ ∧ _ < (b.slotPtr (idx j').val).toNat +
          (88 + (b.acct (idx j')).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega
    have same (u v : SvmState) (p : Ptr) (l : Nat)
        (mem : ∀ k, k < l → v.mem (p + UInt64.ofNat k) = u.mem (p + UInt64.ofNat k)) :
        readByteArray v p l = readByteArray u p l := by
      unfold readByteArray
      exact congrArg _ (congrArg _ (funext fun k => mem k.val k.isLt))
    have step := DslPostStage.writeWords_memStackOr (b := b) s (full 0) (fits 0)
    change readByteArray (writeWordsN m (fun i => b.dataPtr (idx i.succ)) (fun i => fs i.succ)
      (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0))) (b.dataPtr (idx i)) ba.size = _
    refine Fin.cases ?_ (fun j => ?_) i ba size held
    · intro ba size held
      have rest := DslPostStage.writeWordsN_memStackOr (b := b) (fun i => idx i.succ) (fun i => fs i.succ)
        (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0)) (fun i => full i.succ) (fun i => fits i.succ)
      have kept : readByteArray (writeWordsN m (fun i => b.dataPtr (idx i.succ)) (fun i => fs i.succ)
          (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0))) (b.dataPtr (idx 0)) ba.size =
            readByteArray (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0)) (b.dataPtr (idx 0)) ba.size := by
        refine same _ _ _ _ (fun k small => ?_)
        refine rest _ (fun h => h.elim (fun low => ?_) ?_)
        · obtain ⟨at_, fit, high⟩ := data 0
          have : k < (b.acct (idx 0)).data.size := by
            change ba.size = (b.acct (idx 0)).data.size at size
            omega
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          have nat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by omega), at_, nat] at low
          omega
        rintro ⟨d, listed, nd, inside⟩
        obtain ⟨e, member, eq⟩ := List.mem_map.mp listed
        obtain rfl : e = d := Fin.ext eq
        obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
        have one : MemStackOr s { s with mem := (fun x =>
            if x = b.dataPtr (idx 0) + UInt64.ofNat k then s.mem x + 1 else s.mem x) }
              (fun x => x = b.dataPtr (idx 0) + UInt64.ofNat k) := fun x out => by
          change (if x = _ then _ else _) = _
          rw [ite_eq_right (fun is => out (Or.inr is))]
        have : ¬ dirtyData b [idx j.succ] (b.dataPtr (idx 0) + UInt64.ofNat k) := by
          intro inside'
          have changed := other 0 j.succ (apart 0 j.succ (Fin.succ_ne_zero j).symm) s
            { s with mem := fun x => if x = b.dataPtr (idx 0) + UInt64.ofNat k then s.mem x + 1 else s.mem x }
            (fun x out => one x fun h => h.elim (fun low => out (Or.inl low))
              (fun is => out (Or.inr (is ▸ inside')))) k (by
              change ba.size = (b.acct (idx 0)).data.size at size
              change k < (b.acct (idx 0)).data.size
              omega)
          change (if _ = _ then _ else _) = _ at changed
          rw [ite_eq_left rfl] at changed
          exact absurd changed (by
            generalize s.mem (b.dataPtr (idx 0) + UInt64.ofNat k) = v
            revert v
            decide)
        exact this ⟨idx j.succ, by simp, nd, inside⟩
      rw [kept]
      have small : (b.dataPtr (idx 0)).toNat + ba.size < 2 ^ 64 := by
        obtain ⟨at_, fit, -⟩ := data 0
        change ba.size = (b.acct (idx 0)).data.size at size
        omega
      exact DslCreateRecord.writeWords_read (fs 0) s ba small (size ▸ fits 0) held
    · intro ba size held
      refine read_written (n := n) (bounds := bounds) m (fun i => idx i.succ) (fun i => fs i.succ)
        (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0)) (fun i => full i.succ)
        (fun i j ne => apart _ _ (fun is => ne (Fin.succ_inj.mp is))) (fun i => fits i.succ) j ba size ?_
      refine Eq.trans (same _ _ _ _ (fun k small => ?_)) held
      exact other j.succ 0 (apart _ _ (Fin.succ_ne_zero j)) _ _ step k (by
        change ba.size = (b.acct (idx j.succ)).data.size at size
        omega)

/-- The tables of the call that `after` made: the records listed in it, and the step it took. -/
private theorem tables_of_call {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β}
    (sized : Handler.WellSized spec) {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    (unsigned : spec.signer v slot new = none) {before done : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (low : before.stackSp = STACK_MEM_HI - 40)
    (privileges : before.callerSlotPrivileges =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (run : spec.toAfter v slot new
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) before = .ok () done) :
    ∃ (entries : List (Fin ms.length × Bool × Bool)) (call : CpiCallArgs) (program : AccountView) (data : ByteSlice)
      (w u : SvmState),
      (∀ e ∈ entries, (canonical (ix := ix) (sg := sg) bounds pid).nonDup e.1 = true) ∧
      (∀ e ∈ entries, e.2.1 = true → e.1.val < n ∧
        (canonical (ix := ix) (sg := sg) bounds pid).key e.1 ∈
          Handler.passedTo (trailingInputs c ms sg ix pid (prefixIndex n count) n) (some spec) v slot new) ∧
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a) ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      w.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges ∧
      CpiInvokeSpec w u call program data
        (entries.map fun e => ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr e.1.val,
          if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
        (entries.map fun e => (canonical (ix := ix) (sg := sg) bounds pid).slotPtr e.1.val) ∧
      SignedCpiCallSpec call u done := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have none_ : CallSigner.ofSeeds (spec.signer v slot new) = none := CallSigner.ofSeeds_none unsigned
  have room : STACK_MEM_LO.toNat + spec.ixReserve.toNat +
      (CallSigner.optReserve (CallSigner.ofSeeds (spec.signer v slot new))).toNat + spec.reserve.toNat ≤
        before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low, CallSigner.optReserve_ofSeeds]
    exact ⟨sized.room v slot new, by decide⟩
  have declaredKey : ∀ d ∈ (spec.entries v slot new).list, d.2.1 = true →
      b.key (idx d.1) ∈
        Handler.passedTo (trailingInputs c ms sg ix pid (prefixIndex n count) n) (some spec) v slot new :=
    fun d member writable => List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨member, writable⟩, rfl⟩
  have keep_of : ∀ (w : SvmState), (∀ x, before.stackSp.toNat ≤ x.toNat → w.mem x = before.mem x) →
      ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a := fun w kept a far =>
    kept a (by omega)
  unfold BoundCpiSpecExt.toAfter at run
  rw [none_] at run room
  cases passing : spec.passed with
  | none =>
    simp only [passing] at run
    have above : ∀ i, ACC_MEM_LO.toNat ≤ ((trailingCursor b idx n).slot i).toNat ∧
        ((trailingCursor b idx n).slot i).toNat + 88 ≤ 2 ^ 64 := fun i => by
      have info := b.slot_info (full i)
      refine ⟨info.1, ?_⟩
      have := info.2.1
      change (b.slotPtr (idx i).val).toNat + 88 ≤ 2 ^ 64
      omega
    have progSmall : ((trailingCursor b idx n).slot spec.progSlot).toNat + 88 < 2 ^ 64 := by
      have := (b.slot_info (full spec.progSlot)).2.1
      change (b.slotPtr (idx spec.progSlot).val).toNat + 88 < 2 ^ 64
      omega
    have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have progAbove := (above spec.progSlot).1
    have keyAt : (AccountView.keyPtr ((trailingCursor b idx n).slot spec.progSlot)).toNat =
        ((trailingCursor b idx n).slot spec.progSlot).toNat + 8 := keyPtr_toNat_of_lt (by omega)
    obtain ⟨_, _, sPre, u, trace, -, -, -, -, -, -, -, -, -, -, privU, -, lowS, kept⟩ :=
      invokeBoundExt_spec_signer (signer := none) sized.ixAligned (sized.ixFits v slot new) sized.aligned
        (sized.sized v slot new) room (fun e _ => above e.1)
        (by
          have := room.2
          change before.stackSp.toNat ≤ (AccountView.keyPtr ((trailingCursor b idx n).slot spec.progSlot)).toNat
          omega)
        (by
          change (AccountView.keyPtr ((trailingCursor b idx n).slot spec.progSlot)).toNat + 32 ≤ 2 ^ 64
          omega) run
    have views : toAccountViews (trailingCursor b idx n) (spec.entries v slot new).list =
        ((spec.entries v slot new).list.map fun e => (idx e.1, e.2)).map fun e => b.slotPtr e.1.val := by
      unfold toAccountViews
      rw [List.map_map]
      rfl
    have metas : toMetaEntries (trailingCursor b idx n) (spec.entries v slot new).list =
        ((spec.entries v slot new).list.map fun e => (idx e.1, e.2)).map fun e =>
          (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0) := by
      unfold toMetaEntries
      rw [List.map_map]
      rfl
    have wire := trace.wire
    have signed := trace.signed
    rw [views, metas] at wire signed
    refine ⟨_, _, _, _, sPre, u, ?_, ?_, keep_of sPre kept, Nat.le_trans lowS room.2,
      wire.privileges.symm.trans (privU.trans privileges), wire, signed⟩
    · intro e member
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp member
      exact full d.1
    · intro e member writable
      obtain ⟨d, inList, rfl⟩ := List.mem_map.mp member
      exact ⟨d.1.isLt, declaredKey d inList writable⟩
  | some max =>
    simp only [passing] at run
    have lenOk : ms.length < 2 ^ 64 := by
      have := bounds.1
      omega
    obtain ⟨-, dups, call, w, u, lowW, kept, wire, signed, -, -, -, -, ⟨-, plainW⟩, -⟩ :=
      PassedCall.invokeBoundPassed_tables (b := b) (idx := idx) (dirty := dirty) (signer := none) full lenOk
        sized.ixAligned (sized.ixFits v slot new) sized.aligned (sized.passedFits max passing v slot new) room
        memory run
    refine ⟨PassedCall.allEntries idx n (spec.entries v slot new), call, _, _, w, u, ?_, ?_, keep_of w kept,
      Nat.le_trans lowW room.2, (plainW rfl).2.1.trans privileges, wire, signed⟩
    · intro e member
      rcases List.mem_append.mp member with declared | later
      · obtain ⟨d, -, rfl⟩ := List.mem_map.mp declared
        exact full d.1
      · obtain ⟨j, listed, rfl⟩ := List.mem_map.mp later
        have dup := dups j listed
        have same := Query.isDup_eq (c := c) (sg := sg) j (by
          rw [txAccSpecs_length]
          exact j.isLt)
        change (!_) = true
        rw [same.trans dup]
        rfl
    · intro e member writable
      rcases List.mem_append.mp member with declared | later
      · obtain ⟨d, inList, rfl⟩ := List.mem_map.mp declared
        exact ⟨d.1.isLt, declaredKey d inList writable⟩
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp later
        cases writable

variable {k m n : Nat} {len : UInt64} {α β γ δ : Type}

/-- `run` after the writes before the call. -/
private def rest {ι : Type} (h : AskHandler k m ι len α β γ δ) (a : α) (slot : UInt64) (b : β)
    (p : Query.Cursor ι) : SolanaM Unit := do
  let self ← pubkeyEq (AccountView.keyPtr (p.slot h.call.progSlot)) p.pid
  SolanaM.require (!self) Err.incorrectProgramId
  h.call.toAfter a slot b p
  let g ← (VerifiedHandler.guardedRead h.answerSpecs h.errAlias [] (h.answer a b)).run p
  let d ← (h.settle a slot b g).run
  emitTargets m h.replyTargets (fun i => h.replies i a slot b g d) p (h.event a slot b g d).emit

/-- The `Handler` whose step after the writes is the rest of `run`, and which logs one line more. -/
private def whole {ι : Type} (h : AskHandler k m ι len α β γ δ) : Handler k ι len α β :=
  { h.toHandler with after := fun a slot b p => rest h a slot b p }

/-- `whole`, with all the checks of the read inside `read`, so that a theorem about it speaks of `distinct` too. -/
private def inside {ι : Type} (h : AskHandler k m ι len α β γ δ) : Handler k ι len α β :=
  { targets := h.targets, specs := [], errAlias := h.errAlias, compute := h.compute, fields := h.fields,
    read := VerifiedHandler.guardedRead h.specs h.errAlias h.distinct h.read,
    event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩, after := fun a slot b p => rest h a slot b p }

private theorem wordStores_bind (p : Ptr) (d : SolanaM Unit) (f : Unit → SolanaM Unit) :
    ∀ ws : Contract.Words, wordStores p ws (d >>= f) = wordStores p ws d >>= f
  | [] => rfl
  | (off, v) :: ws => by
    simp only [wordStores, wordStores_bind p d f ws, bind_assoc]

private theorem wordStoresN_bind (d : SolanaM Unit) (f : Unit → SolanaM Unit) :
    ∀ (q : Nat) (ps : Fin q → Ptr) (fs : Fin q → Contract.Words),
      wordStoresN q ps fs (d >>= f) = wordStoresN q ps fs d >>= f
  | 0, _, _ => rfl
  | q + 1, ps, fs => by
    simp only [wordStoresN]
    rw [wordStoresN_bind d f q, wordStores_bind]

private theorem run_whole {ι : Type} (h : AskHandler k m ι len α β γ δ) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : (whole h).run clock p = h.run clock p >>= fun _ => (⟨0, 0, 0, 0, 0⟩ : Event).emit := by
  have tail (a : α) (slot : UInt64) (b : β) :
      emitTargets k h.targets (fun i => h.fields i a slot b) p
          (rest h a slot b p >>= fun _ => (⟨0, 0, 0, 0, 0⟩ : Event).emit) =
        emitTargets k h.targets (fun i => h.fields i a slot b) p (rest h a slot b p) >>=
          fun _ => (⟨0, 0, 0, 0, 0⟩ : Event).emit := by
    rw [emitTargets_valid, emitTargets_valid]
    exact wordStoresN_bind _ _ _ _ _
  unfold Handler.run AskHandler.run
  simp only [bind_assoc]
  refine bind_congr fun _ => bind_congr fun a => bind_congr fun slot => bind_congr fun b => ?_
  exact tail a slot b

private theorem writeWords_calls (p : Ptr) : ∀ (ws : Contract.Words) (s : SvmState),
    (Contract.writeWords p s ws).cpiCalls = s.cpiCalls
  | [], _ => rfl
  | f :: ws, s => writeWords_calls p ws (s.writeU64 (p + f.1) f.2)

private theorem writeWordsN_calls : ∀ (q : Nat) (_ps : Fin q → Ptr) (_fs : Fin q → Contract.Words) (_s : SvmState),
    (writeWordsN q ps fs s).cpiCalls = s.cpiCalls
  | 0, _, _, _ => rfl
  | q + 1, ps, fs, s => (writeWordsN_calls q _ _ _).trans (writeWords_calls _ _ _)

/-- A writable account is read from its record. -/
private theorem commit_record (bounds : AgaveTxBounds c ms sg ix) (t : SvmState) {j : Fin ms.length}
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

/-- The writes after the call, on a state `t` in which the written records still have their size. -/
private theorem replied_of_writes (bounds : AgaveTxBounds c ms sg ix) (t : SvmState) (q : Nat)
    (idx : Fin q → Fin ms.length) (fs : Fin q → Contract.Words) (keys : Fin q → Pubkey)
    (keyIs : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).key (idx i) = keys i)
    (full : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (idx i) = true)
    (apart : ∀ i j, i ≠ j → keys i ≠ keys j) (writable : ∀ i, metaIsWritable ms (keys i) = true)
    (owned : ∀ i, ((commitIx c ms sg t).acctOrEmpty (keys i)).owner = pid)
    (size : ∀ i, ((commitIx c ms sg t).acctOrEmpty (keys i)).data.size =
      ((canonical (ix := ix) (sg := sg) bounds pid).acct (idx i)).data.size)
    (fits : ∀ i, Contract.Fits ((canonical (ix := ix) (sg := sg) bounds pid).acct (idx i)).data.size (fs i)) :
    Replied c (commitIx c ms sg t)
      (commitIx c ms sg
        (writeWordsN q (fun i => (canonical (ix := ix) (sg := sg) bounds pid).dataPtr (idx i)) fs t))
      pid (List.ofFn fun i => (keys i, fs i)) := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let last := writeWordsN q (fun i => b.dataPtr (idx i)) fs t
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have vals : ∀ i j, i ≠ j → (idx i).val ≠ (idx j).val := fun i j ne same => apart i j ne
    ((keyIs i).symm.trans ((congrArg b.key (Fin.ext same)).trans (keyIs j)))
  have wrote := DslPostStage.writeWordsN_memStackOr (b := b) idx fs t full fits
  have slotOf (j : Fin ms.length) (nd : b.nonDup j = true) : ACC_MEM_LO.toNat ≤ (b.slotPtr j.val).toNat ∧
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 := by
    have info := b.slot_info nd
    exact ⟨info.1, by
      have := info.2.1
      omega⟩
  have dataAt (j : Fin ms.length) (nd : b.nonDup j = true) :
      (b.dataPtr j).toNat = (b.slotPtr j.val).toNat + 88 := by
    have := (slotOf j nd).2
    exact u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := 88) (by
      change (b.slotPtr j.val).toNat + 88 < 2 ^ 64
      omega)
  /- Outside the data of the written records nothing changes. -/
  have kept (x : Ptr) (high : ACC_MEM_LO.toNat ≤ x.toNat)
      (out : ∀ i, x.toNat < (b.slotPtr (idx i).val).toNat + 88 ∨
        (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size + 10240 ≤ x.toNat) :
      last.mem x = t.mem x := by
    refine wrote x (fun h => h.elim (fun low => by omega) ?_)
    rintro ⟨d, listed, nd, inside⟩
    obtain ⟨e, member, eq⟩ := List.mem_map.mp listed
    obtain rfl : e = d := Fin.ext eq
    obtain ⟨i, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    have lo : (b.dataPtr (idx i)).toNat ≤ x.toNat := inside.1
    have top : x.toNat < (b.dataPtr (idx i)).toNat +
        ((b.acct (idx i)).data.size + ABI.maxPermittedDataIncrease.toNat) := inside.2
    have := dataAt (idx i) (full i)
    have := out i
    omega
  /- A record that is not written is outside of the data of the written ones, as far as it may have grown. -/
  have other (j : Fin ms.length) (nd : b.nonDup j = true) (i : Fin q) (ne : (idx i).val ≠ j.val) (x : Ptr)
      (lo : (b.slotPtr j.val).toNat ≤ x.toNat)
      (top : x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240) :
      x.toNat < (b.slotPtr (idx i).val).toNat + 88 ∨
        (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size + 10240 ≤ x.toNat := by
    have dup (e : Fin ms.length) (full_ : b.nonDup e = true) :
        ((txAccSpecs c ms sg)[e.val]'((txAccSpecs_length c ms sg).symm ▸ e.isLt)).isDup = false := by
      simpa [b, canonical] using full_
    have apart_ := inSlotFull_disjoint_of_ne c ms sg ix pid bounds (idx i).isLt j.isLt ne (dup _ (full i))
      (dup j nd) (x := x) (by
        change (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat +
          (88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega)
    change ¬ ((b.slotPtr (idx i).val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr (idx i).val).toNat +
      (88 + (b.acct (idx i)).data.size + ABI.maxPermittedDataIncrease.toNat)) at apart_
    omega
  have field (j : Fin ms.length) (nd : b.nonDup j = true) (off w : UInt64) (le : off.toNat + w.toNat ≤ 88)
      (x : Ptr) (inside : inSpan (b.slotPtr j.val + off) w x) : last.mem x = t.mem x := by
    have fit := slotOf j nd
    have at_ := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := off) (by omega)
    unfold inSpan at inside
    refine kept x (by omega) (fun i => ?_)
    by_cases same : (idx i).val = j.val
    · rw [same]
      omega
    exact other j nd i same x (by omega) (by omega)
  refine ⟨fun p member => ?_, fun p member a get => ?_, fun key out bound => ?_, rfl⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact owned i
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    have before := commit_record bounds t (full i) (keyIs i) (writable i)
    have after := commit_record bounds last (full i) (keyIs i) (writable i)
    obtain rfl : a = readChainAcctFromSlot t (keys i) (b.slotPtr (idx i).val) (c.acctOrEmpty (keys i)).executable :=
      Option.some.inj (get.symm.trans before)
    refine after.trans (congrArg some ?_)
    have fit := slotOf (idx i) (full i)
    have hdr : SpanValid (b.slotPtr (idx i).val) 88 := by
      refine ⟨Nat.le_trans hi fit.1, ?_⟩
      change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
      omega
    have frame : MemStackOr t last (fun x => ¬ ((b.slotPtr (idx i).val).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr (idx i).val).toNat + 88)) := fun x outside => by
      have inside : (b.slotPtr (idx i).val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr (idx i).val).toNat + 88 :=
        Classical.byContradiction fun no => outside (Or.inr no)
      refine field (idx i) (full i) 0 88 (by decide) x ?_
      unfold inSpan
      rw [u64_add_0]
      exact ⟨inside.1, inside.2⟩
    have disjoint (off w : UInt64) (le : off.toNat + w.toNat ≤ 88) :
        ∀ x, inSpan (b.slotPtr (idx i).val + off) w x →
          ¬ ¬ ((b.slotPtr (idx i).val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr (idx i).val).toNat + 88) := by
      intro x inside no
      have at_ := u64_add_toNat_noWrap (a := b.slotPtr (idx i).val) (b := off) (by omega)
      unfold inSpan at inside
      exact no (by omega)
    have owner : readPubkey last (AccountView.ownerPtr (b.slotPtr (idx i).val)) =
        readPubkey t (AccountView.ownerPtr (b.slotPtr (idx i).val)) :=
      frame.readPubkey_outside hdr (off := ABI.accOwnerOffset) (by decide) (disjoint _ _ (by decide))
    have lamports : last.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) =
        t.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) :=
      frame.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (disjoint _ _ (by decide))
    have len : last.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset) =
        t.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset) :=
      frame.readU64_outside hdr (off := ABI.accDataLenOffset) (by decide) (disjoint _ _ (by decide))
    have now : (t.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset)).toNat = (b.acct (idx i)).data.size := by
      have held := size i
      unfold Chain.acctOrEmpty at held
      rw [before] at held
      change (readByteArray t _ _).size = _ at held
      rwa [readByteArray_size] at held
    have data := read_written (bounds := bounds) (n := 0) q idx fs t full vals fits i
      (readByteArray t (b.dataPtr (idx i)) (b.acct (idx i)).data.size) (readByteArray_size _ _ _)
      (by rw [readByteArray_size])
    rw [readByteArray_size] at data
    unfold readChainAcctFromSlot
    simp only [b] at owner lamports len now data ⊢
    simp only [owner, lamports, len, now]
    congr 1
    refine data.trans ?_
    unfold afterWrites
    rw [DslLifecycle.contract_words_apply_data]
    rfl
  · have keysOf : (List.ofFn fun i => (keys i, fs i)).map Prod.fst = List.ofFn keys := by
      rw [List.map_ofFn]
      rfl
    cases writes : metaIsWritable ms key with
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
      have one := commit_record bounds t nd keyB writes
      have two := commit_record bounds last nd keyB writes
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
        refine kept x (by omega) (fun i => other ⟨j, hj⟩ nd i (fun eq => out ?_) x lo (by
          change x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + 10240
          omega))
        rw [keysOf, List.mem_ofFn]
        refine ⟨i, ?_⟩
        rw [← keyIs i, ← keyB]
        exact congrArg b.key (Fin.ext eq)
      unfold Chain.acctOrEmpty
      rw [one, two, same]

/-- `Statement` holds. -/
theorem ran (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) : Statement h := by
  intro c c' ms sg ix pid dupErr calls cpi bounds fits checked success
  obtain ⟨st, post, own, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, run,
    committed, recorded⟩ := success
  obtain ⟨count, distinct⟩ := VerifiedHandler2.prefixTrailing_of_ok dupErr bounds same fits run
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have full : ∀ j : Fin n, distinct.slots.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  let cursor : Query.Cursor (Fin n) := trailingCursor distinct.slots (prefixIndex n count) n
  have route (R : Query.Cursor (Fin n) → UInt64 → SolanaM Unit) :
      withPrefixTrailing n ACC_MEM_LO dupErr (fun cur => getClockSlot >>= fun t => R cur t) st =
        R cursor st.slot w := by
    rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count full]
    exact CheckedDispatch.bind_ok clock.run
  have first : (h st.slot).run (pure st.slot) cursor w = .ok () post :=
    (route (fun cur t => (h t).run (pure t) cur)).symm.trans run
  have logged : ∃ l, ((⟨0, 0, 0, 0, 0⟩ : Event).emit) post = .ok () { post with logs := l } := ⟨_, rfl⟩
  obtain ⟨l, logged⟩ := logged
  have again : Handler.entry (fun t => whole (h t)) getClockSlot dupErr ACC_MEM_LO st =
      .ok () { post with logs := l } := by
    refine (route (fun cur t => (whole (h t)).run (pure t) cur)).trans ?_
    change (whole (h st.slot)).run (pure st.slot) cursor w = _
    rw [run_whole]
    exact (CheckedDispatch.bind_ok first).trans logged
  have logs : ∀ q, (commitIx c ms sg { post with logs := l }).accts q = (commitIx c ms sg post).accts q := fun q =>
    congrFun (Handler.commitIxAcctsGo_logs ms (txAccSpecs c ms sg) post l 0 ms _ _) q
  have rerun : RanWith cpi (Handler.entry (fun t => whole (h t)) getClockSlot dupErr) c ms sg ix pid
      (commitIx c ms sg { post with logs := l }) calls :=
    ⟨st, _, own, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, again, rfl,
      recorded⟩
  have rerun' : RanWith cpi (Handler.entry (fun t => inside (h t)) getClockSlot dupErr) c ms sg ix pid
      (commitIx c ms sg { post with logs := l }) calls := rerun
  have safe : (whole (h c.slot)).toUpdateN.Safe := checked.safe
  have bound : (whole (h c.slot)).toUpdateN.Bounded := checked.bounded
  obtain ⟨_, v, new, b, before, done, saw, sat, read, computed, apart, at_, memory, low, clockSlot, silent, nested,
    pinned, by_, rights, slots, wrote, stepped, agree, slotKept, made, handler, writes_, held, is, unique⟩ :=
    Handler.ran_with (fun t => whole (h t)) safe bound bounds rerun fits
  obtain ⟨_, v', _, _, _, _, _, -, read', -⟩ :=
    Handler.ran_with (fun t => inside (h t)) (show (inside (h c.slot)).toUpdateN.Safe from checked.safe)
      (show (inside (h c.slot)).toUpdateN.Bounded from by
        intro x long
        exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => checked.bounded x long⟩⟩)
      bounds rerun' fits
  subst is
  let H := h c.slot
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let p : Query.Cursor (Fin n) := trailingCursor b idx n
  let x := trailingInputs c ms sg ix pid idx n
  have inner : (VerifiedHandler.guardedRead H.specs H.errAlias H.distinct H.read).eval x = .ok v' := read'
  obtain ⟨-, apartKeys, -⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ _).mp inner
  have sized : Handler.WellSized H.call := checked.sized
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => (at_ j).1
  change rest H v c.slot new p before = .ok () done at stepped
  unfold rest at stepped
  obtain ⟨self, s1, selfRun, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  obtain ⟨selfIs, same1⟩ := (pubkeyEq_ok_iff ..).mp selfRun
  rw [same1] at stepped
  obtain ⟨_, s2, notSelf, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  obtain ⟨checkSelf, same2⟩ := (require_ok_iff ..).mp notSelf
  rw [same2] at stepped
  obtain ⟨_, after, called, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  obtain ⟨g, s3, answered_, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  obtain ⟨d, s4, settled, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  rw [emitTargets_valid] at stepped
  have stored := wordStoresN_ok_tail stepped
  -- the instruction is as long as `len`
  have long : len.toNat ≤ ix.size := by
    have enough := first
    unfold AskHandler.run at enough
    obtain ⟨_, _, enough, -⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp enough
    have le := of_decide_eq_true ((require_ok_iff ..).mp enough).1
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at le
    exact distinct.slots.ixSlice_len_toNat ▸ le
  have dirtyOk : ∀ i ∈ slotsListN k fun j => idx (H.targets j), Touched bounds pid n i := by
    intro i member
    obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    refine ⟨full _, (H.targets j).isLt, ?_⟩
    rw [(at_ _).2]
    exact writes_ j
  have count_ : n ≤ ms.length := count
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have preKept : KeptAfterCall bounds pid n before := by
    refine kept_of_outside bounds (fun y high outside => memory y (fun h => h.elim (fun small => by omega) ?_))
    rintro ⟨i, listed, nd, inSpan⟩
    obtain ⟨e, member, eq⟩ := List.mem_map.mp listed
    obtain rfl : e = i := Fin.ext eq
    have out : y.toNat < (b.slotPtr e.val).toNat + 40 ∨
        (b.slotPtr e.val).toNat + 88 + (b.acct e).data.size + 10240 ≤ y.toNat := outside e (dirtyOk e member)
    have data : (b.dataPtr e.val).toNat = (b.slotPtr e.val).toNat + 88 :=
      u64_add_toNat_noWrap (a := b.slotPtr e.val) (b := 88) (by
        have := (b.slot_info nd).2.1
        change (b.slotPtr e.val).toNat + 88 < 2 ^ 64
        omega)
    have lo : (b.dataPtr e.val).toNat ≤ y.toNat := inSpan.1
    have top : y.toNat < (b.dataPtr e.val).toNat + ((b.acct e).data.size + ABI.maxPermittedDataIncrease.toNat) :=
      inSpan.2
    have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have preDecodes := decode_after_call (l := len.toNat) bounds preKept idx full long count
  have program : x.key H.call.progSlot ≠ pid := by
    have own_ : readPubkey before p.pid = pid := preDecodes.key .program trivial
    have prog : readPubkey before (AccountView.keyPtr (p.slot H.call.progSlot)) = x.key H.call.progSlot :=
      (preDecodes.key (.account H.call.progSlot) trivial).trans rfl
    intro equal
    have : self = true := selfIs.trans (decide_eq_true (prog.trans (equal.trans own_.symm)))
    rw [this] at checkSelf
    exact absurd checkSelf (by decide)
  obtain ⟨entries, call, programView, data, tables, u, entriesFull, entriesFirst, keep, stackHigh, wPriv, wire,
    signed⟩ := tables_of_call (dirty := slotsListN k fun j => idx (H.targets j)) sized bounds count unique
      (checked.unsigned v c.slot new) memory low rights called
  have afterKept : KeptAfterCall bounds pid n after :=
    kept_of_outside bounds (unchanged_after_call bounds entriesFull (fun e member yes => (entriesFirst e member yes).1)
      dirtyOk memory keep stackHigh wPriv wire signed)
  let c₂ := commitIx c ms sg after
  let y := trailingInputs c₂ ms sg ix pid idx n
  have decodes := decode_after_call (l := len.toNat) bounds afterKept idx full long count
  rw [(VerifiedHandler.guardedRead H.answerSpecs H.errAlias [] (H.answer v new)).valid decodes
    (checked.answerBounded v new y long)] at answered_
  change Query.result after ((VerifiedHandler.guardedRead H.answerSpecs H.errAlias [] (H.answer v new)).eval y) =
    .ok g s3 at answered_
  cases answer : (VerifiedHandler.guardedRead H.answerSpecs H.errAlias [] (H.answer v new)).eval y with
  | error e =>
    rw [answer] at answered_
    cases answered_
  | ok got =>
    rw [answer] at answered_
    cases answered_
    obtain ⟨answerSat, -, answerRead⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ _).mp answer
    rw [Scalar.valid] at settled
    cases settle : (H.settle v c.slot new g).eval with
    | error e =>
      rw [settle] at settled
      cases settled
    | ok done_ =>
      rw [settle] at settled
      cases settled
      have acct : ∀ i : Fin n, b.acct (idx i) = x.acct i := fun _ => rfl
      obtain ⟨replyApart, replyEach⟩ := checked.replySafe x y v new g d rfl rfl rfl sat apartKeys answerSat
        answerRead settle
      have replied := replied_of_writes bounds after m (fun i => idx (H.replyTargets i))
        (fun i => (H.replies i v c.slot new g d).words) (fun i => y.key (H.replyTargets i))
        (fun i => (at_ (H.replyTargets i)).2) (fun i => full _) replyApart (fun i => (replyEach i).1)
        (fun i => (replyEach i).2.1) (fun i => (replyEach i).2.2.1)
        (fun i => (replyEach i).2.2.1 ▸ (replyEach i).2.2.2)
      let last := writeWordsN m (fun i => b.dataPtr (idx (H.replyTargets i)))
        (fun i => (H.replies i v c.slot new g d).words) after
      change (H.event v c.slot new g d).emit last = .ok () done at stored
      have quiet := (KeepsAccounts.log64 _ _ _ _ _ _ _ _ stored).1
      have finalLogs : ∃ l, done = { last with logs := l } := by
        cases stored
        exact ⟨_, rfl⟩
      have agreeLast : ∀ key, c'.accts key = (commitIx c ms sg last).accts key := by
        intro key
        obtain ⟨l', eq⟩ := finalLogs
        rw [committed, ← logs key, agree key, eq]
        exact congrFun (Handler.commitIxAcctsGo_logs ms (txAccSpecs c ms sg) last l' 0 ms _ _) key
      have final : Replied c (commitIx c ms sg after) c' pid
          (List.ofFn fun i => (y.key (H.replyTargets i), (H.replies i v c.slot new g d).words)) := by
        refine ⟨replied.owned, fun p member a get => (agreeLast _).trans (replied.written p member a get),
          fun key out bound => ?_, by rw [committed]; rfl⟩
        refine Eq.trans ?_ (replied.others key out bound)
        unfold Chain.acctOrEmpty
        rw [agreeLast]
      have madeCalls : calls = after.cpiCalls := by
        exact made.trans (quiet.trans (writeWordsN_calls ..))
      have room : STACK_MEM_LO.toNat + H.call.ixReserve.toNat +
          (CallSigner.optReserve (CallSigner.ofSeeds (H.call.signer v c.slot new))).toNat + H.call.reserve.toNat ≤
            before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        rw [low, CallSigner.optReserve_ofSeeds]
        exact ⟨sized.room v c.slot new, by decide⟩
      have run_ := called
      unfold BoundCpiSpecExt.toAfter at run_
      obtain ⟨calledOk, but_, -⟩ := Handler.called_from (c' := commitIx c ms sg after) H.call sized.ixAligned
        sized.aligned (sized.ixFits v c.slot new) (sized.sized v c.slot new)
        (fun max is => sized.passedFits max is v c.slot new) b count (fun j => full j) room memory bounds wrote
        silent (fun _ => rfl) rfl run_
      have none_' : CallSigner.ofSeeds (H.call.signer v c.slot new) = none :=
        CallSigner.ofSeeds_none (checked.unsigned ..)
      have writesMeta : ∀ i ∈ slotsListN k fun j => idx (H.targets j), metaIsWritable ms (b.key i) = true := by
        intro i member
        have := (dirtyOk i member).2.2
        exact this
      obtain ⟨mem, inv, mem', presents, accepted, answered⟩ := Handler.answered_of_spec
        (dirty := slotsListN k fun j => idx (H.targets j)) sized bounds count unique writesMeta (Or.inl none_')
        memory room rights held run_
      have untouched : ∀ key, key ∉ Handler.passedTo x (some H.call) v c.slot new →
          (commitIx c ms sg after).accts key = (commitIx c ms sg before).accts key := by
        intro key free
        refine commitIx_agree bounds (fun j hj keyJ nodup y_ lo top => ?_) (fun j hj keyJ nodup => ?_)
        · have mine : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
            (serializeTx_slot_info c ms sg ix pid bounds hj nodup).1
          have same : MemStackOr b.sPre tables (dirtyData b (slotsListN k fun j => idx (H.targets j))) :=
            fun z out => (keep z (Nat.le_of_not_lt fun small => out (Or.inl small))).trans (memory z out)
          refine (slot_kept_of_tables (b := b) wire signed entriesFull same stackHigh (by have := wire.infosEnd; rw [List.length_map] at this; omega)
            (k := key) (fun e member yes is => free (is ▸ (entriesFirst e member yes).2)) hj keyJ nodup bounds y_
            lo top).trans (keep y_ (by omega))
        · exact (len_after_writes b memory hj nodup).trans (by rw [keyJ])
      refine ⟨count, v, new, commitIx c ms sg before, commitIx c ms sg after, g, d, mem, inv, mem', sat, read,
        computed, wrote, madeCalls ▸ calledOk, program, presents, handler ▸ accepted, untouched, answered,
        answerSat, answerRead, settle, final⟩

end LeanSVM.Verify.AskHandler

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AskHandler."
