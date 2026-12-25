import LeanSVM.Verify.AskHandler
import LeanSVM.Verify.CallPassedWritable
import LeanSVM.Verify.DslCreateRecordChain
import LeanSVM.Verify.QueryAfterCall

/-!
# Memory and chain after the call of an `AskHandler` (`lean-svm#191`)

`after_call`: once the call returned, a query reads the accounts of the chain it left, and that chain is `AfterCall`.
`kept_of_writes` is the first half for the state before the call. The call is one that the program does not sign.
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
def Touched (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (n : Nat) (i : Fin ms.length) : Prop :=
  (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true ∧ i.val < n ∧
    metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true

/-- `x` is in no part of the record of `i` that the instruction can change: everything from its owner to the end of
the space it can grow into. -/
def Outside (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (i : Fin ms.length) (x : Ptr) : Prop :=
  x.toNat < ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val).toNat + 40 ∨
    ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val).toNat + 88 +
      ((canonical (ix := ix) (sg := sg) bounds pid).acct i).data.size + 10240 ≤ x.toNat

theorem kept_of_unchanged (bounds : AgaveTxBounds c ms sg ix) {n : Nat} {t : SvmState}
    (same : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → (∀ i, Touched bounds pid n i → Outside bounds pid i x) →
      t.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x) : KeptAfterCall bounds pid n t := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have specLt (j : Fin ms.length) : j.val < b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact j.isLt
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
    | true =>
      have := full j nd
      omega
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
    rcases apart j i (fun eq => here eq.symm) with first | later
    · omega
    · omega
  refine ⟨fun j nd x lo hi => ?_, fun j dup => ?_, fun j nd free x lo hi => ?_, fun x far => ?_⟩
  · have := full j nd
    refine inRecord j x lo (by
      change x.toNat < (b.slotPtr j.val).toNat + 40 at hi
      omega) (fun i here _ => ?_)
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

/-- A call writes only into what it can change of the accounts that it was passed writable, and that the transaction
can write: `may` holds of these. `w` is the state before the tables of the call were written. -/
theorem kept_by_call (bounds : AgaveTxBounds c ms sg ix) {may : Fin ms.length → Prop}
    {entries : List (Fin ms.length × Bool × Bool)}
    (full : ∀ e ∈ entries, (canonical (ix := ix) (sg := sg) bounds pid).nonDup e.1 = true)
    (first : ∀ e ∈ entries, e.2.1 = true →
      metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key e.1) = true → may e.1)
    {dirty : List (Fin ms.length)} {w u done : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre w
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wPriv : w.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice}
    (wire : CpiInvokeSpec w u call program data
      (entries.map fun e => ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr e.1.val,
        if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
      (entries.map fun e => (canonical (ix := ix) (sg := sg) bounds pid).slotPtr e.1.val))
    (signed : SignedCpiCallSpec call u done) (x : Ptr) (over : w.stackSp.toNat ≤ x.toNat)
    (tables : call.infosPtr.toNat + 56 * entries.length ≤ x.toNat)
    (outside : ∀ i, may i → Outside bounds pid i x) : done.mem x = w.mem x := by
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
    rw [(b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots memory nd)).2.2.1,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := at_ i nd
    omega
  have named (i : Fin ms.length) (nd : b.nonDup i = true) : accKey w (b.slotPtr i.val) = b.key i := by
    exact (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots memory nd)).1
  have room : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  refine (CallRecord.unwritten wire signed ?_ (Or.inr ?_) ?_).trans (wire.above x over)
  · intro a member
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
    have nd := full e listed
    rw [len e.1 nd, room]
    exact (at_ e.1 nd).2
  · rwa [List.length_map]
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
    exact outside e.1 (one ▸ first e' member' flag (one ▸ metaWritable))

/-- The same for the call that `after` made, against the start of the instruction. `before` is the state in which
`after` started. -/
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
  have at_ (i : Fin ms.length) (nd : b.nonDup i = true) :
      (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 := by
    have := (b.slot_info nd).2.1
    have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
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
    have hi : x.toNat < (b.dataPtr d.val).toNat + ((b.acct d).data.size + ABI.maxPermittedDataIncrease.toNat) :=
      inside.2
    have : x.toNat < (b.slotPtr d.val).toNat + 40 ∨
        (b.slotPtr d.val).toNat + 88 + (b.acct d).data.size + 10240 ≤ x.toNat := outside d (dirtyOk d inDirty)
    omega
  have inside := wire.infosEnd
  rw [List.length_map] at inside
  exact ((kept_by_call (may := Touched bounds pid n) bounds full
    (fun e member yes writable => ⟨full e member, first e member yes, writable⟩)
    (fun z out => (keep z (Nat.le_of_not_lt fun small => out (Or.inl small))).trans (memory z out)) stackHigh wPriv
    wire signed x (by omega) (by omega) outside).trans (keep x (by omega))).trans start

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
    (lens : before.callerSlotOrigDataLens =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens)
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
      w.callerSlotOrigDataLens = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens ∧
      CpiInvokeSpec w u call program data
        (entries.map fun e => ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr e.1.val,
          if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
        (entries.map fun e => (canonical (ix := ix) (sg := sg) bounds pid).slotPtr e.1.val) ∧
      SignedCpiCallSpec call u done ∧
      ∀ key signer, (key, true, signer) ∈
          Handler.calledWith (trailingInputs c ms sg ix pid (prefixIndex n count) n) spec v slot new →
        ∃ e ∈ entries, e.2.1 = true ∧ (canonical (ix := ix) (sg := sg) bounds pid).key e.1 = key := by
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
    obtain ⟨_, _, sPre, u, trace, -, -, -, -, -, -, -, -, -, -, privU, lensU, lowS, kept, -⟩ :=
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
      wire.privileges.symm.trans (privU.trans privileges),
      wire.origDataLens.symm.trans (lensU.trans lens), wire, signed, ?_⟩
    · intro e member
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp member
      exact full d.1
    · intro e member writable
      obtain ⟨d, inList, rfl⟩ := List.mem_map.mp member
      exact ⟨d.1.isLt, declaredKey d inList writable⟩
    · intro key signer named
      unfold Handler.calledWith at named
      rw [passing] at named
      obtain ⟨d, inList, is⟩ := List.mem_map.mp named
      exact ⟨(idx d.1, d.2), List.mem_map.mpr ⟨d, inList, rfl⟩, congrArg (·.2.1) is, congrArg Prod.fst is⟩
  | some max =>
    simp only [passing] at run
    have lenOk : ms.length < 2 ^ 64 := by
      have := bounds.1
      omega
    obtain ⟨-, dups, call, w, u, lowW, kept, wire, signed, -, -, -, -, ⟨-, plainW⟩, -, -⟩ :=
      PassedCall.invokeBoundPassed_tables (b := b) (idx := idx) (dirty := dirty) (signer := none) full lenOk
        sized.ixAligned (sized.ixFits v slot new) sized.aligned (sized.passedFits max passing v slot new) room
        memory run
    refine ⟨PassedCall.allEntries idx n (spec.entries v slot new), call, _, _, w, u, ?_, ?_, keep_of w kept,
      Nat.le_trans lowW room.2, (plainW rfl).2.1.trans privileges,
      (plainW rfl).2.2.trans lens, wire, signed, ?_⟩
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
    · intro key signer named
      unfold Handler.calledWith at named
      rw [passing] at named
      rcases List.mem_append.mp named with declared | later
      · obtain ⟨d, inList, is⟩ := List.mem_map.mp declared
        exact ⟨(idx d.1, d.2), List.mem_append_left _ (List.mem_map.mpr ⟨d, inList, rfl⟩),
          congrArg (·.2.1) is, congrArg Prod.fst is⟩
      · obtain ⟨_, -, is⟩ := List.mem_map.mp later
        exact Bool.noConfusion (show false = true from congrArg (·.2.1) is)

/-- Writes to touched accounts leave what a query needs to read the accounts. -/
theorem kept_of_writes (bounds : AgaveTxBounds c ms sg ix) {n : Nat} {dirty : List (Fin ms.length)}
    (dirtyOk : ∀ i ∈ dirty, Touched bounds pid n i) {before : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty)) : KeptAfterCall bounds pid n before := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine kept_of_unchanged bounds (fun y high outside => memory y (fun h => h.elim (fun small => by omega) ?_))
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

/-- After the call, a query reads the accounts of the chain that the call left, and that chain is `AfterCall`. And what
the call was passed writable is writable in the transaction and not executable, or the runtime had refused it. -/
theorem after_call {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : Handler.WellSized spec)
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    (dirtyOk : ∀ i ∈ dirty, Touched bounds pid n i) (unsigned : spec.signer v slot new = none)
    {before after : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (low : before.stackSp = STACK_MEM_HI - 40)
    (rights : before.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (held : before.callerSlotOrigDataLens =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens)
    (clock : before.sysvars = c.sysvars)
    (called : spec.toAfter v slot new
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) before = .ok () after) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    KeptAfterCall bounds pid n after ∧
      AfterCall before.cpiHandler (x.key spec.progSlot) (spec.data v slot new).toBytes
        (Handler.calledWith x spec v slot new) (commitIx c ms sg before) (commitIx c ms sg after) ∧
      ∀ key signer, (key, true, signer) ∈ Handler.calledWith x spec v slot new →
        metaIsWritable ms key = true ∧ (c.acctOrEmpty key).executable = false := by
  intro x
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  obtain ⟨entries, call, programView, data, tables, u, entriesFull, entriesFirst, keep, stackHigh, wPriv, wLens,
    wire, signed, listed_⟩ := tables_of_call (dirty := dirty) sized bounds count unique
      unsigned memory low rights held called
  have afterKept : KeptAfterCall bounds pid n after :=
    kept_of_unchanged bounds (unchanged_after_call bounds entriesFull
      (fun e member yes => (entriesFirst e member yes).1) dirtyOk memory keep stackHigh wPriv wire signed)
  have room : STACK_MEM_LO.toNat + spec.ixReserve.toNat +
      (CallSigner.optReserve (CallSigner.ofSeeds (spec.signer v slot new))).toNat + spec.reserve.toNat ≤
        before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low, CallSigner.optReserve_ofSeeds]
    exact ⟨sized.room v slot new, by decide⟩
  have run_ := called
  unfold BoundCpiSpecExt.toAfter at run_
  have none_' : CallSigner.ofSeeds (spec.signer v slot new) = none :=
    CallSigner.ofSeeds_none unsigned
  have writesMeta : ∀ i ∈ dirty, metaIsWritable ms (b.key i) = true := by
    intro i member
    have := (dirtyOk i member).2.2
    exact this
  obtain ⟨mem, inv, mem', presents, accepted, answered, -⟩ := Handler.answered_of_spec
    (dirty := dirty) sized bounds count unique writesMeta (fun _ => Or.inl none_')
    memory room rights held clock run_
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have untouched : ∀ key, key ∉ Handler.passedTo x (some spec) v slot new →
      (commitIx c ms sg after).accts key = (commitIx c ms sg before).accts key := by
    intro key free
    refine commitIx_agree bounds (fun j hj keyJ nodup y_ lo top => ?_) (fun j hj keyJ nodup => ?_)
    · have mine : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
        (serializeTx_slot_info c ms sg ix pid bounds hj nodup).1
      have same : MemStackOr b.sPre tables (dirtyData b (dirty)) :=
        fun z out => (keep z (Nat.le_of_not_lt fun small => out (Or.inl small))).trans (memory z out)
      refine (slot_kept_of_tables (b := b) wire signed entriesFull same stackHigh (by
          have := wire.infosEnd
          rw [List.length_map] at this
          omega) (k := key) (fun e member yes is => free (is ▸ (entriesFirst e member yes).2)) hj keyJ nodup bounds y_
        lo top).trans (keep y_ (by omega))
    · exact (len_after_writes b memory hj nodup).trans (by rw [keyJ])
  refine ⟨afterKept, ?_, fun key signer named => by
    obtain ⟨e, member, writes, rfl⟩ := listed_ key signer named
    have small : 0 < ms.length := Nat.lt_of_le_of_lt (Nat.zero_le _) e.1.isLt
    have some_ : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (entriesFirst e member writes).1
    exact CallPassedWritable.writable_plain (dirty := dirty) wire signed entriesFull small
      ((⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ some_)
      (fun z out => (keep z (Nat.le_of_not_lt fun small => out (Or.inl small))).trans (memory z out)) stackHigh wPriv
      wLens member writes⟩
  refine ⟨mem, inv, mem', presents, accepted, fun key free => congrArg (fun a => match a with
    | some a => a
    | none => { key, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty })
      (untouched key fun listed => ?_), answered⟩
  obtain ⟨e, member, rfl⟩ := List.mem_map.mp listed
  obtain ⟨member, writes⟩ := List.mem_filter.mp member
  have named : (x.key e.1, e.2) ∈ Handler.calledWith x spec v slot new := by
    have here : (x.key e.1, e.2) ∈ (spec.entries v slot new).list.map fun e => (x.key e.1, e.2) :=
      List.mem_map.mpr ⟨e, member, rfl⟩
    unfold Handler.calledWith
    split
    · exact here
    · exact List.mem_append_left _ here
  refine free e.2.2 ?_
  rw [← writes]
  exact named

end LeanSVM.Verify.AskHandler

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AskHandler."
