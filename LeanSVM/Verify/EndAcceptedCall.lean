import LeanSVM.Verify.DslCreateRecordSlots
import LeanSVM.Verify.EndAccepted
import LeanSVM.Verify.CallLinked
import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.CallEnds
import LeanSVM.Verify.PassedCall

/-!
# A call keeps `Synced` (lean-svm#180, #209)

`Synced.of_call`: if every owner and length was as Solana last saw them before a call, and the runtime accepts the
call, then they are so after it. It takes the tables of the call (`CpiInvokeSpec`), whatever code wrote them.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Query LeanSVM.Verify.TxCommitFrame
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length}

/-- What stays true of every account from one call to the next: its address is where the transaction put it, and it is
at most 10 KiB longer than the transaction gave it. -/
def SlotsHeld (b : TxSlotBundle c ms sg ix pid ms.length) (s : SvmState) : Prop :=
  ∀ J : Fin ms.length, (PassedCall.every b).nonDup J = true →
    readPubkey s (AccountView.keyPtr (b.slotPtr J.val)) = b.key J ∧
      (s.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat ≤ (b.acct J).data.size + 10240

/-- Each account of the instruction, at its first mention, is one of the slots of `every b`. -/
theorem slot_of_first_mention (b : TxSlotBundle c ms sg ix pid ms.length) {slot : (TxAccMeta × SerializedAccSpec) × Nat}
    (listed : slot ∈ (ms.zip (txAccSpecs c ms sg)).zipIdx) (first : slot.1.2.isDup = false) :
    ∃ J : Fin ms.length, (PassedCall.every b).nonDup J = true ∧ slot.1.1 = ms[J] ∧ slot.2 = J.val := by
  obtain ⟨-, lt, same⟩ := List.mem_zipIdx listed
  simp only [Nat.sub_zero, List.getElem_zip, Nat.zero_add, List.length_zip] at same lt
  have short : slot.2 < ms.length := by omega
  have specLt : slot.2 < (txAccSpecs c ms sg).length := by rw [txAccSpecs_length]; exact short
  refine ⟨⟨slot.2, short⟩, ?_, by rw [same]; rfl, rfl⟩
  have dup : ((txAccSpecs c ms sg)[slot.2]'specLt).isDup = false := by
    rw [same] at first
    exact first
  rw [Query.isDup_eq (c := c) (sg := sg) ⟨slot.2, short⟩ specLt] at dup
  simp [PassedCall.every, dup]

/-- After a run with `Synced`, Solana last saw an account as its slot shows it at the end. -/
theorem Synced.at_slot (b : TxSlotBundle c ms sg ix pid ms.length) {post : SvmState} (synced : Synced c ms sg post)
    (J : Fin ms.length) (first : (PassedCall.every b).nonDup J = true) :
    SameShape (lastSynced post.cpiCalls (CpiAccountSnapshot.of (c.acctOrEmpty (b.key J))))
      (CpiAccountSnapshot.of (readChainAcctFromSlot post (b.key J) (b.slotPtr J.val) false)) := by
  have specLt : J.val < (txAccSpecs c ms sg).length := by rw [txAccSpecs_length]; exact J.isLt
  have listed : ((ms[J], (txAccSpecs c ms sg)[J.val]'specLt), J.val) ∈ (ms.zip (txAccSpecs c ms sg)).zipIdx := by
    refine List.mk_mem_zipIdx_iff_getElem?.mpr ?_
    rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip]
    rfl
  have dup : ((txAccSpecs c ms sg)[J.val]'specLt).isDup = false := by
    rw [Query.isDup_eq (c := c) (sg := sg) J specLt]
    simpa [PassedCall.every] using first
  exact (synced _ listed dup).2

/-- Two first mentions have different addresses. -/
private theorem first_key_inj {J K : Fin ms.length} (ndJ : (PassedCall.every b).nonDup J = true)
    (ndK : (PassedCall.every b).nonDup K = true) (same : b.key K = b.key J) : K = J := by
  have later : ∀ {x y : Fin ms.length}, x.val < y.val → (PassedCall.every b).nonDup y = true →
      b.key x = b.key y → False := by
    intro x y less full equal
    have seen : (trailingEntry c ms sg y).dup = true := by
      refine decide_eq_true (List.mem_map.mpr ⟨ms[x], ?_, equal⟩)
      exact List.mem_take_iff_getElem.mpr ⟨x.val, by omega, rfl⟩
    simp [PassedCall.every, seen] at full
  rcases Nat.lt_trichotomy K.val J.val with less | equal | greater
  · exact (later less ndJ same).elim
  · exact Fin.ext equal
  · exact (later greater ndK same.symm).elim

private theorem length_bytes (mem : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n
  | 0, _ => rfl
  | n + 1, p => congrArg (· + 1) (length_bytes mem n (p + 1))

private theorem data_length (s : SvmState) (p : Ptr) (n : Nat) : (readByteArray s p n).data.toList.length = n := by
  rw [Array.length_toList]
  exact Array.size_ofFn ..

/-- The writeback length is at most the longer of the two lengths it is made from. -/
private theorem writeback_len_le (old new : UInt64) (room : old.toNat + 10240 < 2 ^ 64) :
    (cpiWritebackDataLen old new).toNat ≤ max old.toNat new.toNat := by
  have ten : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have capped : (cpiCappedDataLen old new).toNat ≤ max old.toNat new.toNat := by
    unfold cpiCappedDataLen
    split
    · next grows =>
      split
      · omega
      · next far =>
        have sum := u64_add_toNat_noWrap (a := old) (b := MAX_PERMITTED_DATA_INCREASE) (by omega)
        rw [UInt64.le_iff_toNat_le] at far
        omega
    · omega
  unfold cpiWritebackDataLen
  split
  · exact capped
  · next over =>
    rw [UInt64.le_iff_toNat_le] at over
    omega

/-- A call that the runtime accepts keeps every owner and length as Solana last saw them. `w` is the state before the
tables of the call were written, `u` the one in which the call was made. -/
theorem Synced.of_call {w u done : SvmState} {call : CpiCallArgs} {program : AccountView} {ixSlice : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (before : Synced c ms sg w) (held : SlotsHeld b w)
    (wire : CpiInvokeSpec w u call program ixSlice entries views)
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, (PassedCall.every b).nonDup J = true ∧ a = b.slotPtr J.val)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (lens : w.callerSlots = b.sPre.callerSlots)
    (calls : u.cpiCalls = w.cpiCalls) (signed : SignedCpiCallSpec call u done) :
    Synced c ms sg done ∧ SlotsHeld b done := by
  let prop := CpiInvokeAuto.proposal call u
  let inv := call.inv u
  let mode := cpiModeOf u inv
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have ten : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have room' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have facts : ∀ J : Fin ms.length, (PassedCall.every b).nonDup J = true →
      ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat ∧
        (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240 < 2 ^ 64 := fun J nd =>
    ⟨((PassedCall.every b).slot_info nd).1, ((PassedCall.every b).slot_info nd).2.1⟩
  have same : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = w.mem x := fun x far =>
    wire.above x (by omega)
  have shown : ∀ info ∈ cpiActiveInfos u.mem inv, ∃ K : Fin ms.length, (PassedCall.every b).nonDup K = true ∧
      info = expectedCpiInfo w info.infoPtr (b.slotPtr K.val) ∧ info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
    intro info member
    have listed := cpiActiveInfos_mem member
    rw [wire.infos] at listed
    obtain ⟨view, among, is, -, fits⟩ := CallRecord.info_of_mem _ views wire.infosEnd listed
    obtain ⟨K, nd, rfl⟩ := named view among
    have := wire.infosEnd
    exact ⟨K, nd, is, by omega⟩
  -- The length that an account may be written to.
  have grown : ∀ info ∈ cpiActiveInfos u.mem inv, ∀ K : Fin ms.length, (PassedCall.every b).nonDup K = true →
      info = expectedCpiInfo w info.infoPtr (b.slotPtr K.val) → cpiMetaAllowsWrite u.mem inv info = true →
      memReadU64 prop (info.infoPtr + 16) = memReadU64 prop (b.slotPtr K.val + ABI.accDataLenOffset) ∧
        (memReadU64 prop (info.infoPtr + 16)).toNat ≤ (b.acct K).data.size + 10240 := by
    intro info member K nd is allows
    have lamports : info.lamportsPtr = b.slotPtr K.val + ABI.accLamportsOffset := by rw [is]; rfl
    have length : info.dataLen = w.readU64 (b.slotPtr K.val + ABI.accDataLenOffset) := by rw [is]; rfl
    have slot := facts K nd
    have lam : (b.slotPtr K.val + ABI.accLamportsOffset).toNat = (b.slotPtr K.val).toNat + 72 :=
      (u64_add_toNat_noWrap (by omega)).trans (by rw [h72])
    have next : info.lamportsPtr + 8 = b.slotPtr K.val + ABI.accDataLenOffset := by
      refine UInt64.toNat_inj.mp ?_
      rw [lamports, u64_add_toNat_noWrap (by omega), lam, u64_add_toNat_noWrap (by omega), h8, h80]
    have original : cpiSlotAt inv.callerSlots info.lamportsPtr =
        some (callerSlotOfSpec (b.slotPtr K.val) (b.specs[K.val]'(by
          rw [TxSlotBundle.specs, txAccSpecs_length]; exact K.isLt))) := by
      change cpiSlotAt u.callerSlots _ = _
      rw [wire.origDataLens, lens, lamports]
      exact b.validInput.cpiSlotAt_accPtr _ ((PassedCall.every b).hNonDup K nd)
    have size : (b.specs[K.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact K.isLt)).dataLen.toNat =
        (b.acct K).data.size := by
      have valid := b.validInput.slotsValid K.val (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact K.isLt)
      have whole : (b.specs[K.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact K.isLt)).isDup = false :=
        (PassedCall.every b).hNonDup K nd
      unfold ValidAccSlot at valid
      simp only [whole, Bool.false_eq_true, ite_false] at valid
      have read : b.sPre.readU64 (b.slotPtr K.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct K).data.size :=
        ((PassedCall.every b).slot_info nd).2.2.2.2.2.2.1
      rw [← valid.2.2.2.2.2.2.2.1.symm.trans read |>.symm] at *
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have checked := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp signed.dataLens info member)).2
    change (if !cpiMetaAllowsWrite u.mem inv info then true
      else if !cpiGrowthOk inv info (memReadU64 prop (info.infoPtr + 16)) then false
      else if !memEq32 u.mem info.ownerPtr inv.progKeyPtr then _ else _) = true at checked
    rw [allows] at checked
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at checked
    split at checked
    · cases checked
    next growth =>
    have agree : memReadU64 prop (info.infoPtr + 16) = memReadU64 prop (info.lamportsPtr + 8) := by
      have lens : cpiLensAgree u.mem prop info = true := by
        split at checked
        · exact checked
        · simp only [Bool.and_eq_true] at checked
          exact checked.1.1.2
      have unmoved : memReadU64 u.mem (info.lamportsPtr + 8) = info.dataLen := by
        have cell : (b.slotPtr K.val + ABI.accDataLenOffset).toNat = (b.slotPtr K.val).toNat + 80 :=
          (u64_add_toNat_noWrap (by omega)).trans (by rw [h80])
        rw [next, length, ← memReadU64_eq_readU64]
        exact SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => same x (by
          have := inside.1
          omega)
      simp only [cpiLensAgree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at lens
      rcases lens with equal | ⟨given, kept_⟩
      · exact equal
      · rw [given, kept_, unmoved]
    refine ⟨by rw [agree, next], ?_⟩
    have bound := (held K nd).2
    have ok : cpiGrowthOk inv info (memReadU64 prop (info.infoPtr + 16)) = true := by simpa using growth
    unfold cpiGrowthOk at ok
    simp only [original, Bool.or_eq_true, decide_eq_true_eq] at ok
    have growth : memReadU64 prop (info.infoPtr + 16) ≤ info.dataLen ∨
        (memReadU64 prop (info.infoPtr + 16)).toNat ≤
          (b.specs[K.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact K.isLt)).dataLen.toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat := ok
    rcases growth with kept | near
    · rw [length, UInt64.le_iff_toNat_le] at kept
      omega
    · omega
  -- A write of the call lies in the slot of its account, behind the address.
  have window : ∀ info ∈ cpiActiveInfos u.mem inv, ∀ K : Fin ms.length, (PassedCall.every b).nonDup K = true →
      info = expectedCpiInfo w info.infoPtr (b.slotPtr K.val) → info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat →
      ∀ y : Ptr, ACC_MEM_LO.toNat ≤ y.toNat → cpiAccountWritable u.mem prop inv info y mode = true →
      (b.slotPtr K.val).toNat + 40 ≤ y.toNat ∧
        y.toNat < (b.slotPtr K.val).toNat + 88 + (b.acct K).data.size + 10240 := by
    intro info member K nd is stack y far writes
    unfold cpiAccountWritable cpiWriteWindowOf at writes
    cases allows : cpiMetaAllowsWrite u.mem inv info with
    | false => simp [allows] at writes
    | true =>
    obtain ⟨agree, bound⟩ := grown info member K nd is allows
    have slot := facts K nd
    have current := (held K nd).2
    have lamports : info.lamportsPtr = b.slotPtr K.val + ABI.accLamportsOffset := by rw [is]; rfl
    have length : info.dataLen = w.readU64 (b.slotPtr K.val + ABI.accDataLenOffset) := by rw [is]; rfl
    have owner : info.ownerPtr = AccountView.ownerPtr (b.slotPtr K.val) := by rw [is]; rfl
    have data : info.dataPtr = AccountView.dataPtr (b.slotPtr K.val) := by rw [is]; rfl
    have lam : info.lamportsPtr.toNat = (b.slotPtr K.val).toNat + 72 := by
      rw [lamports, u64_add_toNat_noWrap (by omega), h72]
    have next : (info.lamportsPtr + 8).toNat = (b.slotPtr K.val).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), lam, h8]
    have own : info.ownerPtr.toNat = (b.slotPtr K.val).toNat + 40 := by
      rw [owner]
      exact ownerPtr_toNat_of_lt (by omega)
    have dat : info.dataPtr.toNat = (b.slotPtr K.val).toNat + 88 := by
      rw [data]
      exact dataPtr_toNat_of_lt (by omega)
    have ip : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      rw [u64_add_toNat_noWrap (by omega), h16]
    have len : (cpiWritebackDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16))).toNat ≤
        (b.acct K).data.size + 10240 := by
      have old : info.dataLen.toNat ≤ (b.acct K).data.size + 10240 := by rw [length]; exact current
      have : 20480 ≤ ACC_MEM_LO.toNat := by decide
      exact Nat.le_trans (writeback_len_le _ _ (by omega)) (Nat.max_le.mpr ⟨old, bound⟩)
    simp only [allows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at writes
    rcases writes with lam_ | ⟨-, (own_ | ⟨-, stack_ | len_⟩) | data_⟩
    · have := CallRecord.span_of_sub_lt (by omega) lam_
      omega
    · have := CallRecord.span_of_sub_lt (by omega) own_
      omega
    · have := CallRecord.span_of_sub_lt (by omega) stack_
      omega
    · have := CallRecord.span_of_sub_lt (by omega) len_
      omega
    · split at data_
      · have := CallRecord.span_of_sub_lt (by omega) data_
        omega
      · exact absurd data_ (UInt64.not_lt_zero)
  -- A byte of account `J` that no info of `J` may write is unchanged.
  have untouched : ∀ J : Fin ms.length, (PassedCall.every b).nonDup J = true → ∀ y : Ptr,
      (b.slotPtr J.val).toNat ≤ y.toNat →
      y.toNat < (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240 →
      (y.toNat < (b.slotPtr J.val).toNat + 40 ∨
        ∀ info ∈ cpiActiveInfos u.mem inv, info ≠ expectedCpiInfo w info.infoPtr (b.slotPtr J.val)) →
      done.mem y = w.mem y := by
    intro J nd y lo hi off
    have far : ACC_MEM_LO.toNat ≤ y.toNat := Nat.le_trans (facts J nd).1 lo
    have no : cpiAddrWritable u.mem prop inv y mode = false := by
      refine List.any_eq_false.mpr fun info member writes => ?_
      obtain ⟨K, ndK, is, stack⟩ := shown info member
      have inside := window info member K ndK is stack y far writes
      by_cases mine : K = J
      · subst mine
        rcases off with below | none
        · omega
        · exact none info member is
      · have ySlot : inSlotFull (b.slotPtr J.val) (b.acct J).data.size y := by
          unfold inSlotFull inSpanNat
          omega
        refine (inSlotFull_disjoint_of_ne c ms sg ix pid b.hB K.isLt J.isLt (fun h => mine (Fin.ext h))
          ((PassedCall.every b).hNonDup _ ndK) ((PassedCall.every b).hNonDup _ nd) ySlot) ?_
        change inSlotFull (b.slotPtr K.val) (b.acct K).data.size y
        unfold inSlotFull inSpanNat
        omega
    refine (signed.writeback y).trans ?_
    change (if cpiAddrWritable u.mem prop inv y mode then prop y else u.mem y) = w.mem y
    rw [no]
    exact same y far
  have heldAfter : SlotsHeld b done := by
    intro J nd
    have slot := facts J nd
    have at8 : (AccountView.keyPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    have cell : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 :=
      (u64_add_toNat_noWrap (by omega)).trans (by rw [h80])
    refine ⟨?_, ?_⟩
    · refine (readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_).trans (held J nd).1
      have := inside.1
      have := inside.2
      exact untouched J nd x (by omega) (by omega) (Or.inl (by omega))
    · by_cases wrote : ∃ info ∈ cpiActiveInfos u.mem inv,
          info = expectedCpiInfo w info.infoPtr (b.slotPtr J.val) ∧
            cpiMetaAllowsWrite u.mem inv info = true ∧
            (mode == .committed || memEq32 u.mem info.ownerPtr inv.progKeyPtr) = true
      · obtain ⟨info, member, is, allows, owned⟩ := wrote
        obtain ⟨agree, bound⟩ := grown info member J nd is allows
        have lamports : info.lamportsPtr = b.slotPtr J.val + ABI.accLamportsOffset := by rw [is]; rfl
        have next : info.lamportsPtr + 8 = b.slotPtr J.val + ABI.accDataLenOffset := by
          refine UInt64.toNat_inj.mp ?_
          rw [lamports, u64_add_toNat_noWrap (by
            rw [u64_add_toNat_noWrap (by omega), h72, h8]; omega), u64_add_toNat_noWrap (by omega), h72, h8, cell]
        have new : done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) =
            ({ u with mem := prop } : SvmState).readU64 (b.slotPtr J.val + ABI.accDataLenOffset) := by
          refine readU64_eq_of_memEqRange (by omega) fun x inside => ?_
          have := inside.1
          have := inside.2
          have within : decide (x - (info.lamportsPtr + 8) < 8) = true := by
            rw [next]
            refine decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_)
            rw [UInt64.toNat_sub_of_le x _ (UInt64.le_iff_toNat_le.mpr inside.1)]
            omega
          refine (signed.writeback x).trans ?_
          change (if cpiAddrWritable u.mem prop inv x mode then prop x else u.mem x) = prop x
          by_cases changed : memReadU64 prop (info.infoPtr + 16) = info.dataLen
          · have stays : prop x = u.mem x := by
              have unmoved : memReadU64 u.mem (b.slotPtr J.val + ABI.accDataLenOffset) = info.dataLen := by
                have length : info.dataLen = w.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) := by rw [is]; rfl
                rw [length, ← memReadU64_eq_readU64]
                exact SplTokenSpecs.memReadU64_eq_of_span (by omega) fun z within_ => same z (by
                  have := within_.1
                  omega)
              refine ReadBytesInverse.memEqRange_of_readU64 (s := { SvmState.empty with mem := prop })
                (s' := { SvmState.empty with mem := u.mem }) (a := b.slotPtr J.val + ABI.accDataLenOffset) (by omega)
                ?_ x inside
              rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
              change memReadU64 prop _ = memReadU64 u.mem _
              rw [← agree, changed, unmoved]
            rw [stays, ite_self]
          have yes : cpiAddrWritable u.mem prop inv x mode = true := by
            refine List.any_eq_true.mpr ⟨info, member, ?_⟩
            unfold cpiAccountWritable cpiWriteWindowOf
            have flag : (memEq32 u.mem info.ownerPtr inv.progKeyPtr || mode == .committed) = true := by
              rw [Bool.or_comm]; exact owned
            have moved : (memReadU64 prop (info.infoPtr + 16) != info.dataLen) = true := bne_iff_ne.mpr changed
            simp only [allows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, flag, moved,
              within, Bool.true_and, Bool.true_or, Bool.or_true]
          rw [yes]
          rfl
        rw [new, ← memReadU64_eq_readU64 { u with mem := prop }, ← agree]
        exact bound
      · have kept : done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) =
            w.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) := by
          refine readU64_eq_of_memEqRange (by omega) fun x inside => ?_
          have := inside.1
          have := inside.2
          have far : ACC_MEM_LO.toNat ≤ x.toNat := by omega
          have no : cpiAddrWritable u.mem prop inv x mode = false := by
            refine List.any_eq_false.mpr fun info member writes => ?_
            obtain ⟨K, ndK, is, stack⟩ := shown info member
            have where_ := window info member K ndK is stack x far writes
            by_cases mine : K = J
            · subst mine
              have lamports : info.lamportsPtr = b.slotPtr K.val + ABI.accLamportsOffset := by rw [is]; rfl
              have own : info.ownerPtr.toNat = (b.slotPtr K.val).toNat + 40 := by
                rw [is]
                exact ownerPtr_toNat_of_lt (by omega)
              have data : info.dataPtr.toNat = (b.slotPtr K.val).toNat + 88 := by
                rw [is]
                exact dataPtr_toNat_of_lt (by omega)
              have lam : info.lamportsPtr.toNat = (b.slotPtr K.val).toNat + 72 := by
                rw [lamports, u64_add_toNat_noWrap (by omega), h72]
              have ip : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
                have h16 : (16 : UInt64).toNat = 16 := rfl
                have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
                rw [u64_add_toNat_noWrap (by omega), h16]
              unfold cpiAccountWritable cpiWriteWindowOf at writes
              cases allows : cpiMetaAllowsWrite u.mem inv info with
              | false => simp [allows] at writes
              | true =>
                have other : (memEq32 u.mem info.ownerPtr inv.progKeyPtr || mode == .committed) = false := by
                  rw [Bool.or_comm]
                  exact Bool.eq_false_iff.mpr fun owned => wrote ⟨info, member, is, allows, owned⟩
                simp only [allows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, other,
                  Bool.false_and, Bool.or_false, decide_eq_true_eq] at writes
                have := CallRecord.span_of_sub_lt (by omega) writes
                omega
            · have ySlot : inSlotFull (b.slotPtr J.val) (b.acct J).data.size x := by
                unfold inSlotFull inSpanNat
                omega
              refine (inSlotFull_disjoint_of_ne c ms sg ix pid b.hB K.isLt J.isLt (fun h => mine (Fin.ext h))
                ((PassedCall.every b).hNonDup _ ndK) ((PassedCall.every b).hNonDup _ nd) ySlot) ?_
              change inSlotFull (b.slotPtr K.val) (b.acct K).data.size x
              unfold inSlotFull inSpanNat
              omega
          refine (signed.writeback x).trans ?_
          change (if cpiAddrWritable u.mem prop inv x mode then prop x else u.mem x) = w.mem x
          rw [no]
          exact same x far
        rw [kept]
        exact (held J nd).2
  refine ⟨?_, heldAfter⟩
  have one : done.cpiCalls = w.cpiCalls ++ [cpiCallOf u.mem done.mem inv] := by
    rw [← calls]
    exact CallRecord.cpiCalls_of_step signed.run
  refine before.call one fun slot listed first => ?_
  obtain ⟨J, nd, meta_, at_⟩ := slot_of_first_mention b listed first
  rw [meta_, at_]
  have slotJ := facts J nd
  have startKey : (CpiAccountSnapshot.of (c.acctOrEmpty (ms[J]).key)).key = pubkeyToBytes (b.key J) := by
    change pubkeyToBytes (c.acctOrEmpty (ms[J]).key).key = _
    rw [HandlerCpiWriteback.acctOrEmpty_key]
    rfl
  have keyNat : (AccountView.keyPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  -- An info with the address of `J` is the info of `J`.
  have mine : ∀ info ∈ cpiActiveInfos u.mem inv, ∀ (mem : Ptr → UInt8),
      (∀ K : Fin ms.length, (PassedCall.every b).nonDup K = true →
        memReadBytes mem (AccountView.keyPtr (b.slotPtr K.val)) 32 = pubkeyToBytes (b.key K)) →
      memReadBytes mem info.keyPtr 32 = pubkeyToBytes (b.key J) →
      info = expectedCpiInfo w info.infoPtr (b.slotPtr J.val) := by
    intro info member mem keys found
    obtain ⟨K, ndK, is, -⟩ := shown info member
    have at_ : info.keyPtr = AccountView.keyPtr (b.slotPtr K.val) := by rw [is]; rfl
    rw [at_, keys K ndK] at found
    obtain rfl := first_key_inj nd ndK (pubkeyToBytes_injective found)
    exact is
  have keysBefore : ∀ K : Fin ms.length, (PassedCall.every b).nonDup K = true →
      memReadBytes u.mem (AccountView.keyPtr (b.slotPtr K.val)) 32 = pubkeyToBytes (b.key K) := by
    intro K ndK
    have slot := facts K ndK
    have at8 : (AccountView.keyPtr (b.slotPtr K.val)).toNat = (b.slotPtr K.val).toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    refine (memReadBytes_32_eq_pubkeyToBytes u _).trans (congrArg pubkeyToBytes ?_)
    refine (readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_).trans (held K ndK).1
    have := inside.1
    exact same x (by omega)
  have keysAfter : ∀ K : Fin ms.length, (PassedCall.every b).nonDup K = true →
      memReadBytes done.mem (AccountView.keyPtr (b.slotPtr K.val)) 32 = pubkeyToBytes (b.key K) := fun K ndK =>
    (memReadBytes_32_eq_pubkeyToBytes done _).trans (congrArg pubkeyToBytes (heldAfter K ndK).1)
  -- What a snapshot of the info of `J` shows.
  have snapshot : ∀ (t : SvmState) (r : Ptr) (n : UInt64),
      memReadBytes t.mem (AccountView.keyPtr (b.slotPtr J.val)) 32 = pubkeyToBytes (b.key J) →
      n = t.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) →
      SameShape (slotSnapshot t (ms[J]).key (b.slotPtr J.val))
        (cpiSnapshot t.mem { expectedCpiInfo w r (b.slotPtr J.val) with dataLen := n }) := by
    intro t r n _ length
    refine ⟨?_, ?_⟩
    · exact memReadBytes_32_eq_pubkeyToBytes t _
    · change (memReadBytes t.mem _ n.toNat).length = (readByteArray t _ (t.readU64 _).toNat).data.toList.length
      rw [length_bytes, data_length, length]
  have lengthBefore : w.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) =
      u.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) := by
    have cell : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 :=
      (u64_add_toNat_noWrap (by omega)).trans (by rw [h80])
    refine (readU64_eq_of_memEqRange (by omega) fun x inside => ?_).symm
    have := inside.1
    exact same x (by omega)
  have shapeU : SameShape (slotSnapshot w (ms[J]).key (b.slotPtr J.val))
      (slotSnapshot u (ms[J]).key (b.slotPtr J.val)) := by
    have own : (AccountView.ownerPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 40 :=
      ownerPtr_toNat_of_lt (by omega)
    refine ⟨congrArg pubkeyToBytes (readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_), ?_⟩
    · have := inside.1
      exact same x (by omega)
    · change (readByteArray u _ (u.readU64 _).toNat).data.toList.length =
        (readByteArray w _ (w.readU64 _).toNat).data.toList.length
      rw [data_length, data_length, lengthBefore]
  let start := CpiAccountSnapshot.of (c.acctOrEmpty (ms[J]).key)
  change (∀ x ∈ (cpiActiveInfos u.mem inv).map (cpiSnapshot u.mem), x.key = start.key →
      SameShape (slotSnapshot w (ms[J]).key (b.slotPtr J.val)) x) ∧
    (∀ x ∈ (cpiActiveInfos u.mem inv).map (cpiSnapshotLeft done.mem), x.key = start.key →
      SameShape x (slotSnapshot done (ms[J]).key (b.slotPtr J.val))) ∧
    ((∀ x ∈ (cpiActiveInfos u.mem inv).map (cpiSnapshotLeft done.mem), x.key ≠ start.key) →
      SameShape (slotSnapshot w (ms[J]).key (b.slotPtr J.val)) (slotSnapshot done (ms[J]).key (b.slotPtr J.val)))
  rw [show start.key = pubkeyToBytes (b.key J) from startKey]
  refine ⟨fun x member keyed => ?_, fun x member keyed => ?_, fun absent => ?_⟩
  · obtain ⟨info, active, rfl⟩ := List.mem_map.mp member
    have is := mine info active u.mem keysBefore keyed
    have length : info.dataLen = u.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) := by
      rw [is]
      exact lengthBefore
    have := snapshot u info.infoPtr info.dataLen (keysBefore J nd) length
    rw [is]
    rw [is] at this
    exact shapeU.trans this
  · obtain ⟨info, active, rfl⟩ := List.mem_map.mp member
    have is := mine info active done.mem keysAfter keyed
    have length : memReadU64 done.mem (info.infoPtr + 16) = done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) := by
      have cell : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 :=
        (u64_add_toNat_noWrap (by have := facts J nd; omega)).trans (by rw [h80])
      have headers : ∀ view ∈ views, ∃ K : Fin ms.length, (PassedCall.every b).nonDup K = true ∧
          view = b.slotPtr K.val := named
      have viewJ : b.slotPtr J.val ∈ views := by
        have listed := cpiActiveInfos_mem active
        rw [wire.infos] at listed
        obtain ⟨view, among, fields, -, -⟩ := CallRecord.info_of_mem _ views wire.infosEnd listed
        have equal : AccountView.keyPtr view = AccountView.keyPtr (b.slotPtr J.val) := by
          have := congrArg CpiAccountInfo.keyPtr (fields.symm.trans is)
          exact this
        have : view = b.slotPtr J.val := (UInt64.add_left_inj _).mp equal
        rwa [this] at among
      rw [← memReadU64_eq_readU64]
      refine CallRecord.lens_after signed wire.infosEnd wire.infos (fun view among => ?_) active viewJ
        (by rw [is]; rfl) (fun view among => ?_) (fun j activeJ window some_ x within => ?_) ?_
      · obtain ⟨K, ndK, rfl⟩ := headers view among
        have := facts K ndK
        exact ⟨this.1, by omega⟩
      · obtain ⟨K, ndK, rfl⟩ := headers view among
        by_cases mine : J = K
        · exact Or.inl (by rw [mine])
        have apart_ := TxCommitFrame.slotDisjoint (b := PassedCall.every b) mine nd ndK
        unfold SlotDisjoint at apart_
        change (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + ABI.maxPermittedDataIncrease.toNat ≤
            (b.slotPtr K.val).toNat ∨
          (b.slotPtr K.val).toNat + 88 + (b.acct K).data.size + ABI.maxPermittedDataIncrease.toNat ≤
            (b.slotPtr J.val).toNat at apart_
        rcases apart_ with left | right
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      · obtain ⟨K, ndK, isK, -⟩ := shown j activeJ
        have slot := facts K ndK
        have old : j.dataLen.toNat ≤ (b.acct K).data.size + 10240 := by
          rw [show j.dataLen = w.readU64 (b.slotPtr K.val + ABI.accDataLenOffset) by rw [isK]; rfl]
          exact (held K ndK).2
        have data : j.dataPtr.toNat = (b.slotPtr K.val).toNat + 88 := by
          rw [show j.dataPtr = AccountView.dataPtr (b.slotPtr K.val) by rw [isK]; rfl]
          exact dataPtr_toNat_of_lt (by omega)
        have most : window.maxLen.toNat ≤ (b.acct K).data.size + 10240 := by
          unfold cpiWriteWindowOf at some_
          cases allows : cpiMetaAllowsWrite u.mem inv j with
          | false =>
            change (if !cpiMetaAllowsWrite u.mem inv j then none else _) = some window at some_
            rw [allows] at some_
            cases some_
          | true =>
            obtain ⟨-, proposed⟩ := grown j activeJ K ndK isK allows
            change (if !cpiMetaAllowsWrite u.mem inv j then none else _) = some window at some_
            rw [allows] at some_
            injection some_ with some_
            subst some_
            dsimp only
            split
            · have : 20480 ≤ ACC_MEM_LO.toNat := by decide
              exact Nat.le_trans (writeback_len_le _ _ (by omega)) (Nat.max_le.mpr ⟨old, proposed⟩)
            · exact Nat.zero_le _
        have span := CallRecord.span_of_sub_lt (by omega) within
        refine ⟨by omega, fun inside => ?_⟩
        have lo := inside.1
        have hi := inside.2
        have h8' : (8 : UInt64).toNat = 8 := rfl
        rw [cell] at lo hi
        rw [h8'] at hi
        by_cases mine : K = J
        · subst mine
          omega
        have ySlot : inSlotFull (b.slotPtr J.val) (b.acct J).data.size x := by
          unfold inSlotFull inSpanNat
          have := facts J nd
          omega
        refine (inSlotFull_disjoint_of_ne c ms sg ix pid b.hB K.isLt J.isLt (fun h => mine (Fin.ext h))
          ((PassedCall.every b).hNonDup _ ndK) ((PassedCall.every b).hNonDup _ nd) ySlot) ?_
        change inSlotFull (b.slotPtr K.val) (b.acct K).data.size x
        unfold inSlotFull inSpanNat
        omega
      · rw [← memReadU64_eq_readU64 w]
        exact SplTokenSpecs.memReadU64_eq_of_span (by omega) fun z within_ => same z (by
          have := within_.1
          have := facts J nd
          omega)
    have := snapshot done info.infoPtr _ (keysAfter J nd) length
    unfold cpiSnapshotLeft
    rw [is] at this ⊢
    exact ⟨this.1.symm, this.2.symm⟩
  · have none : ∀ info ∈ cpiActiveInfos u.mem inv,
        info ≠ expectedCpiInfo w info.infoPtr (b.slotPtr J.val) := by
      intro info active is
      refine absent _ (List.mem_map_of_mem active) ?_
      have at_ : info.keyPtr = AccountView.keyPtr (b.slotPtr J.val) := by rw [is]; rfl
      change memReadBytes done.mem info.keyPtr 32 = _
      rw [at_]
      exact keysAfter J nd
    have header : ∀ x : Ptr, (b.slotPtr J.val).toNat ≤ x.toNat → x.toNat < (b.slotPtr J.val).toNat + 88 →
        done.mem x = w.mem x := fun x lo hi => untouched J nd x lo (by omega) (Or.inr none)
    have own : (AccountView.ownerPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 40 :=
      ownerPtr_toNat_of_lt (by omega)
    have cell : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 :=
      (u64_add_toNat_noWrap (by omega)).trans (by rw [h80])
    have length : done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) =
        w.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x inside => by
        have := inside.1
        have := inside.2
        exact header x (by omega) (by omega)
    refine ⟨congrArg pubkeyToBytes (readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_), ?_⟩
    · have := inside.1
      have := inside.2
      exact header x (by omega) (by omega)
    · change (readByteArray done _ (done.readU64 _).toNat).data.toList.length =
        (readByteArray w _ (w.readU64 _).toNat).data.toList.length
      rw [data_length, data_length, length]

/-- Writes that leave the address, owner and length of every account, and make no call, change neither. -/
theorem Synced.frame {s t : SvmState} (before : Synced c ms sg s) (held : SlotsHeld b s)
    (calls : t.cpiCalls = s.cpiCalls)
    (header : ∀ J : Fin ms.length, (PassedCall.every b).nonDup J = true → ∀ x : Ptr,
      (b.slotPtr J.val).toNat ≤ x.toNat → x.toNat < (b.slotPtr J.val).toNat + 88 →
      ¬ ((b.slotPtr J.val).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr J.val).toNat + 80) → t.mem x = s.mem x) :
    Synced c ms sg t ∧ SlotsHeld b t := by
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have kept : ∀ J : Fin ms.length, (PassedCall.every b).nonDup J = true →
      readPubkey t (AccountView.keyPtr (b.slotPtr J.val)) = readPubkey s (AccountView.keyPtr (b.slotPtr J.val)) ∧
      readPubkey t (AccountView.ownerPtr (b.slotPtr J.val)) = readPubkey s (AccountView.ownerPtr (b.slotPtr J.val)) ∧
      t.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) = s.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) := by
    intro J nd
    have slot : (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240 < 2 ^ 64 :=
      ((PassedCall.every b).slot_info nd).2.1
    have at8 : (AccountView.keyPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    have at40 : (AccountView.ownerPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 40 :=
      ownerPtr_toNat_of_lt (by omega)
    have cell : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 :=
      (u64_add_toNat_noWrap (by omega)).trans (by rw [h80])
    refine ⟨readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_,
      readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_,
      readU64_eq_of_memEqRange (by omega) fun x inside => ?_⟩
    all_goals
      have := inside.1
      have := inside.2
      exact header J nd x (by omega) (by omega) (by omega)
  have shape : ∀ J : Fin ms.length, (PassedCall.every b).nonDup J = true →
      SameShape (slotSnapshot s (ms[J]).key (b.slotPtr J.val)) (slotSnapshot t (ms[J]).key (b.slotPtr J.val)) := by
    intro J nd
    refine ⟨congrArg pubkeyToBytes (kept J nd).2.1, ?_⟩
    change (readByteArray t _ (t.readU64 _).toNat).data.toList.length =
      (readByteArray s _ (s.readU64 _).toNat).data.toList.length
    rw [data_length, data_length, (kept J nd).2.2]
  refine ⟨fun slot listed first => ?_, fun J nd => ?_⟩
  · obtain ⟨J, nd, meta_, at_⟩ := slot_of_first_mention b listed first
    obtain ⟨old, now⟩ := before slot listed first
    rw [calls]
    refine ⟨old, ?_⟩
    rw [meta_, at_] at now ⊢
    exact now.trans (shape J nd)
  · rw [(kept J nd).1, (kept J nd).2.2]
    exact held J nd

/-- Writes to the stack and to account data, from a later state, and no call. -/
theorem Synced.data_writes {s t : SvmState} {dirty : List (Fin ms.length)} (before : Synced c ms sg s)
    (held : SlotsHeld b s) (calls : t.cpiCalls = s.cpiCalls) (frame : MemStackOr s t (dirtyData b dirty)) :
    Synced c ms sg t ∧ SlotsHeld b t := by
  refine before.frame held calls fun J nd x lo hi _ => frame x fun inside => ?_
  have above := ((PassedCall.every b).slot_info nd).1
  change ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat at above
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rcases inside with low | data
  · omega
  · exact DslCreateRecord.header_kept b J.isLt ((PassedCall.every b).hNonDup J nd) lo hi data

/-- A call whose tables `CallRecord.Wired` places, whatever code wrote them. -/
theorem Synced.of_wired {mid post : SvmState} {program : AccountView} {entries : List MetaEntry}
    {views : List AccountView} {made : CpiCall} (before : Synced c ms sg mid) (held : SlotsHeld b mid)
    (wired : CallRecord.Wired mid post program entries views)
    (one : post.cpiCalls = mid.cpiCalls ++ [made])
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, (PassedCall.every b).nonDup J = true ∧ a = b.slotPtr J.val)
    (top : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (lens : mid.callerSlots = b.sPre.callerSlots)
    (sameLens : post.callerSlots = mid.callerSlots) :
    Synced c ms sg post ∧ SlotsHeld b post := by
  obtain ⟨s, u, call, ix, same, -, stack, wire, step⟩ := wired
  have signed := signedCall_of_run step
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  -- `s` differs from `mid` only below the accounts, and has its record of calls replaced by the one of `mid`.
  let w : SvmState := { s with cpiCalls := mid.cpiCalls }
  have kept := before.frame (t := w) held rfl fun J nd x lo _ _ => same x (by
    have := ((PassedCall.every b).slot_info nd).1
    change ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat at this
    omega)
  have calls : u.cpiCalls = mid.cpiCalls :=
    (List.append_inj' ((CallRecord.cpiCalls_of_step step).symm.trans one) rfl).1
  have wired' : CpiInvokeSpec w u call program ix entries views := { wire with
    infos := wire.infos.trans (by
      generalize call.infosPtr = p
      clear wire named stack
      induction views generalizing p with
      | nil => rfl
      | cons a rest ih => exact congrArg (_ :: ·) (ih _)) }
  have lensS : s.callerSlots = mid.callerSlots :=
    wire.origDataLens.symm.trans ((CallLinked.lens_of_step step).symm.trans sameLens)
  exact kept.1.of_call kept.2 wired' named (stack top) (lensS.trans lens) calls signed

/-- A successful `invokeSigned`, with or without a signer seed. -/
theorem Synced.of_invokeSigned {s t : SvmState} {reserve : UInt64} {program : AccountView} {ixSlice : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (before : Synced c ms sg s) (held : SlotsHeld b s)
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, (PassedCall.every b).nonDup J = true ∧ a = b.slotPtr J.val)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (run : invokeSigned reserve program ixSlice entries views groups count s = .ok () t) :
    Synced c ms sg t ∧ SlotsHeld b t := by
  obtain ⟨u, marshalled, wire, signed, -⟩ := invokeSigned_spec aligned fit room (fun a among => by
    obtain ⟨J, nd, rfl⟩ := named a among
    have info := (PassedCall.every b).slot_info nd
    have slot : (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240 < 2 ^ 64 := info.2.1
    exact ⟨info.1, by omega⟩) run
  have keeps : CallRecord.KeepsCalls (marshal (callArgs (s.stackSp - reserve) entries views groups count) program
      ixSlice entries views) := by
    unfold marshal
    exact .bind (CallRecord.keeps_writeInfosList _ _) fun _ => .bind (CallRecord.keeps_writeMetasList _ _) fun _ =>
      CallRecord.keeps_writeInstruction _ _ _ _ _ _
  have calls := keeps _ _ _ marshalled
  exact before.of_call held wire named room.2 lens calls signed

/-- A successful call of a handler's `after`, with or without a signer seed. -/
theorem Synced.of_invokeBoundExt {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64} {s t : SvmState}
    {program : AccountView} {data : IxBytes} {entries : BoundEntries ι} {signer : Option (CallSigner ι)}
    {p : Query.Cursor ι} {err : UInt64} (before : Synced c ms sg s) (held : SlotsHeld b s)
    (named : ∀ e ∈ entries.list, ∃ J : Fin ms.length, (PassedCall.every b).nonDup J = true ∧
      p.slot e.1 = b.slotPtr J.val)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve) (ixFits : data.byteLen ≤ ixReserve.toNat)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (CallSigner.optReserve signer).toNat + reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : invokeBoundExt target reserve ixReserve program data entries signer p err s = .ok () t) :
    Synced c ms sg t ∧ SlotsHeld b t := by
  obtain ⟨groups, count, w, invoked, stack, above⟩ := CallRecord.before_tables ixAligned ixFits room run
  -- `w` has made no call yet and has the lengths of `s`: both sides of `w` show the same about the state `t`.
  have calls : w.cpiCalls = s.cpiCalls := by
    obtain ⟨made, whole⟩ := CallRecord.one_invokeBoundExt _ _ _ _ _ _ _ _ _ _ _ _ run
    obtain ⟨made', late⟩ := CallRecord.one_invokeSigned _ _ _ _ _ _ _ _ _ _ invoked
    exact (List.append_inj' (late.symm.trans whole) rfl).1
  have sameLens : w.callerSlots = s.callerSlots :=
    (CallLinked.tables_invokeSigned _ _ _ _ _ _ _ _ _ _ invoked).2.symm.trans
      (CallLinked.tables_invokeBoundExt _ _ _ _ _ _ _ _ _ _ _ _ run).2
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have kept := before.frame held calls fun J nd x lo _ _ => above x (by
    have := ((PassedCall.every b).slot_info nd).1
    change ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat at this
    omega)
  refine kept.1.of_invokeSigned kept.2 (fun a among => ?_) (sameLens.trans lens) aligned ?_
    ⟨by omega, by omega⟩ invoked
  · obtain ⟨e, listed, rfl⟩ := List.mem_map.mp among
    exact named e listed
  · simp only [toMetaEntries, toAccountViews, List.length_map]
    omega

/-- A successful call of a handler's `after` that also passes on the accounts behind the declared ones. -/
theorem Synced.of_invokeBoundPassed {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64}
    {mid post : SvmState} {data : IxBytes} {entries : BoundEntries ι} {signer : Option (CallSigner ι)} {max n : Nat}
    {idx : ι → Fin ms.length} {program : ι} {dirty : List (Fin ms.length)} {err : UInt64}
    (before : Synced c ms sg mid) (held : SlotsHeld b mid) (full : ∀ i, b.nonDup (idx i) = true)
    (lenOk : ms.length < 2 ^ 64) (lens : mid.callerSlots = b.sPre.callerSlots)
    (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve) (ixFits : data.byteLen ≤ ixReserve.toNat)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * (entries.list.length + max) ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (CallSigner.optReserve signer).toNat + reserve.toNat ≤
      mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (memory : MemStackOr b.sPre mid (dirtyData b dirty))
    (run : invokeBoundPassed target reserve ixReserve (b.slotPtr (idx program).val) data entries signer
      (trailingCursor b idx n) max err mid = .ok () post) :
    Synced c ms sg post ∧ SlotsHeld b post := by
  obtain ⟨-, firsts, call, w, u, stack, above, wire, signed, -⟩ :=
    PassedCall.invokeBoundPassed_tables full lenOk ixAligned ixFits aligned fits room memory run
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let w' : SvmState := { w with cpiCalls := mid.cpiCalls }
  have kept := before.frame (t := w') held rfl fun J nd x lo _ _ => above x (by
    have := ((PassedCall.every b).slot_info nd).1
    change ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat at this
    omega)
  have calls : u.cpiCalls = mid.cpiCalls := by
    obtain ⟨made, whole⟩ := PassedCall.one_invokeBoundPassed _ _ _ _ _ _ _ _ _ _ _ _ _ run
    exact (List.append_inj' ((CallRecord.cpiCalls_of_step signed.run).symm.trans whole) rfl).1
  have sameLens : w.callerSlots = mid.callerSlots :=
    wire.origDataLens.symm.trans ((CallLinked.lens_of_step signed.run).symm.trans
      (CallLinked.tables_invokeBoundPassed _ _ _ _ _ _ _ _ _ _ _ _ _ run).2)
  have wire' : CpiInvokeSpec w' u call _ _ _ _ := { wire with infos := wire.infos.trans (by
    generalize call.infosPtr = p
    generalize List.map _ (PassedCall.allEntries idx n entries) = views
    induction views generalizing p with
    | nil => rfl
    | cons a rest ih => exact congrArg (_ :: ·) (ih _)) }
  refine kept.1.of_call kept.2 wire' (fun a among => ?_) (Nat.le_trans stack room.2) (sameLens.trans lens) calls
    signed
  obtain ⟨e, listed, rfl⟩ := List.mem_map.mp among
  rcases List.mem_append.mp listed with declared | passed
  · obtain ⟨d, -, rfl⟩ := List.mem_map.mp declared
    exact ⟨idx d.1, PassedCall.every_full (full d.1), rfl⟩
  · obtain ⟨j, behind, rfl⟩ := List.mem_map.mp passed
    exact ⟨j, by simp [PassedCall.every, firsts j behind], rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Synced."

end LeanSVM.Verify
