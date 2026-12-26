import LeanSVM.Verify.SystemCallAnswered

/-!
# LeanSVM.Verify.DslCreateRecordAccepted

That the calls `Allocate` and `Assign` of a creation succeed. What each of them did is proved in
`DslCreateRecordCpi`, and that the transfer succeeds in `DslCreateRecordFunded`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SystemCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.CallAccepted
open LeanSVM.Verify.SplTokenSpecs

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ixd pid ms.length} {s : SvmState} {i j : Fin ms.length}

/-- **`Allocate` succeeds** for an unused account that may be written and that the seeds sign for. -/
theorem allocate_works (R : Ready b s) (full : b.nonDup j = true) (system : accKey s (b.slotPtr j.val) = systemProgId)
    (G : Granted b i true false) {group : Ptr} {space : UInt64} (low : 128 < s.stackSp.toNat)
    (signs : ∀ u : SvmState, (∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) →
      cpiSignedBySeeds u.mem (pubkeyToBytes pid) (AccountView.keyPtr (b.slotPtr i.val)) group 1 = true)
    (policy : CpiPolicyNested pid s.cpiHandler) (empty : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 0)
    (owner : accOwner s (b.slotPtr i.val) = systemProgId) (small : space ≤ 10240)
    (allocated : s.txDataAllocated.toNat + 10240 ≤ MAX_TX_DATA_ALLOC.toNat) :
    ∃ t, DslCreateRecord.cpiExecAllocate (b.slotPtr j.val) (b.slotPtr i.val) space group s = .ok () t ∧
      (STACK_MEM_LO.toNat + 128 ≤ s.stackSp.toNat → StackKept s t) := by
  have top := R.top
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e128 : (128 : UInt64).toNat = 128 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have bounds := DslCreateRecord.slot_bounds b G.full
  have at_ : (s.stackSp - 128).toNat = s.stackSp.toNat - 128 := (u64_sub_toNat_noWrap (by omega)).trans (by rw [e128])
  have h112 := ptr_add (b := s.stackSp - 128) 112 112 (by omega)
  have h116 : (s.stackSp - 128 + 112 + 4).toNat = (s.stackSp - 128).toNat + 116 := by
    rw [ptr_add 4 4 (by omega), h112]
  obtain ⟨s1, first⟩ : ∃ s1, s1 = ({ s with stackSp := s.stackSp - 128 } : SvmState).writeU32
      (s.stackSp - 128 + 112 + 0) 8 := ⟨_, rfl⟩
  obtain ⟨d, second⟩ : ∃ d, d = s1.writeU64 (s.stackSp - 128 + 112 + 4) space := ⟨_, rfl⟩
  have steps : DslCreateRecord.cpiExecAllocate (b.slotPtr j.val) (b.slotPtr i.val) space group s =
      DslCreateRecord.groupTail (b.slotPtr j.val) (b.slotPtr i.val) (s.stackSp - 128) 12 group d := by
    have code : DslCreateRecord.cpiExecAllocate (b.slotPtr j.val) (b.slotPtr i.val) space group = (do
        let buf ← stackAlloc 128
        storeU32 (buf + 112) 0 8
        storeU64 (buf + 112) 4 space
        DslCreateRecord.groupTail (b.slotPtr j.val) (b.slotPtr i.val) buf 12 group) := rfl
    have alloc : stackAlloc 128 s = .ok (s.stackSp - 128) { s with stackSp := s.stackSp - 128 } := rfl
    have store1 : storeU32 (s.stackSp - 128 + 112) 0 8 { s with stackSp := s.stackSp - 128 } = .ok () s1 := by
      rw [first]
      rfl
    have store2 : storeU64 (s.stackSp - 128 + 112) 4 space s1 = .ok () d := by
      rw [second]
      rfl
    rw [code, CheckedDispatch.bind_ok alloc, CheckedDispatch.bind_ok store1, CheckedDispatch.bind_ok store2]
  have sp : d.stackSp = s.stackSp - 128 := by
    rw [second, first]
    rfl
  have above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → d.mem x = s.mem x := fun x hx => by
    rw [second, first]
    refine (mem_writeU64_outside_span _ _ x _ (by omega) fun h => ?_).trans
      (mem_writeU32_outside _ _ x _ (by
        rw [u64_add_0]
        omega) fun h => ?_)
    · unfold inSpan at h
      omega
    · unfold inSpan at h
      rw [u64_add_0] at h
      omega
  have same : SameCaller 0 s d := by
    rw [second, first]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _⟩
  have ready : Ready b d := R.next same (by
    rw [sp]
    omega) (fun x hx => above x (Nat.le_trans top (Nat.le_trans (Nat.le_of_lt high)
      (CallerHeaderByte.input_le b.validInput hx.header))))
    (R.sizes_above fun x hx => above x (Nat.le_trans top hx))
  have allocation : d.txDataAllocated.toNat ≤ s.txDataAllocated.toNat := same.grown
  have opcode : d.readU32 (s.stackSp - 128 + 112) = 8 := by
    refine (readU32_eq_of_memEqRange (s2 := s1) (by omega) fun x hx => ?_).trans ?_
    · rw [second]
      refine mem_writeU64_outside_span _ _ x _ (by omega) fun h => ?_
      unfold inSpan at h hx
      omega
    · rw [first, u64_add_0]
      exact readU32_writeU32_same ..
  have amount : d.readU64 (s.stackSp - 128 + 112 + 4) = space := by
    rw [second]
    exact SvmState.readU64_writeU64_same ..
  have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
  have ownerAt := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have dataAt := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have zero : d.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 0 := by
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => above x ?_).trans empty
    have := hx.1
    omega
  have small' := UInt64.le_iff_toNat_le.mp small
  have e10240 : (10240 : UInt64).toNat = 10240 := rfl
  have cap : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  obtain ⟨t, run, stack⟩ := one_signed (group := group) (len := 12) ready full (by
      rw [(ready.slot full).1, ← (R.slot full).1]
      exact system) G (by
      rw [sp]
      omega) (by
      rw [sp]
      omega) (fun u agree => signs u fun x hx => (agree x (by
        rw [sp]
        omega)).trans (above x hx)) (by omega) (by
      rw [zero]
      exact Nat.zero_le _) fun mem inv p asked => by
    have at112 (x : Ptr) (hx : s.stackSp.toNat - 16 ≤ x.toNat) : mem x = d.mem x := asked.above x (by
      rw [sp]
      omega)
    have pointer : inv.dataPtr = s.stackSp - 128 + 112 := asked.dataPtr.trans (by rw [sp])
    have op : memReadU32 mem inv.dataPtr = 8 := by
      rw [pointer]
      refine Eq.trans (readU32_eq_of_memEqRange (s1 := { SvmState.empty with mem := mem }) (s2 := d) (by omega)
        fun x hx => at112 x ?_) opcode
      have := hx.1
      omega
    have value : memReadU64 mem (inv.dataPtr + 4) = space := by
      rw [pointer, memReadU64_eq_readU64 { SvmState.empty with mem := mem }]
      refine Eq.trans (readU64_eq_of_memEqRange (s2 := d) (by omega) fun x hx => at112 x ?_) amount
      have := hx.1
      omega
    have unowned : memIsZero32 mem (AccountView.ownerPtr (b.slotPtr i.val)) = true := by
      rw [memIsZero32_iff_readPubkey { SvmState.empty with mem := mem }]
      refine Eq.trans (readPubkey_eq_of_memEqRange (s2 := s) (by omega) fun x hx => ?_) owner
      have := hx.1
      exact (at112 x (by omega)).trans (above x (by omega))
    have answer := allocate_accepted asked.system asked.dataLen op value asked.resolved asked.signer asked.writable zero
      unowned (UInt64.le_iff_toNat_le.mpr (by omega)) (by
        rw [asked.allocated]
        omega)
    have modelled : d.cpiHandler mem inv = defaultCpiHandler mem inv := by
      rw [same.handler]
      exact policy.1 _ _ (.inl ⟨asked.system, by simp [op, modelledSystemOps]⟩)
    have table := asked.table
    rw [sp] at table
    have h16 := ptr_add (b := p) 16 16 (by omega)
    have at80 : b.slotPtr i.val + ABI.accLamportsOffset + 8 = b.slotPtr i.val + ABI.accDataLenOffset := by
      rw [u64_add_assoc]
      rfl
    refine ⟨_, space, modelled.trans answer, by omega, ?_, ?_, ?_⟩
    · change memReadU64 (memZeroBytes (memWriteU64 (memWriteU64 mem (p + 16) space) (b.slotPtr i.val +
        ABI.accLamportsOffset + 8) space) (AccountView.dataPtr (b.slotPtr i.val)) space.toNat) (p + 16) = space
      rw [at80]
      refine (memReadU64_eq_of_span (by omega) fun x hx => ?_).trans (memReadU64_writeU64_same mem (p + 16) space)
      unfold inSpan at hx
      refine (memZeroBytes_outside _ _ x _ (by omega) fun h => ?_).trans
        (memWriteU64_outside _ _ x _ (by omega) fun h => ?_)
      · unfold inSpanNat at h
        omega
      · unfold inSpan at h
        omega
    · change memReadU64 (memZeroBytes (memWriteU64 (memWriteU64 mem (p + 16) space) (b.slotPtr i.val +
        ABI.accLamportsOffset + 8) space) (AccountView.dataPtr (b.slotPtr i.val)) space.toNat) _ = space
      rw [at80]
      refine (memReadU64_eq_of_span (by omega) fun x hx => ?_).trans (memReadU64_writeU64_same
        (memWriteU64 mem (p + 16) space) _ space)
      unfold inSpan at hx
      refine memZeroBytes_outside _ _ x _ (by omega) fun h => ?_
      unfold inSpanNat at h
      omega
    · have at72 := ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
      change memReadU64 (memZeroBytes (memWriteU64 (memWriteU64 mem (p + 16) space) (b.slotPtr i.val +
        ABI.accLamportsOffset + 8) space) (AccountView.dataPtr (b.slotPtr i.val)) space.toNat) _ = _
      rw [at80]
      refine memReadU64_eq_of_span (by omega) fun x hx => ?_
      unfold inSpan at hx
      refine (memZeroBytes_outside _ _ x _ (by omega) fun h => ?_).trans
        ((memWriteU64_outside _ _ x _ (by omega) fun h => ?_).trans
          (memWriteU64_outside _ _ x _ (by omega) fun h => ?_))
      · unfold inSpanNat at h
        omega
      · unfold inSpan at h
        omega
      · unfold inSpan at h
        omega
  rw [sp] at run stack
  exact ⟨t, steps.trans run, fun room x low top => (stack (by omega) x (by omega) top).trans (above x low)⟩

private theorem all_zero {mem : Ptr → UInt8} : ∀ (n : Nat) (p : Ptr), p.toNat + n < 2 ^ 64 →
    (∀ x, inSpanNat p n x → mem x = 0) → memAllZero mem p n = true
  | 0, _, _, _ => rfl
  | n + 1, p, fits, zero => by
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have next : (p + 1).toNat = p.toNat + 1 := (u64_add_toNat_noWrap (by omega)).trans (by rw [e1])
    unfold memAllZero
    rw [zero p ⟨Nat.le_refl _, by omega⟩, all_zero n (p + 1) (by omega) fun x hx => zero x (by
      unfold inSpanNat at hx ⊢
      omega)]
    rfl

/-- **`Assign` succeeds** for an account of the System program that may be written, holds only zeros, and that the
seeds sign for. `new` points to the address of the new owner. -/
theorem assign_works (R : Ready b s) (full : b.nonDup j = true) (system : accKey s (b.slotPtr j.val) = systemProgId)
    (G : Granted b i true false) {group new : Ptr} (low : 152 < s.stackSp.toNat)
    (signs : ∀ u : SvmState, (∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) →
      cpiSignedBySeeds u.mem (pubkeyToBytes pid) (AccountView.keyPtr (b.slotPtr i.val)) group 1 = true)
    (policy : CpiPolicyNested pid s.cpiHandler)
    (short : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat ≤ 10240)
    (zeros : ∀ x, inSpanNat (b.dataPtr i.val) (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat x →
      s.mem x = 0)
    (owner : accOwner s (b.slotPtr i.val) = systemProgId) (newAt : ACC_MEM_LO.toNat ≤ new.toNat)
    (newFits : new.toNat + 32 < 2 ^ 64) (allocated : s.txDataAllocated.toNat + 10240 ≤ MAX_TX_DATA_ALLOC.toNat) :
    ∃ t, DslCreateRecord.cpiExecAssign (b.slotPtr j.val) (b.slotPtr i.val) new group s = .ok () t ∧
      (STACK_MEM_LO.toNat + 152 ≤ s.stackSp.toNat → StackKept s t) := by
  have top := R.top
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e152 : (152 : UInt64).toNat = 152 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have bounds := DslCreateRecord.slot_bounds b G.full
  have at_ : (s.stackSp - 152).toNat = s.stackSp.toNat - 152 := (u64_sub_toNat_noWrap (by omega)).trans (by rw [e152])
  have h112 := ptr_add (b := s.stackSp - 152) 112 112 (by omega)
  have h116 : (s.stackSp - 152 + 112 + 4).toNat = (s.stackSp - 152).toNat + 116 := by
    rw [ptr_add 4 4 (by omega), h112]
  obtain ⟨s1, first⟩ : ∃ s1, s1 = ({ s with stackSp := s.stackSp - 152 } : SvmState).writeU32
      (s.stackSp - 152 + 112 + 0) 1 := ⟨_, rfl⟩
  obtain ⟨d, second⟩ : ∃ d, d = writePubkey s1 (s.stackSp - 152 + 112 + 4) (readPubkey s1 new) := ⟨_, rfl⟩
  have store2 : pubkeyCopy (s.stackSp - 152 + 112 + 4) new s1 = .ok () d :=
    (pubkeyCopy_ok_iff _ _ _ _ (Or.inl (by omega)) (by omega) (by omega)).mpr second
  have steps : DslCreateRecord.cpiExecAssign (b.slotPtr j.val) (b.slotPtr i.val) new group s =
      DslCreateRecord.groupTail (b.slotPtr j.val) (b.slotPtr i.val) (s.stackSp - 152) 36 group d := by
    have code : DslCreateRecord.cpiExecAssign (b.slotPtr j.val) (b.slotPtr i.val) new group = (do
        let buf ← stackAlloc 152
        storeU32 (buf + 112) 0 1
        pubkeyCopy (buf + 112 + 4) new
        DslCreateRecord.groupTail (b.slotPtr j.val) (b.slotPtr i.val) buf 36 group) := rfl
    have alloc : stackAlloc 152 s = .ok (s.stackSp - 152) { s with stackSp := s.stackSp - 152 } := rfl
    have store1 : storeU32 (s.stackSp - 152 + 112) 0 1 { s with stackSp := s.stackSp - 152 } = .ok () s1 := by
      rw [first]
      rfl
    rw [code, CheckedDispatch.bind_ok alloc, CheckedDispatch.bind_ok store1, CheckedDispatch.bind_ok store2]
  have start : SameCaller 0 s s1 := by
    rw [first]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _⟩
  have same : SameCaller 0 s d := start.trans (keeps_pubkeyCopy _ _ _ _ _ store2)
  have sp : d.stackSp = s.stackSp - 152 := by
    rw [second, first]
    rfl
  have above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → d.mem x = s.mem x := fun x hx => by
    rw [second]
    refine (mem_writePubkey_outside_span _ _ x _ (by omega) fun h => ?_).trans ?_
    · unfold inSpan at h
      omega
    · rw [first]
      refine mem_writeU32_outside _ _ x _ (by
        rw [u64_add_0]
        omega) fun h => ?_
      unfold inSpan at h
      rw [u64_add_0] at h
      omega
  have ready : Ready b d := R.next same (by
    rw [sp]
    omega) (fun x hx => above x (Nat.le_trans top (Nat.le_trans (Nat.le_of_lt high)
      (CallerHeaderByte.input_le b.validInput hx.header))))
    (R.sizes_above fun x hx => above x (Nat.le_trans top hx))
  have allocation : d.txDataAllocated.toNat ≤ s.txDataAllocated.toNat := same.grown
  have opcode : d.readU32 (s.stackSp - 152 + 112) = 1 := by
    refine (readU32_eq_of_memEqRange (s2 := s1) (by omega) fun x hx => ?_).trans ?_
    · rw [second]
      refine mem_writePubkey_outside_span _ _ x _ (by omega) fun h => ?_
      unfold inSpan at h hx
      omega
    · rw [first, u64_add_0]
      exact readU32_writeU32_same ..
  have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
  have ownerAt := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have dataAt := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have length : d.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
      s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => above x (by
      have := hx.1
      omega)
  obtain ⟨t, run, stack⟩ := one_signed (group := group) (len := 36) ready full (by
      rw [(ready.slot full).1, ← (R.slot full).1]
      exact system) G (by
      rw [sp]
      omega) (by
      rw [sp]
      omega) (fun u agree => signs u fun x hx => (agree x (by
        rw [sp]
        omega)).trans (above x hx)) (by omega) (by
      rw [length]
      exact short) fun mem inv p asked => by
    have at112 (x : Ptr) (hx : s.stackSp.toNat - 40 ≤ x.toNat) : mem x = d.mem x := asked.above x (by
      rw [sp]
      omega)
    have pointer : inv.dataPtr = s.stackSp - 152 + 112 := asked.dataPtr.trans (by rw [sp])
    have op : memReadU32 mem inv.dataPtr = 1 := by
      rw [pointer]
      refine Eq.trans (readU32_eq_of_memEqRange (s1 := { SvmState.empty with mem := mem }) (s2 := d) (by omega)
        fun x hx => at112 x ?_) opcode
      have := hx.1
      omega
    have unowned : memIsZero32 mem (AccountView.ownerPtr (b.slotPtr i.val)) = true := by
      rw [memIsZero32_iff_readPubkey { SvmState.empty with mem := mem }]
      refine Eq.trans (readPubkey_eq_of_memEqRange (s2 := s) (by omega) fun x hx => ?_) owner
      have := hx.1
      exact (at112 x (by omega)).trans (above x (by omega))
    have empty : memAllZero mem (AccountView.dataPtr (b.slotPtr i.val))
        (d.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = true := by
      rw [length]
      refine all_zero _ _ (by omega) fun x hx => ?_
      have low := hx.1
      exact ((at112 x (by omega)).trans (above x (by omega))).trans (zeros x hx)
    obtain ⟨prop, answer, which⟩ := assign_accepted asked.system asked.dataLen op asked.resolved asked.signer
      asked.writable unowned empty
    have modelled : d.cpiHandler mem inv = defaultCpiHandler mem inv := by
      rw [same.handler]
      exact policy.1 _ _ (.inl ⟨asked.system, by simp [op, modelledSystemOps]⟩)
    have table := asked.table
    rw [sp] at table
    have h16 := ptr_add (b := p) 16 16 (by omega)
    have kept (x : Ptr) (off : ¬ inSpanNat (AccountView.ownerPtr (b.slotPtr i.val)) 32 x) : prop x = mem x := by
      rcases which with rfl | rfl
      · rfl
      · exact memCopyBytes_outside _ _ _ x 32 (by
          change (AccountView.ownerPtr (b.slotPtr i.val)).toNat + 32 ≤ _
          omega) off
    refine ⟨prop, _, modelled.trans answer, by
      rw [length]
      exact short, (memReadU64_eq_of_span (by omega) fun x hx => kept x fun h => ?_).trans asked.length,
      (memReadU64_eq_of_span (m2 := d.mem) (by omega) fun x hx => ?_),
      memReadU64_eq_of_span (by
        have := ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
        omega) fun x hx => kept x fun h => ?_⟩
    · unfold inSpan at hx
      unfold inSpanNat at h
      omega
    · unfold inSpan at hx
      refine (kept x fun h => ?_).trans (at112 x (by omega))
      unfold inSpanNat at h
      omega
    · have at72 := ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
      unfold inSpan at hx
      unfold inSpanNat at h
      omega
  rw [sp] at run stack
  exact ⟨t, steps.trans run, fun room x low top => (stack (by omega) x (by omega) top).trans (above x low)⟩

end LeanSVM.Verify.SystemCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SystemCall."
