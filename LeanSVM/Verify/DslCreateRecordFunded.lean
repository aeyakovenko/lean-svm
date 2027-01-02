import LeanSVM.Verify.SystemCallAnswered

/-!
# LeanSVM.Verify.DslCreateRecordFunded

That the transfer of a creation succeeds. What it did is proved in `CpiTransferExact` and `DslCreateRecordCpi`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SystemCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.CallAccepted
open LeanSVM.Verify.SplTokenSpecs

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ixd pid ms.length} {s : SvmState} {i j k : Fin ms.length}

/-- Two passed accounts with different addresses that record no program resolve to themselves. -/
theorem two_resolved {mem : Ptr → UInt8} {inv : CpiInvocation} {x y : CpiAccountInfo}
    (infos : inv.infos = [x, y]) (len : inv.metasLen = 2) (ptr : inv.metasPtr ≠ 0)
    (one : memReadU64 mem inv.metasPtr = x.keyPtr) (two : memReadU64 mem (inv.metasPtr + 16) = y.keyPtr)
    (differ : memEq32 mem x.keyPtr y.keyPtr = false) (first : cpiNoProgramRecord mem inv.callerSlots x.keyPtr)
    (second : cpiNoProgramRecord mem inv.callerSlots y.keyPtr) : resolveDefaultCpiInfos mem inv = some [x, y] := by
  obtain ⟨z, a, c, which, key, takenA, takenC, found⟩ := resolveDefaultCpiInfos_metas2_any mem inv x y [] infos len ptr
    (by
      rw [one]
      exact memEq32_self ..)
    (by
      rw [two]
      exact memEq32_self ..)
  rw [one] at takenA
  rw [two] at takenC
  rcases which with rfl | rfl
  · rw [differ] at key
    exact absurd key (by decide)
  · rw [found, takenA.eq_of_noProgramRecord first, takenC.eq_of_noProgramRecord second]

/-- As `two_resolved`, for a second account that may be a program: what is taken for it says what its info says. -/
theorem two_resolved_own {mem : Ptr → UInt8} {inv : CpiInvocation} {x : CpiAccountInfo} {s : SvmState}
    {acc : AccountView} {ip : Ptr}
    (infos : inv.infos = [x, expectedCpiInfo s ip acc]) (len : inv.metasLen = 2) (ptr : inv.metasPtr ≠ 0)
    (one : memReadU64 mem inv.metasPtr = x.keyPtr) (two : memReadU64 mem (inv.metasPtr + 16) = acc.keyPtr)
    (differ : memEq32 mem x.keyPtr acc.keyPtr = false) (first : cpiNoProgramRecord mem inv.callerSlots x.keyPtr)
    (slots : inv.callerSlots = s.callerSlots) (own : OwnRecord s acc)
    (keys : memReadBytes mem acc.keyPtr 32 = memReadBytes s.mem acc.keyPtr 32) :
    ∃ ip', resolveDefaultCpiInfos mem inv = some [x, expectedCpiInfo s ip' acc] := by
  obtain ⟨z, a, c, which, key, takenA, takenC, found⟩ := resolveDefaultCpiInfos_metas2_any mem inv x
    (expectedCpiInfo s ip acc) [] infos len ptr
    (by
      rw [one]
      exact memEq32_self ..)
    (by
      rw [two]
      exact memEq32_self ..)
  rw [one] at takenA
  rw [two] at takenC
  rcases which with rfl | rfl
  · change memEq32 mem z.keyPtr acc.keyPtr = true at key
    rw [differ] at key
    exact absurd key (by decide)
  · rw [slots] at takenC
    obtain ⟨ip', is⟩ := expected_of_taken own rfl keys takenC
    exact ⟨ip', by rw [found, takenA.eq_of_noProgramRecord first, is]⟩

/-- A passed account that may be written records no program, in any state that kept the accounts. -/
theorem Ready.noRecord {si : Bool} (R : Ready b s) (G : Granted b i true si) {mem : Ptr → UInt8}
    (same : ∀ z : Ptr, ACC_MEM_LO.toNat ≤ z.toNat → mem z = s.mem z) :
    cpiNoProgramRecord mem s.callerSlots (AccountView.keyPtr (b.slotPtr i.val)) := by
  have bounds := DslCreateRecord.slot_bounds b G.full
  have none_ := (R.rights G).1.plain.2
  unfold cpiNoProgramRecord at none_ ⊢
  rw [keyBytes_of_above (by omega) (by omega) same]
  exact none_

/-- The call of the transfer written out, in the form of `Ready.builtin_call`. -/
private theorem transfer_eq (system p t : AccountView) (amount : UInt64) :
    CPI.systemTransfer system p t amount = (do
      let buf ← stackAlloc 200
      storeU32 (buf + 184) 0 2
      storeU64 (buf + 184) 4 amount
      (writeMetasList (buf + 40) [(p, 1, 1), (t, 1, 0)] >>= fun _ => writeInfosList (buf + 72) [p, t] >>= fun _ =>
        CPI.writeInstruction buf (AccountView.keyPtr system) (buf + 40) 2 (buf + 184) 12 >>= fun _ => do
          let rc ← sysInvokeSignedC buf (buf + 72) 2 0 0
          SolanaM.require (rc == 0) rc)) := by
  unfold CPI.systemTransfer
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]

/-- What the System program is asked in a transfer from account `i` to account `k`, and that it accepts. -/
private theorem transfer_asked (R : Ready b s) (full : b.nonDup j = true)
    (system : accKey s (b.slotPtr j.val) = systemProgId) (P : Granted b i true true) (T : Granted b k true false)
    (differ : b.key i ≠ b.key k) {len : Ptr} (fit : s.stackSp.toNat + 184 ≤ STACK_MEM_HI.toNat) {u : SvmState}
    (wire : CpiInvokeSpec (aboveTables s 2) u (layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call (b.slotPtr j.val)
      ⟨s.stackSp + 184, len⟩ (metasOf b [(i, 1, 1), (k, 1, 0)]) (viewsOf b [(i, 1, 1), (k, 1, 0)]))
    (valid : cpiPrivilegesValid u.mem ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u) = true) :
    let inv := (layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u
    let x := expectedCpiInfo s (s.stackSp + 72) (b.slotPtr i.val)
    let y := expectedCpiInfo s (s.stackSp + 72 + 56) (b.slotPtr k.val)
    inv.infos = [x, y] ∧ (∀ z, s.stackSp.toNat + 184 ≤ z.toNat → u.mem z = s.mem z) ∧ isSystemProgInv u.mem inv ∧
      resolveDefaultCpiInfos u.mem inv = some [x, y] ∧ cpiCalleeIsSigner u.mem inv 0 x = true ∧
      cpiCalleeIsWritable u.mem inv 0 x = true ∧ cpiCalleeIsWritable u.mem inv 1 y = true ∧
      memReadU64 u.mem (x.infoPtr + 16) = x.dataLen ∧ memReadU64 u.mem (y.infoPtr + 16) = y.dataLen ∧
      memEq32 u.mem x.keyPtr y.keyPtr = false := by
  intro inv x y
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  let es : List (Passed ms) := [(i, 1, 1), (k, 1, 0)]
  have at_ : (aboveTables s es.length).stackSp.toNat = s.stackSp.toNat + 184 :=
    ptr_add (b := s.stackSp) 184 184 (by omega)
  have fit' : (aboveTables s es.length).stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨len_, some_, ptr⟩ := table_at (es := es) (List.cons_ne_nil _ _) (show 2 ≤ 255 by decide) wire valid
  have infos : inv.infos = [x, y] := wire.infos
  have above (z : Ptr) (hz : s.stackSp.toNat + 184 ≤ z.toNat) : u.mem z = s.mem z :=
    wire.above z (Nat.le_trans (Nat.le_of_eq at_) hz)
  have rightsP := rights_of (es := es) (groups := 0) (count := 0) R wire P.full u.mem (s.stackSp + 72)
  have rightsT := rights_of (es := es) (groups := 0) (count := 0) R wire T.full u.mem (s.stackSp + 72 + 56)
  have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      [expectedCpiMeta (b.slotPtr i.val) 1 1, expectedCpiMeta (b.slotPtr k.val) 1 0] := wire.metas
  have first : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[0]? =
      some (expectedCpiMeta (b.slotPtr i.val) 1 1) := by
    rw [metas]
    rfl
  have second : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[1]? =
      some (expectedCpiMeta (b.slotPtr k.val) 1 0) := by
    rw [metas]
    rfl
  have length : inv.metasLen = 2 := len_
  have pointers := metas
  rw [length] at pointers
  have key1 : memReadU64 u.mem inv.metasPtr = x.keyPtr :=
    congrArg CpiAccountMeta.pubkeyPtr (List.cons.inj pointers).1
  have key2 : memReadU64 u.mem (inv.metasPtr + 16) = y.keyPtr :=
    congrArg CpiAccountMeta.pubkeyPtr (List.cons.inj (List.cons.inj pointers).2).1
  have key (l : Fin ms.length) (hl : b.nonDup l = true) :
      readPubkey u (AccountView.keyPtr (b.slotPtr l.val)) = b.key l := by
    have bounds := DslCreateRecord.slot_bounds b hl
    have keyAt : (AccountView.keyPtr (b.slotPtr l.val)).toNat = (b.slotPtr l.val).toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    refine Eq.trans (readPubkey_eq_of_memEqRange (by omega) fun z hz => above z ?_) (R.slot hl).1
    have := hz.1
    omega
  have apart : memEq32 u.mem x.keyPtr y.keyPtr = false := by
    refine Bool.eq_false_iff.mpr fun same => differ ?_
    have h := (memEq32_iff_readPubkey u _ _).mp same
    exact (key i P.full).symm.trans (h.trans (key k T.full))
  have lens (info : CpiAccountInfo) (h : info ∈ inv.infos) : memReadU64 u.mem (info.infoPtr + 16) = info.dataLen :=
    lens_at _ _ h
  refine ⟨infos, above, system_of (es := es) (groups := 0) (count := 0) R full system fit' wire,
    two_resolved infos length ptr key1 key2 apart (by
      rw [show inv.callerSlots = s.callerSlots from wire.origDataLens]
      exact R.noRecord P fun z hz => above z (Nat.le_trans fit (Nat.le_trans (Nat.le_of_lt high) hz))) (by
      rw [show inv.callerSlots = s.callerSlots from wire.origDataLens]
      exact R.noRecord T fun z hz => above z (Nat.le_trans fit (Nat.le_trans (Nat.le_of_lt high) hz))),
    callee_signer some_ ptr first rfl rfl (.inl ((congrArg Prod.fst rightsP).trans (decide_eq_true (P.sign rfl)))),
    callee_writable some_ ptr first rfl rfl ((congrArg Prod.snd rightsP).trans (P.write rfl).1),
    callee_writable some_ ptr second rfl rfl ((congrArg Prod.snd rightsT).trans (T.write rfl).1),
    lens x ?_, lens y ?_, apart⟩
  · rw [infos]
    exact List.mem_cons_self ..
  · rw [infos]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- The System program accepts the transfer, and the runtime accepts the data lengths after it. -/
private theorem transfer_answered (R : Ready b s) (full : b.nonDup j = true)
    (system : accKey s (b.slotPtr j.val) = systemProgId) (P : Granted b i true true) (T : Granted b k true false)
    (differ : b.key i ≠ b.key k) {amount : UInt64} (fit : s.stackSp.toNat + 200 ≤ STACK_MEM_HI.toNat)
    (policy : CpiPolicyNested pid s.cpiHandler) (opcode : s.readU32 (s.stackSp + 184) = 2)
    (value : s.readU64 (s.stackSp + 184 + 4) = amount)
    (wallet : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 0)
    (small : (s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat ≤ 10485760)
    (owner : accOwner s (b.slotPtr i.val) = systemProgId)
    (enough : amount.toNat ≤ (s.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)).toNat)
    (fits : (s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64) {u : SvmState}
    (wire : CpiInvokeSpec (aboveTables s 2) u (layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call (b.slotPtr j.val)
      ⟨s.stackSp + 184, 12⟩ (metasOf b [(i, 1, 1), (k, 1, 0)]) (viewsOf b [(i, 1, 1), (k, 1, 0)]))
    (valid : cpiPrivilegesValid u.mem ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u) = true) :
    ∃ prop, cpiDataLensValid u.mem prop ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u)
        (cpiActiveInfos u.mem ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u)) = true ∧
      s.cpiHandler u.mem ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u) = (0, prop) ∧
      cpiLamportsBalanced u.mem prop ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u) = true := by
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have boundsP := DslCreateRecord.slot_bounds b P.full
  have boundsT := DslCreateRecord.slot_bounds b T.full
  have apart := DslCreateRecord.slots_apart b (fun h => differ (congrArg b.key h)) P.full T.full
  have h184 := ptr_add (b := s.stackSp) 184 184 (by omega)
  have h188 : (s.stackSp + 184 + 4).toNat = s.stackSp.toNat + 188 := by
    rw [ptr_add 4 4 (by omega), h184]
  have h72 := ptr_add (b := s.stackSp) 72 72 (by omega)
  have h88 : (s.stackSp + 72 + 16).toNat = s.stackSp.toNat + 88 := by
    rw [ptr_add 16 16 (by omega), h72]
  have h128 : (s.stackSp + 72 + 56).toNat = s.stackSp.toNat + 128 := by
    rw [ptr_add 56 56 (by omega), h72]
  have h144 : (s.stackSp + 72 + 56 + 16).toNat = s.stackSp.toNat + 144 := by
    rw [ptr_add 16 16 (by omega), h128]
  have p72 := ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
  have t72 := ptr_add (b := b.slotPtr k.val) ABI.accLamportsOffset 72 (by omega)
  have p80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
  have t80 := ptr_add (b := b.slotPtr k.val) ABI.accDataLenOffset 80 (by omega)
  have ownerAt := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  obtain ⟨infos, above, sys, resolved, signer, writable, writable', len1, len2, keys⟩ :=
    transfer_asked R full system P T differ (by omega) wire valid
  have pointer : ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u).dataPtr = s.stackSp + 184 := wire.dataPtr
  have length : ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u).dataLen = 12 := wire.dataLen
  have slotsAt : ((layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u).callerSlots = s.callerSlots :=
    wire.origDataLens
  generalize (layoutOf b s [(i, 1, 1), (k, 1, 0)] 0 0).call.inv u = inv at *
  have read (p : Ptr) (h1 : s.stackSp.toNat + 184 ≤ p.toNat) (h2 : p.toNat + 8 ≤ 2 ^ 64) :
      memReadU64 u.mem p = s.readU64 p := by
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => above x (Nat.le_trans h1 hx.1)
  have op : memReadU32 u.mem inv.dataPtr = 2 := by
    rw [pointer]
    refine Eq.trans (readU32_eq_of_memEqRange (s1 := u) (s2 := s) (by omega) fun x hx => above x ?_) opcode
    have := hx.1
    omega
  have moved : memReadU64 u.mem (inv.dataPtr + 4) = amount := by
    rw [pointer]
    exact (read _ (by omega) (by omega)).trans value
  have unowned : memIsZero32 u.mem (AccountView.ownerPtr (b.slotPtr i.val)) = true := by
    rw [memIsZero32_iff_readPubkey]
    refine Eq.trans (readPubkey_eq_of_memEqRange (s2 := s) (by omega) fun x hx => above x ?_) owner
    have := hx.1
    omega
  have answer := defaultCpiHandler_systemTransfer_succeeds u.mem inv _ _ [] sys (by
      rw [length]
      decide) op resolved signer writable writable' wallet unowned (by
      change (b.slotPtr i.val + ABI.accLamportsOffset).toNat + 8 ≤ (b.slotPtr k.val + ABI.accLamportsOffset).toNat ∨
        (b.slotPtr k.val + ABI.accLamportsOffset).toNat + 8 ≤ (b.slotPtr i.val + ABI.accLamportsOffset).toNat
      omega) (by
      change (b.slotPtr i.val + ABI.accLamportsOffset).toNat + 8 ≤ _
      omega) (by
      change (b.slotPtr k.val + ABI.accLamportsOffset).toNat + 8 ≤ _
      omega) (by
      rw [moved]
      exact Nat.le_trans enough (Nat.le_of_eq (congrArg UInt64.toNat (read _ (by omega) (by omega))).symm)) (by
      rw [moved]
      change (memReadU64 u.mem (b.slotPtr k.val + ABI.accLamportsOffset)).toNat + _ < _
      rw [read _ (by omega) (by omega)]
      exact fits)
  refine ⟨_, ?_, (policy.1 _ _ (.inl ⟨sys, by simp [op, modelledSystemOps]⟩)).trans answer, ?balance⟩
  case balance =>
    have from_ := cpiCalleeIsWritable_implies_cpiMetaAllowsWrite _ _ _ _ writable
    have to_ := cpiCalleeIsWritable_implies_cpiMetaAllowsWrite _ _ _ _ writable'
    have accounts (z : Ptr) (hz : ACC_MEM_LO.toNat ≤ z.toNat) : u.mem z = s.mem z := above z (by
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega)
    have first := mem_cpiActiveInfos_of_writable_head u.mem inv _ _ infos valid from_ (by
      rw [slotsAt]
      exact R.noRecord P accounts)
    have second := mem_cpiActiveInfos_of_writable_find? u.mem inv _ valid to_ (by
      rw [infos, List.find?_cons, keys]
      dsimp only
      rw [List.find?_cons, memEq32_self]) (by
      rw [slotsAt]
      exact R.noRecord T accounts)
    have apartCells : (b.slotPtr i.val + ABI.accLamportsOffset).toNat + 8 ≤
          (b.slotPtr k.val + ABI.accLamportsOffset).toNat ∨
        (b.slotPtr k.val + ABI.accLamportsOffset).toNat + 8 ≤
          (b.slotPtr i.val + ABI.accLamportsOffset).toNat := by omega
    have covered : (memReadU64 u.mem (inv.dataPtr + 4)).toNat ≤
        (memReadU64 u.mem (b.slotPtr i.val + ABI.accLamportsOffset)).toNat := by
      rw [moved, read _ (by omega) (by omega)]
      exact enough
    have room : (memReadU64 u.mem (b.slotPtr k.val + ABI.accLamportsOffset)).toNat +
        (memReadU64 u.mem (inv.dataPtr + 4)).toNat < 2 ^ 64 := by
      rw [moved, read _ (by omega) (by omega)]
      exact fits
    have cell (q : Ptr) (a : AccountView) : (expectedCpiInfo s q a).lamportsPtr = a + ABI.accLamportsOffset := rfl
    refine beq_iff_eq.mpr (CpiCommitAuto.cpiLamportsSumDedup_eq_of_transfer _
      (srcPtr := b.slotPtr i.val + ABI.accLamportsOffset) (dstPtr := b.slotPtr k.val + ABI.accLamportsOffset)
      (delta := (memReadU64 u.mem (inv.dataPtr + 4)).toNat) (fun same => ?_) ⟨_, first, from_, rfl⟩
      ⟨_, second, to_, rfl⟩ ?_ ?_ (fun info active _ notFrom notTo => ?_)).symm
    · have := congrArg UInt64.toNat same
      omega
    · simp only [cell]
      rw [memReadU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) apartCells.symm, memReadU64_writeU64_same,
        u64_sub_toNat_noWrap covered]
      omega
    · simp only [cell]
      rw [memReadU64_writeU64_same, u64_add_toNat_noWrap room]
    · have h := cpiActiveInfos_mem active
      rw [infos] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl notFrom
      · obtain rfl := List.mem_singleton.mp h
        exact absurd rfl notTo
  have outside (v w : UInt64) (p : Ptr) (off1 : p.toNat + 8 ≤ (b.slotPtr i.val).toNat + 72 ∨
      (b.slotPtr i.val).toNat + 80 ≤ p.toNat) (off2 : p.toNat + 8 ≤ (b.slotPtr k.val).toNat + 72 ∨
      (b.slotPtr k.val).toNat + 80 ≤ p.toNat) (nw : p.toNat + 8 ≤ 2 ^ 64) :
      memReadU64 (memWriteU64 (memWriteU64 u.mem (b.slotPtr i.val + ABI.accLamportsOffset) v)
        (b.slotPtr k.val + ABI.accLamportsOffset) w) p = memReadU64 u.mem p := by
    refine (memReadU64_writeU64_disjoint _ _ _ _ (by omega) nw ?_).trans
      (memReadU64_writeU64_disjoint _ _ _ _ (by omega) nw ?_)
    · change _ + 8 ≤ _ ∨ _ + 8 ≤ _
      omega
    · change _ + 8 ≤ _ ∨ _ + 8 ≤ _
      omega
  have step (l : Fin ms.length) : b.slotPtr l.val + ABI.accLamportsOffset + 8 =
      b.slotPtr l.val + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  refine lens_valid (fun info h => ?_)
  rw [infos] at h
  rcases List.mem_cons.mp h with rfl | h
  · change s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = memReadU64 u.mem (b.slotPtr i.val +
      ABI.accLamportsOffset + 8) ∧ s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) ≤ _ ∧
      memReadU64 (memWriteU64 (memWriteU64 u.mem (b.slotPtr i.val + ABI.accLamportsOffset) _)
        (b.slotPtr k.val + ABI.accLamportsOffset) _) (s.stackSp + 72 + 16) = memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (b.slotPtr i.val + ABI.accLamportsOffset + 8) ∧ (memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (s.stackSp + 72 + 16)).toNat ≤ _ ∧ memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (s.stackSp + 72 + 16) ≤ _ ∧
      (memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (s.stackSp + 72 + 16) ≤
          s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) ∨
        (memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (s.stackSp + 72 + 16)).toNat ≤ MAX_PERMITTED_DATA_INCREASE.toNat)
    have now : memReadU64 u.mem (s.stackSp + 72 + 16) = 0 := len1.trans wallet
    rw [step, outside _ _ _ (by omega) (by omega) (by omega), outside _ _ _ (by omega) (by omega) (by omega), now,
      read _ (by omega) (by omega), wallet]
    exact ⟨rfl, by decide, rfl, Nat.zero_le _, by decide, .inr (Nat.zero_le _)⟩
  · obtain rfl := List.mem_singleton.mp h
    change s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) = memReadU64 u.mem (b.slotPtr k.val +
      ABI.accLamportsOffset + 8) ∧ s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) ≤ _ ∧
      memReadU64 (memWriteU64 (memWriteU64 u.mem (b.slotPtr i.val + ABI.accLamportsOffset) _)
        (b.slotPtr k.val + ABI.accLamportsOffset) _) (s.stackSp + 72 + 56 + 16) = memReadU64 (memWriteU64 (memWriteU64
        u.mem (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (b.slotPtr k.val + ABI.accLamportsOffset + 8) ∧ (memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (s.stackSp + 72 + 56 + 16)).toNat ≤ _ ∧ memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (s.stackSp + 72 + 56 + 16) ≤ _ ∧
      (memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (s.stackSp + 72 + 56 + 16) ≤
          s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) ∨
        (memReadU64 (memWriteU64 (memWriteU64 u.mem
        (b.slotPtr i.val + ABI.accLamportsOffset) _) (b.slotPtr k.val + ABI.accLamportsOffset) _)
        (s.stackSp + 72 + 56 + 16)).toNat ≤ MAX_PERMITTED_DATA_INCREASE.toNat)
    have now : memReadU64 u.mem (s.stackSp + 72 + 56 + 16) = s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) := len2
    rw [step, outside _ _ _ (by omega) (by omega) (by omega), outside _ _ _ (by omega) (by omega) (by omega), now,
      read _ (by omega) (by omega)]
    have le : s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) ≤ 10485760 := UInt64.le_iff_toNat_le.mpr small
    exact ⟨rfl, le, rfl, Nat.le_add_right _ _, le, .inl (UInt64.le_refl _)⟩

/-- The call itself, from the state `s` after the instruction data was written at 184 bytes above the stack pointer. -/
private theorem transfer_called (R : Ready b s) (full : b.nonDup j = true)
    (system : accKey s (b.slotPtr j.val) = systemProgId) (P : Granted b i true true) (T : Granted b k true false)
    (differ : b.key i ≠ b.key k) {amount : UInt64} (low : 0 < s.stackSp.toNat)
    (fit : s.stackSp.toNat + 200 ≤ STACK_MEM_HI.toNat)
    (policy : CpiPolicyNested pid s.cpiHandler) (opcode : s.readU32 (s.stackSp + 184) = 2)
    (value : s.readU64 (s.stackSp + 184 + 4) = amount)
    (wallet : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 0)
    (small : (s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat ≤ 10485760)
    (owner : accOwner s (b.slotPtr i.val) = systemProgId)
    (enough : amount.toNat ≤ (s.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)).toNat)
    (fits : (s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64)
    (allocated : s.txDataAllocated.toNat + 20480 ≤ MAX_TX_DATA_ALLOC.toNat) :
    ∃ t, (writeMetasList (s.stackSp + 40) [(b.slotPtr i.val, 1, 1), (b.slotPtr k.val, 1, 0)] >>= fun _ =>
      writeInfosList (s.stackSp + 72) [b.slotPtr i.val, b.slotPtr k.val] >>= fun _ =>
      CPI.writeInstruction s.stackSp (AccountView.keyPtr (b.slotPtr j.val)) (s.stackSp + 40) 2 (s.stackSp + 184) 12
        >>= fun _ => do
          let rc ← sysInvokeSignedC s.stackSp (s.stackSp + 72) 2 0 0
          SolanaM.require (rc == 0) rc) s = .ok () t ∧
      (STACK_MEM_LO.toNat ≤ s.stackSp.toNat → StackKept (aboveTables s 2) t) := by
  let es : List (Passed ms) := [(i, 1, 1), (k, 1, 0)]
  exact R.builtin_call (es := es) (groups := 0) (count := 0) (ix := ⟨s.stackSp + 184, 12⟩) full
    (R.system_unlinked system) low (by
      change _ + 184 ≤ _
      omega) (show 2 ≤ 255 by decide) allocated (by
      refine List.nodup_cons.mpr ⟨fun h => differ (List.mem_singleton.mp h), ?_⟩
      exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) (fun e h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨show (1 : UInt8) ≤ 1 by decide, show (1 : UInt8) ≤ 1 by decide,
          P.full, P.size, fun _ => P.write rfl, nofun⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨show (1 : UInt8) ≤ 1 by decide, show (0 : UInt8) ≤ 1 by decide, T⟩)
    (fun u _ => cpiSignerSeedsValid_of_zero _ _ rfl) (fun e h signs => by
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl (P.sign rfl)
      · obtain rfl := List.mem_singleton.mp h
        exact absurd rfl signs)
    (fun u _ wire valid _ => transfer_answered R full system P T differ fit policy opcode value wallet small owner enough
      fits wire valid)

/-- **The transfer succeeds** when the payer signed, is a wallet (an account of the System program without data) and
holds the amount. The target may be any other writable account with at most 10 MiB of data. -/
theorem transfer_works (R : Ready b s) (full : b.nonDup j = true) (system : accKey s (b.slotPtr j.val) = systemProgId)
    (P : Granted b i true true) (T : Granted b k true false) (differ : b.key i ≠ b.key k) {amount : UInt64}
    (low : 200 < s.stackSp.toNat) (policy : CpiPolicyNested pid s.cpiHandler)
    (wallet : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 0)
    (small : (s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat ≤ 10485760)
    (owner : accOwner s (b.slotPtr i.val) = systemProgId)
    (enough : amount.toNat ≤ (s.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)).toNat)
    (fits : (s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64)
    (allocated : s.txDataAllocated.toNat + 20480 ≤ MAX_TX_DATA_ALLOC.toNat) :
    ∃ t, CPI.systemTransfer (b.slotPtr j.val) (b.slotPtr i.val) (b.slotPtr k.val) amount s = .ok () t ∧
      (STACK_MEM_LO.toNat + 200 ≤ s.stackSp.toNat → StackKept s t) := by
  have top := R.top
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e200 : (200 : UInt64).toNat = 200 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have boundsP := DslCreateRecord.slot_bounds b P.full
  have boundsT := DslCreateRecord.slot_bounds b T.full
  have apart := DslCreateRecord.slots_apart b (fun h => differ (congrArg b.key h)) P.full T.full
  have at_ : (s.stackSp - 200).toNat = s.stackSp.toNat - 200 := (u64_sub_toNat_noWrap (by omega)).trans (by rw [e200])
  have h184 := ptr_add (b := s.stackSp - 200) 184 184 (by omega)
  have h188 : (s.stackSp - 200 + 184 + 4).toNat = (s.stackSp - 200).toNat + 188 := by
    rw [ptr_add 4 4 (by omega), h184]
  obtain ⟨s1, first⟩ : ∃ s1, s1 = ({ s with stackSp := s.stackSp - 200 } : SvmState).writeU32
      (s.stackSp - 200 + 184 + 0) 2 := ⟨_, rfl⟩
  obtain ⟨d, second⟩ : ∃ d, d = s1.writeU64 (s.stackSp - 200 + 184 + 4) amount := ⟨_, rfl⟩
  have alloc : stackAlloc 200 s = .ok (s.stackSp - 200) { s with stackSp := s.stackSp - 200 } := rfl
  have store1 : storeU32 (s.stackSp - 200 + 184) 0 2 { s with stackSp := s.stackSp - 200 } = .ok () s1 := by
    rw [first]
    rfl
  have store2 : storeU64 (s.stackSp - 200 + 184) 4 amount s1 = .ok () d := by
    rw [second]
    rfl
  have sp : d.stackSp = s.stackSp - 200 := by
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
  have opcode : d.readU32 (s.stackSp - 200 + 184) = 2 := by
    refine (readU32_eq_of_memEqRange (s2 := s1) (by omega) fun x hx => ?_).trans ?_
    · rw [second]
      refine mem_writeU64_outside_span _ _ x _ (by omega) fun h => ?_
      unfold inSpan at h hx
      omega
    · rw [first, u64_add_0]
      exact readU32_writeU32_same ..
  have value : d.readU64 (s.stackSp - 200 + 184 + 4) = amount := by
    rw [second]
    exact SvmState.readU64_writeU64_same ..
  have p72 := ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
  have t72 := ptr_add (b := b.slotPtr k.val) ABI.accLamportsOffset 72 (by omega)
  have p80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
  have t80 := ptr_add (b := b.slotPtr k.val) ABI.accDataLenOffset 80 (by omega)
  have ownerAt := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have read (p : Ptr) (h1 : s.stackSp.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ 2 ^ 64) : d.readU64 p = s.readU64 p :=
    readU64_eq_of_memEqRange (by omega) fun x hx => above x (Nat.le_trans h1 hx.1)
  have zeroP : d.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 0 := (read _ (by omega) (by omega)).trans wallet
  have sizeT : (d.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat ≤ 10485760 := by
    rw [read _ (by omega) (by omega)]
    exact small
  have ownerNow : accOwner d (b.slotPtr i.val) = systemProgId :=
    Eq.trans (readPubkey_eq_of_memEqRange (by omega) fun x hx => above x (by
      have := hx.1
      omega)) owner
  obtain ⟨t, run, stack⟩ := transfer_called (amount := amount) ready full (by
      rw [(ready.slot full).1, ← (R.slot full).1]
      exact system) P T differ (by
      rw [sp]
      omega) (by
      rw [sp]
      omega) (same.handler ▸ policy) (by
      rw [sp]
      exact opcode) (by
      rw [sp]
      exact value) zeroP sizeT ownerNow (by
      rw [read _ (by omega) (by omega)]
      exact enough) (by
      rw [read _ (by omega) (by omega)]
      exact fits) (by omega)
  rw [sp] at run
  have tables : (aboveTables d 2).stackSp.toNat = (s.stackSp - 200).toNat + 184 := by
    rw [← sp]
    exact ptr_add (b := d.stackSp) 184 184 (by
      rw [sp]
      omega)
  refine ⟨t, ?_, fun room x low high => (stack (by
    rw [sp]
    omega) x (by omega) high).trans (above x low)⟩
  rw [transfer_eq, CheckedDispatch.bind_ok alloc, CheckedDispatch.bind_ok store1, CheckedDispatch.bind_ok store2]
  exact run

end LeanSVM.Verify.SystemCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SystemCall."
