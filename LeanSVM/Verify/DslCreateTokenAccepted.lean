import LeanSVM.Verify.DslCreateRecordFunded

/-!
# LeanSVM.Verify.DslCreateTokenAccepted

That `InitializeAccount3` of the classic SPL Token program succeeds for a new account of 165 zero bytes
(`lean-svm#185`). What it did is `SplTokenSpecs.tokenInitializeAccount3_ok`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SystemCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.CallAccepted
open LeanSVM.Verify.SplTokenSpecs

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ixd pid ms.length} {s : SvmState} {j k m : Fin ms.length}

/-- What the accounts hold when the call can be made: the new account at `k` and the mint at `m`. -/
structure Initializable (s : SvmState) (account mint : AccountView) : Prop where
  owned : accOwner s account = splTokenProgId
  size : s.readU64 (account + ABI.accDataLenOffset) = 165
  blank : s.mem (AccountView.dataPtr account + 108) = 0
  mintOwned : accOwner s mint = splTokenProgId
  mintSize : s.readU64 (mint + ABI.accDataLenOffset) = 82
  mintReady : s.mem (AccountView.dataPtr mint + 45) = 1
  plain : accKey s mint ≠ nativeMintPubkey
  zero : ∀ n, n < 101 → s.mem (AccountView.dataPtr account + 64 + UInt64.ofNat n) = 0
  funded : rentExemptMinBalance s.rent 165 ≤ (s.readU64 (account + ABI.accLamportsOffset)).toNat

private theorem memAllZero_of (mem : Ptr → UInt8) : ∀ (n : Nat) (p : Ptr),
    (∀ i, i < n → mem (p + UInt64.ofNat i) = 0) → memAllZero mem p n = true
  | 0, _, _ => rfl
  | n + 1, p, h => by
    have first : mem p = 0 := by simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using h 0 (by omega)
    refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr first, memAllZero_of mem n (p + 1) fun i hi => ?_⟩
    rw [u64_add_assoc, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]
    exact h (i + 1) (by omega)

private theorem init_eq (token account mint : AccountView) (owner : Ptr) :
    CPI.tokenInitializeAccount3 token account mint owner = (do
      let buf ← stackAlloc 224
      storeU8 (buf + 184) 0 18
      pubkeyCopy (buf + 184 + 1) owner
      (writeMetasList (buf + 40) [(account, 1, 0), (mint, 0, 0)] >>= fun _ =>
        writeInfosList (buf + 72) [account, mint] >>= fun _ =>
        CPI.writeInstruction buf (AccountView.keyPtr token) (buf + 40) 2 (buf + 184) 33 >>= fun _ => do
          let rc ← sysInvokeSignedC buf (buf + 72) 2 0 0
          SolanaM.require (rc == 0) rc)) := by
  unfold CPI.tokenInitializeAccount3
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]

/-- The call itself, from the state `s` after the instruction data was written at 184 bytes above the stack pointer. -/
private theorem init_called (R : Ready b s) (full : b.nonDup j = true)
    (classic : accKey s (b.slotPtr j.val) = splTokenProgId) (T : Granted b k true false)
    (M : Granted b m false false) (mintRec : OwnRecord s (b.slotPtr m.val)) (differ : b.key k ≠ b.key m)
    (low : 0 < s.stackSp.toNat)
    (fit : s.stackSp.toNat + 224 ≤ STACK_MEM_HI.toNat) (policy : CpiPolicyNested pid s.cpiHandler)
    (opcode : s.mem (s.stackSp + 184) = 18) (ready : Initializable s (b.slotPtr k.val) (b.slotPtr m.val))
    (allocated : s.txDataAllocated.toNat + 20480 ≤ MAX_TX_DATA_ALLOC.toNat) :
    ∃ t, (writeMetasList (s.stackSp + 40) [(b.slotPtr k.val, 1, 0), (b.slotPtr m.val, 0, 0)] >>= fun _ =>
      writeInfosList (s.stackSp + 72) [b.slotPtr k.val, b.slotPtr m.val] >>= fun _ =>
      CPI.writeInstruction s.stackSp (AccountView.keyPtr (b.slotPtr j.val)) (s.stackSp + 40) 2 (s.stackSp + 184) 33
        >>= fun _ => do
          let rc ← sysInvokeSignedC s.stackSp (s.stackSp + 72) 2 0 0
          SolanaM.require (rc == 0) rc) s = .ok () t := by
  let es : List (Passed ms) := [(k, 1, 0), (m, 0, 0)]
  have different : k ≠ m := fun h => differ (congrArg b.key h)
  obtain ⟨t, run, -⟩ := R.builtin_call (es := es) (groups := 0) (count := 0) (ix := ⟨s.stackSp + 184, 33⟩) full
    (classic ▸ R.unlinked.1) low (by
      change _ + 184 ≤ _
      omega) (show 2 ≤ 255 by decide) allocated (by
      refine List.nodup_cons.mpr ⟨fun h => differ (List.mem_singleton.mp h), ?_⟩
      exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) (fun e h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨show (1 : UInt8) ≤ 1 by decide, show (0 : UInt8) ≤ 1 by decide, T⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨show (0 : UInt8) ≤ 1 by decide, show (0 : UInt8) ≤ 1 by decide, M⟩)
    (fun u _ => cpiSignerSeedsValid_of_zero _ _ rfl) (fun e h signs => by
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl signs
      · obtain rfl := List.mem_singleton.mp h
        exact absurd rfl signs)
    (fun u _ wire valid rentU => by
      have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have at_ : (aboveTables s es.length).stackSp.toNat = s.stackSp.toNat + 184 :=
        ptr_add (b := s.stackSp) 184 184 (by omega)
      have fit' : (aboveTables s es.length).stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
      obtain ⟨len_, some_, ptr⟩ := table_at (es := es) (List.cons_ne_nil _ _) (show 2 ≤ 255 by decide) wire valid
      let inv := (layoutOf b s es 0 0).call.inv u
      let x := expectedCpiInfo s (s.stackSp + 72) (b.slotPtr k.val)
      let y := expectedCpiInfo s (s.stackSp + 72 + 56) (b.slotPtr m.val)
      have infos : inv.infos = [x, y] := wire.infos
      have above (z : Ptr) (hz : s.stackSp.toNat + 184 ≤ z.toNat) : u.mem z = s.mem z :=
        wire.above z (Nat.le_trans (Nat.le_of_eq at_) hz)
      have rightsT := rights_of (es := es) (groups := 0) (count := 0) R wire T.full u.mem (s.stackSp + 72)
      have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
          [expectedCpiMeta (b.slotPtr k.val) 1 0, expectedCpiMeta (b.slotPtr m.val) 0 0] := wire.metas
      have first : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[0]? =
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
      have boundsK := DslCreateRecord.slot_bounds b T.full
      have boundsM := DslCreateRecord.slot_bounds b M.full
      have boundsJ := DslCreateRecord.slot_bounds b full
      have keyAt (l : Fin ms.length) (hl : b.nonDup l = true) :
          (AccountView.keyPtr (b.slotPtr l.val)).toNat = (b.slotPtr l.val).toNat + 8 := by
        have bounds := DslCreateRecord.slot_bounds b hl
        exact keyPtr_toNat_of_lt (by omega)
      have e32 : (32 : UInt64).toNat = 32 := rfl
      have keyNow (l : Fin ms.length) (hl : b.nonDup l = true) :
          readPubkey u (AccountView.keyPtr (b.slotPtr l.val)) =
            accKey s (b.slotPtr l.val) := by
        have bounds := DslCreateRecord.slot_bounds b hl
        have at8 := keyAt l hl
        refine readPubkey_eq_of_memEqRange (by omega) fun z hz => above z ?_
        have := hz.1
        omega
      have apart : memEq32 u.mem x.keyPtr y.keyPtr = false := by
        refine Bool.eq_false_iff.mpr fun same => differ ?_
        have h := (memEq32_iff_readPubkey u _ _).mp same
        exact (R.slot T.full).1.symm.trans ((keyNow k T.full).symm.trans
          (h.trans ((keyNow m M.full).trans (R.slot M.full).1)))
      have program : readPubkey u inv.progKeyPtr = splTokenProgId := by
        change readPubkey u ((layoutOf b s es 0 0).call.inv u).progKeyPtr = _
        rw [wire.programPtr]
        exact (keyNow j full).trans classic
      have token : isSplTokenV1Inv u.mem inv := (isSplTokenV1Inv_iff_readPubkey u inv).mpr program
      have pointer : inv.dataPtr = s.stackSp + 184 := wire.dataPtr
      have dataLen : inv.dataLen = 33 := wire.dataLen
      have h184 := ptr_add (b := s.stackSp) 184 184 (by omega)
      have op : u.mem inv.dataPtr = 18 := by
        rw [pointer]
        exact (above _ (by omega)).trans opcode
      have accounts (z : Ptr) (hz : ACC_MEM_LO.toNat ≤ z.toNat) : u.mem z = s.mem z := above z (by omega)
      have slots : inv.callerSlots = s.callerSlots := wire.origDataLens
      obtain ⟨ip, resolved⟩ := two_resolved_own (s := s) (acc := b.slotPtr m.val) infos length ptr key1 key2 apart
        (by
          rw [slots]
          exact R.noRecord T accounts) slots
        mintRec
        (keyBytes_of_above (by omega) (by omega) accounts)
      have writable : cpiCalleeIsWritable u.mem inv 0 x = true :=
        callee_writable some_ ptr first rfl rfl ((congrArg Prod.snd rightsT).trans (T.write rfl).1)
      have h80k := ptr_add (b := b.slotPtr k.val) ABI.accDataLenOffset 80 (by omega)
      have h80m := ptr_add (b := b.slotPtr m.val) ABI.accDataLenOffset 80 (by omega)
      have ownerK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
      have ownerM := ownerPtr_toNat_of_lt (a := b.slotPtr m.val) (by omega)
      have dataK := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
      have dataM := dataPtr_toNat_of_lt (a := b.slotPtr m.val) (by omega)
      have stack : s.stackSp.toNat + 184 ≤ ACC_MEM_LO.toNat := by omega
      have ownerNow (l : Fin ms.length) (hl : b.nonDup l = true)
          (owned : accOwner s (b.slotPtr l.val) = splTokenProgId) :
          memEq32 u.mem (AccountView.ownerPtr (b.slotPtr l.val)) inv.progKeyPtr = true := by
        have bounds := DslCreateRecord.slot_bounds b hl
        have at40 := ownerPtr_toNat_of_lt (a := b.slotPtr l.val) (by omega)
        refine (memEq32_iff_readPubkey u _ _).mpr (Eq.trans ?_ program.symm)
        refine Eq.trans (readPubkey_eq_of_memEqRange (by omega) fun z hz => above z ?_) owned
        have := hz.1
        omega
      have dataByte (l : Fin ms.length) (hl : b.nonDup l = true) (n : Nat) (hn : n < 165) :
          u.mem (AccountView.dataPtr (b.slotPtr l.val) + UInt64.ofNat n) =
            s.mem (AccountView.dataPtr (b.slotPtr l.val) + UInt64.ofNat n) := by
        have bounds := DslCreateRecord.slot_bounds b hl
        have at88 := dataPtr_toNat_of_lt (a := b.slotPtr l.val) (by omega)
        have here : (AccountView.dataPtr (b.slotPtr l.val) + UInt64.ofNat n).toNat =
            (AccountView.dataPtr (b.slotPtr l.val)).toNat + n := u64_add_ofNat_toNat_noWrap (by omega)
        exact above _ (by omega)
      have lenNow (l : Fin ms.length) (hl : b.nonDup l = true) :
          s.readU64 (b.slotPtr l.val + ABI.accDataLenOffset) =
            memReadU64 u.mem (b.slotPtr l.val + ABI.accDataLenOffset) := by
        have bounds := DslCreateRecord.slot_bounds b hl
        have h80 := ptr_add (b := b.slotPtr l.val) ABI.accDataLenOffset 80 (by omega)
        rw [memReadU64_eq_readU64]
        exact (readU64_eq_of_memEqRange (by omega) fun z hz => above z (by
          have := hz.1
          omega)).symm
      have blank : u.mem (x.dataPtr + 108) = 0 := (dataByte k T.full 108 (by omega)).trans ready.blank
      have mintReady : u.mem (y.dataPtr + 45) = 1 := (dataByte m M.full 45 (by omega)).trans ready.mintReady
      have notNative : isNativeMintKey u.mem y.keyPtr = false := by
        refine Bool.eq_false_iff.mpr fun yes => ready.plain ?_
        exact (keyNow m M.full).symm.trans ((isNativeMintKey_iff_readPubkey u _).mp yes)
      have lamNow : memReadU64 u.mem x.lamportsPtr = s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset) := by
        have h72 := ptr_add (b := b.slotPtr k.val) ABI.accLamportsOffset 72 (by omega)
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by
          change (b.slotPtr k.val + ABI.accLamportsOffset).toNat + 8 ≤ _
          omega) fun z hz => above z (by
          have := hz.1
          change (b.slotPtr k.val + ABI.accLamportsOffset).toNat ≤ z.toNat at this
          omega)
      have zeros : memAllZero u.mem (x.dataPtr + 64) 101 = true := by
        refine memAllZero_of _ _ _ fun n hn => ?_
        have split : AccountView.dataPtr (b.slotPtr k.val) + 64 + UInt64.ofNat n =
            AccountView.dataPtr (b.slotPtr k.val) + UInt64.ofNat (64 + n) := by
          rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, u64_add_assoc, ← UInt64.ofNat_add]
        change u.mem (AccountView.dataPtr (b.slotPtr k.val) + 64 + UInt64.ofNat n) = 0
        rw [split, dataByte k T.full (64 + n) (by omega), ← split]
        exact ready.zero n hn
      have answer := defaultCpiHandler_splInitializeAccount3_succeeds u.mem inv x
        (expectedCpiInfo s ip (b.slotPtr m.val)) [] token (by
          rw [dataLen]
          decide) op resolved writable (ownerNow k T.full ready.owned) ready.size blank
        (fun _ => ⟨ownerNow m M.full ready.mintOwned, ready.mintSize, mintReady⟩)
        (by
          change rentExemptMinBalance u.rent 165 ≤ (memReadU64 u.mem x.lamportsPtr).toNat
          rw [rentU, lamNow]
          exact ready.funded) zeros
      have modelled : s.cpiHandler u.mem inv = defaultCpiHandler u.mem inv :=
        policy.1 _ _ (.inr ⟨token, by
              rw [op]
              decide⟩)
      rw [show (expectedCpiInfo s ip (b.slotPtr m.val)).keyPtr = y.keyPtr from rfl] at answer
      simp only [notNative, Bool.false_eq_true, ↓reduceIte] at answer
      -- The new bytes lie in the data of the new account.
      have kept (p : Ptr) (fits : p.toNat + 8 ≤ 2 ^ 64)
          (off : p.toNat + 8 ≤ (AccountView.dataPtr (b.slotPtr k.val)).toNat ∨
            (AccountView.dataPtr (b.slotPtr k.val)).toNat + 165 ≤ p.toNat) (key : Ptr) (amount : UInt64) :
          memReadU64 (memWriteU8 (memZeroBytes (memWriteU64 (memCopyBytes (memCopyBytes u.mem x.dataPtr y.keyPtr 32)
            (x.dataPtr + 32) key 32) (x.dataPtr + 64) amount) (x.dataPtr + 72) 93) (x.dataPtr + 108) 1) p =
            memReadU64 u.mem p := by
        have at32 : (x.dataPtr + 32).toNat = x.dataPtr.toNat + 32 := ptr_add 32 32 (by
          change (AccountView.dataPtr (b.slotPtr k.val)).toNat + _ < _
          omega)
        have at64 : (x.dataPtr + 64).toNat = x.dataPtr.toNat + 64 := ptr_add 64 64 (by
          change (AccountView.dataPtr (b.slotPtr k.val)).toNat + _ < _
          omega)
        have at72 : (x.dataPtr + 72).toNat = x.dataPtr.toNat + 72 := ptr_add 72 72 (by
          change (AccountView.dataPtr (b.slotPtr k.val)).toNat + _ < _
          omega)
        have at108 : (x.dataPtr + 108).toNat = x.dataPtr.toNat + 108 := ptr_add 108 108 (by
          change (AccountView.dataPtr (b.slotPtr k.val)).toNat + _ < _
          omega)
        have data : x.dataPtr.toNat = (AccountView.dataPtr (b.slotPtr k.val)).toNat := rfl
        refine memReadU64_eq_of_span fits fun z hz => ?_
        have low := hz.1
        have up := hz.2
        have e8 : (8 : UInt64).toNat = 8 := rfl
        have same : z ≠ x.dataPtr + 108 := fun h => by
          have := congrArg UInt64.toNat h
          omega
        rw [show ∀ (mem : Ptr → UInt8) v, memWriteU8 mem (x.dataPtr + 108) v z = mem z from fun _ _ => ite_eq_right (mt
            eq_of_beq same),
          memZeroBytes_outside _ _ z 93 (by omega) (fun h => by
            unfold inSpanNat at h
            omega), memWriteU64_outside _ _ z _ (by omega) (fun h => by
            unfold inSpan at h
            omega), memCopyBytes_outside _ _ _ z 32 (by omega) (fun h => by
            unfold inSpanNat at h
            omega), memCopyBytes_outside _ _ _ z 32 (by
            change (AccountView.dataPtr (b.slotPtr k.val)).toNat + 32 ≤ _
            omega) (fun h => by
            unfold inSpanNat at h
            omega)]
      have e8 : (8 : UInt64).toNat = 8 := rfl
      have at80 (l : Fin ms.length) : b.slotPtr l.val + ABI.accLamportsOffset + 8 =
          b.slotPtr l.val + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      have h72 := ptr_add (b := s.stackSp) 72 72 (by omega)
      have info1 : (s.stackSp + 72 + 16).toNat = s.stackSp.toNat + 88 := by
        rw [ptr_add 16 16 (by omega), h72]
      have h128 : (s.stackSp + 72 + 56).toNat = s.stackSp.toNat + 128 := by
        rw [ptr_add 56 56 (by omega), h72]
      have info2 : (s.stackSp + 72 + 56 + 16).toNat = s.stackSp.toNat + 144 := by
        rw [ptr_add 16 16 (by omega), h128]
      have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
      have cap : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      have apartSlots := DslCreateRecord.slots_apart b different T.full M.full
      refine ⟨_, ?_, modelled.trans answer, ?balance⟩
      case balance =>
        refine beq_iff_eq.mpr (ConstructiveAuto.cpiLamportsSumDedup_eq_of_pointwise _ fun info active _ => ?_).symm
        have h := cpiActiveInfos_mem active
        rw [infos] at h
        rcases List.mem_cons.mp h with rfl | h
        · change memReadU64 _ (b.slotPtr k.val + ABI.accLamportsOffset) =
            memReadU64 u.mem (b.slotPtr k.val + ABI.accLamportsOffset)
          have at72 := ptr_add (b := b.slotPtr k.val) ABI.accLamportsOffset 72 (by omega)
          have data := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
          exact kept _ (by omega) (by omega) _ _
        · obtain rfl := List.mem_singleton.mp h
          change memReadU64 _ (b.slotPtr m.val + ABI.accLamportsOffset) =
            memReadU64 u.mem (b.slotPtr m.val + ABI.accLamportsOffset)
          have at72 := ptr_add (b := b.slotPtr m.val) ABI.accLamportsOffset 72 (by omega)
          have data := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
          exact kept _ (by omega) (by omega) _ _
      refine lens_valid (fun info h => ?_)
      rw [infos] at h
      have step (l : Fin ms.length) (info : Ptr) (size : UInt64) (l_full : b.nonDup l = true)
          (now : memReadU64 u.mem (info + 16) = size)
          (len : s.readU64 (b.slotPtr l.val + ABI.accDataLenOffset) = size) (small : size.toNat ≤ 165)
          (infoOff : (info + 16).toNat + 8 ≤ (AccountView.dataPtr (b.slotPtr k.val)).toNat)
          (lenOff : (b.slotPtr l.val + ABI.accDataLenOffset).toNat + 8 ≤
              (AccountView.dataPtr (b.slotPtr k.val)).toNat ∨
            (AccountView.dataPtr (b.slotPtr k.val)).toNat + 165 ≤
              (b.slotPtr l.val + ABI.accDataLenOffset).toNat) (key : Ptr) (amount : UInt64) :
          let prop := memWriteU8 (memZeroBytes (memWriteU64 (memCopyBytes (memCopyBytes u.mem x.dataPtr y.keyPtr 32)
            (x.dataPtr + 32) key 32) (x.dataPtr + 64) amount) (x.dataPtr + 72) 93) (x.dataPtr + 108) 1
          size = memReadU64 u.mem (b.slotPtr l.val + ABI.accLamportsOffset + 8) ∧ size ≤ MAX_ACCOUNT_DATA_LEN ∧
            memReadU64 prop (info + 16) = memReadU64 prop (b.slotPtr l.val + ABI.accLamportsOffset + 8) ∧
            (memReadU64 prop (info + 16)).toNat ≤ size.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ∧
            memReadU64 prop (info + 16) ≤ MAX_ACCOUNT_DATA_LEN ∧
            (memReadU64 prop (info + 16) ≤ size ∨
              (memReadU64 prop (info + 16)).toNat ≤ MAX_PERMITTED_DATA_INCREASE.toNat) := by
        intro prop
        have bounds := DslCreateRecord.slot_bounds b l_full
        have h80 := ptr_add (b := b.slotPtr l.val) ABI.accDataLenOffset 80 (by omega)
        have one : memReadU64 prop (info + 16) = size :=
          (kept _ (by omega) (.inl infoOff) key amount).trans now
        have two : memReadU64 prop (b.slotPtr l.val + ABI.accDataLenOffset) = size :=
          (kept _ (by omega) lenOff key amount).trans ((lenNow l l_full).symm.trans len)
        rw [at80, one, two]
        exact ⟨len.symm.trans (lenNow l l_full), UInt64.le_iff_toNat_le.mpr (by omega), rfl, by omega,
          UInt64.le_iff_toNat_le.mpr (by omega), .inr (by omega)⟩
      rcases List.mem_cons.mp h with rfl | h
      · have now : memReadU64 u.mem (s.stackSp + 72 + 16) = 165 := (lens_at _ _ (by
          rw [infos]
          exact List.mem_cons_self .. : x ∈ inv.infos)).trans ready.size
        rw [show x.dataLen = 165 from ready.size]
        exact step k (s.stackSp + 72) 165 T.full now ready.size (by decide) (by omega) (.inl (by omega)) _ _
      · obtain rfl := List.mem_singleton.mp h
        have now : memReadU64 u.mem (s.stackSp + 72 + 56 + 16) = 82 := (lens_at _ _ (by
          rw [infos]
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..) : y ∈ inv.infos)).trans ready.mintSize
        rw [show y.dataLen = 82 from ready.mintSize]
        exact step m (s.stackSp + 72 + 56) 82 M.full now ready.mintSize (by decide) (by omega) (by omega) _ _)
  exact ⟨t, run⟩

/-- **`InitializeAccount3` succeeds** for a new account of 165 zero bytes that is owned by SPL Token, with a mint that
is not the one of wrapped SOL. `owner` points to the address of the authority. `mintRec` says that a program recorded
under the mint's address is the mint, which holds in every transaction. -/
theorem initialize_works (R : Ready b s) (full : b.nonDup j = true)
    (classic : accKey s (b.slotPtr j.val) = splTokenProgId) (T : Granted b k true false)
    (M : Granted b m false false) (mintRec : OwnRecord s (b.slotPtr m.val)) (differ : b.key k ≠ b.key m)
    {owner : Ptr} (low : 224 < s.stackSp.toNat)
    (policy : CpiPolicyNested pid s.cpiHandler) (ready : Initializable s (b.slotPtr k.val) (b.slotPtr m.val))
    (ownerAt : ACC_MEM_LO.toNat ≤ owner.toNat) (ownerFits : owner.toNat + 32 < 2 ^ 64)
    (allocated : s.txDataAllocated.toNat + 20480 ≤ MAX_TX_DATA_ALLOC.toNat) :
    ∃ t, CPI.tokenInitializeAccount3 (b.slotPtr j.val) (b.slotPtr k.val) (b.slotPtr m.val) owner s = .ok () t := by
  have top := R.top
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e224 : (224 : UInt64).toNat = 224 := rfl
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have boundsK := DslCreateRecord.slot_bounds b T.full
  have boundsM := DslCreateRecord.slot_bounds b M.full
  have boundsJ := DslCreateRecord.slot_bounds b full
  have at_ : (s.stackSp - 224).toNat = s.stackSp.toNat - 224 := (u64_sub_toNat_noWrap (by omega)).trans (by rw [e224])
  have h184 := ptr_add (b := s.stackSp - 224) 184 184 (by omega)
  have h185 : (s.stackSp - 224 + 184 + 1).toNat = (s.stackSp - 224).toNat + 185 := by
    rw [ptr_add 1 1 (by omega), h184]
  obtain ⟨s1, first⟩ : ∃ s1, s1 = ({ s with stackSp := s.stackSp - 224 } : SvmState).writeU8
      (s.stackSp - 224 + 184 + 0) 18 := ⟨_, rfl⟩
  obtain ⟨d, second⟩ : ∃ d, d = writePubkey s1 (s.stackSp - 224 + 184 + 1) (readPubkey s1 owner) := ⟨_, rfl⟩
  have alloc : stackAlloc 224 s = .ok (s.stackSp - 224) { s with stackSp := s.stackSp - 224 } := rfl
  have store1 : storeU8 (s.stackSp - 224 + 184) 0 18 { s with stackSp := s.stackSp - 224 } = .ok () s1 := by
    rw [first]
    rfl
  have store2 : pubkeyCopy (s.stackSp - 224 + 184 + 1) owner s1 = .ok () d :=
    (pubkeyCopy_ok_iff _ _ _ _ (Or.inl (by omega)) (by omega) (by omega)).mpr second
  have sp : d.stackSp = s.stackSp - 224 := by
    rw [second, first]
    rfl
  have above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → d.mem x = s.mem x := fun x hx => by
    rw [second]
    refine (mem_writePubkey_outside_span _ _ x _ (by omega) fun h => ?_).trans ?_
    · unfold inSpan at h
      omega
    · rw [first]
      refine mem_writeU8_ne _ _ x _ fun h => ?_
      have := congrArg UInt64.toNat h
      rw [u64_add_0] at this
      omega
  have same : SameCaller 0 s d := by
    have start : SameCaller 0 s s1 := by
      rw [first]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _⟩
    exact start.trans (keeps_pubkeyCopy _ _ _ _ _ store2)
  have now : Ready b d := R.next same (by
    rw [sp]
    omega) (fun x hx => above x (Nat.le_trans top (Nat.le_trans (Nat.le_of_lt high)
      (CallerHeaderByte.input_le b.validInput hx.header))))
    (R.sizes_above fun x hx => above x (Nat.le_trans top hx))
  have allocation : d.txDataAllocated.toNat ≤ s.txDataAllocated.toNat := same.grown
  have opcode : d.mem (s.stackSp - 224 + 184) = 18 := by
    rw [second]
    refine (mem_writePubkey_outside_span _ _ _ _ (by omega) fun h => ?_).trans ?_
    · unfold inSpan at h
      omega
    · rw [first, u64_add_0]
      exact mem_writeU8_same ..
  have word (p : Ptr) (h1 : s.stackSp.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ 2 ^ 64) : d.readU64 p = s.readU64 p :=
    readU64_eq_of_memEqRange (by omega) fun x hx => above x (Nat.le_trans h1 hx.1)
  have key (p : Ptr) (h1 : s.stackSp.toNat ≤ p.toNat) (h2 : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey d p = readPubkey s p :=
    readPubkey_eq_of_memEqRange h2 fun x hx => above x (Nat.le_trans h1 hx.1)
  have h80k := ptr_add (b := b.slotPtr k.val) ABI.accDataLenOffset 80 (by omega)
  have h80m := ptr_add (b := b.slotPtr m.val) ABI.accDataLenOffset 80 (by omega)
  have ownerK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
  have ownerM := ownerPtr_toNat_of_lt (a := b.slotPtr m.val) (by omega)
  have keyM := keyPtr_toNat_of_lt (a := b.slotPtr m.val) (by omega)
  have keyJ := keyPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have dataK := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
  have dataM := dataPtr_toNat_of_lt (a := b.slotPtr m.val) (by omega)
  have at108 : (AccountView.dataPtr (b.slotPtr k.val) + 108).toNat =
      (AccountView.dataPtr (b.slotPtr k.val)).toNat + 108 := ptr_add 108 108 (by omega)
  have at45 : (AccountView.dataPtr (b.slotPtr m.val) + 45).toNat =
      (AccountView.dataPtr (b.slotPtr m.val)).toNat + 45 := ptr_add 45 45 (by omega)
  have later : Initializable d (b.slotPtr k.val) (b.slotPtr m.val) :=
    ⟨(key _ (by omega) (by omega)).trans ready.owned, (word _ (by omega) (by omega)).trans ready.size,
      (above _ (by omega)).trans ready.blank, (key _ (by omega) (by omega)).trans ready.mintOwned,
      (word _ (by omega) (by omega)).trans ready.mintSize, (above _ (by omega)).trans ready.mintReady,
      fun h => ready.plain ((key _ (by omega) (by omega)).symm.trans h),
      fun n hn => by
        have e64 : (64 : UInt64).toNat = 64 := rfl
        have en : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
        have at_ : (AccountView.dataPtr (b.slotPtr k.val) + 64 + UInt64.ofNat n).toNat =
            (AccountView.dataPtr (b.slotPtr k.val)).toNat + 64 + n := by
          rw [UInt64.toNat_add, UInt64.toNat_add, e64, en, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        exact (above _ (by omega)).trans (ready.zero n hn),
      by
        have h72 := ptr_add (b := b.slotPtr k.val) ABI.accLamportsOffset 72 (by omega)
        have ls : (ABI.accLamportsOffset : UInt64).toNat = 72 := rfl
        rw [same.rent, word _ (by omega) (by omega)]
        exact ready.funded⟩
  have mintLater : OwnRecord d (b.slotPtr m.val) := by
    have boundsM := DslCreateRecord.slot_bounds b M.full
    refine mintRec.of_header same.lens (by omega) fun x from_ _ _ => above x ?_
    omega
  obtain ⟨t, run⟩ := init_called (k := k) (m := m) now full ((key _ (by omega) (by omega)).trans classic) T M mintLater
    differ (by
      rw [sp]
      omega) (by
      rw [sp]
      omega) (same.handler ▸ policy) (by
      rw [sp]
      exact opcode) later (by omega)
  rw [sp] at run
  refine ⟨t, ?_⟩
  rw [init_eq, CheckedDispatch.bind_ok alloc, CheckedDispatch.bind_ok store1, CheckedDispatch.bind_ok store2]
  exact run

end LeanSVM.Verify.SystemCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SystemCall."
