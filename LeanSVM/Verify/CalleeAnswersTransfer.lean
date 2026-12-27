import LeanSVM.Verify.CalleeAnswers
import LeanSVM.Verify.CallEnds
import LeanSVM.Verify.TransactionHandlerTransfer

/-!
# `Runs` for a handler that makes one token transfer, or no call

`runs_of_transfer`: an instruction of a declared handler that writes its own accounts and then makes one signed
SPL Token `TransferChecked` obeys every account rule that `Runs` names, if it succeeds. The authority of the
transfer may be a signer of the transaction or an address of the program. All that the caller of the theorem proves
about the handler's code is that it does succeed, whatever `inner` does. `runs_of_quiet` is the same for a handler
that makes no call.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.VerifiedCpiHandler

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.SplTokenSpecs TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The same transaction with every account passed writable. -/
private abbrev opened (ms : List TxAccMeta) : List TxAccMeta := ms.map ({ · with isWritable := true })

private theorem offsets_of_opened (all all' : List TxAccMeta) :
    ∀ (rest : List TxAccMeta) (seen : List Pubkey) (k : Nat),
    accOffsetNat (txAccSpecsAux c all' sg seen (opened rest)) k = accOffsetNat (txAccSpecsAux c all sg seen rest) k
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | m :: rest, seen, k + 1 => by
    have later := offsets_of_opened all all' rest (m.key :: seen) k
    simp only [opened, List.map_cons, txAccSpecsAux, accOffsetNat] at later ⊢
    rw [later]
    congr 1
    cases findKeyIdx m.key seen.reverse with
    | some _ => rfl
    | none => rfl

/-- With distinct keys, committing with every account writable reads each account at its slot. -/
private theorem opened_reads (bounds : AgaveTxBounds c ms sg ix) (keys : (ms.map TxAccMeta.key).Nodup)
    (j : Fin ms.length) {s post : SvmState}
    (named : memReadBytes post.mem (AccountView.keyPtr ((canonical bounds pid).slotPtr j.val)) 32 =
      pubkeyToBytes (ms[j.val]).key)
    (length : post.readU64 ((canonical bounds pid).slotPtr j.val + ABI.accDataLenOffset) =
      s.readU64 ((canonical bounds pid).slotPtr j.val + ABI.accDataLenOffset)) :
    CpiAccountSnapshot.of ((commitIx c (opened ms) sg post).acctOrEmpty (ms[j.val]).key) =
      cpiSnapshot post.mem (expectedCpiInfo s 0 ((canonical bounds pid).slotPtr j.val)) := by
  have writes : metaIsWritable (opened ms) (ms[j.val]).key = true :=
    List.any_eq_true.mpr ⟨{ ms[j.val] with isWritable := true },
      List.mem_map_of_mem (List.getElem_mem j.isLt), by simp only [beq_self_eq_true, Bool.and_self]⟩
  obtain ⟨k, inside, same, -, committed⟩ := DslCreateRecord.commitIx_writable_slot c (opened ms) sg post writes
  have short : k < ms.length := by simpa only [opened, List.length_map] using inside
  have here : k = j.val := by
    refine (List.Nodup.getElem_inj keys (hi := by simpa only [List.length_map] using short)
      (hj := by simpa only [List.length_map] using j.isLt)).mp ?_
    simpa only [List.getElem_map, opened] using same
  have slot_ : accPtr ACC_MEM_LO (txAccSpecs c (opened ms) sg) k = (canonical bounds pid).slotPtr j.val := by
    rw [here]
    change _ = accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val
    unfold accPtr txAccSpecs
    rw [offsets_of_opened]
  unfold Chain.acctOrEmpty
  rw [committed, slot_]
  unfold cpiSnapshot expectedCpiInfo
  simp only [CpiAccountSnapshot.of, readChainAcctFromSlot, readByteArray]
  rw [named, ← length, memReadBytes_32_eq_pubkeyToBytes_mem _ (AccountView.ownerPtr _), memReadPubkey_eq_readPubkey,
    Handler.bytes_ofFn, Array.toList_ofFn]
  rfl

/-- What `before` holds of the account in a slot: its header, and its data if the handler did not write it. -/
private theorem slot_of_start (bounds : AgaveTxBounds c ms sg ix) (j : Fin ms.length)
    (full : (canonical bounds pid).nonDup j = true) {dirty : List (Fin ms.length)} {s : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      ((canonical bounds pid).inDirtyDataSlots (dirty.map Fin.val))) :
    let p := (canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val
    let a := (canonical (ix := ix) (sg := sg) bounds pid).acct j
    let x := cpiSnapshot s.mem (expectedCpiInfo s 0 p)
    x.key = pubkeyToBytes ((canonical (ix := ix) (sg := sg) bounds pid).key j) ∧ x.lamports = a.lamports ∧
      x.owner = pubkeyToBytes a.owner ∧ x.data.length = a.data.size ∧ (j ∉ dirty → x.data = a.data.data.toList) := by
  intro p a x
  let b := canonical (ix := ix) (sg := sg) bounds pid
  have info := b.slot_info full
  have size : a.data.size < 2 ^ 64 := by
    have : p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info.2.1
    omega
  have header : AccMemUnchanged b.sPre s p 88 := b.hdr_unchanged_of_inDirtyDataSlots memory full
  have facts := b.slot_hdr_info_of_unchanged full header
  have length : (s.readU64 (p + ABI.accDataLenOffset)).toNat = a.data.size := by
    rw [facts.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt size]
  have pubkey : ∀ q : Ptr, memReadBytes s.mem q 32 = pubkeyToBytes (readPubkey s q) := fun q => by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadPubkey_eq_readPubkey]
  have valid : SpanValid p 88 := ⟨by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : ACC_MEM_LO.toNat ≤ p.toNat := info.1
    omega, by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have : p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info.2.1
    omega⟩
  refine ⟨(pubkey _).trans (congrArg pubkeyToBytes facts.1), ?_, (pubkey _).trans (congrArg pubkeyToBytes facts.2.1),
    ?_, fun clean => ?_⟩
  · change s.readU64 (p + ABI.accLamportsOffset) = a.lamports
    rw [← header.readU64 valid (by decide)]
    exact info.2.2.2.2.2.1
  · change (memReadBytes s.mem _ (s.readU64 (p + ABI.accDataLenOffset)).toNat).length = _
    rw [length, Handler.bytes_ofFn, List.length_ofFn]
  · change memReadBytes s.mem (AccountView.dataPtr p) (s.readU64 (p + ABI.accDataLenOffset)).toNat = _
    rw [length]
    exact Handler.bytes_of_read _ _ _ (clean_slot_mem_eq b full clean memory)

private theorem snapshot_eq {x y : CpiAccountSnapshot} (key : x.key = y.key) (lamports : x.lamports = y.lamports)
    (owner : x.owner = y.owner) (data : x.data = y.data) : x = y := by
  cases x
  cases y
  cases key
  cases lamports
  cases owner
  cases data
  rfl

private theorem ownChange_refl (program : Pubkey) (writable : Bool) (a : CpiAccountSnapshot) :
    OwnChange program writable a a :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, UInt64.le_refl _⟩, fun changed => absurd rfl changed⟩

/-- What a successful instruction did to every account: see the module's header. `plain`: the account that pays is not
a wrapped-SOL account, so no lamports move. `other`: the caller of this program is not the token program. -/
private theorem rules_of_transfer {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spl : SplTransferCall (Fin n) α β} (declared : ∀ a slot new p, (h c.slot).after a slot new p = spl.run a new p)
    (classic : spl.programs = .classic) (whole : ms.length = n)
    (apart : spl.src ≠ spl.dst) (clean : ∀ i, (h c.slot).targets i ≠ spl.src ∧ (h c.slot).targets i ≠ spl.dst)
    (plain : (c.acctOrEmpty (ms[spl.src.val]'(whole.symm ▸ spl.src.isLt)).key).splIsNative = 0)
    {caller : Pubkey} (other : caller ≠ splTokenProgId) {dupErr : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    {st post : SvmState} (policy : CpiPolicyNested pid st.cpiHandler)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (lens : st.callerSlots = (serializeTx c ms sg ix pid).callerSlots)
    (none_ : st.cpiCalls = []) (run : Handler.entry h getClockSlot dupErr ACC_MEM_LO st = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    (∀ m ∈ ms,
      let old := CpiAccountSnapshot.of (c.acctOrEmpty m.key)
      let new := CpiAccountSnapshot.of ((commitIx c (opened ms) sg post).acctOrEmpty m.key)
      OwnChanges pid m.isWritable (pubkeyToBytes m.key) old post.cpiCalls new ∧
        new.data.length = old.data.length ∧ new.lamports = old.lamports) ∧
      ∀ call ∈ post.cpiCalls, call.program ≠ pubkeyToBytes caller := by
  obtain ⟨count, v, new, b, before, done, -, saw, -, -, -, -, at_, memory, low, -, silent, handlerIs, -, -, -, -,
    wrote, stepped, -, made_, writes_, lensBefore, is, unique, sameMem, -⟩ :=
    Handler.ran_from h safe bound bounds same stack now none_ run fits
  subst is
  let b := canonical (ix := ix) (sg := sg) bounds pid
  let idx := prefixIndex n count
  have keys : (ms.map TxAccMeta.key).Nodup := by
    rwa [List.take_of_length_le (Nat.le_of_eq whole)] at unique
  have full : ∀ i, b.nonDup (idx i) = true := fun i => (at_ i).1
  have every : ∀ j : Fin ms.length, ∃ i : Fin n, idx i = j := fun j => ⟨⟨j.val, whole ▸ j.isLt⟩, Fin.ext rfl⟩
  have fullAt : ∀ j : Fin ms.length, b.nonDup j = true := fun j => by
    obtain ⟨i, rfl⟩ := every j
    exact full i
  have keyInj : ∀ i j : Fin ms.length, b.key i = b.key j → i = j := fun i j equal => by
    refine Fin.ext ((List.Nodup.getElem_inj keys (hi := by simp only [List.length_map, i.isLt])
      (hj := by simp only [List.length_map, j.isLt])).mp ?_)
    simp only [List.getElem_map]
    exact equal
  rw [declared] at stepped
  have run_ : spl.run v new (Query.slotCursor b idx) before = .ok () done := stepped
  have minimum : spl.auth.minStack ≤ before.stackSp.toNat := by
    rw [low]
    have : 450 ≤ (STACK_MEM_HI - 40).toNat := by decide
    have : spl.auth.minStack ≤ 449 := by
      unfold SplAuthKind.minStack
      split
      all_goals decide
    omega
  have high : before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low]
    decide
  obtain ⟨made, grown, is_, -, wired⟩ := spl.recorded b idx full minimum high run_
  have one : done.cpiCalls = before.cpiCalls ++ [made] := grown
  have calls : post.cpiCalls = [made] := by rw [made_, one, silent]; rfl
  obtain ⟨allowed, sent⟩ := spl.run_ok_iff.mp run_
  rw [classic] at allowed
  have token : accKey before (b.slotPtr (idx spl.tokProg).val) = splTokenProgId := beq_iff_eq.mp allowed
  -- the slots
  have info : ∀ j : Fin ms.length, ACC_MEM_LO.toNat ≤ (b.slotPtr j.val).toNat ∧
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 := fun j => by
    have slot_ := b.slot_info (fullAt j)
    exact ⟨slot_.1, slot_.2.1⟩
  let dirty := slotsListN k fun i => idx ((h c.slot).targets i)
  have start := fun j => slot_of_start (dirty := dirty) bounds j (fullAt j) memory
  have length : ∀ j : Fin ms.length,
      before.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size := fun j =>
    (b.slot_hdr_info_of_unchanged (fullAt j) (b.hdr_unchanged_of_inDirtyDataSlots memory (fullAt j))).2.2.1
  have keyBefore : ∀ j : Fin ms.length, accKey before (b.slotPtr j.val) = b.key j := fun j =>
    (b.slot_hdr_info_of_unchanged (fullAt j) (b.hdr_unchanged_of_inDirtyDataSlots memory (fullAt j))).1
  have notDirty : ∀ i : Fin n, (∀ t, (h c.slot).targets t ≠ i) → idx i ∉ dirty := fun i free member => by
    obtain ⟨t, equal⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    exact free t (Fin.ext (by
      have := congrArg Fin.val equal
      exact this))
  have differ : idx spl.src ≠ idx spl.dst := fun equal => apart (Fin.ext (by
    have := congrArg Fin.val equal
    exact this))
  have disjoint : ∀ i j : Fin ms.length, i ≠ j → SlotDisjoint b i j := fun i j ne =>
    TxCommitFrame.slotDisjoint ne (fullAt i) (fullAt j)
  have mintSpan := info (idx spl.mint)
  have sizeOf (j : Fin ms.length) : (b.acct j).data.size < 2 ^ 64 := by
    have := (info j).2
    omega
  have lenNat (j : Fin ms.length) :
      (before.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size := by
    rw [length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (sizeOf j)]
  have inside : ∀ i : Fin n, (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64 := fun i => by
    have := (info (idx i)).2
    omega
  have srcRoom : (b.slotPtr (idx spl.src).val).toNat + 88 +
      (before.readU64 (b.slotPtr (idx spl.src).val + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 := by
    rw [lenNat]
    exact (info _).2
  have dstRoom : (b.slotPtr (idx spl.dst).val).toNat + 88 +
      (before.readU64 (b.slotPtr (idx spl.dst).val + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 := by
    rw [lenNat]
    exact (info _).2
  have mintRoom : (b.slotPtr (idx spl.mint).val).toNat + 170 < 2 ^ 64 := by
    have := (info (idx spl.mint)).2
    omega
  have keysApart : accKey before (b.slotPtr (idx spl.src).val) ≠ accKey before (b.slotPtr (idx spl.dst).val) := by
    rw [keyBefore, keyBefore]
    exact fun equal => differ (keyInj _ _ equal)
  have slotsApart : spansDisjoint (b.slotPtr (idx spl.src).val) 253 (b.slotPtr (idx spl.dst).val) 253 := by
    have := disjoint _ _ differ
    unfold SlotDisjoint at this
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h253 : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint
    omega
  have known : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 →
      before.cpiHandler mem inv = defaultCpiHandler mem inv := fun mem inv token_ op =>
    (handlerIs ▸ policy).1 mem inv (Or.inr ⟨token_, by
      rw [op]
      decide⟩)
  have own : ∀ j : Fin ms.length, OwnRecord before (b.slotPtr j.val) := fun j =>
    (OwnRecord.of_bundle b (fullAt j)).of_header (lensBefore.trans lens) (by have := (info j).2; omega)
      fun x from_ to_ _ => (b.hdr_unchanged_of_inDirtyDataSlots memory (fullAt j) x ⟨from_, to_⟩).symm
  -- what the token program changes, for both kinds of authority
  have effects : (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SplTransferFootprintGen (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val) x →
        done.mem x = before.mem x) ∧
      before.readU64 (b.slotPtr (idx spl.src).val + ABI.accDataLenOffset) = 165 ∧
      SplTransferLamports before done (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val)
        (spl.amount v new) := by
    unfold SplTransferCall.send at sent
    cases kind : spl.auth with
    | signer signer =>
      rw [kind] at sent
      dsimp only at sent
      have facts := tokenTransferChecked_general_ok_of_model (hCpi := before.cpiHandler) known rfl (by
        rw [low]
        decide) high (info _).1 (inside _) token (info _).1 srcRoom (info _).1 dstRoom (info _).1 mintRoom
        (info (idx signer)).1 (inside _) keysApart slotsApart (own _) (own _) (own _) sent
      exact ⟨facts.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        facts.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        facts.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | pda authority tag seedAcct bump =>
      rw [kind] at sent
      dsimp only at sent
      have seed := info (idx seedAcct)
      have at8 : (AccountView.keyPtr (b.slotPtr (idx seedAcct).val)).toNat =
          (b.slotPtr (idx seedAcct).val).toNat + 8 := keyPtr_toNat_of_lt (by omega)
      have facts := tokenTransferCheckedSigned_general_ok_spec_of_model (hCpi := before.cpiHandler) known rfl (by
        rw [low]
        decide) high (info _).1 (inside _) token (info _).1 srcRoom (info _).1 dstRoom (info _).1 mintRoom
        (info (idx authority)).1 (inside _) (hSeedLo := by
          change ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr (idx seedAcct).val)).toNat
          omega) (hSeedNW := by
          change (AccountView.keyPtr (b.slotPtr (idx seedAcct).val)).toNat + 32 < 2 ^ 64
          omega) keysApart slotsApart (own _) (own _) (own _) sent
      exact ⟨facts.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        facts.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        facts.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨footprint, srcLen, lamports⟩ := effects
  have srcSize : (b.acct (idx spl.src)).data.size = 165 := by
    have := congrArg UInt64.toNat srcLen
    rw [lenNat] at this
    exact this
  have native : before.readU32 (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 109) = 0 :=
    (clean_slot_u32 b (full _) (notDirty _ fun t => (clean t).1) memory (off := 109) (by omega)).trans plain
  have unmoved : done.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) =
        before.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ∧
      done.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) =
        before.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) := by
    have flow := lamports
    unfold SplTransferLamports TransferLamports at flow
    simp only [native, ↓reduceIte, Nat.add_zero] at flow
    exact ⟨UInt64.toNat_inj.mp flow.1, UInt64.toNat_inj.mp flow.2⟩
  -- every byte of a slot that the transfer leaves alone
  have frame : ∀ (j : Fin ms.length) (off : Nat), off < 88 + (b.acct j).data.size →
      (j = idx spl.src ∨ j = idx spl.dst → off < 72 ∨ 80 ≤ off) →
      (j = idx spl.src ∨ j = idx spl.dst → off < 152 ∨ 217 ≤ off) →
      done.mem (b.slotPtr j.val + UInt64.ofNat off) = before.mem (b.slotPtr j.val + UInt64.ofNat off) := by
    intro j off inside header data_
    have here := info j
    have at_off : (b.slotPtr j.val + UInt64.ofNat off).toNat = (b.slotPtr j.val).toNat + off :=
      add_ofNat_toNat_ext (by omega)
    refine footprint _ (by omega) fun hit => ?_
    have part : ∀ t : Fin n, (b.slotPtr (idx t).val).toNat + 88 + (b.acct (idx t)).data.size + 10240 < 2 ^ 64 ∧
        (AccountView.dataPtr (b.slotPtr (idx t).val) + 64).toNat = (b.slotPtr (idx t).val).toNat + 152 ∧
        (b.slotPtr (idx t).val + ABI.accLamportsOffset).toNat = (b.slotPtr (idx t).val).toNat + 72 := fun t => by
      have slot_ := (info (idx t)).2
      have at88 : (AccountView.dataPtr (b.slotPtr (idx t).val)).toNat = (b.slotPtr (idx t).val).toNat + 88 :=
        dataPtr_toNat_of_lt (by omega)
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      refine ⟨slot_, ?_, ?_⟩
      · rw [u64_add_toNat_noWrap (by omega), h64, at88]
      · rw [u64_add_toNat_noWrap (by omega), h72]
    have apartFrom : ∀ t : Fin n, j ≠ idx t → ∀ x, x < 217 ∨ x < 88 + (b.acct (idx t)).data.size →
        x ≤ 88 + (b.acct (idx t)).data.size + 10240 →
        (b.slotPtr j.val).toNat + off ≠ (b.slotPtr (idx t).val).toNat + x := fun t ne x small big => by
      have := disjoint _ _ ne
      unfold SlotDisjoint at this
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h65 : (65 : UInt64).toNat = 65 := rfl
    unfold SplTransferFootprintGen inSpan at hit
    rw [at_off] at hit
    obtain ⟨hS, hSd, hSl⟩ := part spl.src
    obtain ⟨hD, hDd, hDl⟩ := part spl.dst
    rw [hSd, hDd, hSl, hDl, h8, h65] at hit
    by_cases isSrc : j = idx spl.src
    · have h1 := header (Or.inl isSrc)
      have h2 := data_ (Or.inl isSrc)
      have notDst : j ≠ idx spl.dst := isSrc ▸ differ
      have at_ := apartFrom spl.dst notDst
      have same_ : (b.slotPtr j.val).toNat = (b.slotPtr (idx spl.src).val).toNat := by rw [isSrc]
      rcases hit with hit | hit | hit | hit
      · omega
      · exact at_ ((b.slotPtr j.val).toNat + off - (b.slotPtr (idx spl.dst).val).toNat) (by omega) (by omega)
          (by omega)
      · omega
      · exact at_ ((b.slotPtr j.val).toNat + off - (b.slotPtr (idx spl.dst).val).toNat) (by omega) (by omega)
          (by omega)
    · have at_ := apartFrom spl.src isSrc
      by_cases isDst : j = idx spl.dst
      · have h1 := header (Or.inr isDst)
        have h2 := data_ (Or.inr isDst)
        have same_ : (b.slotPtr j.val).toNat = (b.slotPtr (idx spl.dst).val).toNat := by rw [isDst]
        rcases hit with hit | hit | hit | hit
        · exact at_ ((b.slotPtr j.val).toNat + off - (b.slotPtr (idx spl.src).val).toNat) (by omega)
            (by omega) (by omega)
        · omega
        · exact at_ ((b.slotPtr j.val).toNat + off - (b.slotPtr (idx spl.src).val).toNat) (by omega)
            (by omega) (by omega)
        · omega
      · have atD := apartFrom spl.dst isDst
        have dstSize : 0 ≤ (b.acct (idx spl.dst)).data.size := Nat.zero_le _
        rcases hit with hit | hit | hit | hit
        · exact at_ ((b.slotPtr j.val).toNat + off - (b.slotPtr (idx spl.src).val).toNat) (by omega) (by omega)
            (by omega)
        · exact atD ((b.slotPtr j.val).toNat + off - (b.slotPtr (idx spl.dst).val).toNat) (by omega) (by omega)
            (by omega)
        · exact at_ ((b.slotPtr j.val).toNat + off - (b.slotPtr (idx spl.src).val).toNat) (by omega) (by omega)
            (by omega)
        · exact atD ((b.slotPtr j.val).toNat + off - (b.slotPtr (idx spl.dst).val).toNat) (by omega) (by omega)
            (by omega)
  have piece : ∀ (j : Fin ms.length) (p : Ptr) (off m : Nat), p.toNat = (b.slotPtr j.val).toNat + off →
      off + m ≤ 88 + (b.acct j).data.size →
      (j = idx spl.src ∨ j = idx spl.dst → off + m ≤ 72 ∨ 80 ≤ off) →
      (j = idx spl.src ∨ j = idx spl.dst → off + m ≤ 152 ∨ 217 ≤ off) →
      ∀ t, t < m → done.mem (p + UInt64.ofNat t) = before.mem (p + UInt64.ofNat t) := by
    intro j p off m at_ inside header data_ t within
    have here := info j
    have step : p + UInt64.ofNat t = b.slotPtr j.val + UInt64.ofNat (off + t) := UInt64.toNat_inj.mp (by
      rw [add_ofNat_toNat_ext (by omega), add_ofNat_toNat_ext (by omega), at_]
      omega)
    rw [step]
    exact frame j (off + t) (by omega) (fun w => by have := header w; omega) (fun w => by have := data_ w; omega)
  have shown : ∀ j : Fin ms.length,
      let p := b.slotPtr j.val
      let x := cpiSnapshot before.mem (expectedCpiInfo before 0 p)
      let y := cpiSnapshot post.mem (expectedCpiInfo before 0 p)
      y.key = x.key ∧ y.owner = x.owner ∧ y.lamports = x.lamports ∧ y.data.length = x.data.length ∧
        (j ≠ idx spl.src → j ≠ idx spl.dst → y.data = x.data) ∧
        post.readU64 (p + ABI.accDataLenOffset) = before.readU64 (p + ABI.accDataLenOffset) := by
    intro j p x y
    have here : ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 := info j
    have at8 : (AccountView.keyPtr p).toNat = p.toNat + 8 := keyPtr_toNat_of_lt (by omega)
    have at40 : (AccountView.ownerPtr p).toNat = p.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
    have at88 : (AccountView.dataPtr p).toNat = p.toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have at72 : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := by
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      rw [u64_add_toNat_noWrap (by omega), h72]
    have at80 : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := by
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), h80]
    have word : ∀ (q : Ptr) (off : Nat), q.toNat = p.toNat + off → off + 8 ≤ 88 →
        (∀ t, t < 8 → done.mem (q + UInt64.ofNat t) = before.mem (q + UInt64.ofNat t)) →
        memReadU64 done.mem q = memReadU64 before.mem q := fun q off at_ _ bytes => by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact SplTokenSpecs.memReadU64_eq_of_span (by omega) fun z inside => by
        have eq : z = q + UInt64.ofNat (z.toNat - q.toNat) := UInt64.toNat_inj.mp (by
          have := inside.1
          have := inside.2
          have := z.toNat_lt
          rw [add_ofNat_toNat_ext (by omega)]
          omega)
        rw [eq]
        exact bytes _ (by
          have := inside.1
          have := inside.2
          omega)
    have len80 : memReadU64 done.mem (p + ABI.accDataLenOffset) = memReadU64 before.mem (p + ABI.accDataLenOffset) :=
      word _ 80 at80 (by omega) (piece j _ 80 8 at80 (by omega) (fun _ => Or.inr (by omega))
        fun _ => Or.inl (by omega))
    have lam : memReadU64 done.mem (p + ABI.accLamportsOffset) =
        memReadU64 before.mem (p + ABI.accLamportsOffset) := by
      by_cases isSrc : j = idx spl.src
      · subst isSrc
        exact unmoved.1
      by_cases isDst : j = idx spl.dst
      · subst isDst
        exact unmoved.2
      exact word _ 72 at72 (by omega) (piece j _ 72 8 at72 (by omega)
        (fun w => absurd w (not_or.mpr ⟨isSrc, isDst⟩)) fun w => absurd w (not_or.mpr ⟨isSrc, isDst⟩))
    have keyBytes : memReadBytes done.mem (AccountView.keyPtr p) 32 =
        memReadBytes before.mem (AccountView.keyPtr p) 32 :=
      memReadBytes_congr_ext (by omega) (piece j _ 8 32 at8 (by omega) (fun _ => Or.inl (by omega))
        fun _ => Or.inl (by omega))
    have ownerBytes : memReadBytes done.mem (AccountView.ownerPtr p) 32 =
        memReadBytes before.mem (AccountView.ownerPtr p) 32 :=
      memReadBytes_congr_ext (by omega) (piece j _ 40 32 at40 (by omega) (fun _ => Or.inl (by omega))
        fun _ => Or.inl (by omega))
    refine ⟨?_, ?_, ?_, ?_, fun notSrc notDst => ?_, ?_⟩
    · change memReadBytes post.mem _ 32 = memReadBytes before.mem _ 32
      rw [sameMem]
      exact keyBytes
    · change memReadBytes post.mem _ 32 = memReadBytes before.mem _ 32
      rw [sameMem]
      exact ownerBytes
    · change memReadU64 post.mem _ = memReadU64 before.mem _
      rw [sameMem]
      exact lam
    · change (memReadBytes post.mem _ _).length = (memReadBytes before.mem _ _).length
      rw [Handler.bytes_ofFn, Handler.bytes_ofFn, List.length_ofFn, List.length_ofFn]
    · change memReadBytes post.mem (AccountView.dataPtr p) (before.readU64 (p + ABI.accDataLenOffset)).toNat =
        memReadBytes before.mem (AccountView.dataPtr p) (before.readU64 (p + ABI.accDataLenOffset)).toNat
      rw [sameMem, lenNat]
      exact memReadBytes_congr_ext (by omega) (piece j _ 88 _ at88 (by omega)
        (fun w => absurd w (not_or.mpr ⟨notSrc, notDst⟩)) fun w => absurd w (not_or.mpr ⟨notSrc, notDst⟩))
    · change memReadU64 post.mem _ = memReadU64 before.mem _
      rw [sameMem]
      exact len80
  -- the record of the call
  have inViews : ∀ a ∈ [b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val, b.slotPtr (idx spl.dst).val,
      b.slotPtr (idx spl.authAcct).val], ∃ j : Fin ms.length, a = b.slotPtr j.val := fun a member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl⟩
  obtain ⟨umem, ends⟩ := ends_of_wired wired high
    (fun a member => by
      obtain ⟨j, rfl⟩ := inViews a member
      rw [lenNat]
      exact info j)
    (fun a member a' member' => by
      obtain ⟨i, rfl⟩ := inViews a member
      obtain ⟨j, rfl⟩ := inViews a' member'
      by_cases same_ : i = j
      · exact Or.inl (by rw [same_])
      · have apart_ := disjoint i j same_
        unfold SlotDisjoint at apart_
        have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rw [hMax] at apart_
        rw [lenNat, lenNat]
        exact Or.inr apart_) one
    (fun e listed => by
      have window : ∀ j : Fin ms.length, CpiInvokeAuto.AccWindow (b.slotPtr j.val) := fun j => by
        have far : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have := info j
        exact ⟨by omega, by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl
      all_goals exact window _)
    (fun a member => by
      obtain ⟨j, rfl⟩ := inViews a member
      exact own j)
    (spl.lens_run run_)
  have asBefore : ∀ j : Fin ms.length, cpiSnapshot umem (expectedCpiInfo before 0 (b.slotPtr j.val)) =
      cpiSnapshot before.mem (expectedCpiInfo before 0 (b.slotPtr j.val)) := fun j => by
    have here := info j
    have at8 : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    have at40 : (AccountView.ownerPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 40 :=
      ownerPtr_toNat_of_lt (by omega)
    have at88 : (AccountView.dataPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    have at72 : (b.slotPtr j.val + ABI.accLamportsOffset).toNat = (b.slotPtr j.val).toNat + 72 := by
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      rw [u64_add_toNat_noWrap (by omega), h72]
    have read : ∀ (q : Ptr) (m : Nat), ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + m < 2 ^ 64 →
        memReadBytes umem q m = memReadBytes before.mem q m := fun q m far fit =>
      memReadBytes_congr_ext fit fun t within => ends.same _ (by
        rw [add_ofNat_toNat_ext (by omega)]
        omega)
    have word : memReadU64 umem (b.slotPtr j.val + ABI.accLamportsOffset) =
        memReadU64 before.mem (b.slotPtr j.val + ABI.accLamportsOffset) :=
      SplTokenSpecs.memReadU64_eq_of_span (by omega) fun z inside => ends.same z (by
        have := inside.1
        omega)
    unfold cpiSnapshot expectedCpiInfo
    dsimp only
    rw [read _ 32 (by omega) (by omega), read _ 32 (by omega) (by omega), word,
      read _ _ (by omega) (by rw [lenNat]; omega)]
  have named : ∀ j : Fin ms.length,
      (cpiSnapshot before.mem (expectedCpiInfo before 0 (b.slotPtr j.val))).key = pubkeyToBytes (b.key j) :=
    fun j => (start j).1
  have elsewhere : ∀ call ∈ post.cpiCalls, call.program ≠ pubkeyToBytes caller := fun call listed => by
    rw [calls, List.mem_singleton] at listed
    subst listed
    rw [is_.1, token]
    exact fun equal => other (pubkeyToBytes_injective equal).symm
  refine ⟨fun m member => ?_, elsewhere⟩
  intro old new'
  obtain ⟨j', inside, rfl⟩ := List.mem_iff_getElem.mp member
  let j : Fin ms.length := ⟨j', inside⟩
  have keyIs : b.key j = (ms[j']).key := rfl
  have keyOfAcct : (b.acct j).key = b.key j := by
    change (c.acctOrEmpty (b.key j)).key = b.key j
    unfold Chain.acctOrEmpty
    cases found : c.accts (b.key j) with
    | none => rfl
    | some a => exact c.keysConsistent _ a found
  obtain ⟨xKey, xLamports, xOwner, xLength, xData⟩ := start j
  obtain ⟨yKey, yOwner, yLamports, yLength, yData, yLen⟩ := shown j
  have new_ : new' = cpiSnapshot post.mem (expectedCpiInfo before 0 (b.slotPtr j.val)) :=
    opened_reads bounds keys j (yKey.trans xKey) yLen
  have oldLength : old.data.length = (b.acct j).data.size := by
    change (b.acct j).data.data.toList.length = _
    rw [Array.length_toList]
    rfl
  refine ⟨?_, by rw [new_, yLength, xLength, oldLength],
    by rw [new_, yLamports, xLamports]; rfl⟩
  have oldKey : old.key = pubkeyToBytes (b.key j) := congrArg pubkeyToBytes keyOfAcct
  have changed : OwnChange pid (ms[j']).isWritable old
      (cpiSnapshot before.mem (expectedCpiInfo before 0 (b.slotPtr j.val))) := by
    by_cases target : j ∈ dirty
    · obtain ⟨t, equal⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp target
      have keyT : b.key j = (trailingInputs c ms sg ix pid idx n).key ((h c.slot).targets t) :=
        equal ▸ (at_ _).2
      have owned : (b.acct j).owner = pid := by
        have := wrote.owned _ (List.mem_ofFn.mpr ⟨t, rfl⟩)
        change (c.acctOrEmpty (b.key j)).owner = pid
        rw [keyT]
        exact this
      have writable : (ms[j']).isWritable = true := by
        have flag : metaIsWritable ms (b.key j) = true := by
          rw [keyT, ← saw.writable]
          exact writes_ t
        obtain ⟨m', among, hit⟩ := List.any_eq_true.mp flag
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        obtain ⟨j'', inside', rfl⟩ := List.mem_iff_getElem.mp among
        have equal' : (⟨j'', inside'⟩ : Fin ms.length) = j := keyInj _ _ hit.1
        have : j'' = j' := congrArg Fin.val equal'
        subst this
        exact hit.2
      have ownerIs : old.owner = pubkeyToBytes pid := congrArg pubkeyToBytes owned
      have ownerSame : (cpiSnapshot before.mem (expectedCpiInfo before 0 (b.slotPtr j.val))).owner = old.owner :=
        xOwner
      exact ⟨fun read => absurd (writable.symm.trans read) (by decide), fun foreign => absurd ownerIs foreign,
        fun moved => absurd ownerSame moved⟩
    · have : cpiSnapshot before.mem (expectedCpiInfo before 0 (b.slotPtr j.val)) = old :=
        snapshot_eq (xKey.trans oldKey.symm) xLamports xOwner (xData target)
      rw [this]
      exact ownChange_refl ..
  rw [calls]
  have same_ : ∀ (i : Fin ms.length), pubkeyToBytes (b.key i) = pubkeyToBytes (ms[j']).key → i = j := fun i equal =>
    keyInj _ _ (pubkeyToBytes_injective equal)
  have found : ∀ x ∈ made.sent, (x.key == pubkeyToBytes (ms[j']).key) = true →
      x = cpiSnapshot before.mem (expectedCpiInfo before 0 (b.slotPtr j.val)) := fun x member_ hit => by
    obtain ⟨a, among, rfl⟩ := ends.sent x member_
    obtain ⟨i, rfl⟩ := inViews a among
    rw [asBefore] at hit ⊢
    rw [named, beq_iff_eq] at hit
    rw [same_ i hit]
  have kept : ∀ i : Fin ms.length, accountAfter before done (b.slotPtr i.val) =
      cpiSnapshot post.mem (expectedCpiInfo before 0 (b.slotPtr i.val)) := fun i => by
    unfold accountAfter
    rw [← memReadU64_eq_readU64, ← sameMem, memReadU64_eq_readU64, (shown i).2.2.2.2.2]
    rfl
  have back : ∀ x ∈ made.returned, (x.key == pubkeyToBytes (ms[j']).key) = true → x = new' := fun x member_ hit => by
    obtain ⟨a, among, rfl⟩ := ends.returned x member_
    obtain ⟨i, rfl⟩ := inViews a among
    rw [kept] at hit ⊢
    rw [(shown i).1, named, beq_iff_eq] at hit
    rw [same_ i hit, new_]
  unfold OwnChanges
  split
  · next x y sentIs backIs =>
    have x_ := found x (List.mem_of_find?_eq_some sentIs) (List.find?_some sentIs :)
    have y_ := back y (List.mem_of_find?_eq_some backIs) (List.find?_some backIs :)
    refine ⟨x_ ▸ changed, ?_⟩
    rw [y_]
    exact ownChange_refl ..
  · next absent =>
    have untouched : ∀ t ∈ [spl.src, spl.dst], j ≠ idx t := fun t isEnd equal => by
      have entry_ : (b.slotPtr (idx t).val, (1 : UInt8), (0 : UInt8)) ∈
          [(b.slotPtr (idx spl.src).val, (1 : UInt8), (0 : UInt8)), (b.slotPtr (idx spl.mint).val, 0, 0),
            (b.slotPtr (idx spl.dst).val, 1, 0), (b.slotPtr (idx spl.authAcct).val, 0, 1)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at isEnd ⊢
        rcases isEnd with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      have view_ : b.slotPtr (idx t).val ∈ [b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val,
          b.slotPtr (idx spl.dst).val, b.slotPtr (idx spl.authAcct).val] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at isEnd ⊢
        rcases isEnd with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      obtain ⟨a, among, keyA, sentIn, backIn⟩ := ends.writable _ entry_ (show (1 : UInt8) ≠ 0 by decide) view_
      obtain ⟨i, rfl⟩ := inViews a among
      have key_ : pubkeyToBytes (b.key i) = pubkeyToBytes (ms[j']).key := by
        have left := (congrArg CpiAccountSnapshot.key (asBefore i)).trans (named i)
        have right := (congrArg CpiAccountSnapshot.key (asBefore (idx t))).trans (named (idx t))
        refine left.symm.trans (keyA.trans (right.trans ?_))
        rw [← equal]
        rfl
      have i_ := same_ i key_
      have isSome : ∀ (l : List CpiAccountSnapshot) (x : CpiAccountSnapshot), x ∈ l →
          x.key = pubkeyToBytes (ms[j']).key →
          (l.find? (·.key == pubkeyToBytes (ms[j']).key)).isSome = true := fun l x among_ hit =>
        List.find?_isSome.mpr ⟨x, among_, beq_iff_eq.mpr hit⟩
      obtain ⟨x, sentIs⟩ := Option.isSome_iff_exists.mp (isSome _ _ sentIn (by
        rw [asBefore, named, i_]
        rfl))
      obtain ⟨y, backIs⟩ := Option.isSome_iff_exists.mp (isSome _ _ backIn (by
        rw [kept, (shown i).1, named, i_]
        rfl))
      exact absent x y sentIs backIs
    have notSrc := untouched spl.src List.mem_cons_self
    have notDst := untouched spl.dst (List.mem_cons_of_mem _ List.mem_cons_self)
    have : new' = cpiSnapshot before.mem (expectedCpiInfo before 0 (b.slotPtr j.val)) := by
      rw [new_]
      exact snapshot_eq yKey yLamports yOwner (yData notSrc notDst)
    rw [this]
    exact changed

/-- `Runs` for such a handler: all that is left to prove about its code is that the instruction succeeds, whatever
the model says of the calls it does not describe. `Runs`'s account rules then hold by `rules_of_transfer`. -/
theorem runs_of_transfer {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spl : SplTransferCall (Fin n) α β} (declared : ∀ a slot new p, (h c.slot).after a slot new p = spl.run a new p)
    (classic : spl.programs = .classic) (apart : spl.src ≠ spl.dst)
    (clean : ∀ i, (h c.slot).targets i ≠ spl.src ∧ (h c.slot).targets i ≠ spl.dst)
    {accounts : List (Pubkey × Bool × Bool)} (whole : accounts.length = n)
    (plain : (c.acctOrEmpty (accounts[spl.src.val]'(whole.symm ▸ spl.src.isLt)).1).splIsNative = 0)
    {caller : Pubkey} (other : caller ≠ splTokenProgId) {dupErr : UInt64} {data : List UInt8}
    (dataIs : ix.data.toList = data) (signers : ∀ key, key ∈ sg ↔ ∃ w, (key, w, true) ∈ accounts)
    (unique : (accounts.map (·.1)).Nodup) (bounds : AgaveTxBounds c (metasOf accounts) sg ix)
    (succeeds : ∀ inner linked returns, CpiPolicyNested pid inner → PinnedUnlinked linked →
      ∃ post, Handler.entry h getClockSlot dupErr ACC_MEM_LO
        { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    Runs caller pid (Handler.entry h getClockSlot dupErr) data accounts c := by
  refine ⟨sg, ix, dataIs, signers, unique, bounds, fun inner linked returns policy unlinked => ?_⟩
  obtain ⟨post, run⟩ := succeeds inner linked returns policy unlinked
  have listed : (metasOf accounts).length = n := by
    rw [metasOf, List.length_map]
    exact whole
  have native : (c.acctOrEmpty ((metasOf accounts)[spl.src.val]'(listed.symm ▸ spl.src.isLt)).key).splIsNative =
      0 := by
    simp only [metasOf, List.getElem_map]
    exact plain
  obtain ⟨each, elsewhere⟩ := rules_of_transfer h safe bound declared classic listed apart clean native other
    bounds (st := { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns }) policy rfl rfl rfl rfl rfl run fits
  have account : ∀ a ∈ accounts, ({ key := a.1, isWritable := a.2.1 } : TxAccMeta) ∈ metasOf accounts :=
    fun _ member => List.mem_map_of_mem member
  refine ⟨post, run, fun a member => ?_, ?_, elsewhere⟩
  · exact ⟨(each _ (account a member)).1, (each _ (account a member)).2.1⟩
  · exact congrArg List.sum (List.map_congr_left fun a member => congrArg UInt64.toNat (each _ (account a member)).2.2)

/-- `Runs` for an instruction that makes no call and changes data only: of each account that was passed it left the
data as it was, or the account was passed writable and is the program's own. All that is read off the memory after the
run: outside the accounts' data it is as serialized. -/
theorem runs_of_data {entry : Ptr → SolanaM Unit} {accounts : List (Pubkey × Bool × Bool)} (caller : Pubkey)
    {data : List UInt8} (dataIs : ix.data.toList = data) (signers : ∀ key, key ∈ sg ↔ ∃ w, (key, w, true) ∈ accounts)
    (unique : (accounts.map (·.1)).Nodup) (bounds : AgaveTxBounds c (metasOf accounts) sg ix)
    (succeeds : ∀ inner linked returns, CpiPolicyNested pid inner → PinnedUnlinked linked →
      let b := canonical (ix := ix) (sg := sg) bounds pid
      ∃ post, entry ACC_MEM_LO { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post ∧
        post.cpiCalls = [] ∧
        MemStackOr b.sPre post
          (b.inDirtyDataSlots ((List.finRange (metasOf accounts).length).map Fin.val)) ∧
        ∀ j : Fin (metasOf accounts).length,
          ((metasOf accounts)[j.val]).isWritable = true ∧ (b.acct j).owner = pid ∨
            readByteArray post (b.dataPtr j) (b.acct j).data.size = (b.acct j).data) :
    Runs caller pid entry data accounts c := by
  refine ⟨sg, ix, dataIs, signers, unique, bounds, fun inner linked returns policy unlinked => ?_⟩
  obtain ⟨post, run, calls, memory, kept⟩ := succeeds inner linked returns policy unlinked
  refine ⟨post, run, ?_⟩
  let ms := metasOf accounts
  let b := canonical (ix := ix) (sg := sg) bounds pid
  have keys : (ms.map TxAccMeta.key).Nodup := by
    simp only [ms, metasOf, List.map_map]
    exact unique
  have full : ∀ j : Fin ms.length, b.nonDup j = true := fun j =>
    (⟨bounds, by rw [List.take_length]; exact keys⟩ :
      StrictInput.Prefix ms.length c ms sg ix pid).full j j.isLt
  have each : ∀ m ∈ ms,
      let old := CpiAccountSnapshot.of (c.acctOrEmpty m.key)
      let new := CpiAccountSnapshot.of ((commitIx c (opened ms) sg post).acctOrEmpty m.key)
      OwnChange pid m.isWritable old new ∧ new.data.length = old.data.length ∧ new.lamports = old.lamports := by
    intro m member old new'
    obtain ⟨j', inside, rfl⟩ := List.mem_iff_getElem.mp member
    let j : Fin ms.length := ⟨j', inside⟩
    have keyOfAcct : (b.acct j).key = b.key j := by
      change (c.acctOrEmpty (b.key j)).key = b.key j
      unfold Chain.acctOrEmpty
      cases found : c.accts (b.key j) with
      | none => rfl
      | some a => exact c.keysConsistent _ a found
    obtain ⟨xKey, xLamports, xOwner, xLength, -⟩ := slot_of_start bounds j (full j) memory
    have new_ : new' = cpiSnapshot post.mem (expectedCpiInfo post 0 (b.slotPtr j.val)) :=
      opened_reads bounds keys j xKey rfl
    have oldLength : old.data.length = (b.acct j).data.size := by
      change (b.acct j).data.data.toList.length = _
      rw [Array.length_toList]
      rfl
    refine ⟨?_, by rw [new_, xLength, oldLength], by rw [new_, xLamports]; rfl⟩
    have oldKey : old.key = pubkeyToBytes (b.key j) := congrArg pubkeyToBytes keyOfAcct
    rw [new_]
    rcases kept j with ⟨writable, owned⟩ | same
    · have ownerIs : old.owner = pubkeyToBytes pid := congrArg pubkeyToBytes owned
      exact ⟨fun read => absurd (writable.symm.trans read) (by decide), fun foreign => absurd ownerIs foreign,
        fun moved => absurd xOwner moved⟩
    · have length : (post.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size := by
        refine Eq.trans ?_ xLength
        change _ = (memReadBytes post.mem _ _).length
        rw [Handler.bytes_ofFn, List.length_ofFn]
        rfl
      have xData : (cpiSnapshot post.mem (expectedCpiInfo post 0 (b.slotPtr j.val))).data =
          (b.acct j).data.data.toList := by
        change memReadBytes post.mem (b.dataPtr j)
          (post.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = _
        rw [length]
        refine Handler.bytes_of_read _ _ _ fun off small => ?_
        have at_ := byteArrayRead_readByteArray post (b.dataPtr j) (b.acct j).data.size off small
        rw [same] at at_
        exact at_.symm
      have : cpiSnapshot post.mem (expectedCpiInfo post 0 (b.slotPtr j.val)) = old :=
        snapshot_eq (xKey.trans oldKey.symm) xLamports xOwner xData
      rw [this]
      exact ownChange_refl ..
  have account : ∀ a ∈ accounts, ({ key := a.1, isWritable := a.2.1 } : TxAccMeta) ∈ ms :=
    fun _ member => List.mem_map_of_mem member
  refine ⟨fun a member => ?_, ?_, ?_⟩
  · rw [calls]
    exact ⟨(each _ (account a member)).1, (each _ (account a member)).2.1⟩
  · exact congrArg List.sum (List.map_congr_left fun a member => congrArg UInt64.toNat (each _ (account a member)).2.2)
  · rw [calls]
    exact fun _ listed => nomatch listed

/-- `Runs` for a declared handler that makes no call: it is enough that the instruction succeeds, whatever `inner`
does. It writes data of accounts of its own program that were passed writable, so every other account stays as it was,
and no account changes its length or its lamports. `whole`: every account that is passed is one of the handler's. -/
theorem runs_of_quiet {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (quiet : ∀ a slot new p, (h c.slot).after a slot new p = Pure.pure ())
    {accounts : List (Pubkey × Bool × Bool)} (whole : accounts.length = n)
    (caller : Pubkey) {dupErr : UInt64} {data : List UInt8}
    (dataIs : ix.data.toList = data) (signers : ∀ key, key ∈ sg ↔ ∃ w, (key, w, true) ∈ accounts)
    (unique : (accounts.map (·.1)).Nodup) (bounds : AgaveTxBounds c (metasOf accounts) sg ix)
    (succeeds : ∀ inner linked returns, CpiPolicyNested pid inner → PinnedUnlinked linked →
      ∃ post, Handler.entry h getClockSlot dupErr ACC_MEM_LO
        { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    Runs caller pid (Handler.entry h getClockSlot dupErr) data accounts c := by
  refine runs_of_data caller dataIs signers unique bounds fun inner linked returns policy unlinked => ?_
  obtain ⟨post, run⟩ := succeeds inner linked returns policy unlinked
  obtain ⟨count, v, new, b, before, done, -, saw, -, -, -, -, at_, memory, -, -, silent, -, -, -, -, -, wrote,
    stepped, -, made_, writes_, -, is, -, sameMem, -⟩ :=
    Handler.ran_from h safe bound (st := { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns }) bounds rfl rfl rfl rfl run fits
  subst is
  rw [quiet] at stepped
  obtain rfl : before = done := by
    simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq, true_and] at stepped
    exact stepped
  have calls : post.cpiCalls = [] := made_.trans silent
  let ms := metasOf accounts
  let b := canonical (ix := ix) (sg := sg) bounds pid
  have keys : (ms.map TxAccMeta.key).Nodup := by
    simp only [ms, metasOf, List.map_map]
    exact unique
  have listed : ms.length = n := by
    simp only [ms, metasOf, List.length_map]
    exact whole
  have full : ∀ j : Fin ms.length, b.nonDup j = true := fun j =>
    (at_ ⟨j.val, listed ▸ j.isLt⟩).1
  have keyInj : ∀ i j : Fin ms.length, b.key i = b.key j → i = j := fun i j equal => by
    refine Fin.ext ((List.Nodup.getElem_inj keys (hi := by simp only [List.length_map, i.isLt])
      (hj := by simp only [List.length_map, j.isLt])).mp ?_)
    simp only [List.getElem_map]
    exact equal
  have memory' : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre post
      ((canonical (ix := ix) (sg := sg) bounds pid).inDirtyDataSlots
        ((List.finRange ms.length).map Fin.val)) := by
    intro a outside
    rw [sameMem]
    refine memory a fun near => outside (near.imp id fun inside => ?_)
    obtain ⟨i, -, unique_, span⟩ := inside
    exact ⟨i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, unique_, span⟩
  refine ⟨post, run, calls, memory', fun j => ?_⟩
  by_cases target : j ∈ slotsListN k fun i => prefixIndex n count ((h c.slot).targets i)
  · obtain ⟨t, equal⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp target
    have keyT := equal ▸ (at_ ((h c.slot).targets t)).2
    have owned : (b.acct j).owner = pid := by
      have := wrote.owned _ (List.mem_ofFn.mpr ⟨t, rfl⟩)
      change (c.acctOrEmpty (b.key j)).owner = pid
      rw [keyT]
      exact this
    have writable : (ms[j.val]).isWritable = true := by
      have flag : metaIsWritable ms (b.key j) = true := by
        rw [keyT, ← saw.writable]
        exact writes_ t
      obtain ⟨m', among, hit⟩ := List.any_eq_true.mp flag
      simp only [Bool.and_eq_true, beq_iff_eq] at hit
      obtain ⟨j'', inside', rfl⟩ := List.mem_iff_getElem.mp among
      have equal' : (⟨j'', inside'⟩ : Fin ms.length) = j := keyInj _ _ hit.1
      have : j'' = j.val := congrArg Fin.val equal'
      subst this
      exact hit.2
    exact .inl ⟨writable, owned⟩
  · have same := clean_slot_mem_eq b (full j) target memory
    refine .inr (byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun off small => ?_)
    rw [readByteArray_size] at small
    rw [byteArrayRead_readByteArray _ _ _ _ small, sameMem]
    exact same off small

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedCpiHandler.runs_of_transfer"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedCpiHandler.runs_of_quiet"

end LeanSVM.Verify.VerifiedCpiHandler
