import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.DslSplForwardBridge
import LeanSVM.Verify.DslSplForwardCall
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.TransactionStepCpi

/-!
# What `SplTransferCall.run` did to the chain (`lean-svm#206`)

`SplTransferCall.transferred` is about the call, whatever handler it is in: the handler wrote its own accounts, made
the call, and then left the accounts alone. From the successful `run` it gives what `commitIx` holds afterwards.

With the classic SPL Token program the amounts are stated. With Token-2022 nothing is promised: to the policy of
`EntryStep` it is a program like any other, so not even the balances are known. A promise about amounts takes
`programs := .classic`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.DslSplForward

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The account that a serialized slot commits. -/
theorem commit_slot (b : TxSlotBundle c ms sg ix pid ms.length) {i : Fin ms.length}
    (full : b.nonDup i = true) (writable : metaIsWritable ms (b.key i) = true) (t : SvmState) :
    (commitIx c ms sg t).acctOrEmpty (b.key i) =
      readChainAcctFromSlot t (b.key i) (b.slotPtr i.val) (b.acct i).executable := by
  have written := commitIx_slot (c := c) (ms := ms) (sg := sg) t (b.key i) writable
    (readChainAcctFromSlot t (b.key i) (b.slotPtr i.val) (b.acct i).executable) fun j hj key nodup => by
      have same : j = i.val := Classical.byContradiction fun ne =>
        absurd key (txAccSpecs_nonDup_key_ne c ms sg hj i.isLt ne nodup (b.hNonDup i full))
      subst same
      rfl
  unfold Chain.acctOrEmpty
  rw [written]

/-- An address in data byte `j` of the slot `i`. -/
private theorem data_addr (b : TxSlotBundle c ms sg ix pid ms.length) {i : Fin ms.length} (full : b.nonDup i = true)
    (size : (b.acct i).data.size = 165) {j : Nat} (small : j < 165) :
    (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat j).toNat = (b.slotPtr i.val).toNat + 88 + j ∧
    ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat := by
  have info := b.slot_info full
  have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have wide : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 := info.2.1
  have data := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  exact ⟨(u64_add_ofNat_toNat_noWrap (by omega)).trans (congrArg (· + j) data), info.1⟩

/-- What the committed source or destination holds, in terms of the state after the call. -/
private structure Read (b : TxSlotBundle c ms sg ix pid ms.length) (i : Fin ms.length) (post : SvmState)
    (a : ChainAcct) : Prop where
  owner : a.owner = accOwner post (b.slotPtr i.val)
  lamports : a.lamports = post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)
  size : a.data.size = 165
  byte : ∀ j, j < 165 → byteArrayRead a.data j = post.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat j)
  amount : a.splAmount = splBalance post (b.slotPtr i.val)

private theorem read_of_commit (b : TxSlotBundle c ms sg ix pid ms.length) {i : Fin ms.length}
    (full : b.nonDup i = true) (writable : metaIsWritable ms (b.key i) = true) (size : (b.acct i).data.size = 165)
    {post final : SvmState} (after : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → final.mem x = post.mem x)
    (len : post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
    Read b i post ((commitIx c ms sg final).acctOrEmpty (b.key i)) := by
  have info := b.slot_info full
  have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have wide : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 := info.2.1
  have low : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat := info.1
  have at8 (k : UInt64) (small : k.toNat ≤ 88) : (b.slotPtr i.val + k).toNat = (b.slotPtr i.val).toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have data := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have key32 := at8 40 (by decide)
  have lam := at8 ABI.accLamportsOffset (by decide)
  have dlen := at8 ABI.accDataLenOffset (by decide)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have n80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have word (p : Ptr) (high : ACC_MEM_LO.toNat ≤ p.toNat) (fit : p.toNat + 8 ≤ 2 ^ 64) :
      final.readU64 p = post.readU64 p :=
    readU64_eq_of_mem_agree fit fun x hx => after x (Nat.le_trans high hx.1)
  have len' : final.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165 :=
    (word _ (by omega) (by omega)).trans len
  have eq : (commitIx c ms sg final).acctOrEmpty (b.key i) =
      { key := b.key i, owner := readPubkey final (AccountView.ownerPtr (b.slotPtr i.val)),
        lamports := final.readU64 (b.slotPtr i.val + ABI.accLamportsOffset),
        data := readByteArray final (AccountView.dataPtr (b.slotPtr i.val)) 165,
        executable := (b.acct i).executable } := by
    rw [commit_slot b full writable]
    unfold readChainAcctFromSlot
    rw [len']
    rfl
  have bytes (j : Nat) (small : j < 165) :
      byteArrayRead (readByteArray final (AccountView.dataPtr (b.slotPtr i.val)) 165) j =
        post.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat j) := by
    rw [byteArrayRead_readByteArray _ _ _ _ small]
    have here := (data_addr b full size small).1
    exact after _ (by omega)
  rw [eq]
  refine ⟨?_, word _ (by omega) (by omega), readByteArray_size .., bytes, ?_⟩
  · refine readPubkey_eq_of_memEqRange (by
      change (b.slotPtr i.val + 40).toNat + 32 ≤ 2 ^ 64
      omega) fun x hx => after x ?_
    have := hx.1
    change (b.slotPtr i.val + 40).toNat ≤ x.toNat at this
    omega
  · unfold ChainAcct.splAmount splBalance
    rw [byteArrayReadU64_readByteArray _ _ _ _ (by omega) (by omega)]
    have here := (data_addr b full size (j := 64) (by omega)).1
    change (AccountView.dataPtr (b.slotPtr i.val) + 64).toNat = _ at here
    change final.readU64 (AccountView.dataPtr (b.slotPtr i.val) + 64) =
      post.readU64 (AccountView.dataPtr (b.slotPtr i.val) + 64)
    exact word _ (by omega) (by omega)

/-- What a successful call of SPL Token did to the memory, in the terms of `tokenTransferChecked_general_ok`. -/
private structure Moved (mid post : SvmState) (source mint dest authority : AccountView) (amount : UInt64) : Prop where
  enough : amount.toNat ≤ (splBalance mid source).toNat
  fits : (splBalance mid dest).toNat + amount.toNat < 2 ^ 64
  sourceAmount : splBalance post source = splBalance mid source - amount
  destAmount : splBalance post dest = splBalance mid dest + amount
  sourceLen : post.readU64 (source + ABI.accDataLenOffset) = 165
  destLen : post.readU64 (dest + ABI.accDataLenOffset) = 165
  sourceOwner : accOwner post source = splTokenProgId
  destOwner : accOwner post dest = splTokenProgId
  sourceOwnerBefore : accOwner mid source = splTokenProgId
  destOwnerBefore : accOwner mid dest = splTokenProgId
  sourceMint : splMint post source = accKey mid mint
  destMint : splMint post dest = accKey mid mint
  sourceLenBefore : mid.readU64 (source + ABI.accDataLenOffset) = 165
  destLenBefore : mid.readU64 (dest + ABI.accDataLenOffset) = 165
  allowed : splOwner mid source = accKey mid authority ∨
    (mid.readU32 (AccountView.dataPtr source + 72) = 1 ∧
      readPubkey mid (AccountView.dataPtr source + 76) = accKey mid authority ∧
      amount.toNat ≤ (mid.readU64 (AccountView.dataPtr source + 121)).toNat)
  writableSource : accCallerWritable mid source = true
  writableDest : accCallerWritable mid dest = true
  frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → post.mem x = mid.mem x
  tight : mid.readU32 (AccountView.dataPtr source + 72) = 0 →
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → post.mem x = mid.mem x
  lamports : SplTransferLamports mid post source dest amount
  native : (mid.readU32 (AccountView.dataPtr source + 109) != 0) =
    (mid.readU32 (AccountView.dataPtr dest + 109) != 0)

/-- What `SplTransferCall.run` did, whatever handler it is in. `mid` is the state in which the handler makes the call,
    after writing only the accounts `dirty` and stack. `final` is the state in which the handler ends. The authority may
    be the source itself (`spl.auth.acct = spl.src`).

    With Token-2022 nothing is promised, not even balances: a promise about amounts must require
    `programs := .classic`. -/
theorem VerifiedCpiHandler.SplTransferCall.transferred {ι α β : Type} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    {dirty : List (Fin ms.length)} {mid post final : SvmState} {a : α} {r : β}
    (policy : CpiPolicyNested pid mid.cpiHandler) (same : MemStackOr b.sPre mid (dirtyData b dirty))
    (low : spl.auth.minStack ≤ mid.stackSp.toNat) (high : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (caller : mid.callerProgramId = pubkeyToBytes pid)
    (privileges : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (cleanSrc : idx spl.src ∉ dirty) (cleanDst : idx spl.dst ∉ dirty) (distinct : idx spl.src ≠ idx spl.dst)
    (run : spl.run a r (Query.slotCursor b idx) mid = .ok () post)
    (after : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → final.mem x = post.mem x) :
    spl.programs.allows (b.key (idx spl.tokProg)) = true ∧
    (b.key (idx spl.tokProg) = splTokenProgId →
      spl.auth.AuthOk (Query.inputs c ms sg ix pid idx) sg a ∧
      Transferred c (commitIx c ms sg final) (b.key (idx spl.mint)) (b.key (idx spl.src)) (b.key (idx spl.dst))
        (b.key (idx spl.authAcct)) (spl.amount a r) ∧
      ∀ k, k ≠ b.key (idx spl.src) → k ≠ b.key (idx spl.dst) →
        (commitIx c ms sg final).accts k = (commitIx c ms sg mid).accts k) := by
  obtain ⟨allowed, sent⟩ := spl.run_ok_iff.mp run
  have tokKey : accKey mid (b.slotPtr (idx spl.tokProg).val) = b.key (idx spl.tokProg) :=
    slot_key_mid b (full _) same
  refine ⟨tokKey ▸ allowed, fun classic => ?_⟩
  have model : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 →
      mid.cpiHandler mem inv = defaultCpiHandler mem inv := fun mem inv token tag =>
    policy.1 mem inv (Or.inr ⟨token, by
      rw [tag]
      decide⟩)
  let slots : TransferSlots b :=
    { token := idx spl.tokProg, source := idx spl.src, mint := idx spl.mint,
      destination := idx spl.dst, authority := idx spl.authAcct,
      token_nonDup := full _, source_nonDup := full _, mint_nonDup := full _,
      destination_nonDup := full _, authority_nonDup := full _,
      source_ne_destination := distinct, token_key := classic }
  obtain ⟨tokLo, tokNW, tokId, srcLo, srcNW, dstLo, dstNW, mintLo, mintNW, authLo, authNW, keys, apart⟩ :=
    transfer_geometry slots same
  dsimp only [slots] at tokLo tokNW tokId srcLo srcNW dstLo dstNW mintLo mintNW authLo authNW keys apart
  -- what the call did to the memory, and who signed
  have called : Moved mid post (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.mint).val)
        (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.authAcct).val) (spl.amount a r) ∧
      spl.auth.AuthOk (Query.inputs c ms sg ix pid idx) sg a := by
    have isSigner : ∀ i, b.nonDup i = true → accCallerSigner mid (b.slotPtr i.val) = true → b.key i ∈ sg :=
      fun i nd yes => (accCallerSigner_iff_mem_signers c ms sg ix pid b.hB privileges i.isLt (b.hNonDup i nd)).mp yes
    cases auth : spl.auth with
    | signer k =>
      rw [auth] at low
      obtain ⟨⟨_, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _, _, h22, _, _, h25, h26, h27,
        h28, h29, h30, h31, h32, h33, _, _, h36⟩, h15⟩ :=
        tokenTransferChecked_general_ok_of_model model rfl low high tokLo tokNW tokId srcLo srcNW dstLo dstNW mintLo
          mintNW authLo authNW keys apart (by
            simpa [SplTransferCall.send, auth, SplTransferCall.authAcct, SplAuthKind.acct, slotCursor] using sent)
      refine ⟨⟨h5, h6, h7, h8, h11, h12, h9, h10, h30, h31, h13, h14, h32, h33, ?_, h25, h26, h28, h29, h36, h22⟩, ?_⟩
      · simpa [SplTransferCall.authAcct, SplAuthKind.acct, auth] using h15
      obtain ⟨who, member, key, signed⟩ := h27
      rw [transfer_slot_key_eq_authority slots same (a := who)
        (by simpa [slots, SplTransferCall.authAcct, SplAuthKind.acct, auth] using member)
        (by simpa [slots, SplTransferCall.authAcct, SplAuthKind.acct, auth] using key)] at signed
      have := isSigner _ (full _) signed
      simpa [slots, SplTransferCall.authAcct, SplAuthKind.acct, auth, SplAuthKind.AuthOk, Query.inputs,
        TxSlotBundle.key, TxSlotBundle.accMeta] using this
    | pda k tag seedAcct bump =>
      rw [auth] at low
      have seed := accPtr_key_bounds (slot_accPtrOk b (full seedAcct))
      have seedKey : readPubkey mid (AccountView.keyPtr (b.slotPtr (idx seedAcct).val)) = b.key (idx seedAcct) :=
        slot_key_mid b (full seedAcct) same
      obtain ⟨⟨_, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _, _, h22, _, _, h25, h26, h27,
        h28, h29, h30, h31, h32, h33, _, _, h36⟩, h15⟩ :=
        tokenTransferCheckedSigned_general_ok_spec_of_model model rfl low high tokLo tokNW tokId srcLo srcNW dstLo
          dstNW mintLo mintNW authLo authNW seed.1 seed.2 keys apart (by
            simpa [SplTransferCall.send, auth, SplTransferCall.authAcct, SplAuthKind.acct, slotCursor] using sent)
      refine ⟨⟨h5, h6, h7, h8, h11, h12, h9, h10, h30, h31, h13, h14, h32, h33, ?_, h25, h26, h28, h29, h36, h22⟩, ?_⟩
      · simpa [SplTransferCall.authAcct, SplAuthKind.acct, auth] using h15
      intro outside
      have unsigned : ∀ who ∈ [b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val,
          b.slotPtr (idx spl.dst).val, b.slotPtr (idx spl.authAcct).val],
          accKey mid who = accKey mid (b.slotPtr (idx spl.authAcct).val) → accCallerSigner mid who = false := by
        intro who member key
        rw [transfer_slot_key_eq_authority slots same (a := who) (by simpa [slots] using member)
          (by simpa [slots] using key)]
        cases yes : accCallerSigner mid (b.slotPtr (idx spl.authAcct).val) with
        | false => rfl
        | true =>
          refine absurd (isSigner _ (full _) yes) ?_
          simpa [SplTransferCall.authAcct, SplAuthKind.acct, auth, Query.inputs, TxSlotBundle.key,
            TxSlotBundle.accMeta] using outside
      have derived := (h27 (by simpa [SplTransferCall.authAcct, SplAuthKind.acct, auth] using unsigned)).1
      have authKey : accKey mid (b.slotPtr (idx spl.authAcct).val) = b.key (idx spl.authAcct) :=
        slot_key_mid b (full _) same
      rw [caller, seedKey, authKey] at derived
      simpa [SplTransferCall.authAcct, SplAuthKind.acct, auth, Query.inputs, TxSlotBundle.key,
        TxSlotBundle.accMeta] using derived
  obtain ⟨moved, who⟩ := called
  refine ⟨who, ?_⟩
  have srcW : metaIsWritable ms (b.key (idx spl.src)) = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB privileges (idx spl.src).isLt
      (b.hNonDup _ (full _))).mp moved.writableSource
  have dstW : metaIsWritable ms (b.key (idx spl.dst)) = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB privileges (idx spl.dst).isLt
      (b.hNonDup _ (full _))).mp moved.writableDest
  have srcSize : (b.acct (idx spl.src)).data.size = 165 := by
    have header := (b.slot_hdr_info_of_unchanged (full spl.src)
      (b.hdr_unchanged_of_inDirtyDataSlots same (full spl.src))).2.2.1
    rw [moved.sourceLenBefore] at header
    have := slot_size_lt64 b (idx spl.src)
    have := congrArg UInt64.toNat header
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  have dstSize : (b.acct (idx spl.dst)).data.size = 165 := by
    have header := (b.slot_hdr_info_of_unchanged (full spl.dst)
      (b.hdr_unchanged_of_inDirtyDataSlots same (full spl.dst))).2.2.1
    rw [moved.destLenBefore] at header
    have := slot_size_lt64 b (idx spl.dst)
    have := congrArg UInt64.toNat header
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  have srcNow := read_of_commit b (full spl.src) srcW srcSize after moved.sourceLen
  have dstNow := read_of_commit b (full spl.dst) dstW dstSize after moved.destLen
  -- what the chain held before, in terms of the state in which the call was made
  have owner (i : ι) : (b.acct (idx i)).owner = accOwner mid (b.slotPtr (idx i).val) :=
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots same (full i))).2.1.symm
  have held (i : ι) (clean : idx i ∉ dirty) (j : Nat) (hj : j < (b.acct (idx i)).data.size) :
      mid.mem (AccountView.dataPtr (b.slotPtr (idx i).val) + UInt64.ofNat j) = byteArrayRead (b.acct (idx i)).data j :=
    clean_slot_mem_eq b (full i) clean same j hj
  have lamports (i : ι) : (b.acct (idx i)).lamports =
      mid.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) := by
    have info := b.slot_info (full i)
    have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have wide : (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size + 10240 < 2 ^ 64 := info.2.1
    have at72 : (b.slotPtr (idx i).val + ABI.accLamportsOffset).toNat = (b.slotPtr (idx i).val).toNat + 72 :=
      u64_add_toNat_noWrap (b := ABI.accLamportsOffset) (by
        have : ABI.accLamportsOffset.toNat = 72 := rfl
        omega)
    have unchanged := b.hdr_unchanged_of_inDirtyDataSlots same (full i)
    refine info.2.2.2.2.2.1.symm.trans (readU64_eq_of_mem_agree (by omega) fun x hx => ?_)
    have := hx.1
    have := hx.2
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact unchanged x ⟨by omega, by omega⟩
  -- the two slots lie apart
  have slotsApart := apart
  unfold spansDisjoint at slotsApart
  have n253 : (253 : UInt64).toNat = 253 := rfl
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n65 : (65 : UInt64).toNat = 65 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have out (i : ι) (is : i = spl.src ∨ i = spl.dst) (size : (b.acct (idx i)).data.size = 165) (j : Nat)
      (small : j < 165) (lo hi : Nat) (narrow : lo = 64 ∧ hi ≤ 129 ∧ 72 ≤ hi) (outside : j < lo ∨ hi ≤ j)
      (own : i = spl.src → hi = 129 ∨ mid.readU32 (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 72) = 0) :
      post.mem (AccountView.dataPtr (b.slotPtr (idx i).val) + UInt64.ofNat j) =
        mid.mem (AccountView.dataPtr (b.slotPtr (idx i).val) + UInt64.ofNat j) := by
    have here := data_addr b (full i) size small
    have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have srcWide : (b.slotPtr (idx spl.src).val).toNat + 88 + (b.acct (idx spl.src)).data.size + 10240 < 2 ^ 64 :=
      (b.slot_info (full spl.src)).2.1
    have dstWide : (b.slotPtr (idx spl.dst).val).toNat + 88 + (b.acct (idx spl.dst)).data.size + 10240 < 2 ^ 64 :=
      (b.slot_info (full spl.dst)).2.1
    have srcData := dataPtr_toNat_of_lt (a := b.slotPtr (idx spl.src).val) (by omega)
    have dstData := dataPtr_toNat_of_lt (a := b.slotPtr (idx spl.dst).val) (by omega)
    have srcAmount := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr (idx spl.src).val)) (b := 64) (by omega)
    have dstAmount := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr (idx spl.dst).val)) (b := 64) (by omega)
    have srcLam := u64_add_toNat_noWrap (a := b.slotPtr (idx spl.src).val) (b := ABI.accLamportsOffset) (by omega)
    have dstLam := u64_add_toNat_noWrap (a := b.slotPtr (idx spl.dst).val) (b := ABI.accLamportsOffset) (by omega)
    have high : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (b.slotPtr (idx i).val) + UInt64.ofNat j).toNat := by omega
    rcases is with rfl | rfl
    · rcases own rfl with wide | none
      · refine moved.frame _ high ?_
        unfold SplTransferFootprintGen inSpan
        omega
      · by_cases short : hi = 129
        · refine moved.frame _ high ?_
          unfold SplTransferFootprintGen inSpan
          omega
        · refine moved.tight none _ high ?_
          unfold SplTransferFootprintTight inSpan
          omega
    · refine moved.frame _ high ?_
      unfold SplTransferFootprintGen inSpan
      omega
  have bytes (i : ι) (is : i = spl.src ∨ i = spl.dst) (clean : idx i ∉ dirty)
      (size : (b.acct (idx i)).data.size = 165) (now : ChainAcct) (read : Read b (idx i) post now)
      (lo hi : Nat) (narrow : lo = 64 ∧ hi ≤ 129 ∧ 72 ≤ hi)
      (own : i = spl.src → hi = 129 ∨ mid.readU32 (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 72) = 0)
      (still : (b.acct (idx i)).splIsNative = 0 → now.lamports = (b.acct (idx i)).lamports) :
      OnlyBytes lo hi (b.acct (idx i)) now := by
    refine ⟨?_, read.size.trans size.symm, still, fun j outside => ?_⟩
    · rw [read.owner, owner i]
      rcases is with rfl | rfl
      · rw [moved.sourceOwner, moved.sourceOwnerBefore]
      · rw [moved.destOwner, moved.destOwnerBefore]
    by_cases small : j < 165
    · rw [read.byte j small, out i is size j small lo hi narrow outside own]
      exact held i clean j (size.symm ▸ small)
    · have past : ¬ j < (b.acct (idx i)).data.size := size.symm ▸ small
      have past' : ¬ j < now.data.size := read.size.symm ▸ small
      unfold byteArrayRead
      rw [dite_eq_right past, dite_eq_right past']
  -- the fields of the two token accounts before
  have amountBefore (i : ι) (clean : idx i ∉ dirty) (size : (b.acct (idx i)).data.size = 165) :
      (b.acct (idx i)).splAmount = splBalance mid (b.slotPtr (idx i).val) :=
    (clean_slot_u64 b (full i) clean same (off := 64) (by omega)).symm
  have mintBefore (i : ι) (is : i = spl.src ∨ i = spl.dst) (clean : idx i ∉ dirty)
      (size : (b.acct (idx i)).data.size = 165) : (b.acct (idx i)).splMint = b.key (idx spl.mint) := by
    have first : (b.acct (idx i)).splMint = readPubkey mid (AccountView.dataPtr (b.slotPtr (idx i).val)) := by
      have read := clean_slot_pubkey b (full i) clean same (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
      exact read.symm
    have kept : readPubkey post (AccountView.dataPtr (b.slotPtr (idx i).val)) =
        readPubkey mid (AccountView.dataPtr (b.slotPtr (idx i).val)) := by
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have wide : (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size + 10240 < 2 ^ 64 :=
        (b.slot_info (full i)).2.1
      have data := dataPtr_toNat_of_lt (a := b.slotPtr (idx i).val) (by omega)
      refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
      have from_ := hx.1
      have to_ := hx.2
      have n32 : (32 : UInt64).toNat = 32 := rfl
      have at_ : x = AccountView.dataPtr (b.slotPtr (idx i).val) +
          UInt64.ofNat (x.toNat - (AccountView.dataPtr (b.slotPtr (idx i).val)).toNat) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      rw [at_]
      exact out i is size _ (by omega) 64 129 ⟨rfl, Nat.le_refl _, by omega⟩ (Or.inl (by omega)) fun _ => Or.inl rfl
    have key : accKey mid (b.slotPtr (idx spl.mint).val) = b.key (idx spl.mint) := slot_key_mid b (full _) same
    rw [first, ← kept, ← key]
    have named : splMint post (b.slotPtr (idx i).val) = accKey mid (b.slotPtr (idx spl.mint).val) := by
      rcases is with rfl | rfl
      · exact moved.sourceMint
      · exact moved.destMint
    unfold splMint at named
    rw [show SPL_TOKEN_MINT_OFF = 0 from rfl, u64_add_0] at named
    exact named
  have ownerBefore : (b.acct (idx spl.src)).splOwner =
      splOwner mid (b.slotPtr (idx spl.src).val) :=
    (clean_slot_pubkey b (full _) cleanSrc same (off := 32) (by omega)).symm
  have delegateBefore : (b.acct (idx spl.src)).splDelegateOpt =
      mid.readU32 (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 72) :=
    (clean_slot_u32 b (full _) cleanSrc same (off := 72) (by omega)).symm
  have nativeBefore : (b.acct (idx spl.src)).splIsNative =
      mid.readU32 (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 109) :=
    (clean_slot_u32 b (full _) cleanSrc same (off := 109) (by omega)).symm
  have flow := moved.lamports
  unfold SplTransferLamports TransferLamports at flow
  rw [← nativeBefore, ← lamports spl.src, ← lamports spl.dst, ← srcNow.lamports, ← dstNow.lamports] at flow
  have stillSrc : (b.acct (idx spl.src)).splIsNative = 0 →
      ((commitIx c ms sg final).acctOrEmpty (b.key (idx spl.src))).lamports = (b.acct (idx spl.src)).lamports := by
    intro plain
    rw [ite_eq_left plain] at flow
    exact UInt64.toNat_inj.mp flow.1
  have stillDst : (b.acct (idx spl.src)).splIsNative = 0 →
      ((commitIx c ms sg final).acctOrEmpty (b.key (idx spl.dst))).lamports = (b.acct (idx spl.dst)).lamports := by
    intro plain
    rw [ite_eq_left plain] at flow
    exact UInt64.toNat_inj.mp flow.2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, stillDst⟩, fun k notSrc notDst => ?_⟩
  · exact ⟨(owner _).trans moved.sourceOwnerBefore, srcSize, mintBefore _ (Or.inl rfl) cleanSrc srcSize⟩
  · exact ⟨(owner _).trans moved.destOwnerBefore, dstSize, mintBefore _ (Or.inr rfl) cleanDst dstSize⟩
  · change (b.acct (idx spl.src)).splOwner = b.key (idx spl.authAcct) ∨
      ((b.acct (idx spl.src)).splDelegateOpt = 1 ∧ (b.acct (idx spl.src)).splDelegateKey = b.key (idx spl.authAcct) ∧
        (spl.amount a r).toNat ≤ (b.acct (idx spl.src)).splAllowance.toNat)
    have key : accKey mid (b.slotPtr (idx spl.authAcct).val) = b.key (idx spl.authAcct) := slot_key_mid b (full _) same
    have delegate : (b.acct (idx spl.src)).splDelegateKey =
        readPubkey mid (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 76) :=
      (clean_slot_pubkey b (full _) cleanSrc same (off := 76) (by omega)).symm
    have allowance : (b.acct (idx spl.src)).splAllowance =
        mid.readU64 (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 121) :=
      (clean_slot_u64 b (full _) cleanSrc same (off := 121) (by omega)).symm
    rw [ownerBefore, delegateBefore, delegate, allowance, ← key]
    exact moved.allowed
  · change _ = (b.acct (idx spl.src)).splAmount.toNat
    rw [srcNow.amount, moved.sourceAmount, amountBefore _ cleanSrc srcSize,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr moved.enough)]
    exact Nat.sub_add_cancel moved.enough
  · change _ = (b.acct (idx spl.dst)).splAmount.toNat + _
    rw [dstNow.amount, moved.destAmount, amountBefore _ cleanDst dstSize, UInt64.toNat_add,
      Nat.mod_eq_of_lt moved.fits]
  · exact bytes _ (Or.inl rfl) cleanSrc srcSize _ srcNow 64 129 ⟨rfl, Nat.le_refl _, by omega⟩
      (fun _ => Or.inl rfl) stillSrc
  · intro none
    change (b.acct (idx spl.src)).splDelegateOpt = 0 at none
    rw [delegateBefore] at none
    exact bytes _ (Or.inl rfl) cleanSrc srcSize _ srcNow 64 72 ⟨rfl, by omega, Nat.le_refl _⟩ (fun _ => Or.inr none)
      stillSrc
  · refine bytes _ (Or.inr rfl) cleanDst dstSize _ dstNow 64 72 ⟨rfl, by omega, Nat.le_refl _⟩ (fun is => ?_)
      fun plain => stillDst ?_
    · exact absurd (congrArg idx is) (Ne.symm distinct)
    have other : (b.acct (idx spl.dst)).splIsNative =
        mid.readU32 (AccountView.dataPtr (b.slotPtr (idx spl.dst).val) + 109) :=
      (clean_slot_u32 b (full _) cleanDst same (off := 109) (by omega)).symm
    have pair := moved.native
    rw [← nativeBefore, ← other, plain] at pair
    simpa using pair
  · intro wrapped
    change (b.acct (idx spl.src)).splIsNative ≠ 0 at wrapped
    rw [ite_eq_right wrapped] at flow
    exact flow
  · refine commitIx_agree b.hB (fun j hj key nodup y lo hi => ?_) (fun j hj key nodup => ?_)
    · have high : ACC_MEM_LO.toNat ≤ y.toNat :=
        Nat.le_trans (serializeTx_slot_info c ms sg ix Pubkey.zero b.hB hj nodup).1 lo
      refine (after y high).trans (moved.frame y high fun hit => ?_)
      have far (i : ι) (other : k ≠ b.key (idx i)) (inside : (b.slotPtr (idx i).val).toNat ≤ y.toNat ∧
          y.toNat < (b.slotPtr (idx i).val).toNat + 253) (size : (b.acct (idx i)).data.size = 165) : False := by
        have ne : (idx i).val ≠ j := fun same' => other (by
          change k = (ms[(idx i).val]'(idx i).isLt).key
          subst same'
          exact key.symm)
        have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        have apart' := inSlotFull_disjoint_of_ne c ms sg ix pid b.hB (idx i).isLt hj ne (b.hNonDup _ (full i)) nodup
          (x := y) (by
          change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ y.toNat ∧ y.toNat <
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat +
              (88 + (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat)
          rw [key, room]
          omega)
        change ¬ ((b.slotPtr (idx i).val).toNat ≤ y.toNat ∧ y.toNat < (b.slotPtr (idx i).val).toNat +
          (88 + (b.acct (idx i)).data.size + ABI.maxPermittedDataIncrease.toNat)) at apart'
        rw [size, room] at apart'
        omega
      have srcWide : (b.slotPtr (idx spl.src).val).toNat + 88 + (b.acct (idx spl.src)).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.slot_info (full spl.src)).2.1
      have dstWide : (b.slotPtr (idx spl.dst).val).toNat + 88 + (b.acct (idx spl.dst)).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.slot_info (full spl.dst)).2.1
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have srcData := dataPtr_toNat_of_lt (a := b.slotPtr (idx spl.src).val) (by omega)
      have dstData := dataPtr_toNat_of_lt (a := b.slotPtr (idx spl.dst).val) (by omega)
      have srcAmount := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr (idx spl.src).val)) (b := 64)
          (by omega)
      have dstAmount := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr (idx spl.dst).val)) (b := 64)
          (by omega)
      have srcLam := u64_add_toNat_noWrap (a := b.slotPtr (idx spl.src).val) (b := ABI.accLamportsOffset) (by omega)
      have dstLam := u64_add_toNat_noWrap (a := b.slotPtr (idx spl.dst).val) (b := ABI.accLamportsOffset) (by omega)
      unfold SplTransferFootprintGen inSpan at hit
      rcases hit with hit | hit | hit | hit
      · exact far spl.src notSrc (by omega) srcSize
      · exact far spl.dst notDst (by omega) dstSize
      · exact far spl.src notSrc (by omega) srcSize
      · exact far spl.dst notDst (by omega) dstSize
    · exact (len_after_writes b same hj nodup).trans (by rw [key])

/-- `did` for a handler with two written accounts whose one call is a declared token transfer. -/
theorem VerifiedCpiHandler.VerifiedCpiHandler2.transferred {n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedCpiHandler2 (Fin n) len α β) (spl : SplTransferCall (Fin n) α β) {rest : α → UInt64 → β → SolanaM Unit}
    (one : ∀ a slot r p, h.after a slot r p = spl.run a r p >>= fun _ => rest a slot r)
    (quiet : ∀ a slot r, KeepsAccounts (rest a slot r))
    (bound : h.toCpiUpdate2.Bounded) (safe : h.toCpiUpdate2.Safe) {c' : Chain} {calls : List CpiCall} {dupErr : UInt64}
    (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling (h.entry getClockSlot dupErr) c ms sg ix pid c' calls)
    (distinct : spl.src ≠ spl.dst := by decide) (cleanSrc : spl.src ∉ [h.first, h.second] := by decide)
    (cleanDst : spl.dst ∉ [h.first, h.second] := by decide) (fits : n < 2 ^ 64 := by decide) :
    ∃ x v new, Saw x c ms sg ix pid ∧ (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧
      (h.compute v c.slot).eval = .ok new ∧ spl.programs.allows (x.key spl.tokProg) = true ∧
      (x.key spl.tokProg = splTokenProgId →
        spl.auth.AuthOk x sg v ∧
        Transferred c c' (x.key spl.mint) (x.key spl.src) (x.key spl.dst) (x.key spl.authAcct) (spl.amount v new) ∧
        WroteBut c c' pid [(x.key h.first, (h.fields₁ v c.slot new).words),
          (x.key h.second, (h.fields₂ v c.slot new).words)] [x.key spl.src, x.key spl.dst]) := by
  obtain ⟨st, post, same, stack, now, -, none, caller, privileges, _, _, policy, _, run, rfl, -⟩ := ran
  obtain ⟨b, count, v, new, mid, full, saw, sat, read, computed, _, called, midSame, low, _, handler, who, rights,
    wrote⟩ := h.before bound safe bounds same stack now none caller privileges run fits
  rw [one] at called
  obtain ⟨⟨⟩, post', sent, last⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp called
  obtain ⟨_, after⟩ := quiet _ _ _ _ _ _ last
  have inj (i j : Fin n) (ne : i ≠ j) : prefixIndex n count i ≠ prefixIndex n count j := fun same' =>
    ne (Fin.ext (by simpa [prefixIndex] using congrArg Fin.val same'))
  have clean (i : Fin n) (out : i ∉ [h.first, h.second]) :
      prefixIndex n count i ∉ [prefixIndex n count h.first, prefixIndex n count h.second] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨inj _ _ out.1, inj _ _ out.2⟩
  have room : spl.auth.minStack ≤ mid.stackSp.toNat := by
    rw [low]
    cases spl.auth with
    | signer => exact (by decide : 376 ≤ (STACK_MEM_HI - 40).toNat)
    | pda => exact (by decide : 449 ≤ (STACK_MEM_HI - 40).toNat)
  obtain ⟨allowed, then_⟩ := spl.transferred b (prefixIndex n count) full (handler ▸ policy) midSame room (by
      rw [low]
      decide) who rights (clean _ cleanSrc) (clean _ cleanDst) (inj _ _ distinct) sent after
  refine ⟨_, v, new, saw, sat, read, computed, allowed, fun classic => ?_⟩
  obtain ⟨signed, moved, others⟩ := then_ classic
  refine ⟨signed, moved, WroteBut.of_agree wrote (fun k free => ?_) rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
  exact others k free.1 free.2

end LeanSVM.Verify
