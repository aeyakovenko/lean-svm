import LeanSVM.Verify.DslCpiBurnCommit
import LeanSVM.Verify.TransactionHandlerTransfer

/-!
# What a declared burn did to the chain (`lean-svm#206`)

`Handler.ran_burn_signed` says what a successful instruction of a handler with `after` = `burn.run` did to the chain.
`SplBurnSignedCall.recorded` says which call a successful `burn.run` made. `SplBurnSignedCall.burned` is about the
call, whatever handler it is in: the handler wrote its own accounts, made the call, and then left the accounts alone.
From the successful `run` it gives what `commitIx` holds afterwards. The declared burn calls only the classic SPL
Token program.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslCpiMintBurn
open LeanSVM.Verify.CallRecord LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The data of `Burn`. -/
def CallRecord.burnData (amount : UInt64) : List UInt8 := 8 :: u64ToLeBytes amount

/-- The signed burn makes one call. -/
private theorem one_burnSigned (tokProg account mint auth : AccountView) (amount : UInt64) (tag : UInt32)
    (seed : Ptr) (bump : UInt8) :
    MakesOneCall (CPI.tokenBurnSigned tokProg account mint auth amount tag seed bump) := by
  unfold CPI.tokenBurnSigned
  refine (keeps_stackAlloc _).then fun _ => ?_
  refine (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ =>
    (keeps_store32 _ _ _).then fun _ => (keeps_store8 _ _ _).then fun _ => ?_
  refine (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ =>
    (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ =>
    (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => ?_
  unfold CPI.cpiExecBurn
  refine (keeps_load _ _).then fun _ => (keeps_load _ _).then fun _ => (keeps_load _ _).then fun _ =>
    (keeps_stackAlloc _).then fun buf => ?_
  refine (keeps_store8 _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_meta _ _ _ _).then fun _ =>
    (keeps_meta _ _ _ _).then fun _ => (keeps_meta _ _ _ _).then fun _ => ?_
  refine (keeps_info _ _).then fun _ => (keeps_info _ _).then fun _ => (keeps_info _ _).then fun _ =>
    (keeps_writeInstruction _ _ _ _ _ _).then fun _ => ?_
  intro s _ t run
  exact ⟨_, cpiCalls_of_step (call := ⟨buf, buf + 88, 3, _, 1⟩) (cpi_require_rc0_elim (err := id) run)⟩

/-- The call that a successful `burn.run` made: `Burn` of the declared amount to SPL Token, the token account and
the mint writable, the authority as the only signer. -/
theorem DslCpiMintBurn.SplBurnSignedCall.recorded {ι α : Type} (burn : SplBurnSignedCall ι α)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    {mid post : SvmState} {a : α} (room : MathSpecs.StackRoom mid 369)
    (run : burn.run a (Query.slotCursor b idx) mid = .ok () post) :
    ∃ made : CpiCall, post.cpiCalls = mid.cpiCalls ++ [made] ∧
      made.Is (accKey mid (b.slotPtr (idx burn.tokProg).val))
        [(accKey mid (b.slotPtr (idx burn.account).val), true, false),
          (accKey mid (b.slotPtr (idx burn.mint).val), true, false),
          (accKey mid (b.slotPtr (idx burn.auth).val), false, true)]
        (burnData (burn.amount a)) := by
  have sent := (burn.run_ok_iff.mp run).2
  let q := burn.toSignedBurnRequest a (Query.slotCursor b idx)
  change q.run mid = .ok () post at sent
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have ok (i : ι) : AccPtrOk (b.slotPtr (idx i).val) := slot_accPtrOk b (full i)
  have views : ∀ v ∈ q.views, WireAuto.CpiBufAuto.inAccMem v 88 := by
    intro v member
    simp only [SignedBurnRequest.views, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals exact ⟨Nat.le_trans above (ok _).1, (ok _).2⟩
  obtain ⟨wire, -, -, bytes, runEq⟩ := SignedBurnRequest.stage q mid room views
  have step := cpi_require_rc0_elim (err := id) (runEq.symm.trans sent)
  have low := room.1
  have top := room.2
  have sp : (SignedBurnRequest.prepared q mid (mid.stackSp - 96)).stackSp.toNat ≤ mid.stackSp.toNat := by
    have : (mid.stackSp - 96).toNat = mid.stackSp.toNat - 96 :=
      u64_sub_toNat_noWrap (show 96 ≤ mid.stackSp.toNat by omega)
    change (mid.stackSp - 96).toNat ≤ _
    omega
  have live (i : ι) : (SignedBurnRequest.prepared q mid (mid.stackSp - 96)).stackSp.toNat ≤
      (b.slotPtr (idx i).val).toNat ∧ (b.slotPtr (idx i).val).toNat + 40 ≤ 2 ^ 64 := by
    have := (ok i).1
    have := (ok i).2
    omega
  have programAt : (AccountView.keyPtr (b.slotPtr (idx burn.tokProg).val)).toNat =
      (b.slotPtr (idx burn.tokProg).val).toNat + 8 := keyPtr_toNat_of_lt (by
    have := (ok burn.tokProg).2
    omega)
  obtain ⟨made, grown, is, -⟩ := recorded_of_step (data := burnData (burn.amount a)) wire step (by
      rw [← wire.dataPtr]
      exact bytes) (by
      have := live burn.tokProg
      have := (ok burn.tokProg).2
      change _ ≤ (AccountView.keyPtr (b.slotPtr (idx burn.tokProg).val)).toNat ∧
        (AccountView.keyPtr (b.slotPtr (idx burn.tokProg).val)).toNat + 32 ≤ 2 ^ 64
      omega) (fun e member => by
      simp only [SignedBurnRequest.layout, SignedBurnRequest.entries, metasFirstLayout, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      all_goals exact live _)
  have key (i : ι) : accKey (SignedBurnRequest.prepared q mid (mid.stackSp - 96)) (b.slotPtr (idx i).val) =
      accKey mid (b.slotPtr (idx i).val) := by
    have bounds := accPtr_key_bounds (ok i)
    exact readPubkey_eq_of_above bounds.1 bounds.2 fun x hx =>
      SignedBurnRequest.prepared_mem_above q mid room x (by omega)
  obtain ⟨made0, one⟩ := one_burnSigned _ _ _ _ _ _ _ _ mid _ post sent
  have called := cpiCalls_of_step step
  have same : made = made0 := by
    have both := grown.symm.trans one
    exact List.singleton_inj.mp (List.append_inj' both rfl).2
  refine ⟨made0, one, ?_⟩
  subst same
  change made.Is (accKey _ (b.slotPtr (idx burn.tokProg).val))
    [(accKey _ (b.slotPtr (idx burn.account).val), true, false),
      (accKey _ (b.slotPtr (idx burn.mint).val), true, false),
      (accKey _ (b.slotPtr (idx burn.auth).val), false, true)] (burnData (burn.amount a)) at is
  rw [key burn.tokProg, key burn.account, key burn.mint, key burn.auth] at is
  exact is

/-- What the committed account of a writable slot holds, in terms of the state after the call. -/
private structure Now (b : TxSlotBundle c ms sg ix pid ms.length) (i : Fin ms.length) (post : SvmState) (n : Nat)
    (a : ChainAcct) : Prop where
  owner : a.owner = accOwner post (b.slotPtr i.val)
  lamports : a.lamports = post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)
  size : a.data.size = n
  byte : ∀ j, j < n → byteArrayRead a.data j = post.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat j)
  word : ∀ off : UInt64, off.toNat + 8 ≤ n →
    byteArrayReadU64 a.data off.toNat = post.readU64 (AccountView.dataPtr (b.slotPtr i.val) + off)

private theorem now_of_commit (b : TxSlotBundle c ms sg ix pid ms.length) {i : Fin ms.length}
    (full : b.nonDup i = true) (writable : metaIsWritable ms (b.key i) = true) {n : Nat}
    (size : (b.acct i).data.size = n) {post final : SvmState}
    (after : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → final.mem x = post.mem x)
    (len : post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat n) :
    Now b i post n ((commitIx c ms sg final).acctOrEmpty (b.key i)) := by
  have info := b.slot_info full
  have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have wide : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 := info.2.1
  have low : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat := info.1
  have small : n < 2 ^ 64 := by omega
  have at8 (k : UInt64) (le : k.toNat ≤ 88) : (b.slotPtr i.val + k).toNat = (b.slotPtr i.val).toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have data := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have lam := at8 ABI.accLamportsOffset (by decide)
  have dlen := at8 ABI.accDataLenOffset (by decide)
  have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have n80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have word (p : Ptr) (high : ACC_MEM_LO.toNat ≤ p.toNat) (fit : p.toNat + 8 ≤ 2 ^ 64) :
      final.readU64 p = post.readU64 p :=
    readU64_eq_of_mem_agree fit fun x hx => after x (Nat.le_trans high hx.1)
  have len' : (final.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = n := by
    rw [word _ (by omega) (by omega), len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have eq : (commitIx c ms sg final).acctOrEmpty (b.key i) =
      { key := b.key i, owner := readPubkey final (AccountView.ownerPtr (b.slotPtr i.val)),
        lamports := final.readU64 (b.slotPtr i.val + ABI.accLamportsOffset),
        data := readByteArray final (AccountView.dataPtr (b.slotPtr i.val)) n,
        executable := (b.acct i).executable } := by
    rw [commit_slot b full writable]
    unfold readChainAcctFromSlot
    rw [len']
  have bytes (j : Nat) (lt : j < n) :
      byteArrayRead (readByteArray final (AccountView.dataPtr (b.slotPtr i.val)) n) j =
        post.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat j) := by
    rw [byteArrayRead_readByteArray _ _ _ _ lt]
    have here : (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat j).toNat = (b.slotPtr i.val).toNat + 88 + j :=
      (u64_add_ofNat_toNat_noWrap (by omega)).trans (congrArg (· + j) data)
    exact after _ (by omega)
  rw [eq]
  refine ⟨?_, word _ (by omega) (by omega), readByteArray_size .., bytes, fun off fit => ?_⟩
  · refine readPubkey_eq_of_memEqRange (by
      change (b.slotPtr i.val + 40).toNat + 32 ≤ 2 ^ 64
      have := at8 40 (by decide)
      have n40 : (40 : UInt64).toNat = 40 := rfl
      omega) fun x hx => after x ?_
    have := hx.1
    change (b.slotPtr i.val + 40).toNat ≤ x.toNat at this
    have := at8 40 (by decide)
    omega
  · rw [byteArrayReadU64_readByteArray _ _ _ _ fit (by omega), UInt64.ofNat_toNat]
    have here : (AccountView.dataPtr (b.slotPtr i.val) + off).toNat = (b.slotPtr i.val).toNat + 88 + off.toNat :=
      (u64_add_toNat_noWrap (by omega)).trans (congrArg (· + off.toNat) data)
    exact word _ (by omega) (by omega)

/-- What `SplBurnSignedCall.run` did, whatever handler it is in. `mid` is the state in which the handler makes the
call, after writing only the accounts `dirty` and stack. `final` is the state in which the handler ends. -/
theorem DslCpiMintBurn.SplBurnSignedCall.burned {ι α : Type} (burn : SplBurnSignedCall ι α)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    {dirty : List (Fin ms.length)} {mid post final : SvmState} {a : α}
    (policy : CpiPolicyNested pid mid.cpiHandler) (same : MemStackOr b.sPre mid (dirtyData b dirty))
    (room : MathSpecs.StackRoom mid 369) (caller : mid.callerProgramId = pubkeyToBytes pid)
    (privileges : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (cleanAccount : idx burn.account ∉ dirty) (cleanMint : idx burn.mint ∉ dirty)
    (accountMint : idx burn.account ≠ idx burn.mint) (accountAuth : idx burn.account ≠ idx burn.auth)
    (mintAuth : idx burn.mint ≠ idx burn.auth)
    (run : burn.run a (Query.slotCursor b idx) mid = .ok () post)
    (after : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → final.mem x = post.mem x) :
    b.key (idx burn.tokProg) = splTokenProgId ∧
    (b.key (idx burn.auth) ∈ sg ∨
      (pdaDerive (pda3SeedsBytes burn.tag (b.key (idx burn.seedAcct)) (burn.bump a)) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key (idx burn.auth)) ∧ ConcreteIsOffCurvePda (b.key (idx burn.auth)))) ∧
    Burned c (commitIx c ms sg final) (b.key (idx burn.mint)) (b.key (idx burn.account)) (b.key (idx burn.auth))
      (burn.amount a) ∧
    ∀ k, k ≠ b.key (idx burn.account) → k ≠ b.key (idx burn.mint) →
      (commitIx c ms sg final).accts k = (commitIx c ms sg mid).accts k := by
  obtain ⟨program, sent⟩ := burn.run_ok_iff.mp run
  have tokKey : b.key (idx burn.tokProg) = splTokenProgId := (slot_key_mid b (full _) same).symm.trans program
  have slots : burn.Slots idx dirty := ⟨accountMint, accountAuth, mintAuth, cleanAccount, cleanMint⟩
  have geom := burn.burnGeom (a := a) full slots same room
  have moved := (burn.toSignedBurnRequest a (Query.slotCursor b idx)).moved_of_run geom
    (fun mem inv token tag => policy.1 mem inv (Or.inr ⟨token, by
      rw [tag]
      decide⟩)) program sent
  refine ⟨tokKey, ?_⟩
  let A := idx burn.account
  let M := idx burn.mint
  have hdr (i : ι) := b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots same (full i))
  have accountW : metaIsWritable ms (b.key A) = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB privileges A.isLt (b.hNonDup _ (full _))).mp
      moved.accountWritable
  have mintW : metaIsWritable ms (b.key M) = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB privileges M.isLt (b.hNonDup _ (full _))).mp
      moved.mintWritable
  have signed : b.key (idx burn.auth) ∈ sg ∨
      (pdaDerive (pda3SeedsBytes burn.tag (b.key (idx burn.seedAcct)) (burn.bump a)) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key (idx burn.auth)) ∧ ConcreteIsOffCurvePda (b.key (idx burn.auth))) := by
    by_cases signer : b.key (idx burn.auth) ∈ sg
    · exact Or.inl signer
    refine Or.inr ?_
    have no : accCallerSigner mid (b.slotPtr (idx burn.auth).val) = false :=
      Bool.eq_false_iff.mpr fun h => signer ((accCallerSigner_iff_mem_signers c ms sg ix pid b.hB privileges
        (idx burn.auth).isLt (b.hNonDup _ (full _))).mp h)
    have derived := moved.signed no
    have seedKey : readPubkey mid (AccountView.keyPtr (b.slotPtr (idx burn.seedAcct).val)) =
        b.key (idx burn.seedAcct) := (hdr burn.seedAcct).1
    change pdaDerive (pda3SeedsBytes burn.tag
      (readPubkey mid (AccountView.keyPtr (b.slotPtr (idx burn.seedAcct).val))) (burn.bump a))
      mid.callerProgramId = pubkeyToBytes (accKey mid (b.slotPtr (idx burn.auth).val)) ∧
      ConcreteIsOffCurvePda (accKey mid (b.slotPtr (idx burn.auth).val)) at derived
    rw [seedKey, caller, (hdr burn.auth).1] at derived
    exact derived
  refine ⟨signed, ?_⟩
  have sizeOf (i : ι) (n : UInt64) (len : mid.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset) = n) :
      (b.acct (idx i)).data.size = n.toNat := by
    rw [← len, (hdr i).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b (idx i))]
  have sizeA : (b.acct A).data.size = 165 := sizeOf _ 165 moved.accountSize
  have sizeM : (b.acct M).data.size = 82 := sizeOf _ 82 moved.mintSize
  have room64 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have wideA : (b.slotPtr A.val).toNat + 88 + (b.acct A).data.size + 10240 < 2 ^ 64 := (b.slot_info (full _)).2.1
  have wideM : (b.slotPtr M.val).toNat + 88 + (b.acct M).data.size + 10240 < 2 ^ 64 := (b.slot_info (full _)).2.1
  have lowA : ACC_MEM_LO.toNat ≤ (b.slotPtr A.val).toNat := (b.slot_info (full _)).1
  have lowM : ACC_MEM_LO.toNat ≤ (b.slotPtr M.val).toNat := (b.slot_info (full _)).1
  have dataA := dataPtr_toNat_of_lt (a := b.slotPtr A.val) (by omega)
  have dataM := dataPtr_toNat_of_lt (a := b.slotPtr M.val) (by omega)
  have amountAt := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr A.val)) (b := 64) (by
    have : (64 : UInt64).toNat = 64 := rfl
    omega)
  have supplyAt := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr M.val)) (b := 36) (by
    have : (36 : UInt64).toNat = 36 := rfl
    omega)
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n36 : (36 : UInt64).toNat = 36 := rfl
  have n65 : (65 : UInt64).toNat = 65 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have disj := slotDisjoint accountMint (full burn.account) (full burn.mint)
  unfold TxCommitFrame.SlotDisjoint at disj
  change (b.slotPtr A.val).toNat + 88 + (b.acct A).data.size + _ ≤ (b.slotPtr M.val).toNat ∨
    (b.slotPtr M.val).toNat + 88 + (b.acct M).data.size + _ ≤ (b.slotPtr A.val).toNat at disj
  have stack : mid.stackSp.toNat ≤ ACC_MEM_LO.toNat :=
    Nat.le_trans room.2 (by decide)
  -- what the call left alone, in addresses
  have frame (y : Ptr) (high : ACC_MEM_LO.toNat ≤ y.toNat)
      (outA : y.toNat < (b.slotPtr A.val).toNat + 88 + 64 ∨ (b.slotPtr A.val).toNat + 88 + 129 ≤ y.toNat ∨
        ((b.slotPtr A.val).toNat + 88 + 76 ≤ y.toNat ∧ y.toNat < (b.slotPtr A.val).toNat + 88 + 121))
      (outM : y.toNat < (b.slotPtr M.val).toNat + 88 + 36 ∨ (b.slotPtr M.val).toNat + 88 + 44 ≤ y.toNat) :
      post.mem y = mid.mem y := by
    have at72 : (AccountView.dataPtr (b.slotPtr A.val) + 72).toNat = (b.slotPtr A.val).toNat + 88 + 72 :=
      (u64_add_toNat_noWrap (b := 72) (by
        have : (72 : UInt64).toNat = 72 := rfl
        omega)).trans (congrArg (· + 72) dataA)
    have at121 : (AccountView.dataPtr (b.slotPtr A.val) + 121).toNat = (b.slotPtr A.val).toNat + 88 + 121 :=
      (u64_add_toNat_noWrap (b := 121) (by
        have : (121 : UInt64).toNat = 121 := rfl
        omega)).trans (congrArg (· + 121) dataA)
    have n4 : (4 : UInt64).toNat = 4 := rfl
    refine moved.frame y (Nat.le_trans stack high) (fun hit => ?_) (fun hit => ?_) (fun hit => ?_) (fun hit => ?_)
    · change inSpan (AccountView.dataPtr (b.slotPtr A.val) + 64) 8 y at hit
      unfold inSpan at hit
      omega
    · change inSpan (AccountView.dataPtr (b.slotPtr A.val) + 72) 4 y at hit
      unfold inSpan at hit
      omega
    · change inSpan (AccountView.dataPtr (b.slotPtr A.val) + 121) 8 y at hit
      unfold inSpan at hit
      omega
    · change inSpan (AccountView.dataPtr (b.slotPtr M.val) + 36) 8 y at hit
      unfold inSpan at hit
      omega
  have lenKept (i : ι) (mine : idx i = A ∨ idx i = M) :
      post.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset) =
        mid.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset) ∧
      accOwner post (b.slotPtr (idx i).val) = accOwner mid (b.slotPtr (idx i).val) ∧
      post.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) =
        mid.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) := by
    have wide : (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size + 10240 < 2 ^ 64 :=
      (b.slot_info (full i)).2.1
    have low : ACC_MEM_LO.toNat ≤ (b.slotPtr (idx i).val).toNat := (b.slot_info (full i)).1
    have head (y : Ptr) (lo : (b.slotPtr (idx i).val).toNat ≤ y.toNat)
        (hi : y.toNat < (b.slotPtr (idx i).val).toNat + 88) : post.mem y = mid.mem y := by
      refine frame y (Nat.le_trans low lo) ?_ ?_
      all_goals
        rcases mine with h | h
        all_goals
          rw [h] at lo hi
          omega
    have at8 (k : UInt64) (le : k.toNat ≤ 80) :
        (b.slotPtr (idx i).val + k).toNat = (b.slotPtr (idx i).val).toNat + k.toNat :=
      u64_add_toNat_noWrap (by omega)
    have word (k : UInt64) (le : k.toNat ≤ 80) :
        post.readU64 (b.slotPtr (idx i).val + k) = mid.readU64 (b.slotPtr (idx i).val + k) := by
      have := at8 k le
      refine readU64_eq_of_mem_agree (by omega) fun x hx => head x ?_ ?_
      · have := hx.1
        omega
      · have := hx.2
        omega
    refine ⟨word _ (by decide), ?_, word _ (by decide)⟩
    have := at8 40 (by decide)
    have h40 : (40 : UInt64).toNat = 40 := rfl
    refine readPubkey_eq_of_memEqRange (by
      change (b.slotPtr (idx i).val + 40).toNat + 32 ≤ 2 ^ 64
      omega) fun x hx => ?_
    have from_ := hx.1
    have to_ := hx.2
    change (b.slotPtr (idx i).val + 40).toNat ≤ x.toNat at from_
    change x.toNat < (b.slotPtr (idx i).val + 40).toNat + 32 at to_
    exact head x (by omega) (by omega)
  have keptA := lenKept burn.account (Or.inl rfl)
  have keptM := lenKept burn.mint (Or.inr rfl)
  have nowA := now_of_commit b (full burn.account) accountW sizeA after (keptA.1.trans moved.accountSize)
  have nowM := now_of_commit b (full burn.mint) mintW sizeM after (keptM.1.trans moved.mintSize)
  have lamports (i : ι) : (b.acct (idx i)).lamports =
      mid.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) := by
    have info := b.slot_info (full i)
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
  have held (i : ι) (clean : idx i ∉ dirty) (j : Nat) (hj : j < (b.acct (idx i)).data.size) :
      mid.mem (AccountView.dataPtr (b.slotPtr (idx i).val) + UInt64.ofNat j) = byteArrayRead (b.acct (idx i)).data j :=
    clean_slot_mem_eq b (full i) clean same j hj
  have past {x y : ChainAcct} {n j : Nat} (hx : x.data.size = n) (hy : y.data.size = n) (big : ¬ j < n) :
      byteArrayRead x.data j = byteArrayRead y.data j := by
    unfold byteArrayRead
    rw [dite_eq_right (hx.symm ▸ big), dite_eq_right (hy.symm ▸ big)]
  have still (i : ι) (mine : idx i = A ∨ idx i = M) (now : ChainAcct) {n : Nat} (read : Now b (idx i) post n now) :
      now.owner = (b.acct (idx i)).owner ∧ now.lamports = (b.acct (idx i)).lamports := by
    have kept := lenKept i mine
    exact ⟨read.owner.trans (kept.2.1.trans (hdr i).2.1), read.lamports.trans (kept.2.2.trans (lamports i).symm)⟩
  have stillA := still burn.account (Or.inl rfl) _ nowA
  have stillM := still burn.mint (Or.inr rfl) _ nowM
  -- the token account outside the bytes that may change
  have bytesA (lo hi : Nat)
      (call : ∀ j, j < 165 → j < lo ∨ hi ≤ j →
        post.mem (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j) =
          mid.mem (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j)) :
      OnlyBytes lo hi (b.acct A) ((commitIx c ms sg final).acctOrEmpty (b.key A)) := by
    refine ⟨stillA.1, nowA.size.trans sizeA.symm, fun _ => stillA.2, fun j outside => ?_⟩
    by_cases small : j < 165
    · rw [nowA.byte j small, call j small outside]
      exact held burn.account cleanAccount j (sizeA.symm ▸ small)
    · exact past nowA.size sizeA small
  have at_ (j : Nat) (small : j < 165) :
      (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j).toNat = (b.slotPtr A.val).toNat + 88 + j :=
    (u64_add_ofNat_toNat_noWrap (by omega)).trans (congrArg (· + j) dataA)
  have wholeA : OnlyBytes 64 129 (b.acct A) ((commitIx c ms sg final).acctOrEmpty (b.key A)) := by
    refine bytesA 64 129 fun j small outside => ?_
    have := at_ j small
    exact frame (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j) (by omega) (by omega) (by omega)
  have keptA' : ∀ i, 76 ≤ i → i < 121 →
      byteArrayRead ((commitIx c ms sg final).acctOrEmpty (b.key A)).data i = byteArrayRead (b.acct A).data i := by
    intro j from_ to_
    have small : j < 165 := by omega
    have := at_ j small
    rw [nowA.byte j small, frame (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j) (by omega) (by omega)
      (by omega)]
    exact held burn.account cleanAccount j (sizeA.symm ▸ small)
  have mintBytes : OnlyBytes 36 44 (b.acct M) ((commitIx c ms sg final).acctOrEmpty (b.key M)) := by
    refine ⟨stillM.1, nowM.size.trans sizeM.symm, fun _ => stillM.2, fun j outside => ?_⟩
    by_cases small : j < 82
    · have here : (AccountView.dataPtr (b.slotPtr M.val) + UInt64.ofNat j).toNat = (b.slotPtr M.val).toNat + 88 + j :=
        (u64_add_ofNat_toNat_noWrap (by omega)).trans (congrArg (· + j) dataM)
      rw [nowM.byte j small,
        frame (AccountView.dataPtr (b.slotPtr M.val) + UInt64.ofNat j) (by omega) (by omega) (by omega)]
      exact held burn.mint cleanMint j (sizeM.symm ▸ small)
    · exact past nowM.size sizeM small
  -- the fields before
  have amountBefore : (b.acct A).splAmount = mid.readU64 (AccountView.dataPtr (b.slotPtr A.val) + 64) :=
    (clean_slot_u64 b (full burn.account) cleanAccount same (off := 64) (sizeA.symm ▸ by decide)).symm
  have supplyBefore : (b.acct M).splSupply = mid.readU64 (AccountView.dataPtr (b.slotPtr M.val) + 36) :=
    (clean_slot_u64 b (full burn.mint) cleanMint same (off := 36) (sizeM.symm ▸ by decide)).symm
  have mintBefore : (b.acct A).splMint = b.key M := by
    have first : (b.acct A).splMint = readPubkey mid (AccountView.dataPtr (b.slotPtr A.val)) := by
      have read := clean_slot_pubkey b (full burn.account) cleanAccount same (off := 0) (sizeA.symm ▸ by decide)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
      exact read.symm
    have named : readPubkey mid (AccountView.dataPtr (b.slotPtr A.val)) = accKey mid (b.slotPtr M.val) :=
      moved.accountMint
    exact first.trans (named.trans (hdr burn.mint).1)
  have ownerBefore : (b.acct A).splOwner = readPubkey mid (AccountView.dataPtr (b.slotPtr A.val) + 32) :=
    (clean_slot_pubkey b (full burn.account) cleanAccount same (off := 32) (sizeA.symm ▸ by decide)).symm
  have delegateOpt : (b.acct A).splDelegateOpt = mid.readU32 (AccountView.dataPtr (b.slotPtr A.val) + 72) :=
    (clean_slot_u32 b (full burn.account) cleanAccount same (off := 72) (sizeA.symm ▸ by decide)).symm
  have delegate : (b.acct A).splDelegateKey = readPubkey mid (AccountView.dataPtr (b.slotPtr A.val) + 76) :=
    (clean_slot_pubkey b (full burn.account) cleanAccount same (off := 76) (sizeA.symm ▸ by decide)).symm
  have allowance : (b.acct A).splAllowance = mid.readU64 (AccountView.dataPtr (b.slotPtr A.val) + 121) :=
    (clean_slot_u64 b (full burn.account) cleanAccount same (off := 121) (sizeA.symm ▸ by decide)).symm
  have authKey : accKey mid (b.slotPtr (idx burn.auth).val) = b.key (idx burn.auth) := (hdr burn.auth).1
  have debit : (burn.amount a).toNat ≤ (b.acct A).splAmount.toNat :=
    UInt64.le_iff_toNat_le.mp (amountBefore ▸ moved.debit)
  have supplied : (burn.amount a).toNat ≤ (b.acct M).splSupply.toNat :=
    UInt64.le_iff_toNat_le.mp (supplyBefore ▸ moved.supply)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun k notAccount notMint => ?_⟩
  · exact ⟨(hdr burn.account).2.1.symm.trans moved.accountOwner, sizeA, mintBefore⟩
  · exact ⟨(hdr burn.mint).2.1.symm.trans moved.mintOwner, sizeM⟩
  · change (b.acct A).splOwner = b.key (idx burn.auth) ∨
      ((b.acct A).splDelegateOpt = 1 ∧ (b.acct A).splDelegateKey = b.key (idx burn.auth) ∧
        (burn.amount a).toNat ≤ (b.acct A).splAllowance.toNat)
    rw [ownerBefore, delegateOpt, delegate, allowance, ← authKey]
    exact moved.allowed.imp id fun d => ⟨d.1, d.2.1, UInt64.le_iff_toNat_le.mp d.2.2⟩
  · change ((commitIx c ms sg final).acctOrEmpty (b.key A)).splAmount.toNat + (burn.amount a).toNat =
      (b.acct A).splAmount.toNat
    have now : ((commitIx c ms sg final).acctOrEmpty (b.key A)).splAmount = (b.acct A).splAmount - burn.amount a :=
      (nowA.word 64 (by decide)).trans (amountBefore ▸ moved.balance_after)
    rw [now, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr debit)]
    exact Nat.sub_add_cancel debit
  · change ((commitIx c ms sg final).acctOrEmpty (b.key M)).splSupply.toNat + (burn.amount a).toNat =
      (b.acct M).splSupply.toNat
    have now : ((commitIx c ms sg final).acctOrEmpty (b.key M)).splSupply = (b.acct M).splSupply - burn.amount a :=
      (nowM.word 36 (by decide)).trans (supplyBefore ▸ moved.supply_after)
    rw [now, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr supplied)]
    exact Nat.sub_add_cancel supplied
  · exact wholeA
  · exact keptA'
  · intro none
    change (b.acct A).splDelegateOpt = 0 at none
    rw [delegateOpt] at none
    refine bytesA 64 72 fun j small outside => ?_
    have := at_ j small
    have far : ¬ (mid.readU32 (AccountView.dataPtr (b.slotPtr A.val) + 72) = 1 ∧
        readPubkey mid (AccountView.dataPtr (b.slotPtr A.val) + 76) =
          accKey mid (b.slotPtr (idx burn.auth).val)) := fun d => by
      rw [none] at d
      exact absurd d.1 (by decide)
    have high : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j).toNat := by omega
    refine moved.tight far (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j) (Nat.le_trans stack high)
      (fun hit => ?_) (fun hit => ?_)
    · change inSpan (AccountView.dataPtr (b.slotPtr A.val) + 64) 8
        (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j) at hit
      unfold inSpan at hit
      omega
    · change inSpan (AccountView.dataPtr (b.slotPtr M.val) + 36) 8
        (AccountView.dataPtr (b.slotPtr A.val) + UInt64.ofNat j) at hit
      unfold inSpan at hit
      omega
  · exact mintBytes
  · exact ⟨stillA.2, stillM.2⟩
  · refine commitIx_agree b.hB (fun j hj key nodup y lo hi => ?_) (fun j hj key nodup => ?_)
    · have high : ACC_MEM_LO.toNat ≤ y.toNat :=
        Nat.le_trans (serializeTx_slot_info c ms sg ix Pubkey.zero b.hB hj nodup).1 lo
      have far (i : ι) (other : k ≠ b.key (idx i)) :
          y.toNat < (b.slotPtr (idx i).val).toNat ∨
            (b.slotPtr (idx i).val).toNat + (88 + (b.acct (idx i)).data.size + 10240) ≤ y.toNat := by
        have ne : (idx i).val ≠ j := fun same' => other (by
          change k = (ms[(idx i).val]'(idx i).isLt).key
          subst same'
          exact key.symm)
        have apart' := inSlotFull_disjoint_of_ne c ms sg ix pid b.hB (idx i).isLt hj ne (b.hNonDup _ (full i)) nodup
          (x := y) (by
          change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ y.toNat ∧ y.toNat <
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat +
              (88 + (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat)
          rw [key, room64]
          omega)
        change ¬ ((b.slotPtr (idx i).val).toNat ≤ y.toNat ∧ y.toNat < (b.slotPtr (idx i).val).toNat +
          (88 + (b.acct (idx i)).data.size + ABI.maxPermittedDataIncrease.toNat)) at apart'
        rw [room64] at apart'
        omega
      have farA := far burn.account notAccount
      have farM := far burn.mint notMint
      change y.toNat < (b.slotPtr A.val).toNat ∨
        (b.slotPtr A.val).toNat + (88 + (b.acct A).data.size + 10240) ≤ y.toNat at farA
      change y.toNat < (b.slotPtr M.val).toNat ∨
        (b.slotPtr M.val).toNat + (88 + (b.acct M).data.size + 10240) ≤ y.toNat at farM
      exact (after y high).trans (frame y high (by omega) (by omega))
    · exact (len_after_writes b same hj nodup).trans (by rw [key])

/-- `Burned` reads only the accounts. -/
private theorem burned_congr {c' c'' : Chain} {mint src auth : Pubkey} {amount : UInt64}
    (same : ∀ q, c'.accts q = c''.accts q) (burnt : Burned c c'' mint src auth amount) :
    Burned c c' mint src auth amount := by
  have eq (q : Pubkey) : c'.acctOrEmpty q = c''.acctOrEmpty q := by
    unfold Chain.acctOrEmpty
    rw [same q]
  exact ⟨burnt.source, burnt.mintAccount, burnt.allowed, eq src ▸ burnt.left, eq mint ▸ burnt.supply,
    eq src ▸ burnt.sourceBytes, eq src ▸ burnt.sourceKept, eq src ▸ burnt.sourceByOwner, eq mint ▸ burnt.mintBytes,
    eq src ▸ eq mint ▸ burnt.lamports⟩

namespace Handler

/-- What one successful instruction of a handler did whose `after` is the declared burn `burn`, signed for a program
address, made only when `when_` holds. With the burn: the one call is `Burn` of the declared amount to SPL Token with
these accounts and signer; the authority signed the transaction or is this program's address from the three seeds;
`Burned` holds; and apart from the token account and the mint the accounts are as the writes leave them. Without it:
no call, only the writes. -/
theorem ran_burn_signed {c' : Chain} {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {burn : SplBurnSignedCall (Fin n) α} {when_ : α → UInt64 → β → Bool}
    (declared : ∀ a slot new p, (h c.slot).after a slot new p = if when_ a slot new then burn.run a p
      else Pure.pure ())
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c' calls)
    (accountMint : burn.account ≠ burn.mint) (accountAuth : burn.account ≠ burn.auth)
    (mintAuth : burn.mint ≠ burn.auth)
    (clean : ∀ i, (h c.slot).targets i ≠ burn.account ∧ (h c.slot).targets i ≠ burn.mint)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        let writes := List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)
        if when_ v c.slot new then
          x.key burn.tokProg = splTokenProgId ∧
          (∃ made, calls = [made] ∧ made.Is splTokenProgId
            [(x.key burn.account, true, false), (x.key burn.mint, true, false), (x.key burn.auth, false, true)]
            (burnData (burn.amount v))) ∧
          (x.key burn.auth ∈ sg ∨
            (pdaDerive (pda3SeedsBytes burn.tag (x.key burn.seedAcct) (burn.bump v)) (pubkeyToBytes pid) =
                pubkeyToBytes (x.key burn.auth) ∧ ConcreteIsOffCurvePda (x.key burn.auth))) ∧
          Burned c c' (x.key burn.mint) (x.key burn.account) (x.key burn.auth) (burn.amount v) ∧
          WroteBut c c' pid writes [x.key burn.account, x.key burn.mint]
        else calls = [] ∧ WroteBut c c' pid writes [] := by
  obtain ⟨count, v, new, b, before, done, saw, sat, read, computed, apart, at_, memory, low, _, silent, policy, _,
    caller, privileges, _, wrote, stepped, agree, slotKept, made⟩ := Handler.ran h safe bound bounds success fits
  refine ⟨count, v, new, saw, sat, read, computed, apart, ?_⟩
  rw [declared] at stepped
  dsimp only
  split
  · next yes =>
    rw [ite_eq_left yes] at stepped
    let idx := prefixIndex n count
    have full : ∀ i, b.nonDup (idx i) = true := fun i => (at_ i).1
    have keys : ∀ i, b.key (idx i) = (trailingInputs c ms sg ix pid idx n).key i := fun i => (at_ i).2
    have inj : ∀ i j, idx i = idx j → i = j := fun i j same => Fin.ext (by
      have := congrArg Fin.val same
      exact this)
    have run : burn.run v (Query.slotCursor b idx) before = .ok () done := stepped
    have room : MathSpecs.StackRoom before 369 := by
      unfold MathSpecs.StackRoom
      rw [low]
      decide
    have outside (i : Fin n) (free : ∀ j, (h c.slot).targets j ≠ i) :
        idx i ∉ slotsListN k fun j => idx ((h c.slot).targets j) := fun member => by
      obtain ⟨j, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
      exact free j (inj _ _ same)
    have apartIdx {i j : Fin n} (ne : i ≠ j) : idx i ≠ idx j := fun same => ne (inj _ _ same)
    obtain ⟨tokenKey, auth, burnt, rest⟩ := burn.burned b idx full policy memory room caller privileges
      (outside _ fun j => (clean j).1) (outside _ fun j => (clean j).2) (apartIdx accountMint)
      (apartIdx accountAuth) (apartIdx mintAuth) run (final := done) (fun _ _ => rfl)
    obtain ⟨call, grown, is⟩ := burn.recorded b idx full room run
    have header (i : Fin n) : accKey before (b.slotPtr (idx i).val) = (trailingInputs c ms sg ix pid idx n).key i :=
      (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots memory (full i))).1.trans (keys i)
    simp only [keys] at tokenKey auth burnt rest
    simp only [header] at is
    rw [tokenKey] at is
    refine ⟨tokenKey, ⟨call, by
      rw [made, grown, silent]
      rfl, is⟩, auth, burned_congr agree burnt, WroteBut.of_agree wrote (fun q free => ?_) slotKept⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact (agree q).trans (rest q free.1 free.2)
  · next no =>
    rw [ite_eq_right no] at stepped
    cases stepped
    exact ⟨by rw [made, silent], WroteBut.of_agree wrote (fun q _ => agree q) slotKept⟩

end Handler

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurn.SplBurnSignedCall."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end LeanSVM.Verify
