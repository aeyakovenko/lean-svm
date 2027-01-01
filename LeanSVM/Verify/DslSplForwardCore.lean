import LeanSVM.Verify.DslCpiEffect

/-!
Core constructive forward execution engine for compiled `CPI.tokenTransferChecked` (unsigned)
and `mirrorExecTransferChecked` over ANY callee handler satisfying `TransferCalleeAdmits`
(shared by classic SPL Token v1 and Token-2022 165B / 170B ATAs).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiInvokeAuto.CpiMarshalForward
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.WireAuto.CpiBufAuto

/-- An account view pointer lying in the SVM account memory region (`ACC_MEM_LO..`) with 88B header room. -/
abbrev AccPtrOk (a : AccountView) : Prop :=
  ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64

theorem AccPtrOk.toWindow {a : AccountView} (h : AccPtrOk a) : AccWindow a :=
  ⟨Nat.le_trans (by decide) h.1, Nat.le_of_lt h.2⟩

/-- Exact post-state bundle returned by any forward SPL / Token-2022 `TransferChecked` theorem. -/
structure SplTransferFwdPost (s0 sPost : SvmState) (src dst : AccountView)
    (amt : UInt64) (stackUsed : UInt64) : Prop where
  srcBal   : splBalance sPost src = splBalance s0 src - amt
  dstBal   : splBalance sPost dst = splBalance s0 dst + amt
  frame    : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ inSpanNat (AccountView.dataPtr src + 64) 8 x →
    ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 x →
    sPost.mem x = s0.mem x
  traceLen : sPost.cpiTrace.length = s0.cpiTrace.length + 1
  stackSp  : sPost.stackSp = s0.stackSp - stackUsed
  handler  : sPost.cpiHandler = s0.cpiHandler
  caller   : sPost.callerProgramId = s0.callerProgramId
  slot     : sPost.slot = s0.slot

/-- What a 4-account `TransferChecked` needs of each account it passes. The authority can be the source itself.
    `TransferKeys` says which of the four are different accounts. -/
structure TransferAccounts (s0 : SvmState) (tokProg src mint dst auth : AccountView) : Prop where
  tokOk    : AccPtrOk tokProg
  srcOk    : AccPtrOk src
  mintOk   : AccPtrOk mint
  dstOk    : AccPtrOk dst
  authOk   : AccPtrOk auth
  caller   : ∀ a ∈ ([src, mint, dst, auth] : List AccountView), CallerAccount s0 a
  srcCon   : AgaveAuto.CallerSlotConsistent s0 src true
  mintCon  : AgaveAuto.CallerSlotConsistent s0 mint false
  dstCon   : AgaveAuto.CallerSlotConsistent s0 dst true
  authCon  : AgaveAuto.CallerSlotConsistent s0 auth false
  /-- A program recorded under the key of the mint or of the authority is that account. -/
  mintRec  : OwnRecord s0 mint
  authRec  : OwnRecord s0 auth
  srcWr    : accCallerWritable s0 src = true
  dstWr    : accCallerWritable s0 dst = true
  srcSpan  : (AccountView.dataPtr src).toNat + (s0.readU64 (src + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  dstSpan  : (AccountView.dataPtr dst).toNat + (s0.readU64 (dst + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  lensMax  : ∀ a ∈ ([src, mint, dst, auth] : List AccountView),
    s0.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  disjHdr  : ∀ a ∈ ([src, mint, dst, auth] : List AccountView),
    ∀ k : UInt64, k.toNat < 16 →
      ¬ inSpanNat (AccountView.dataPtr src + 64) 8 (a + ABI.accLamportsOffset + k) ∧
      ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 (a + ABI.accLamportsOffset + k)
  txOk     : s0.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  baseNone : s0.cpiBaselineMem = none
  unlinked : pubkeyToBytes (accKey s0 tokProg) ∉ s0.linkedCalleeProgs

/-- Source, mint and destination have different addresses, and one of them with the address of the authority is the
    authority. There are two ways to have this: the authority is a fourth account (`separate`), or it is the source
    (`self`). -/
structure TransferKeys (s0 : SvmState) (src mint dst auth : AccountView) : Prop where
  srcMint : accKey s0 src ≠ accKey s0 mint
  srcDst  : accKey s0 src ≠ accKey s0 dst
  mintDst : accKey s0 mint ≠ accKey s0 dst
  isAuth  : ∀ a ∈ ([src, mint, dst] : List AccountView), accKey s0 a = accKey s0 auth → a = auth

theorem TransferKeys.separate {s0 : SvmState} {src mint dst auth : AccountView}
    (h : ([src, mint, dst, auth].map (accKey s0)).Nodup) : TransferKeys s0 src mint dst auth := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  refine ⟨h.1.1, h.1.2.1, h.2.1.1, fun a ha same => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact absurd same h.1.2.2
  · exact absurd same h.2.1.2
  · exact absurd same h.2.2.1

theorem TransferKeys.self {s0 : SvmState} {src mint dst : AccountView}
    (h : ([src, mint, dst].map (accKey s0)).Nodup) : TransferKeys s0 src mint dst src := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  refine ⟨h.1.1, h.1.2, h.2.1, fun a ha same => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rfl
  · exact absurd same.symm h.1.1
  · exact absurd same.symm h.1.2

/-- An account of the call found by its address is that account. -/
private theorem TransferKeys.find {s0 : SvmState} {src mint dst auth : AccountView}
    (keys : TransferKeys s0 src mint dst auth) {a : AccountView}
    (ha : a ∈ ([src, mint, dst, auth] : List AccountView)) :
    [src, mint, dst, auth].find? (fun v => accKey s0 v == accKey s0 a) = some a := by
  have srcAuth := keys.isAuth src (by simp)
  have mintAuth := keys.isAuth mint (by simp)
  have dstAuth := keys.isAuth dst (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · simp
  · simp [keys.srcMint]
  · simp [keys.srcDst, keys.mintDst]
  · simp only [List.find?_cons, beq_self_eq_true]
    repeat' split
    all_goals simp_all

/-- Account-level structural geometry needed to marshal and commit a 4-account `TransferChecked` with four different
    accounts. -/
structure TransferViewsGeom (s0 : SvmState) (tokProg src mint dst auth : AccountView) : Prop
    extends TransferAccounts s0 tokProg src mint dst auth where
  nodup    : ([src, mint, dst, auth].map (accKey s0)).Nodup

/-- Standard 4-account `TransferChecked` callee proposal predicate: updates ONLY
    `[src.dataPtr + 64, +8)` and `[dst.dataPtr + 64, +8)`, preserving every other byte. -/
def TransferBalanceProposal (s0 : SvmState) (src dst : AccountView) (amt : UInt64)
    (u : SvmState) (prop : UInt64 → UInt8) : Prop :=
  memReadU64 prop (AccountView.dataPtr src + 64) = splBalance s0 src - amt ∧
  memReadU64 prop (AccountView.dataPtr dst + 64) = splBalance s0 dst + amt ∧
  ∀ x : UInt64,
    ¬ inSpanNat (AccountView.dataPtr src + 64) 8 x →
    ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 x →
    prop x = u.mem x

/-- Common callee-side obligation for both unsigned and 3-seed PDA-signed `TransferChecked`. -/
def TransferCalleeAdmits (s0 : SvmState) (tokProg src mint dst auth : AccountView)
    (amt : UInt64) (decimals : UInt8) : Prop :=
  ∀ (u : SvmState) (buf signersPtr : Ptr),
    let entries : List MetaEntry := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
    let views : List AccountView := [src, mint, dst, auth]
    let sgCount : UInt64 := if signersPtr == 0 then 0 else 1
    let L := metasFirstLayout buf entries views signersPtr sgCount
    let inv := L.call.inv u
    buf.toNat + 344 ≤ STACK_MEM_HI.toNat →
    0 < buf.toNat →
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) →
    u.callerProgramId = s0.callerProgramId →
    u.callerSlotPrivileges = s0.callerSlotPrivileges →
    inv.callerSlots = s0.callerSlots →
    inv.progKeyPtr = AccountView.keyPtr tokProg →
    inv.metasPtr = buf + 40 →
    inv.metasLen = 4 →
    inv.dataPtr = buf + 328 →
    inv.dataLen = 10 →
    inv.infos = expectedCpiInfosList s0 (buf + 104) views →
    decodeCpiMetas u.mem inv.metasPtr 4 = expectedCpiMetasList entries →
    u.mem (buf + 328) = 12 →
    memReadU64 u.mem (buf + 329) = amt →
    u.mem (buf + 337) = decimals →
    cpiAccountInfosValid u.mem inv = true →
    cpiPrivilegesValid u.mem inv = true →
    (accCallerSigner s0 auth = true ∨
      cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr auth) signersPtr sgCount = true) →
    ∃ prop, s0.cpiHandler u.mem inv = (0, prop) ∧ TransferBalanceProposal s0 src dst amt u prop

private theorem writeMetasList_bind4 (p : Ptr) (a0 a1 a2 a3 : AccountView)
    (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8) (k : SolanaM Unit) :
    (CPI.writeMeta p a0 w0 sg0 >>= fun _ => CPI.writeMeta (p + 16) a1 w1 sg1 >>= fun _ =>
      CPI.writeMeta (p + 32) a2 w2 sg2 >>= fun _ => CPI.writeMeta (p + 48) a3 w3 sg3 >>= fun _ => k) =
      (writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] >>= fun _ => k) := by
  simp only [writeMetasList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private theorem writeInfosList_bind4 (p : Ptr) (a0 a1 a2 a3 : AccountView) (k : SolanaM Unit) :
    (CPI.writeAccountInfo p a0 >>= fun _ => CPI.writeAccountInfo (p + 56) a1 >>= fun _ =>
      CPI.writeAccountInfo (p + 112) a2 >>= fun _ => CPI.writeAccountInfo (p + 168) a3 >>= fun _ => k) =
      (writeInfosList p [a0, a1, a2, a3] >>= fun _ => k) := by
  simp only [writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private theorem writeMetasList_fields (es : List MetaEntry) (p : Ptr) (s t : SvmState)
    (h : writeMetasList p es s = .ok () t) :
    t.cpiBaselineMem = s.cpiBaselineMem ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction es generalizing p s with
  | nil =>
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hB, hL⟩ := ih (p + 16) s1 h2
    replace h1 := (writeMeta_ok h1).2
    simp only [Bind.bind, SolanaM.bind, storeU64, storeU8] at h1
    cases h1
    exact ⟨hB, hL⟩

private theorem writeInfosList_fields (vs : List AccountView) (p : Ptr) (s t : SvmState)
    (h : writeInfosList p vs s = .ok () t) :
    t.cpiBaselineMem = s.cpiBaselineMem ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction vs generalizing p s with
  | nil =>
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, rfl⟩
  | cons v rest ih =>
    obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hB, hL⟩ := ih (p + 56) s1 h2
    simp only [CPI.writeAccountInfo, AccountView.dataLen, Bind.bind, SolanaM.bind, rawLoadU64,
      rawLoadU8, storeU64, storeU8] at h1
    cases h1
    exact ⟨hB, hL⟩

private theorem cpiModeOf_direct_of_not_mem (s : SvmState) (inv : CpiInvocation)
    (hNot : memReadBytes s.mem inv.progKeyPtr 32 ∉ s.linkedCalleeProgs) :
    cpiModeOf s inv = .direct := by
  unfold cpiModeOf
  have hFalse : s.linkedCalleeProgs.contains (memReadBytes s.mem inv.progKeyPtr 32) = false := by
    cases hC : s.linkedCalleeProgs.contains (memReadBytes s.mem inv.progKeyPtr 32)
    · rfl
    · exact absurd (List.contains_iff_mem.mp hC) hNot
  rw [hFalse]
  rfl

private theorem cpiDataLensValid_of_preserve (origMem prop : UInt64 → UInt8) (inv : CpiInvocation)
    (infos : List CpiAccountInfo)
    (hEq : ∀ i ∈ infos,
      memReadU64 origMem (i.lamportsPtr + 8) = i.dataLen ∧
      memReadU64 prop (i.infoPtr + 16) = i.dataLen ∧
      memReadU64 prop (i.lamportsPtr + 8) = i.dataLen ∧
      i.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    cpiDataLensValid origMem prop inv infos = true := by
  unfold cpiDataLensValid
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨hOrig, hInfo, hSlot, hMax⟩ := hEq i hi
  have hLe : decide (i.dataLen.toNat ≤ i.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) = true :=
    decide_eq_true (Nat.le_add_right _ _)
  have kept : cpiGrowthOk inv i i.dataLen = true := by simp [cpiGrowthOk]
  refine Bool.and_eq_true_iff.mpr ⟨by simp [hOrig], ?_⟩
  have agree : cpiLensAgree origMem prop i = true := by simp [cpiLensAgree, hInfo, hSlot]
  cases cpiMetaAllowsWrite origMem inv i <;> cases memEq32 origMem i.ownerPtr inv.progKeyPtr <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hInfo, agree,
      decide_eq_true hMax, hLe, kept, Bool.and_self]

private theorem inSpanNat_add64_ge_accLo {acc : UInt64} (hOk : AccPtrOk acc)
    (hSpan : (AccountView.dataPtr acc).toNat + 165 + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    {x : UInt64} (hIn : inSpanNat (AccountView.dataPtr acc + 64) 8 x) : ACC_MEM_LO.toNat ≤ x.toNat := by
  have hLo := hOk.1
  have hHi := hOk.2
  have hD : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hNW := u64_add_toNat_noWrap (a := AccountView.dataPtr acc) (b := 64) (by omega)
  unfold inSpanNat at hIn
  omega

private theorem mem_expectedCpiInfosList_4 (s : SvmState) (ip : Ptr) (a0 a1 a2 a3 : AccountView)
    {i : CpiAccountInfo} (hi : i ∈ expectedCpiInfosList s ip [a0, a1, a2, a3]) :
    (i = expectedCpiInfo s ip a0 ∧ a0 ∈ [a0, a1, a2, a3]) ∨
    (i = expectedCpiInfo s (ip + 56) a1 ∧ a1 ∈ [a0, a1, a2, a3]) ∨
    (i = expectedCpiInfo s (ip + 112) a2 ∧ a2 ∈ [a0, a1, a2, a3]) ∨
    (i = expectedCpiInfo s (ip + 168) a3 ∧ a3 ∈ [a0, a1, a2, a3]) := by
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false, u64_add_assoc,
    UInt64.reduceAdd] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simp⟩
  · exact Or.inr (Or.inl ⟨rfl, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp⟩))

private theorem decodeCpiInfos_4_dataLens (mem : UInt64 → UInt8) (ip : Ptr) (s : SvmState)
    (a0 a1 a2 a3 : AccountView)
    (h : decodeCpiInfos mem ip 4 = expectedCpiInfosList s ip [a0, a1, a2, a3]) :
    memReadU64 mem (ip + 16) = s.readU64 (a0 + ABI.accDataLenOffset) ∧
    memReadU64 mem (ip + 56 + 16) = s.readU64 (a1 + ABI.accDataLenOffset) ∧
    memReadU64 mem (ip + 112 + 16) = s.readU64 (a2 + ABI.accDataLenOffset) ∧
    memReadU64 mem (ip + 168 + 16) = s.readU64 (a3 + ABI.accDataLenOffset) := by
  simp only [decodeCpiInfos, expectedCpiInfosList, expectedCpiInfo, u64_add_assoc,
    UInt64.reduceAdd, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, _⟩ := h
  refine ⟨congrArg CpiAccountInfo.dataLen h0, ?_, ?_, ?_⟩
  · simpa [u64_add_assoc, UInt64.reduceAdd] using congrArg CpiAccountInfo.dataLen h1
  · simpa [u64_add_assoc, UInt64.reduceAdd] using congrArg CpiAccountInfo.dataLen h2
  · simpa [u64_add_assoc, UInt64.reduceAdd] using congrArg CpiAccountInfo.dataLen h3

private theorem expectedCpiInfo_eq_of_above {sA s0 : SvmState} {ip : Ptr} {a : AccountView}
    (ma : AccPtrOk a) (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x) :
    expectedCpiInfo sA ip a = expectedCpiInfo s0 ip a := by
  have hH := accHeader_eq_of_above ma.1 ma.2 hAbv
  simp only [expectedCpiInfo, hH.1, hH.2.1, hH.2.2]

private theorem resolveKey_4_0 (s : SvmState) (ip : Ptr) (a0 a1 a2 a3 : AccountView) :
    resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s ip [a0, a1, a2, a3]) (accKey s a0) =
      some (expectedCpiInfo s ip a0) := by
  have hK : cpiInfoKey s.mem (expectedCpiInfo s ip a0) = accKey s a0 := memReadPubkey_eq_readPubkey s _
  simp [expectedCpiInfosList, resolveKey, hK]

private theorem resolveKey_4_2 (s : SvmState) (ip : Ptr) (a0 a1 a2 a3 : AccountView)
    (h02 : accKey s a0 ≠ accKey s a2) (h12 : accKey s a1 ≠ accKey s a2) :
    resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s ip [a0, a1, a2, a3]) (accKey s a2) =
      some (expectedCpiInfo s (ip + 112) a2) := by
  have hK : ∀ a p, cpiInfoKey s.mem (expectedCpiInfo s p a) = accKey s a := fun a p =>
    memReadPubkey_eq_readPubkey s _
  unfold resolveKey
  simp only [expectedCpiInfosList, List.find?, hK, u64_add_assoc, UInt64.reduceAdd]
  have hB0 : @BEq.beq Pubkey instBEqOfDecidableEq (accKey s a0) (accKey s a2) = false := decide_eq_false h02
  have hB1 : @BEq.beq Pubkey instBEqOfDecidableEq (accKey s a1) (accKey s a2) = false := decide_eq_false h12
  have hB2 : @BEq.beq Pubkey instBEqOfDecidableEq (accKey s a2) (accKey s a2) = true := decide_eq_true rfl
  simp only [hB0, hB1, hB2]

theorem buf_add_ne_zero {buf k : Ptr} (hPos : 0 < buf.toNat)
    (hSum : buf.toNat + k.toNat < 2 ^ 64) : buf + k ≠ 0 := fun hz => by
  have hEq := congrArg UInt64.toNat hz
  rw [u64_add_toNat_noWrap hSum, UInt64.toNat_zero] at hEq
  omega

private theorem transfer_accInfosValid_4 {sA u : SvmState} {inv : CpiInvocation}
    {ip : Ptr} {src mint dst auth : AccountView}
    (hInfos : inv.infos = expectedCpiInfosList sA ip [src, mint, dst, auth])
    (hPriv : inv.callerSlotPrivileges = sA.callerSlotPrivileges)
    (slots : inv.callerSlots = sA.callerSlots)
    (hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = sA.mem x)
    (hCaller : ∀ a ∈ ([src, mint, dst, auth] : List AccountView), CallerAccount sA a) :
    cpiAccountInfosValid u.mem inv = true := by
  refine cpiAccountInfosValid_of_all u.mem inv ?_ ?_
    (by rw [hInfos]; exact expectedCpiInfosList_keyed ip _ slots hAbv hCaller)
  · rw [hInfos]
    apply List.all_eq_true.mpr
    intro i hi
    rcases mem_expectedCpiInfosList_4 sA ip src mint dst auth hi with
      ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact expectedCpiInfo_pinned sA _ src (hCaller src ha)
    · exact expectedCpiInfo_pinned sA _ mint (hCaller mint ha)
    · exact expectedCpiInfo_pinned sA _ dst (hCaller dst ha)
    · exact expectedCpiInfo_pinned sA _ auth (hCaller auth ha)
  · rw [hInfos, hPriv]
    apply List.all_eq_true.mpr
    intro i hi
    rcases mem_expectedCpiInfosList_4 sA ip src mint dst auth hi with
      ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (hCaller src ha).2.2.1
    · exact (hCaller mint ha).2.2.1
    · exact (hCaller dst ha).2.2.1
    · exact (hCaller auth ha).2.2.1

/-- A write to the two balances leaves the lamports of every account passed. -/
theorem transfer_lamportsBalanced {s0 sA u : SvmState} {inv : CpiInvocation} {prop : UInt64 → UInt8}
    {ip src dst : Ptr} {amt : UInt64} {views : List AccountView}
    (hInfos : inv.infos = expectedCpiInfosList sA ip views)
    (hViewsOk : ∀ a ∈ views, AccPtrOk a)
    (hDisjHdr : ∀ a ∈ views, ∀ k : UInt64, k.toNat < 16 →
      ¬ inSpanNat (AccountView.dataPtr src + 64) 8 (a + ABI.accLamportsOffset + k) ∧
      ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 (a + ABI.accLamportsOffset + k))
    (hProp : TransferBalanceProposal s0 src dst amt u prop) :
    cpiLamportsBalanced u.mem prop inv = true := by
  have listed : ∀ (ip : Ptr) (views : List AccountView), ∀ info ∈ expectedCpiInfosList sA ip views,
      ∃ a ∈ views, info.lamportsPtr = a + ABI.accLamportsOffset := by
    intro ip views
    induction views generalizing ip with
    | nil => exact fun _ h => (nomatch h)
    | cons a rest ih =>
      intro info h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · obtain ⟨b, hb, eq⟩ := ih _ info h
        exact ⟨b, List.mem_cons_of_mem _ hb, eq⟩
  refine beq_iff_eq.mpr (ConstructiveAuto.cpiLamportsSumDedup_eq_of_pointwise _ fun info hm _ => ?_).symm
  have hMem := cpiActiveInfos_mem hm
  rw [hInfos] at hMem
  obtain ⟨a, ha, eq⟩ := listed _ _ info hMem
  have ok := hViewsOk a ha
  have h72 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := u64_add_toNat_noWrap (b := 72) (by
    have := ok.2
    have width : (72 : UInt64).toNat = 72 := rfl
    omega)
  rw [eq, memReadU64_eq_readU64 { u with mem := prop }, memReadU64_eq_readU64 u]
  refine readU64_eq_of_memEqRange (s1 := { u with mem := prop }) (s2 := u) (by
    have := ok.2
    omega) fun x hx => ?_
  have inside : (x - (a + ABI.accLamportsOffset)).toNat < 8 := by
    have h1 := hx.1
    have h2 := hx.2
    have width : (8 : UInt64).toNat = 8 := rfl
    rw [u64_sub_toNat_noWrap h1]
    omega
  have back : a + ABI.accLamportsOffset + (x - (a + ABI.accLamportsOffset)) = x := by
    rw [UInt64.add_comm, UInt64.sub_add_cancel]
  have h := hDisjHdr a ha (x - (a + ABI.accLamportsOffset)) (by omega)
  rw [back] at h
  exact hProp.2.2 x h.1 h.2

/-- The length cell, counted from the lamports cell. -/
theorem lamportsCell_len (a k : UInt64) : a + ABI.accLamportsOffset + (8 + k) = a + ABI.accDataLenOffset + k := by
  rw [← UInt64.add_assoc, UInt64.add_assoc a]
  rfl

private theorem transfer_dataLensValid_4 {s0 sA u : SvmState} {inv : CpiInvocation} {prop : UInt64 → UInt8}
    {buf : Ptr} {src mint dst auth : AccountView} {amt : UInt64}
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hInfos : inv.infos = expectedCpiInfosList sA (buf + 104) [src, mint, dst, auth])
    (hDec : decodeCpiInfos u.mem (buf + 104) 4 = expectedCpiInfosList sA (buf + 104) [src, mint, dst, auth])
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = sA.mem x)
    (hViewsOk : ∀ a ∈ ([src, mint, dst, auth] : List AccountView), AccPtrOk a)
    (hLensMax : ∀ a ∈ ([src, mint, dst, auth] : List AccountView),
      sA.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hDisjHdr : ∀ a ∈ ([src, mint, dst, auth] : List AccountView),
      ∀ k : UInt64, k.toNat < 8 →
        ¬ inSpanNat (AccountView.dataPtr src + 64) 8 (a + ABI.accDataLenOffset + k) ∧
        ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 (a + ABI.accDataLenOffset + k))
    (hProp : TransferBalanceProposal s0 src dst amt u prop)
    (hStackPres : ∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x) :
    cpiDataLensValid u.mem prop inv (cpiActiveInfos u.mem inv) = true := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hDL4 := decodeCpiInfos_4_dataLens u.mem (buf + 104) sA src mint dst auth hDec
  apply cpiDataLensValid_active
  refine cpiDataLensValid_of_preserve _ _ _ _ ?_
  intro info hInfo
  rw [hInfos] at hInfo
  have hCheckOne : ∀ (a : AccountView) (ip : Ptr), a ∈ ([src, mint, dst, auth] : List AccountView) →
      ip.toNat + 56 ≤ STACK_MEM_HI.toNat →
      memReadU64 u.mem (ip + 16) = sA.readU64 (a + ABI.accDataLenOffset) →
      info = expectedCpiInfo sA ip a →
      memReadU64 u.mem (info.lamportsPtr + 8) = info.dataLen ∧
      memReadU64 prop (info.infoPtr + 16) = info.dataLen ∧
      memReadU64 prop (info.lamportsPtr + 8) = info.dataLen ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro a ip ha hIpHi hUInfo rfl
    have ma := hViewsOk a ha
    have hLamp8 : a + ABI.accLamportsOffset + 8 = a + ABI.accDataLenOffset := by
      rw [u64_add_assoc]
      rfl
    have hOrig : memReadU64 u.mem (a + ABI.accLamportsOffset + 8) = sA.readU64 (a + ABI.accDataLenOffset) := by
      rw [hLamp8, memReadU64_eq_readU64]
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hMa1 := ma.1
      have hMa2 := ma.2
      have hNW := u64_add_toNat_noWrap (a := a) (b := ABI.accDataLenOffset) (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => hAbv x (by
        have := hx.1
        omega)
    have hSlot : memReadU64 prop (a + ABI.accLamportsOffset + 8) = sA.readU64 (a + ABI.accDataLenOffset) := by
      rw [← hOrig]
      apply Token2022Cpi.read_congr
      intro k hk
      rw [hLamp8]
      exact hProp.2.2 _ (hDisjHdr a ha k hk).1 (hDisjHdr a ha k hk).2
    have hInfoLen : memReadU64 prop (ip + 16) = sA.readU64 (a + ABI.accDataLenOffset) := by
      rw [← hUInfo]
      apply Token2022Cpi.read_congr
      intro k hk
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hNW1 := u64_add_toNat_noWrap (a := ip) (b := 16) (by omega)
      have hNW2 := u64_add_toNat_noWrap (a := ip + 16) (b := k) (by omega)
      exact hStackPres _ (by omega)
    exact ⟨hOrig, hInfoLen, hSlot, hLensMax a ha⟩
  have hSlotHi : ∀ k : UInt64, k.toNat + 56 ≤ 344 → (buf + k).toNat + 56 ≤ STACK_MEM_HI.toNat := by
    intro k hk
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  rcases mem_expectedCpiInfosList_4 sA (buf + 104) src mint dst auth hInfo with
    ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  · exact hCheckOne src (buf + 104) ha (hSlotHi 104 (by decide)) hDL4.1 rfl
  · have hEq : buf + 104 + 56 = buf + 160 := by
      rw [u64_add_assoc]
      rfl
    exact hCheckOne mint (buf + 104 + 56) ha (hEq ▸ hSlotHi 160 (by decide)) hDL4.2.1 rfl
  · have hEq : buf + 104 + 112 = buf + 216 := by
      rw [u64_add_assoc]
      rfl
    exact hCheckOne dst (buf + 104 + 112) ha (hEq ▸ hSlotHi 216 (by decide)) hDL4.2.2.1 rfl
  · have hEq : buf + 104 + 168 = buf + 272 := by
      rw [u64_add_assoc]
      rfl
    exact hCheckOne auth (buf + 104 + 168) ha (hEq ▸ hSlotHi 272 (by decide)) hDL4.2.2.2 rfl

private theorem store_transferData_ok (sA : SvmState) (buf amt : UInt64) (decimals : UInt8)
    (hBuf : buf = sA.stackSp - 344) :
    ∃ s1 sD0 sD1 sD2,
      stackAlloc 344 sA = .ok buf s1 ∧ s1 = { sA with stackSp := buf } ∧
      storeU8 (buf + 328) 0 12 s1 = .ok () sD0 ∧
      storeU64 (buf + 328) 1 amt sD0 = .ok () sD1 ∧
      storeU8 (buf + 328) 9 decimals sD1 = .ok () sD2 ∧
      sD2.cpiBaselineMem = sA.cpiBaselineMem ∧ sD2.linkedCalleeProgs = sA.linkedCalleeProgs ∧
      sD2.mem (buf + 337) = decimals := by
  subst hBuf
  have hAl : ((344 : UInt64) + 7 &&& 18446744073709551608) = 344 := by decide
  have hAlloc : stackAlloc 344 sA = .ok (sA.stackSp - 344) { sA with stackSp := sA.stackSp - 344 } := by
    unfold stackAlloc rawStackAlloc
    rw [hAl]
  exact ⟨_, _, _, _, hAlloc, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [SvmState.writeU8, u64_add_assoc, UInt64.reduceAdd]⟩

theorem bind_step_eq {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s s' : SvmState} {a : α} (h : m s = .ok a s') : (m >>= k) s = k a s' := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem mirrorExecTransferChecked_step
    {tokProg src mint dst auth : AccountView} {accs4Ptr signersPtr buf : Ptr}
    {amt : UInt64} {decimals : UInt8} {sA s1 sD0 sD1 sD2 sM sI u : SvmState}
    (hA0 : sA.readU64 accs4Ptr = src) (hA1 : sA.readU64 (accs4Ptr + 8) = mint)
    (hA2 : sA.readU64 (accs4Ptr + 16) = dst) (hA3 : sA.readU64 (accs4Ptr + 24) = auth)
    (above : ∀ a ∈ ([src, mint, dst, auth] : List AccountView), ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (hAlloc : stackAlloc 344 sA = .ok buf s1) (hD0 : storeU8 (buf + 328) 0 12 s1 = .ok () sD0)
    (hD1 : storeU64 (buf + 328) 1 amt sD0 = .ok () sD1) (hD2 : storeU8 (buf + 328) 9 decimals sD1 = .ok () sD2)
    (hM : writeMetasList (buf + 40) [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)] sD2 = .ok () sM)
    (hI : writeInfosList (buf + 104) [src, mint, dst, auth] sM = .ok () sI)
    (hX : CPI.writeInstruction buf tokProg.keyPtr (buf + 40) 4 (buf + 328) 10 sI = .ok () u) :
    mirrorExecTransferChecked tokProg accs4Ptr amt decimals signersPtr sA =
      (do
        let rc ← sysInvokeSignedC buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
        SolanaM.require (rc == 0) rc) u := by
  have check (a : Ptr) (h : a ∈ ([src, mint, dst, auth] : List AccountView)) :
      inputAddr a (ABI.accDataLenOffset + 8) sA = .ok a sA :=
    inputAddr_ok (room := ABI.accDataLenOffset + 8) (above a h).1 (above a h).2 sA
  unfold mirrorExecTransferChecked
  rw [bind_step_eq (show loadU64 accs4Ptr 0 sA = .ok src sA by simp only [loadU64, rawLoadU64, u64_add_0, hA0]),
    bind_step_eq (check src (by simp)),
    bind_step_eq (show loadU64 accs4Ptr 8 sA = .ok mint sA by simp only [loadU64, rawLoadU64, hA1]),
    bind_step_eq (check mint (by simp)),
    bind_step_eq (show loadU64 accs4Ptr 16 sA = .ok dst sA by simp only [loadU64, rawLoadU64, hA2]),
    bind_step_eq (check dst (by simp)),
    bind_step_eq (show loadU64 accs4Ptr 24 sA = .ok auth sA by simp only [loadU64, rawLoadU64, hA3]),
    bind_step_eq (check auth (by simp)),
    bind_step_eq hAlloc, bind_step_eq hD0, bind_step_eq hD1, bind_step_eq hD2]
  rw [writeMetasList_bind4, writeInfosList_bind4, bind_step_eq hM, bind_step_eq hI, bind_step_eq hX]

theorem mirrorExec_stage_and_marshal
    {tokProg src mint dst auth : AccountView} {accs4Ptr signersPtr buf : Ptr}
    {amt : UInt64} {decimals : UInt8} {sA : SvmState}
    (hBufEq : buf = sA.stackSp - 344)
    (hALo : 345 ≤ sA.stackSp.toNat) (hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA0 : sA.readU64 accs4Ptr = src) (hA1 : sA.readU64 (accs4Ptr + 8) = mint)
    (hA2 : sA.readU64 (accs4Ptr + 16) = dst) (hA3 : sA.readU64 (accs4Ptr + 24) = auth)
    (hViewsWin : ∀ a ∈ ([src, mint, dst, auth] : List AccountView), AccWindow a)
    (above : ∀ a ∈ ([src, mint, dst, auth] : List AccountView), ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (hPlain : ∀ a ∈ ([src, dst] : List AccountView), sA.readU8 (a + ABI.accIsExecutableOffset) = 0) :
    let entries : List MetaEntry := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
    let views : List AccountView := [src, mint, dst, auth]
    let L := metasFirstLayout buf entries views signersPtr (if signersPtr == 0 then 0 else 1)
    ∃ (u : SvmState),
      mirrorExecTransferChecked tokProg accs4Ptr amt decimals signersPtr sA =
        (do
          let rc ← sysInvokeSignedC L.call.ixPtr L.call.infosPtr L.call.infosLen
            L.call.seedsPtr L.call.seedsLen
          SolanaM.require (rc == 0) rc) u ∧
      CpiInvokeSpec sA u L.call tokProg ⟨buf + 328, 10⟩ entries views ∧
      CpiScratchFrame buf sA.stackSp sA u ∧
      (L.call.inv u).metasPtr = buf + 40 ∧
      (L.call.inv u).metasLen = 4 ∧
      (L.call.inv u).dataLen = 10 ∧
      cpiMetaFlagsValid u.mem (L.call.inv u).metasPtr 4 = true ∧
      u.mem (buf + 328) = 12 ∧
      memReadU64 u.mem (buf + 329) = amt ∧
      u.mem (buf + 337) = decimals ∧
      u.cpiBaselineMem = sA.cpiBaselineMem ∧
      u.linkedCalleeProgs = sA.linkedCalleeProgs ∧
      L.ixPtr ≠ 0 := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h344Val : (344 : UInt64).toNat = 344 := rfl
  have h344Lt : (344 : UInt64) < sA.stackSp := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hBufSub : buf.toNat = sA.stackSp.toNat - 344 := by
    rw [hBufEq]
    exact u64_sub_toNat_noWrap (by omega)
  obtain ⟨_, bg, sc0⟩ := CpiScratchBudget.alloc_frame_eq (s := sA) (reserve := 344) (buf := buf)
    (by decide) ⟨by omega, hAHi⟩ h344Lt hBufEq.symm
  obtain ⟨s1, sD0, sD1, sD2, hAlloc, hS1Eq, hD0, hD1, hD2, hD2Base, hD2Link, hD2Byte⟩ :=
    store_transferData_ok sA buf amt decimals hBufEq
  have h337 : buf + 328 + 9 = buf + 337 := by
    rw [u64_add_assoc]
    rfl
  have hD2' : storeU8 (buf + 337) 0 decimals sD1 = .ok () sD2 := by
    unfold storeU8 at hD2 ⊢
    rwa [u64_add_0, ← h337]
  obtain ⟨sc1, br1, -⟩ := bg.step_op_u64 (hS1Eq ▸ sc0) (k := 328) (by decide) hD0 hD1
  obtain ⟨_, wD2⟩ := bg.storeU8_step (k := 337) (by decide) hD2'
  have scD2 := sc1.step_storeU8 ((u64_add_0 (buf + 337)).symm ▸ bg.fit (k := 337) (w := 1) (by decide)) hD2'
  let entries : List MetaEntry := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  let views : List AccountView := [src, mint, dst, auth]
  let sgCount : UInt64 := if signersPtr == 0 then 0 else 1
  let L := metasFirstLayout buf entries views signersPtr sgCount
  have hEL : entries.length = 4 := rfl
  have hVL : views.length = 4 := rfl
  have hFitL : L.Fits buf sA.stackSp :=
    bg.fits_metasFirst (entries := entries) (views := views) (groups := signersPtr) (count := sgCount)
      (by
        rw [hEL, hVL]
        decide)
      (by
        rw [hEL]
        decide)
      (by
        rw [hVL]
        decide)
  have hMetasFit : L.metasPtr.toNat + 16 * L.entries.length ≤ STACK_MEM_HI.toNat := by
    have h40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    change (buf + 40).toNat + 64 ≤ _
    omega
  have hEntriesPlain : ∀ e ∈ L.entries, AccWindow e.1 := fun e he => by
    have : e.1 ∈ ([src, mint, dst, auth] : List AccountView) := by
      change e ∈ [((src, 1, 0) : MetaEntry), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
    exact hViewsWin _ this
  have hWrites : PlainWrites sD2 L.entries := by
    intro e he
    have far : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have plainAt (a : AccountView) (listed : a ∈ ([src, dst] : List AccountView)) (win : AccWindow a) :
        sD2.readU8 (a + ABI.accIsExecutableOffset) = 0 := by
      have three : (a + ABI.accIsExecutableOffset).toNat = a.toNat + 3 :=
        u64_add_ofNat_toNat_noWrap (k := 3) (by have := win.2; omega)
      refine Eq.trans ?_ (hPlain a listed)
      exact scD2.outside _ (.inr (by have := win.1; omega))
    change e ∈ [((src, 1, 0) : MetaEntry), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact .inr (plainAt src (by simp) (hViewsWin _ (by simp)))
    · exact .inl rfl
    · exact .inr (plainAt dst (by simp) (hViewsWin _ (by simp)))
    · exact .inl rfl
  obtain ⟨sM, hM⟩ := writeMetasList_ok L.entries L.metasPtr sD2 hMetasFit hEntriesPlain hWrites
  obtain ⟨sI, hI⟩ := writeInfosList_ok L.views L.infosPtr sM
  obtain ⟨u, hX⟩ := writeInstruction_ok L.ixPtr tokProg.keyPtr L.metasPtr
    (UInt64.ofNat L.entries.length) (buf + 328) 10 sI
  have hMFields := writeMetasList_fields L.entries L.metasPtr sD2 sM hM
  have hIFields := writeInfosList_fields L.views L.infosPtr sM sI hI
  have hXFields : u.cpiBaselineMem = sI.cpiBaselineMem ∧ u.linkedCalleeProgs = sI.linkedCalleeProgs := by
    simp only [CPI.writeInstruction, Bind.bind, SolanaM.bind, storeU64] at hX
    cases hX
    exact ⟨rfl, rfl⟩
  obtain ⟨wire, mPtrEq, scU, wAllMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 328)
    (kM := 40) (kI := 104) (wM := 64) (wI := 224) tokProg ⟨buf + 328, 10⟩ hFitL scD2 hViewsWin
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hM hI hX
  have hFlagsM := marshalLayout_metaFlags .metasFirst L tokProg ⟨buf + 328, 10⟩ hFitL
    hViewsWin scD2 (by
      intro e he
      simp only [L, metasFirstLayout, entries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨UInt8.le_refl 1, UInt8.zero_le⟩
      · exact ⟨UInt8.zero_le, UInt8.zero_le⟩
      · exact ⟨UInt8.le_refl 1, UInt8.zero_le⟩
      · exact ⟨UInt8.zero_le, UInt8.le_refl 1⟩) (bind_unit_ok hM (bind_unit_ok hI hX))
  have mLenEq : (L.call.inv u).metasLen.toNat = 4 := by
    have h1 := congrArg List.length wire.metas
    rw [decodeCpiMetas_length] at h1
    exact h1
  have mLen4 : (L.call.inv u).metasLen = 4 := UInt64.toNat_inj.mp mLenEq
  have brU := (br1.preserveSpan bg (k1 := 328) (k2 := 337) (w1 := 9) (w2 := 1) (by decide) (by decide)
    rfl (Or.inl (by decide)) wD2).preserveSpan bg (k1 := 328) (k2 := 0) (w1 := 9) (w2 := 328)
    (by decide) (by decide) rfl (Or.inr (by decide)) wAllMem
  have hBr2 : memReadBytes u.mem (buf + 328) 9 = 12 :: u64ToLeBytes amt := by
    have hL : ([12] ++ u64ToLeBytes amt).length = 9 := by simp [u64ToLeBytes]
    have hEq := brU.2
    rw [hL, List.singleton_append] at hEq
    exact hEq
  have hAmtU : memReadU64 u.mem (buf + 329) = amt := by
    have hL8 : (u64ToLeBytes amt).length = 8 := by simp [u64ToLeBytes]
    have h329 : buf + 328 + 1 = buf + 329 := by
      rw [u64_add_assoc]
      rfl
    have hBytesAmt : memReadBytes u.mem (buf + 329) (u64ToLeBytes amt).length = u64ToLeBytes amt := by
      rw [hL8, ← h329]
      exact (List.cons.inj hBr2).2
    rw [memReadU64_eq_readU64]
    exact BytesReady.to_readU64 (s := u) (p := buf + 329) (v := amt)
      ⟨Nat.le_of_lt (bg.lim (k := 329) (w := 8) (by decide)), hBytesAmt⟩
  have hDecU : u.mem (buf + 337) = decimals := by
    rw [wAllMem (buf + 337) (by
      unfold inSpanNat
      have h0 : (buf + 0).toNat = buf.toNat := by rw [u64_add_0]
      have h337 : (337 : UInt64).toNat = 337 := rfl
      have hAdd := u64_add_toNat_noWrap (a := buf) (b := 337) (by omega)
      omega)]
    exact hD2Byte
  have hIxHdr := IxHdrReady.of_write (bg.hi0 (w := 40) (by decide)) hX
  refine ⟨u, ?_, wire, scU, mPtrEq, mLen4, hIxHdr.2.2.2.2.2, mPtrEq ▸ hFlagsM,
    (List.cons.inj hBr2).1, hAmtU, hDecU,
    hXFields.1.trans (hIFields.1.trans (hMFields.1.trans hD2Base)),
    hXFields.2.trans (hIFields.2.trans (hMFields.2.trans hD2Link)), bg.nz0⟩
  exact mirrorExecTransferChecked_step hA0 hA1 hA2 hA3 above hAlloc hD0 hD1 hD2 hM hI hX

/-- Constructive forward execution of `mirrorExecTransferChecked` for ANY callee handler satisfying
    `TransferCalleeAdmits` (shared by classic SPL v1 and Token-2022, unsigned and PDA-signed). The authority is a fourth
    account or the source. -/
theorem mirrorExecTransferChecked_fwd_keys
    {tokProg src mint dst auth : AccountView} {accs4Ptr signersPtr : Ptr}
    {amt : UInt64} {decimals : UInt8} {s0 sA : SvmState}
    (geom : TransferAccounts s0 tokProg src mint dst auth) (keys : TransferKeys s0 src mint dst auth)
    (hAH : sA.cpiHandler = s0.cpiHandler) (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASlot : sA.slot = s0.slot) (hATx : sA.txDataAllocated = s0.txDataAllocated)
    (hABase : sA.cpiBaselineMem = s0.cpiBaselineMem)
    (_hALink : sA.linkedCalleeProgs = s0.linkedCalleeProgs)
    (hATrace : sA.cpiTrace = s0.cpiTrace)
    (hALens : sA.callerSlots = s0.callerSlots)
    (hALo : 345 ≤ sA.stackSp.toNat) (hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 accs4Ptr = src) (hA1 : sA.readU64 (accs4Ptr + 8) = mint)
    (hA2 : sA.readU64 (accs4Ptr + 16) = dst) (hA3 : sA.readU64 (accs4Ptr + 24) = auth)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hSpSub : s0.stackSp - (s0.stackSp - (sA.stackSp - 344)) = sA.stackSp - 344)
    (hSeeds : ∀ u, CpiScratchFrame (sA.stackSp - 344) sA.stackSp sA u →
      let L := metasFirstLayout (sA.stackSp - 344)
        [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
        [src, mint, dst, auth] signersPtr (if signersPtr == 0 then 0 else 1)
      cpiSignerSeedsValid u.mem (L.call.inv u) = true ∧
      (accCallerSigner s0 auth = true ∨
        cpiSignedBySeeds u.mem u.callerProgramId auth.keyPtr signersPtr
          (if signersPtr == 0 then 0 else 1) = true))
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst auth amt decimals) :
    ∃ sPost, mirrorExecTransferChecked tokProg accs4Ptr amt decimals signersPtr sA = .ok () sPost ∧
      SplTransferFwdPost s0 sPost src dst amt (s0.stackSp - (sA.stackSp - 344)) := by
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAbvAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx =>
    hAbvA x (by omega)
  let buf := sA.stackSp - 344
  have h344Val : (344 : UInt64).toNat = 344 := rfl
  have hBufSub : buf.toNat = sA.stackSp.toNat - 344 := u64_sub_toNat_noWrap (by omega)
  let entries : List MetaEntry := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  let views : List AccountView := [src, mint, dst, auth]
  let sgCount : UInt64 := if signersPtr == 0 then 0 else 1
  let L := metasFirstLayout buf entries views signersPtr sgCount
  have hViewsOk : ∀ a ∈ views, AccPtrOk a := by
    intro a ha
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact geom.srcOk
    · exact geom.mintOk
    · exact geom.dstOk
    · exact geom.authOk
  have hViewsWin : ∀ a ∈ views, AccWindow a := fun a ha => (hViewsOk a ha).toWindow
  have hEntriesWin : ∀ e ∈ entries, AccWindow e.1 := fun e he => by
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact geom.srcOk.toWindow
    · exact geom.mintOk.toWindow
    · exact geom.dstOk.toWindow
    · exact geom.authOk.toWindow
  obtain ⟨u, hStepExec, wire, scU, mPtrEq, mLen4, hDataLen10, hFlags4, hOp12, hAmtU, hDecU,
      hUBaseA, hULinkA, hIxNz⟩ :=
    mirrorExec_stage_and_marshal (tokProg := tokProg) (src := src) (mint := mint) (dst := dst)
      (auth := auth) (accs4Ptr := accs4Ptr) (signersPtr := signersPtr) (buf := buf) (amt := amt)
      (decimals := decimals) rfl hALo hAHi hA0 hA1 hA2 hA3 hViewsWin hViewsOk (fun a ha => by
        have far : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have plainOf (a : AccountView) (ok : AccPtrOk a) (con : AgaveAuto.CallerSlotConsistent s0 a true) :
            sA.readU8 (a + ABI.accIsExecutableOffset) = 0 := by
          have three : (a + ABI.accIsExecutableOffset).toNat = a.toNat + 3 :=
            u64_add_ofNat_toNat_noWrap (k := 3) (by have := ok.toWindow.2; omega)
          exact (hAbvA _ (by have := ok.toWindow.1; omega)).trans con.plain.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact plainOf _ geom.srcOk geom.srcCon
        · exact plainOf _ geom.dstOk geom.dstCon)
  have hKeyEqA : ∀ a, AccPtrOk a → accKey sA a = accKey s0 a := fun a ma => key_eq_abv a ma.1 ma.2 hAbvAcc
  have hOwnEqA : ∀ a, AccPtrOk a → accOwner sA a = accOwner s0 a := fun a ma => owner_eq_abv a ma.1 ma.2 hAbvAcc
  have hLenEqA : ∀ a, AccPtrOk a →
      sA.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) := fun a ma =>
    (accHeader_eq_of_above ma.1 ma.2 hAbvAcc).1
  have hKeysA : TransferKeys sA src mint dst auth := by
    have authEq := hKeyEqA auth geom.authOk
    refine ⟨?_, ?_, ?_, fun a ha same => keys.isAuth a ha ?_⟩
    · rw [hKeyEqA src geom.srcOk, hKeyEqA mint geom.mintOk]
      exact keys.srcMint
    · rw [hKeyEqA src geom.srcOk, hKeyEqA dst geom.dstOk]
      exact keys.srcDst
    · rw [hKeyEqA mint geom.mintOk, hKeyEqA dst geom.dstOk]
      exact keys.mintDst
    · exact (hKeyEqA a (hViewsOk a (List.mem_append_left [auth] ha))).symm.trans (same.trans authEq)
  have hCallerA : ∀ a ∈ views, CallerAccount sA a := fun a ha => by
    have hC := geom.caller a ha
    have ma := hViewsOk a ha
    refine ⟨hC.1, hC.2.1, by rw [hAPriv]; exact hC.2.2.1, hC.2.2.2.of_header hALens hC.2.1 fun x lo _ => hAbvA x ?_⟩
    have far : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have := hC.1
    omega
  have hConA : ∀ a flag, AgaveAuto.CallerSlotConsistent s0 a flag →
      AgaveAuto.CallerSlotConsistent sA a flag := fun _ _ hc => hc.of_agree hALens hAbvA
  have hWrA : ∀ a, AccPtrOk a → accCallerWritable s0 a = true → accCallerWritable sA a = true :=
    fun a ma hw => (accCallerWritable_eq_of_above hAPriv ma.1 ma.2 hAbvAcc).trans hw
  have hSgA : ∀ a, AccPtrOk a → accCallerSigner s0 a = true → accCallerSigner sA a = true :=
    fun a ma hs => (accCallerSigner_eq_of_above hAPriv ma.1 ma.2 hAbvAcc).trans hs
  have hBufPos : 0 < buf.toNat := by omega
  have h40Nat : (40 : UInt64).toNat = 40 := rfl
  have h104Nat : (104 : UInt64).toNat = 104 := rfl
  have hMetasNz : buf + 40 ≠ 0 := buf_add_ne_zero hBufPos (by omega)
  have hInfosNz : L.infosPtr ≠ 0 := buf_add_ne_zero hBufPos (by
    change buf.toNat + (104 : UInt64).toNat < 2 ^ 64
    omega)
  have hPrivEntries : ∀ e ∈ entries, e.1 ∈ views ∧
      AgaveAuto.CallerSlotConsistent sA e.1 (e.2.1 != 0) ∧
      (e.2.1 ≠ 0 → accCallerWritable sA e.1 = true) ∧
      (e.2.2 ≠ 0 → accCallerSigner sA e.1 = true ∨
        cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr e.1) signersPtr sgCount = true) := by
    intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨by simp [views], hConA src true geom.srcCon,
        fun _ => hWrA src geom.srcOk geom.srcWr, fun h => absurd rfl h⟩
    · exact ⟨by simp [views], hConA mint false geom.mintCon,
        fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨by simp [views], hConA dst true geom.dstCon,
        fun _ => hWrA dst geom.dstOk geom.dstWr, fun h => absurd rfl h⟩
    · exact ⟨by simp [views], hConA auth false geom.authCon,
        fun h => absurd rfl h, fun _ =>
          (hSeeds u scU).2.elim (fun hs => Or.inl (hSgA auth geom.authOk hs)) Or.inr⟩
  have hEL255 : L.entries.length ≤ 255 := show 4 ≤ 255 by decide
  have hVL255 : L.views.length ≤ 255 := show 4 ≤ 255 by decide
  have hMLenNat : (L.call.inv u).metasLen.toNat = 4 := congrArg UInt64.toNat mLen4
  have hPriv : cpiPrivilegesValid u.mem (L.call.inv u) = true :=
    wire.privileges_of_views hAHi hEntriesWin hViewsWin (hSeeds u scU).1
      (hMLenNat.symm ▸ hFlags4) hEL255 (fun _ => mPtrEq.symm ▸ hMetasNz) fun e he => by
        rw [hKeysA.find (hPrivEntries e he).1]
        exact (hPrivEntries e he).2
  have hAccInfosValid : cpiAccountInfosValid u.mem (L.call.inv u) = true :=
    transfer_accInfosValid_4 wire.infos wire.privileges wire.origDataLens
      (fun x hx => wire.above x (by omega)) hCallerA
  have hInfosS0 : (L.call.inv u).infos = expectedCpiInfosList s0 (buf + 104) views := by
    rw [wire.infos]
    change expectedCpiInfosList sA (buf + 104) [src, mint, dst, auth] =
      expectedCpiInfosList s0 (buf + 104) [src, mint, dst, auth]
    simp only [expectedCpiInfosList, expectedCpiInfo_eq_of_above geom.srcOk hAbvAcc,
      expectedCpiInfo_eq_of_above geom.mintOk hAbvAcc,
      expectedCpiInfo_eq_of_above geom.dstOk hAbvAcc,
      expectedCpiInfo_eq_of_above geom.authOk hAbvAcc]
  have hMetas4 : decodeCpiMetas u.mem (L.call.inv u).metasPtr 4 = expectedCpiMetasList entries := by
    have hM0 := wire.metas
    rw [hMLenNat] at hM0
    exact hM0
  obtain ⟨prop, hCall0, hProp⟩ := hCallee u buf signersPtr (by omega) hBufPos
    (fun x hx => (wire.above x (by omega)).trans (hAbvAcc x hx))
    (scU.caller.trans hAC) (scU.privileges.trans hAPriv) (wire.origDataLens.trans hALens) wire.programPtr mPtrEq mLen4
        wire.dataPtr
    hDataLen10 hInfosS0 hMetas4 hOp12 hAmtU hDecU hAccInfosValid hPriv (hSeeds u scU).2
  have hSrcSpan := geom.srcSpan
  have hDstSpan := geom.dstSpan
  have hStackPres : ∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x := fun x hx =>
    hProp.2.2 x (fun hin => absurd (inSpanNat_add64_ge_accLo geom.srcOk (by omega) hin) (by omega))
      (fun hin => absurd (inSpanNat_add64_ge_accLo geom.dstOk (by omega) hin) (by omega))
  have hDL : cpiDataLensValid u.mem prop (L.call.inv u) (cpiActiveInfos u.mem (L.call.inv u)) = true :=
    transfer_dataLensValid_4 (by omega) wire.infos wire.infos (fun x hx => wire.above x (by omega))
      hViewsOk (fun a ha => (hLenEqA a (hViewsOk a ha)).symm ▸ geom.lensMax a ha)
      (fun a ha k hk => lamportsCell_len a k ▸ geom.disjHdr a ha (8 + k) (by
        rw [UInt64.toNat_add]
        have : (8 : UInt64).toNat = 8 := rfl
        omega))
      hProp hStackPres
  have hCallA : sA.cpiHandler u.mem (L.call.inv u) = (0, prop) := hAH ▸ hCall0
  obtain ⟨prop', hDL', hCall', hBud⟩ := budget_of_stackPreserved wire prop hCallA hDL
    (hATx ▸ geom.txOk) hStackPres
  have hPropEq : prop' = prop := congrArg Prod.snd (hCall'.symm.trans hCallA)
  subst prop'
  have hCommit : cpiLamportsBalanced u.mem prop (L.call.inv u) = true :=
    transfer_lamportsBalanced wire.infos hViewsOk geom.disjHdr hProp
  obtain ⟨sPost, hSys, ok⟩ := exec_forward (callerSlots := hCallerA) (err := id)
    wire hIxNz (fun _ => hInfosNz) hVL255 hPriv hDL' (fun hSome => by
      rw [hUBaseA, hABase, geom.baseNone] at hSome
      cases hSome)
    hCall' hCommit (by
      dsimp only
      rw [scU.txAlloc]
      exact hBud) hAHi
  have hFrameStep : AccountFrameAuto.StepFrame (writableByte L.call u) 344 sA sPost := by
    refine ⟨fun x outside => ?_, ?_, ok.frame.slotEq.trans scU.slot⟩
    · have above : sA.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
      exact (ok.frame.mem x fun h => h.elim
        (fun h => by
          rw [scU.sp] at h
          omega)
        (fun hw => outside (Or.inr hw))).trans (wire.above x above)
    · have hs := ok.frame.stack
      change sA.stackSp.toNat - 344 ≤ sPost.stackSp.toNat ∧ sPost.stackSp.toNat ≤ sA.stackSp.toNat
      change u.stackSp.toNat ≤ sPost.stackSp.toNat ∧ sPost.stackSp.toNat ≤ u.stackSp.toNat at hs
      rw [scU.sp] at hs
      omega
  have spec : CpiForwardSpec sA u sPost L.call tokProg ⟨buf + 328, 10⟩ entries views 344 := ⟨wire, ok, hFrameStep⟩
  have hPropSpec : proposal L.call u = prop := spec.handler_prop hCallA
  have h64Nat : (64 : UInt64).toNat = 64 := rfl
  have hSrcBalPost : splBalance sPost src = splBalance s0 src - amt := by
    have hWb := spec.writeback_view_owned_u64 (b := src) (i := 0) (w := 1) (sg := 0)
      (infoPtr := L.call.infosPtr) (off := 64) hAHi geom.srcOk.toWindow geom.tokOk.toWindow hViewsWin rfl
      (resolveKey_4_0 sA L.call.infosPtr src mint dst auth) (by decide)
      (hWrA src geom.srcOk geom.srcWr)
      ((hOwnEqA src geom.srcOk).trans (hSrcOwn.trans (hKeyEqA tokProg geom.tokOk).symm))
      (hConA src true geom.srcCon).plain.2
      ((hLenEqA src geom.srcOk).symm ▸ geom.srcSpan) ((hLenEqA src geom.srcOk).symm ▸ by omega)
    rw [hPropSpec] at hWb
    exact hWb.trans hProp.1
  have hDstBalPost : splBalance sPost dst = splBalance s0 dst + amt := by
    have hWb := spec.writeback_view_owned_u64 (b := dst) (i := 2) (w := 1) (sg := 0)
      (infoPtr := L.call.infosPtr + 112) (off := 64) hAHi geom.dstOk.toWindow geom.tokOk.toWindow hViewsWin rfl
      (resolveKey_4_2 sA L.call.infosPtr src mint dst auth hKeysA.srcDst hKeysA.mintDst) (by decide)
      (hWrA dst geom.dstOk geom.dstWr)
      ((hOwnEqA dst geom.dstOk).trans (hDstOwn.trans (hKeyEqA tokProg geom.tokOk).symm))
      (hConA dst true geom.dstCon).plain.2
      ((hLenEqA dst geom.dstOk).symm ▸ geom.dstSpan) ((hLenEqA dst geom.dstOk).symm ▸ by omega)
    rw [hPropSpec] at hWb
    exact hWb.trans hProp.2.1
  have hFramePost : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr src + 64) 8 x →
      ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 x → sPost.mem x = s0.mem x := fun x hx hNS hND => by
    rw [spec.ok.writeback x, hPropSpec, hProp.2.2 x hNS hND, ite_self]
    exact (wire.above x (by omega)).trans (hAbvAcc x hx)
  have hTrace : sPost.cpiTrace.length = s0.cpiTrace.length + 1 := by
    rw [spec.ok.trace, scU.trace.trans hATrace, List.length_append]
    rfl
  obtain ⟨rc, sPost', hSys0, hReq⟩ := (bind_ok_iff ..).mp hSys
  obtain ⟨hRc, hEqPost⟩ := (require_ok_iff ..).mp hReq
  have hRc0 : rc = 0 := beq_iff_eq.mp hRc
  subst hRc0
  subst hEqPost
  obtain ⟨_, _, _, _, _, hSpEq, hHEq, hCEq, hSlEq, _, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys0
  exact ⟨sPost, hStepExec.trans hSys, ⟨hSrcBalPost, hDstBalPost, hFramePost, hTrace,
    hSpEq.trans (scU.sp.trans hSpSub.symm), hHEq.trans (scU.handler.trans hAH),
    hCEq.trans (scU.caller.trans hAC), hSlEq.trans (scU.slot.trans hASlot)⟩⟩

/-- Constructive forward execution of `mirrorExecTransferChecked` for ANY callee handler satisfying
    `TransferCalleeAdmits` for four different accounts. -/
theorem mirrorExecTransferChecked_fwd
    {tokProg src mint dst auth : AccountView} {accs4Ptr signersPtr : Ptr}
    {amt : UInt64} {decimals : UInt8} {s0 sA : SvmState}
    (geom : TransferViewsGeom s0 tokProg src mint dst auth)
    (hAH : sA.cpiHandler = s0.cpiHandler) (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASlot : sA.slot = s0.slot) (hATx : sA.txDataAllocated = s0.txDataAllocated)
    (hABase : sA.cpiBaselineMem = s0.cpiBaselineMem)
    (_hALink : sA.linkedCalleeProgs = s0.linkedCalleeProgs)
    (hATrace : sA.cpiTrace = s0.cpiTrace)
    (hALens : sA.callerSlots = s0.callerSlots)
    (hALo : 345 ≤ sA.stackSp.toNat) (hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 accs4Ptr = src) (hA1 : sA.readU64 (accs4Ptr + 8) = mint)
    (hA2 : sA.readU64 (accs4Ptr + 16) = dst) (hA3 : sA.readU64 (accs4Ptr + 24) = auth)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hSpSub : s0.stackSp - (s0.stackSp - (sA.stackSp - 344)) = sA.stackSp - 344)
    (hSeeds : ∀ u, CpiScratchFrame (sA.stackSp - 344) sA.stackSp sA u →
      let L := metasFirstLayout (sA.stackSp - 344)
        [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
        [src, mint, dst, auth] signersPtr (if signersPtr == 0 then 0 else 1)
      cpiSignerSeedsValid u.mem (L.call.inv u) = true ∧
      (accCallerSigner s0 auth = true ∨
        cpiSignedBySeeds u.mem u.callerProgramId auth.keyPtr signersPtr
          (if signersPtr == 0 then 0 else 1) = true))
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst auth amt decimals) :
    ∃ sPost, mirrorExecTransferChecked tokProg accs4Ptr amt decimals signersPtr sA = .ok () sPost ∧
      SplTransferFwdPost s0 sPost src dst amt (s0.stackSp - (sA.stackSp - 344)) :=
  mirrorExecTransferChecked_fwd_keys geom.toTransferAccounts (.separate geom.nodup)
    hAH hAC hAPriv hASlot hATx hABase _hALink hATrace hALens
    hALo hAHi hAbvA hA0 hA1 hA2 hA3 hSrcOwn hDstOwn hSrcLen hDstLen hSpSub hSeeds hCallee

end LeanSVM.Verify.DslSplForward
