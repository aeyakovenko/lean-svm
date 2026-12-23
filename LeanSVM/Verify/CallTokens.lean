import LeanSVM.Verify.CallOurs
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.Transaction
import LeanSVM.Verify.MessageLayer
import LeanSVM.Verify.HandlerCpiWriteback

/-!
# A called program moves no tokens that nobody signed for (`lean-svm#217`)

`CpiPolicyNested` says nothing about who may take tokens out of a token account: a called program that is nowhere
described may write any token account that it is handed. `CalleeKeepsTokenRule` is Solana's token program's rule for
it, for the call and all that it calls: an assumption about the programs that are deployed, the same one that
`EntryStep` makes of an instruction of another program (`SplTokenV1AcctRuleFull`).

`ran_signed_tokens` says what it gives for the chain after an instruction that makes one declared, signed call.

The token program itself is outside: its calls are those of `IsModelledCall`, which behave as written in
`defaultCpiHandler`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit

/-- The account that `info` stands for, as memory holds it. -/
def cpiChainAcct (mem : UInt64 → UInt8) (info : CpiAccountInfo) : ChainAcct :=
  { key := memReadPubkey mem info.keyPtr, owner := memReadPubkey mem info.ownerPtr,
    lamports := memReadU64 mem info.lamportsPtr,
    data := ⟨Array.ofFn fun i : Fin (memReadU64 mem (info.lamportsPtr + 8)).toNat =>
      mem (info.dataPtr + UInt64.ofNat i.val)⟩ }

/-- The call hands `s` to the called program as a signer. -/
def CallSigns (mem : UInt64 → UInt8) (inv : CpiInvocation) (s : Pubkey) : Prop :=
  ∃ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat, m.isSigner = true ∧ memReadPubkey mem m.pubkeyPtr = s

/-- A called program that nobody has described, with all that it calls, obeys the token program's signature rule: on a
classic SPL token account that it may write, it takes no tokens out and changes neither the authority, the delegate
nor the close authority, unless the authority (or a delegate or close authority that is set) signs: one the call
passes as a signer, or one that a program other than ours can sign for. -/
def CalleeKeepsTokenRule (d : Deployment) (cpi : VerifyCpiHandler) : Prop :=
  ∀ mem mem' inv, ¬ IsModelledCall mem inv → cpi mem inv = (0, mem') →
    ∃ signers : List Pubkey,
      (∀ s ∈ signers, CallSigns mem inv s ∨ ¬ ExternalCannotSign d.isOffCurve d.isProgPda d.userSigns s) ∧
      ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → (cpiChainAcct mem info).isInitSplTokenV1 →
        SplTokenV1AcctRuleFull signers (cpiChainAcct mem info) (some (cpiChainAcct mem' info))

/-- The same of the record of a call and of the chain around it: what was not signed for is kept, and what the call
does not pass as writable is not changed at all. -/
def TokensRuled (d : Deployment) (made : CpiCall) (c c' : Chain) : Prop :=
  (∃ signers : List Pubkey,
    (∀ s ∈ signers, (∃ w, (pubkeyToBytes s, w, true) ∈ made.accounts) ∨
      ¬ ExternalCannotSign d.isOffCurve d.isProgPda d.userSigns s) ∧
    ∀ k, (c.acctOrEmpty k).isInitSplTokenV1 →
      SplTokenV1AcctRuleFull signers (c.acctOrEmpty k) (some (c'.acctOrEmpty k))) ∧
  ∀ k, (∀ s, (pubkeyToBytes k, true, s) ∉ made.accounts) → c'.acctOrEmpty k = c.acctOrEmpty k

/-- A token account stays as it is, or with more lamports. -/
theorem SplTokenV1AcctRuleFull.same_data {signers : List Pubkey} {a b : ChainAcct} (token : a.isInitSplTokenV1)
    (owner : b.owner = a.owner) (more : a.lamports.toNat ≤ b.lamports.toNat) (data : b.data = a.data) :
    SplTokenV1AcctRuleFull signers a (some b) := by
  refine .inl ⟨b, rfl, ?_⟩
  unfold ChainAcct.isInitSplTokenV1 ChainAcct.splMint ChainAcct.splOwner ChainAcct.splDelegateOpt
    ChainAcct.splDelegate ChainAcct.splCloseAuthOpt ChainAcct.splCloseAuth ChainAcct.splAmount ChainAcct.splState
    ChainAcct.splIsNative at *
  rw [owner, data]
  exact ⟨token, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, more, rfl⟩

private theorem byte_of_readBytes (mem : UInt64 → UInt8) (p : UInt64) {n k : Nat} (small : k < n) :
    (memReadBytes mem p n)[k]? = some (mem (p + UInt64.ofNat k)) := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [memReadBytes]
    | succ k =>
      rw [memReadBytes, List.getElem?_cons_succ, ih _ (by omega), UInt64.add_assoc, UInt64.add_comm 1,
        ← show UInt64.ofNat (k + 1) = UInt64.ofNat k + 1 from UInt64.ofNat_add k 1]

private theorem length_covered {orig new : UInt64} {k : Nat} (is : orig.toNat = 165) (small : k < 165) :
    k < (cpiWritebackDataLen orig new).toNat := by
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := by decide
  have capped : 165 ≤ (cpiCappedDataLen orig new).toNat := by
    unfold cpiCappedDataLen
    split
    case isFalse => omega
    case isTrue grows =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at grows
      split
      · omega
      · rw [UInt64.toNat_add, inc, is]
        omega
  unfold cpiWritebackDataLen
  split
  · omega
  · omega

/-- A call whose first data byte is no instruction that the model states is not one that it states. -/
private theorem unmodelled_op {before after : UInt64 → UInt8} {inv : CpiInvocation} {op : UInt8}
    (head : (cpiCallOf before after inv).data.head? = some op) (token : op ∉ modelledTokenOps)
    (system : op.toUInt32 ∉ modelledSystemOps) : ¬ IsModelledCall before inv := by
  change (memReadBytes before inv.dataPtr inv.dataLen.toNat).head? = some op at head
  have first : before inv.dataPtr = op := by
    cases long : inv.dataLen.toNat with
    | zero =>
      rw [long] at head
      exact nomatch head
    | succ k =>
      rw [long] at head
      exact Option.some.inj head
  rintro (⟨-, listed⟩ | ⟨-, listed⟩)
  · refine system ?_
    have low : (memReadU32 before inv.dataPtr).toUInt8 = op := by
      rw [← first]
      unfold memReadU32
      apply UInt8.toBitVec_inj.mp
      refine BitVec.eq_of_getLsbD_eq fun i small => ?_
      simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
      simp [small, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
    simp only [modelledSystemOps, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
    rcases listed with is | is | is <;>
      · rw [is] at low
        subst low
        decide
  · exact token (first ▸ listed)

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A slot whose account bytes are the same holds the same account. -/
private theorem record_same {b : TxSlotBundle c ms sg ix pid ms.length} {before done : SvmState}
    {I : Fin ms.length} (was : Slot b before I) (kept : ∀ x, Bytes b I x → done.mem x = before.mem x)
    (k : Pubkey) (exec : Bool) : readChainAcctFromSlot done k (b.slotPtr I.val) exec =
      readChainAcctFromSlot before k (b.slotPtr I.val) exec := by
  have s1 := was.fits
  have s2 := was.ownerAt
  have s3 := was.lamportsAt
  have s5 := was.dataAt
  have s6 := was.lengthAt'
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have inside (x : Ptr) (lo : (b.slotPtr I.val).toNat + 40 ≤ x.toNat)
      (hi : x.toNat < (b.slotPtr I.val).toNat + 88 + (b.acct I).data.size) : done.mem x = before.mem x :=
    kept x ⟨lo, hi⟩
  have ownerKept : readPubkey done (AccountView.ownerPtr (b.slotPtr I.val)) =
      readPubkey before (AccountView.ownerPtr (b.slotPtr I.val)) :=
    readPubkey_eq_of_memEqRange (by omega) fun x hit => by
      have h1 := hit.1
      have h2 := hit.2
      exact inside x (by omega) (by omega)
  have lamportsKept : done.readU64 (b.slotPtr I.val + ABI.accLamportsOffset) =
      before.readU64 (b.slotPtr I.val + ABI.accLamportsOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hit => by
      have h1 := hit.1
      have h2 := hit.2
      exact inside x (by omega) (by omega)
  have lengthKept : done.readU64 (b.slotPtr I.val + ABI.accDataLenOffset) =
      before.readU64 (b.slotPtr I.val + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hit => by
      have h1 := hit.1
      have h2 := hit.2
      exact inside x (by omega) (by omega)
  have size : (before.readU64 (b.slotPtr I.val + ABI.accDataLenOffset)).toNat = (b.acct I).data.size := was.size
  have dataKept : readByteArray done (AccountView.dataPtr (b.slotPtr I.val)) (b.acct I).data.size =
      readByteArray before (AccountView.dataPtr (b.slotPtr I.val)) (b.acct I).data.size := by
    unfold readByteArray
    refine congrArg _ (congrArg _ (funext fun m => ?_))
    have at88 : (AccountView.dataPtr (b.slotPtr I.val) + UInt64.ofNat m.val).toNat =
        (b.slotPtr I.val).toNat + 88 + m.val := by
      have := m.isLt
      rw [u64_add_ofNat_toNat_noWrap (by omega), s5]
    have := m.isLt
    exact inside _ (by omega) (by omega)
  unfold readChainAcctFromSlot
  dsimp only
  rw [ownerKept, lamportsKept, lengthKept, size, dataKept]

/-- `TokensRuled` for the call that the tables of `views` describe. -/
private theorem tokens_of_tables {d : Deployment} (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) {dirty : List (Fin ms.length)} {before w u done : SvmState}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val)
    (signed : SignedCpiCallSpec call u done) (good : CalleeKeepsTokenRule d u.cpiHandler)
    (other : ¬ IsModelledCall u.mem (call.inv u)) :
    TokensRuled d (cpiCallOf u.mem done.mem (call.inv u)) (commitIx c ms sg before) (commitIx c ms sg done) := by
  have keepU (a : Ptr) (far : STACK_MEM_HI.toNat ≤ a.toNat) : u.mem a = before.mem a :=
    (wire.above a (Nat.le_trans low far)).trans (keep a far)
  have at_ := slot_at b memory keepU
  have was := slot_at b memory (u := before) fun _ _ => rfl
  obtain ⟨sent, flat⟩ := tables_sent b memory keep low wire named
  obtain ⟨signers, signs, rule⟩ := good u.mem (proposal call u) (call.inv u) other signed.success
  have accounts : (cpiCallOf u.mem done.mem (call.inv u)).accounts =
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).map fun m =>
        (memReadBytes u.mem m.pubkeyPtr 32, m.isWritable, m.isSigner) := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have inc' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  -- what one account is after the call
  have each (k : Pubkey) :
      (((commitIx c ms sg before).acctOrEmpty k).isInitSplTokenV1 →
        SplTokenV1AcctRuleFull signers ((commitIx c ms sg before).acctOrEmpty k)
          (some ((commitIx c ms sg done).acctOrEmpty k))) ∧
      ((∀ s, (pubkeyToBytes k, true, s) ∉ (cpiCallOf u.mem done.mem (call.inv u)).accounts) →
        (commitIx c ms sg done).acctOrEmpty k = (commitIx c ms sg before).acctOrEmpty k) := by
    cases writable : metaIsWritable ms k with
    | false =>
      have same : (commitIx c ms sg done).acctOrEmpty k = (commitIx c ms sg before).acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [commitIx_untouched _ _ writable, commitIx_untouched _ _ writable]
      exact ⟨fun token => by
        rw [same]
        exact .same_data token rfl (Nat.le_refl _) rfl, fun _ => same⟩
    | true =>
    obtain ⟨i, hi, key, nodup, -⟩ := commitTx_writable_slot c ms sg before writable
    have record (t : SvmState) : (commitIx c ms sg t).acctOrEmpty k =
        readChainAcctFromSlot t k (b.slotPtr i) (c.acctOrEmpty k).executable := by
      have get := commitIx_slot (c := c) (ms := ms) (sg := sg) t k writable
        (readChainAcctFromSlot t k (b.slotPtr i) (c.acctOrEmpty k).executable) fun m hm mkey mnodup => by
          have one : m = i := Classical.byContradiction fun ne =>
            absurd (mkey.trans key.symm) (txAccSpecs_nonDup_key_ne c ms sg hm hi ne mnodup nodup)
          subst one
          rfl
      unfold Chain.acctOrEmpty at get ⊢
      rw [get]
    rw [record, record]
    let I : Fin ms.length := ⟨i, hi⟩
    have full : b.nonDup I = true := every I nodup
    have S := at_ I full
    have s1 := S.fits
    have s2 := S.ownerAt
    have s3 := S.lamportsAt
    have s4 := S.lengthAt
    have s5 := S.dataAt
    have s6 := S.lengthAt'
    have s7 := S.high
    change (b.slotPtr i).toNat + 88 + (b.acct I).data.size + 10240 < 2 ^ 64 at s1
    change (AccountView.ownerPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 40 at s2
    change (b.slotPtr i + ABI.accLamportsOffset).toNat = (b.slotPtr i).toNat + 72 at s3
    change (AccountView.dataPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 88 at s5
    change (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 at s6
    change (b.slotPtr i + ABI.accLamportsOffset + 8).toNat = (b.slotPtr i).toNat + 80 at s4
    change STACK_MEM_HI.toNat ≤ (b.slotPtr i).toNat at s7
    -- an info of this account, or of another one
    have mine {info : CpiAccountInfo} (listed : info ∈ (call.inv u).infos) :
        (info.ownerPtr = AccountView.ownerPtr (b.slotPtr i) ∧
          info.lamportsPtr = b.slotPtr i + ABI.accLamportsOffset ∧
          info.dataPtr = AccountView.dataPtr (b.slotPtr i) ∧ info.dataLen.toNat = (b.acct I).data.size ∧
          info.keyPtr = AccountView.keyPtr (b.slotPtr i) ∧ (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat) ∨
        ∀ x : Ptr, Bytes b I x → ¬ inSpan info.lamportsPtr 8 x ∧ ¬ CpiOwnerBytes info x ∧
          ¬ inSpan (info.infoPtr + 16) 8 x := by
      obtain ⟨j, nd, hOwner, hLam, hData, hLen, hStack, hKey⟩ := sent info listed
      by_cases one : j = I
      · subst one
        exact .inl ⟨hOwner, hLam, hData, hLen, hKey, hStack⟩
      refine .inr fun x inside => ?_
      have J := at_ j nd
      have a2 := J.ownerAt
      have a3 := J.lamportsAt
      have a4 := J.lengthAt
      have a5 := J.dataAt
      have two : SlotDisjoint b I j := slotDisjoint (Ne.symm one) full nd
      unfold SlotDisjoint at two
      obtain ⟨x1, x2⟩ := inside
      unfold CpiOwnerBytes inSpan inSpanNat
      rw [hOwner, hLam, hData, hLen, a2, a3, a4, a5, inc, h8, h32]
      have := hStack
      have := S.high
      refine ⟨by omega, by omega, by omega⟩
    have effect : ∀ x, done.mem x = if cpiAddrWritable u.mem (proposal call u) (call.inv u) x
        (cpiModeOf u (call.inv u)) then proposal call u x else u.mem x := signed.writeback
    have either (x : Ptr) : done.mem x = proposal call u x ∨ done.mem x = u.mem x := by
      rw [effect x]
      split
      · exact .inl rfl
      · exact .inr rfl
    have beforeAt (x : Ptr) (far : (b.slotPtr i).toNat ≤ x.toNat) : u.mem x = before.mem x :=
      keepU x (Nat.le_trans s7 far)
    have at_addr (p : Ptr) (m : Nat) (fits : p.toNat + m < 2 ^ 64) : (p + UInt64.ofNat m).toNat = p.toNat + m :=
      u64_add_ofNat_toNat_noWrap fits
    -- a byte of this account that the call changed is in a writable window of one of its infos
    have changed (x : Ptr) (inside : Bytes b I x) (moved : done.mem x ≠ u.mem x) :
        ∃ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true ∧
          info.ownerPtr = AccountView.ownerPtr (b.slotPtr i) ∧
          info.lamportsPtr = b.slotPtr i + ABI.accLamportsOffset ∧
          info.dataPtr = AccountView.dataPtr (b.slotPtr i) := by
      obtain ⟨info, active, _, allowed, window⟩ := TxCpiWallAuto.cpi_wall signed.run moved
      have listed := cpiActiveInfos_mem active
      rcases mine listed with here | away
      · exact ⟨info, listed, allowed, here.1, here.2.1, here.2.2.1⟩
      have no := away x inside
      have wrap := flat info listed
      have lam := wrap.lamports
      rcases window with lamports | ⟨_, cells⟩
      · refine absurd ?_ no.1
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at lamports
        have := info.lamportsPtr.toNat_lt
        have := x.toNat_lt
        unfold inSpan
        omega
      exact absurd (ownerBytes_of_window wrap cells) no.2.1
    refine ⟨fun token => ?_, fun unnamed => ?_⟩
    case refine_2 =>
      refine record_same (I := I) (was I full) (fun x inside => ?_) _ _
      have far : (b.slotPtr i).toNat ≤ x.toNat := Nat.le_trans (Nat.le_add_right _ 40) inside.1
      rw [← beforeAt x far]
      refine Classical.byContradiction fun moved => ?_
      obtain ⟨info, listed, allows, hOwner, -, -⟩ := changed x inside moved
      have here := (mine listed).resolve_right fun away => by
        have at40 : Bytes b I (AccountView.ownerPtr (b.slotPtr i)) := by
          change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
          omega
        refine (away _ at40).2.1 (.inr (.inr (.inr ?_)))
        unfold inSpan
        rw [hOwner, h32]
        omega
      have named_ : readPubkey u (AccountView.keyPtr (b.slotPtr i)) = k :=
        ((b.slot_hdr_info_of_unchanged full (s := u) fun y hit =>
          (b.hdr_unchanged_of_inDirtyDataSlots memory full y hit).trans
            (keepU y (Nat.le_trans (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
              (b.slot_info full).1) hit.1)).symm).1).trans key
      unfold cpiMetaAllowsWrite at allows
      split at allows
      · cases allows
      obtain ⟨m, member, is⟩ := List.any_eq_true.mp allows
      rw [Bool.and_eq_true] at is
      have same : memReadPubkey u.mem m.pubkeyPtr = k := by
        rw [← named_]
        have equal := is.2
        rw [here.2.2.2.2.1] at equal
        exact ((memEq32_iff_readPubkey u _ _).mp equal).symm
      refine unnamed m.isSigner ?_
      rw [accounts]
      refine List.mem_map.mpr ⟨m, member, ?_⟩
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, same, is.1]
    have sizeWas : (before.readU64 (b.slotPtr i + ABI.accDataLenOffset)).toNat = (b.acct I).data.size :=
      (was I full).size
    have large : (b.acct I).data.size = 165 := by
      refine sizeWas.symm.trans (Eq.trans ?_ token.2.1)
      change _ = (readByteArray before _ _).size
      simp [readByteArray, ByteArray.size]
    have inData (m : Nat) (small : m < 165) : Bytes b I (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m) := by
      have := at_addr (AccountView.dataPtr (b.slotPtr i)) m (by omega)
      change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
      omega
    by_cases touched : ∃ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true ∧
        info.ownerPtr = AccountView.ownerPtr (b.slotPtr i) ∧
        info.lamportsPtr = b.slotPtr i + ABI.accLamportsOffset ∧ info.dataPtr = AccountView.dataPtr (b.slotPtr i)
    case neg =>
      have kept (x : Ptr) (inside : Bytes b I x) : done.mem x = before.mem x := by
        have far : (b.slotPtr i).toNat ≤ x.toNat := Nat.le_trans (Nat.le_add_right _ 40) inside.1
        rw [← beforeAt x far]
        exact Classical.byContradiction fun moved => touched (changed x inside moved)
      have equal : readChainAcctFromSlot done k (b.slotPtr i) (c.acctOrEmpty k).executable =
          readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable := by
        have ownerKept : readPubkey done (AccountView.ownerPtr (b.slotPtr i)) =
            readPubkey before (AccountView.ownerPtr (b.slotPtr i)) :=
          readPubkey_eq_of_memEqRange (by omega) fun x hit => kept x (by
            have := hit.1
            have := hit.2
            change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
            omega)
        have lamportsKept : done.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
            before.readU64 (b.slotPtr i + ABI.accLamportsOffset) :=
          readU64_eq_of_memEqRange (by omega) fun x hit => kept x (by
            have := hit.1
            have := hit.2
            change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
            omega)
        have lengthKept : done.readU64 (b.slotPtr i + ABI.accDataLenOffset) =
            before.readU64 (b.slotPtr i + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by omega) fun x hit => kept x (by
            have := hit.1
            have := hit.2
            change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
            omega)
        have dataKept : readByteArray done (AccountView.dataPtr (b.slotPtr i)) 165 =
            readByteArray before (AccountView.dataPtr (b.slotPtr i)) 165 := by
          unfold readByteArray
          exact congrArg _ (congrArg _ (funext fun m => kept _ (inData m.val m.isLt)))
        unfold readChainAcctFromSlot
        dsimp only
        rw [ownerKept, lamportsKept, lengthKept, sizeWas, large, dataKept]
      rw [equal]
      exact .same_data token rfl (Nat.le_refl _) rfl
    case pos =>
    obtain ⟨info, listed, allows, hOwner, hLam, hData⟩ := touched
    have here := (mine listed).resolve_right fun away => by
      have inside : Bytes b I (AccountView.ownerPtr (b.slotPtr i)) := by
        change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
        omega
      refine (away _ inside).2.1 (.inr (.inr (.inr ?_)))
      unfold inSpan
      rw [hOwner, h32]
      omega
    have lengthWas : memReadU64 u.mem (info.lamportsPtr + 8) = before.readU64 (b.slotPtr i + ABI.accDataLenOffset) := by
      rw [hLam, UInt64.toNat_inj.mp (s4.trans s6.symm)]
      exact readU64_eq_of_mem_eq fun m small => by
        refine beforeAt _ ?_
        have := at_addr (b.slotPtr i + ABI.accDataLenOffset) m (by omega)
        omega
    -- the account that memory holds at the call is the one before it
    have old : cpiChainAcct u.mem info = { (readChainAcctFromSlot before k (b.slotPtr i)
        (c.acctOrEmpty k).executable) with key := memReadPubkey u.mem info.keyPtr, executable := false } := by
      have owner : memReadPubkey u.mem info.ownerPtr = readPubkey before (AccountView.ownerPtr (b.slotPtr i)) := by
        rw [hOwner]
        exact readPubkey_eq_of_memEqRange (by omega) fun x hit => beforeAt x (by
          have := hit.1
          omega)
      have lamports : memReadU64 u.mem info.lamportsPtr = before.readU64 (b.slotPtr i + ABI.accLamportsOffset) := by
        rw [hLam]
        exact readU64_eq_of_mem_eq fun m small => by
          refine beforeAt _ ?_
          have := at_addr (b.slotPtr i + ABI.accLamportsOffset) m (by omega)
          omega
      unfold cpiChainAcct readChainAcctFromSlot
      dsimp only
      rw [owner, lamports]
      congr 1
      unfold readByteArray
      rw [lengthWas, hData]
      exact congrArg _ (congrArg _ (funext fun m => beforeAt _ (by
        have small : m.val < 165 := by
          have := m.isLt
          omega
        have := at_addr (AccountView.dataPtr (b.slotPtr i)) m.val (by omega)
        omega)))
    have tokenU : (cpiChainAcct u.mem info).isInitSplTokenV1 := by
      rw [old]
      exact token
    have ruled := rule info listed allows tokenU
    rcases ruled with ⟨a', isA, rest⟩ | signer
    case inr =>
      refine .inr ?_
      rw [old] at signer
      exact signer
    case inl =>
    cases isA
    obtain ⟨init, mint, holder, dopt, delegate, copt, close, amount, more, native⟩ := rest
    have lengthNew : (memReadU64 (proposal call u) (info.lamportsPtr + 8)).toNat = 165 := by
      refine Eq.trans ?_ init.2.1
      simp [cpiChainAcct, ByteArray.size]
    -- the owner and the length are the same before and as proposed, so any mix of the two is
    have ownerSame : ∀ m, m < 32 → proposal call u (info.ownerPtr + UInt64.ofNat m) =
        u.mem (info.ownerPtr + UInt64.ofNat m) := by
      intro m small
      have equal : memReadPubkey (proposal call u) info.ownerPtr = memReadPubkey u.mem info.ownerPtr :=
        init.1.trans tokenU.1.symm
      have bytes : memReadBytes (proposal call u) info.ownerPtr 32 = memReadBytes u.mem info.ownerPtr 32 := by
        rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, equal]
      have at_ := congrArg (fun l : List UInt8 => l[m]?) bytes
      simp only [byte_of_readBytes _ _ small] at at_
      exact Option.some.inj at_
    have ownerDone : readPubkey done (AccountView.ownerPtr (b.slotPtr i)) =
        readPubkey before (AccountView.ownerPtr (b.slotPtr i)) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hit => by
        have h1 := hit.1
        have h2 := hit.2
        have far : (b.slotPtr i).toNat ≤ x.toNat := by omega
        rw [← beforeAt x far]
        rcases either x with new | kept
        · obtain ⟨m, rfl, small⟩ : ∃ m, x = info.ownerPtr + UInt64.ofNat m ∧ m < 32 := by
            refine ⟨x.toNat - info.ownerPtr.toNat, ?_, by rw [hOwner]; omega⟩
            apply UInt64.toNat_inj.mp
            rw [at_addr _ _ (by rw [hOwner]; omega), hOwner]
            omega
          exact new.trans (ownerSame m small)
        · exact kept
    have lengthSame : ∀ m, m < 8 → proposal call u (info.lamportsPtr + 8 + UInt64.ofNat m) =
        u.mem (info.lamportsPtr + 8 + UInt64.ofNat m) := by
      refine fun m small => HandlerCpiWriteback.byte_eq_of_memReadU64_eq (UInt64.toNat_inj.mp ?_) small
      rw [lengthNew, lengthWas, sizeWas, large]
    have lengthDone : done.readU64 (b.slotPtr i + ABI.accDataLenOffset) =
        before.readU64 (b.slotPtr i + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hit => by
        have h1 := hit.1
        have h2 := hit.2
        have far : (b.slotPtr i).toNat ≤ x.toNat := by omega
        rw [← beforeAt x far]
        rcases either x with new | kept
        · have address : (info.lamportsPtr + 8).toNat = (b.slotPtr i).toNat + 80 := by
            rw [hLam]
            exact s4
          obtain ⟨m, rfl, small⟩ : ∃ m, x = info.lamportsPtr + 8 + UInt64.ofNat m ∧ m < 8 := by
            refine ⟨x.toNat - (info.lamportsPtr + 8).toNat, ?_, by omega⟩
            apply UInt64.toNat_inj.mp
            rw [at_addr _ _ (by omega)]
            omega
          exact new.trans (lengthSame m small)
        · exact kept
    -- the lamports are those before or the proposed ones, which are not fewer
    have lamportsDone : (before.readU64 (b.slotPtr i + ABI.accLamportsOffset)).toNat ≤
        (done.readU64 (b.slotPtr i + ABI.accLamportsOffset)).toNat := by
      have atLam (m : Nat) (small : m < 8) := at_addr (b.slotPtr i + ABI.accLamportsOffset) m (by omega)
      have uniform : (∀ m, m < 8 → done.mem (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m) =
            proposal call u (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m)) ∨
          (∀ m, m < 8 → done.mem (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m) =
            u.mem (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m)) := by
        by_cases credit : ∀ m, m < 8 → cpiAddrWritable u.mem (proposal call u) (call.inv u)
            (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m) (cpiModeOf u (call.inv u)) = true
        · refine .inl fun m small => ?_
          rw [effect, credit m small]
          rfl
        refine .inr fun m small => ?_
        rw [effect]
        split
        case isFalse => rfl
        case isTrue written =>
        refine absurd (fun j (jsmall : j < 8) => ?_) credit
        obtain ⟨o, active, access⟩ := List.any_eq_true.mp written
        have member := cpiActiveInfos_mem active
        refine List.any_eq_true.mpr ⟨o, active, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf at access ⊢
        have allowed : cpiMetaAllowsWrite u.mem (call.inv u) o = true := by
          refine Classical.byContradiction fun no => ?_
          rw [Bool.not_eq_true] at no
          simp only [no, Bool.not_false, ↓reduceIte] at access
          cases access
        have inside : Bytes b I (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m) := by
          have := atLam m small
          change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
          omega
        have wrap := flat o member
        have lam := wrap.lamports
        simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at access ⊢
        rcases mine member with mineO | away
        case inr =>
          have no := away _ inside
          rcases access with ⟨_, lamports⟩ | ⟨own, cells⟩
          · refine absurd ?_ no.1
            rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at lamports
            have := o.lamportsPtr.toNat_lt
            have := (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m).toNat_lt
            unfold inSpan
            omega
          · refine absurd (ownerBytes_of_window wrap (new := memReadU64 (proposal call u) (o.infoPtr + 16)) ?_) no.2.1
            have either_ : (cpiModeOf u (call.inv u) == .committed) = true ∨
                memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true := own.symm
            simp only [either_, ↓reduceIte] at cells
            rcases cells with ((c | c) | c) | c
            · exact .inl c
            · exact .inr (.inl c)
            · exact .inr (.inr (.inl c))
            · exact .inr (.inr (.inr c))
        case inl =>
          have offset : (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat j) - o.lamportsPtr < 8 := by
            rw [mineO.2.1, UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
              UInt64.toNat_ofNat_of_lt' (by omega : j < 2 ^ 64)]
            exact jsmall
          rcases access with ⟨lamAllowed, _⟩ | ⟨own, cells⟩
          · exact .inl ⟨lamAllowed, offset⟩
          -- the owner's windows of this account do not reach its lamports
          refine absurd cells fun cells => ?_
          have either_ : (cpiModeOf u (call.inv u) == .committed) = true ∨
              memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true := own.symm
          simp only [either_, ↓reduceIte] at cells
          have at72 := atLam m small
          have infoAt : (o.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := mineO.2.2.2.2.2
          have far : ∀ (p x n : UInt64), p.toNat + n.toNat ≤ 2 ^ 64 → x - p < n →
              p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n.toNat := fun p x n fits h => span_of_sub_lt fits h
          have room : (cpiWritebackDataLen o.dataLen (memReadU64 (proposal call u) (o.infoPtr + 16))).toNat ≤
              165 + 10240 := by
            have sum : (o.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat = 165 + 10240 := by
              rw [UInt64.toNat_add, mineO.2.2.2.1.trans large, inc]
            have := cpiWritebackDataLen_le (origLen := o.dataLen)
              (newLen := memReadU64 (proposal call u) (o.infoPtr + 16)) (by
                rw [UInt64.le_iff_toNat_le, sum, mineO.2.2.2.1.trans large]
                omega)
            rw [UInt64.le_iff_toNat_le, sum] at this
            exact this
          rcases cells with ((c | c) | c) | c
          · have := far _ _ 32 (by rw [mineO.1, s2, h32]; omega) c
            rw [mineO.1, s2, at72, s3, h32] at this
            omega
          · have := far _ _ 8 (by rw [h8]; exact Nat.le_trans infoAt (by decide)) c
            rw [at72, s3, h8] at this
            have : STACK_MEM_HI.toNat ≤ (b.slotPtr i).toNat := s7
            omega
          · have := far _ _ 8 (by rw [mineO.2.1, s4, h8]; omega) c
            rw [mineO.2.1, s4, at72, s3, h8] at this
            omega
          · have := far o.dataPtr _ (cpiWritebackDataLen o.dataLen (memReadU64 (proposal call u) (o.infoPtr + 16)))
              (by rw [mineO.2.2.1, s5]; omega) c
            rw [mineO.2.2.1, s5, at72, s3] at this
            omega
      have was_ : u.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
          before.readU64 (b.slotPtr i + ABI.accLamportsOffset) := readU64_eq_of_mem_eq fun m small => by
        refine beforeAt _ ?_
        have := atLam m small
        omega
      rw [← was_]
      rcases uniform with new | kept
      · have read : done.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
            memReadU64 (proposal call u) info.lamportsPtr := by
          rw [hLam]
          exact CpiCommitted.word_eq new
        rw [read]
        have := more
        change (memReadU64 u.mem info.lamportsPtr).toNat ≤ (memReadU64 (proposal call u) info.lamportsPtr).toNat at this
        rw [hLam] at this ⊢
        exact this
      · exact Nat.le_of_eq (congrArg UInt64.toNat (readU64_eq_of_mem_eq kept).symm)
    -- the data is all the old or all the proposed
    have dataDone : (∀ m, m < 165 → done.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m) =
          proposal call u (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m)) ∨
        (∀ m, m < 165 → done.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m) =
          u.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m)) := by
      -- an active writable info of this account whose owner's fields are copied back
      by_cases copied : ∃ o ∈ cpiActiveInfos u.mem (call.inv u), cpiMetaAllowsWrite u.mem (call.inv u) o = true ∧
          o.ownerPtr = AccountView.ownerPtr (b.slotPtr i) ∧ o.dataPtr = AccountView.dataPtr (b.slotPtr i) ∧
          o.dataLen.toNat = 165 ∧ (cpiModeOf u (call.inv u) == .committed ∨
            memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true)
      · obtain ⟨o, active, allowed, -, oData, oLen, mode⟩ := copied
        refine .inl fun m small => ?_
        have written : cpiAddrWritable u.mem (proposal call u) (call.inv u)
            (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m) (cpiModeOf u (call.inv u)) = true := by
          refine List.any_eq_true.mpr ⟨o, active, ?_⟩
          unfold cpiAccountWritable cpiWriteWindowOf
          simp only [allowed, mode, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          refine .inr ⟨mode.symm, .inr ?_⟩
          rw [oData, UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
            UInt64.toNat_ofNat_of_lt' (by omega : m < 2 ^ 64)]
          exact length_covered oLen small
        rw [effect, written]
        rfl
      · refine .inr fun m small => ?_
        rw [effect]
        split
        case isFalse => rfl
        case isTrue written =>
        obtain ⟨o, active, access⟩ := List.any_eq_true.mp written
        have member := cpiActiveInfos_mem active
        unfold cpiAccountWritable cpiWriteWindowOf at access
        have allowed : cpiMetaAllowsWrite u.mem (call.inv u) o = true := by
          refine Classical.byContradiction fun no => ?_
          rw [Bool.not_eq_true] at no
          simp only [no, Bool.not_false, ↓reduceIte] at access
          cases access
        have inside := inData m small
        have wrap := flat o member
        have lam := wrap.lamports
        have at88 := at_addr (AccountView.dataPtr (b.slotPtr i)) m (by omega)
        simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at access
        rcases mine member with mineO | away
        case inr =>
          have no := away _ inside
          rcases access with ⟨_, lamports⟩ | ⟨own, cells⟩
          · refine absurd ?_ no.1
            have := span_of_sub_lt (p := o.lamportsPtr) (k := 8) (by rw [h8]; omega) lamports
            exact this
          · refine absurd (ownerBytes_of_window wrap (new := memReadU64 (proposal call u) (o.infoPtr + 16)) ?_) no.2.1
            have either_ : (cpiModeOf u (call.inv u) == .committed) = true ∨
                memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true := own.symm
            simp only [either_, ↓reduceIte] at cells
            rcases cells with ((c | c) | c) | c
            · exact .inl c
            · exact .inr (.inl c)
            · exact .inr (.inr (.inl c))
            · exact .inr (.inr (.inr c))
        case inl =>
          rcases access with ⟨_, lamports⟩ | ⟨own, _⟩
          · have := span_of_sub_lt (p := o.lamportsPtr) (k := 8) (by rw [h8]; omega) lamports
            rw [mineO.2.1, s3, h8, at88, s5] at this
            omega
          · exact absurd ⟨o, active, allowed, mineO.1, mineO.2.2.1, mineO.2.2.2.1.trans large, own.symm⟩ copied
    have ownerNew : readPubkey done (AccountView.ownerPtr (b.slotPtr i)) =
        (cpiChainAcct u.mem info).owner := by
      rw [ownerDone, old]
      rfl
    have oldData : (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable).data =
        (cpiChainAcct u.mem info).data := by
      rw [old]
    have doneData : (readChainAcctFromSlot done k (b.slotPtr i) (c.acctOrEmpty k).executable).data =
        readByteArray done (AccountView.dataPtr (b.slotPtr i)) 165 := by
      unfold readChainAcctFromSlot
      dsimp only
      rw [lengthDone, sizeWas, large]
    rcases dataDone with new | kept
    · have data : (readChainAcctFromSlot done k (b.slotPtr i) (c.acctOrEmpty k).executable).data =
          (cpiChainAcct (proposal call u) info).data := by
        rw [doneData]
        unfold cpiChainAcct readByteArray
        dsimp only
        refine ByteArray.ext ?_
        refine Array.ext (by simp [lengthNew]) fun m h1 h2 => ?_
        simp only [Array.getElem_ofFn]
        rw [hData]
        exact new m (by simpa using h1)
      refine .inl ⟨_, rfl, ?_⟩
      unfold ChainAcct.isInitSplTokenV1 ChainAcct.splMint ChainAcct.splOwner ChainAcct.splDelegateOpt
        ChainAcct.splDelegate ChainAcct.splCloseAuthOpt ChainAcct.splCloseAuth ChainAcct.splAmount ChainAcct.splState
        ChainAcct.splIsNative at *
      rw [data]
      refine ⟨⟨?_, init.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, lamportsDone, ?_⟩
      · exact ownerNew.trans tokenU.1
      all_goals rw [oldData]
      all_goals assumption
    · have data : (readChainAcctFromSlot done k (b.slotPtr i) (c.acctOrEmpty k).executable).data =
          (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable).data := by
        rw [doneData]
        unfold readChainAcctFromSlot
        dsimp only
        rw [sizeWas, large]
        unfold readByteArray
        refine congrArg _ (congrArg _ (funext fun m => ?_))
        refine (kept m.val m.isLt).trans (beforeAt _ ?_)
        have := at_addr (AccountView.dataPtr (b.slotPtr i)) m.val (by omega)
        omega
      exact .same_data token ownerDone lamportsDone data
  refine ⟨⟨signers, fun s listed => ?_, fun k => (each k).1⟩, fun k => (each k).2⟩
  refine (signs s listed).imp_left fun ⟨m, member, signer, is⟩ => ?_
  refine ⟨m.isWritable, ?_⟩
  rw [accounts]
  refine List.mem_map.mpr ⟨m, member, ?_⟩
  rw [memReadBytes_32_eq_pubkeyToBytes_mem, is, signer]

/-- **A signed call takes no tokens that nobody signed for**: after the writes of the handler (`c₁`), the called
program, which keeps the token program's rule, left token accounts as that rule says, and what it was not given as
writable as it was. The called program is another one, neither System nor SPL Token. -/
theorem ran_signed_tokens {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)} {d : Deployment}
    (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) (sized : WellSized call) {calls : List CpiCall}
    (bounds : AgaveTxBounds c ms sg ix) {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (success : RanLinked linked cpi (signedEntryWith authority h call when_ dupErr owned unsigned) c ms sg ix pid
      c' calls)
    (good : CalleeKeepsTokenRule d cpi)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let g := h (authority.signer x) c.slot
      ∃ (v : α) (new : β), g.read.eval x = .ok v ∧ (g.compute v c.slot).eval = .ok new ∧
        (x.key call.progSlot ≠ pid →
          (x.key call.progSlot = systemProgId ∨ x.key call.progSlot = splTokenProgId →
            ∀ made ∈ calls, ∃ op, made.data.head? = some op ∧ op ∉ modelledTokenOps ∧
              op.toUInt32 ∉ modelledSystemOps) →
          ∃ c₁, Wrote c c₁ pid (List.ofFn fun i => (x.key (g.targets i), (g.fields i v c.slot new).words)) ∧
            ((calls = [] ∧ ∀ q, c'.acctOrEmpty q = c₁.acctOrEmpty q) ∨
              ∃ made, calls = [made] ∧ TokensRuled d made c₁ c')) := by
  obtain ⟨st, post, isLinked, handled, same, stack, now, -, none, caller, privileges, lens, rent, policy, unlinked,
    run, after, recorded⟩ := success
  unfold signedEntryWith at run
  obtain ⟨count, v, new, b, before, done, -, -, -, -, read, computed, -, at_, memory, low, -, -, silent, handler,
    linkedKept, -, -, -, slots, wrote, stepped, agree, made⟩ :=
    ran_pda_from _ (fun signer => safe signer) (fun signer => bound signer) bounds same stack now none run fits
  have chain (q : Pubkey) : c'.acctOrEmpty q = (commitIx c ms sg done).acctOrEmpty q := by
    unfold Chain.acctOrEmpty
    rw [after, agree]
  refine ⟨count, v, new, read, computed, fun self builtin => ⟨_, wrote, ?_⟩⟩
  have calls_ : calls = done.cpiCalls := recorded.symm.trans made
  dsimp only at stepped
  split at stepped
  case isFalse =>
    cases stepped
    exact .inl ⟨calls_.trans silent, chain⟩
  case isTrue =>
  unfold BoundCpiSpecExt.toAfterSigned at stepped
  have one : ∃ x, done.cpiCalls = before.cpiCalls ++ [x] := by
    have run_ := stepped
    cases passing : call.passed with
    | none =>
      simp only [passing] at run_
      exact one_invokeBoundExt _ _ _ _ _ _ _ _ _ _ _ _ run_
    | some max =>
      simp only [passing] at run_
      exact PassedCall.one_invokeBoundPassed _ _ _ _ _ _ _ _ _ _ _ _ _ run_
  obtain ⟨sent_, grown⟩ := one
  rw [silent, List.nil_append] at grown
  refine .inr ⟨sent_, calls_.trans grown, ?_⟩
  refine by_call sized b (fun j nodup => (slots j nodup).1) count (fun j => (at_ j).1) memory ?spare stepped
    @fun _ u made_ program _ _ _ keep low_ wire named signed handler_ linked_ _ is => ?_
  case spare =>
    have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
    rw [low, top]
    change STACK_MEM_LO.toNat + call.ixReserve.toNat + 160 + call.reserve.toNat ≤ _ ∧ _
    exact ⟨by omega, by omega⟩
  have callee := is.trans (at_ call.progSlot).2
  have ruled := tokens_of_tables (d := d) b (fun j nodup => (slots j nodup).1) memory keep low_ wire named signed
    (by rwa [handler_, handler, handled]) ?other
  case other =>
    have named_ : readPubkey u (made_.inv u).progKeyPtr = _ := wire.programPtr ▸ callee
    by_cases system : readPubkey u (made_.inv u).progKeyPtr = systemProgId ∨
        readPubkey u (made_.inv u).progKeyPtr = splTokenProgId
    case neg =>
      rw [not_or] at system
      exact unmodelled rfl system.1 system.2
    have record : done.cpiCalls = _ := cpiCalls_of_step signed.run
    rw [grown] at record
    have empty := (List.append_inj' (show [] ++ [sent_] = _ ++ [_] from record) rfl).2
    obtain ⟨op, head, notToken, notSystem⟩ := builtin (named_ ▸ system) sent_ (by rw [calls_, grown]; exact List.mem_singleton_self _)
    rw [(List.cons.inj empty).1] at head
    exact unmodelled_op head notToken notSystem
  have record : done.cpiCalls = _ := cpiCalls_of_step signed.run
  rw [grown] at record
  have empty := (List.append_inj' (show [] ++ [sent_] = _ ++ [_] from record) rfl).2
  rw [← (List.cons.inj empty).1] at ruled
  obtain ⟨⟨signers, signs, rules⟩, frame⟩ := ruled
  refine ⟨⟨signers, signs, fun q is_ => ?_⟩, fun q unnamed => ?_⟩
  · rw [chain]
    exact rules q is_
  · rw [chain]
    exact frame q unnamed

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."
end Handler
end LeanSVM.Verify
