import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.DslCreateRecordChain
import LeanSVM.Verify.DslPdaSignerRun
import LeanSVM.Verify.TransactionHandlerSigned

/-!
`Handler.works_call`: a handler whose `after` is one declared unsigned call succeeds. What the author still shows is
`Accepts`: the called program, given this data and these accounts, succeeds. The program in its slot, the privileges
and the accounts passed are premises about the instruction, and the marshalling of the call is proved.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM

/-- An account as a called program reads it. -/
def CpiAccountSnapshot.of (a : ChainAcct) : CpiAccountSnapshot :=
  { key := pubkeyToBytes a.key, lamports := a.lamports, owner := pubkeyToBytes a.owner, data := a.data.data.toList }

/-- The pointers of `info` are those of one account in the input region, laid out as the runtime does: the key, the
owner, the lamports and the data, in that order. The entry itself is on the stack. -/
structure InSlot (info : CpiAccountInfo) : Prop where
  low : ACC_MEM_LO.toNat + 72 ≤ info.lamportsPtr.toNat
  key : info.keyPtr = info.lamportsPtr - 64
  owner : info.ownerPtr = info.lamportsPtr - 32
  data : info.dataPtr = info.lamportsPtr + 16
  high : info.lamportsPtr.toNat + 16 + info.dataLen.toNat < 2 ^ 64
  entry : info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat

/-- The memory `mem` and the call `inv` show the called program exactly this: its own address, this instruction data,
these accounts with their writable and signer flags, and each account as it is in `c`. -/
structure Presents (mem : UInt64 → UInt8) (inv : CpiInvocation) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c : Chain) : Prop where
  program : memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes program
  data : memReadBytes mem inv.dataPtr inv.dataLen.toNat = data
  metas : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map
    (fun m => (memReadBytes mem m.pubkeyPtr 32, m.isWritable, m.isSigner)) =
      accounts.map fun a => (pubkeyToBytes a.1, a.2)
  infos : inv.infos.map (cpiSnapshot mem) = accounts.map fun a => CpiAccountSnapshot.of (c.acctOrEmpty a.1)
  pinned : ∀ info ∈ inv.infos, cpiAccountInfoPinned info = true
  lengths : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8)
  stored : ∀ info ∈ inv.infos, memReadU64 mem (info.infoPtr + 16) = info.dataLen
  privileges : ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info →
    (a.2.1 = true → cpiCalleeIsWritable mem inv i info = true) ∧
      (a.2.2 = true → cpiCalleeIsSigner mem inv i info = true)
  slots : ∀ info ∈ inv.infos, InSlot info
  /-- An account that is not executable in `c` is not taken for executable by the call. -/
  executable : ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info →
    (c.acctOrEmpty a.1).executable = false → cpiIsExecutableKey mem inv info.keyPtr = false
  apart : ∀ a ∈ inv.infos, ∀ b ∈ inv.infos, a.lamportsPtr ≠ b.lamportsPtr →
    a.lamportsPtr.toNat + 16 + a.dataLen.toNat + 72 ≤ b.lamportsPtr.toNat ∨
      b.lamportsPtr.toNat + 16 + b.dataLen.toNat + 72 ≤ a.lamportsPtr.toNat

/-- The called program, behaving as `cpi`, given exactly this data and these accounts as they are in `c`, succeeds
and stays within the runtime's limits: account lengths, lamports, owners, and the data a transaction may allocate. -/
def Accepts (cpi : VerifyCpiHandler) (program : Pubkey) (data : List UInt8) (accounts : List (Pubkey × Bool × Bool))
    (c : Chain) : Prop :=
  ∀ mem inv, Presents mem inv program data accounts c →
    ∃ mem', cpi mem inv = (0, mem') ∧ cpiDataLensValid mem mem' inv (cpiActiveInfos mem inv) = true ∧
      cpiCommittedWritebackOk mem mem' inv = true ∧
      (cpiTotalDataIncrease mem mem' inv (cpiActiveInfos mem inv)).toNat ≤ MAX_TX_DATA_ALLOC.toNat

/-- A called program that changed only data bytes and lamports of the accounts it was given, keeping the sum of the
lamports it may write (`sum`), stayed within the limits that `Accepts` asks for. `small`: the accounts passed writable
are not over the size limit of an account. -/
theorem Presents.within_limits_moving {mem mem' : Ptr → UInt8} {inv : CpiInvocation} {program : Pubkey}
    {data : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {c : Chain} (at_ : Presents mem inv program data accounts c)
    (small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (only : ∀ x : Ptr, (∀ info ∈ inv.infos, ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
      ¬ inSpan info.lamportsPtr 8 x) → mem' x = mem x)
    (sum : cpiLamportsSumDedup mem mem' inv mem (cpiActiveInfos mem inv) =
      cpiLamportsSumDedup mem mem' inv mem' (cpiActiveInfos mem inv)) :
    cpiDataLensValid mem mem' inv (cpiActiveInfos mem inv) = true ∧
      cpiCommittedWritebackOk mem mem' inv = true ∧
      (cpiTotalDataIncrease mem mem' inv (cpiActiveInfos mem inv)).toNat ≤ MAX_TX_DATA_ALLOC.toNat := by
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  -- what is read at `q` is unchanged when no account's data or lamports are there
  have word : ∀ q : Ptr, q.toNat + 8 < 2 ^ 64 → (∀ info ∈ inv.infos,
      (q.toNat + 8 ≤ info.dataPtr.toNat ∨ info.dataPtr.toNat + info.dataLen.toNat ≤ q.toNat) ∧
        (q.toNat + 8 ≤ info.lamportsPtr.toNat ∨ info.lamportsPtr.toNat + 8 ≤ q.toNat)) →
      memReadU64 mem' q = memReadU64 mem q := fun q fits clear =>
    SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => only x fun info member => by
      have := clear info member
      have := inside.1
      have := inside.2
      have size : (8 : UInt64).toNat = 8 := rfl
      refine ⟨fun within => ?_, fun within => ?_⟩
      · have := within.1
        have := within.2
        omega
      · have := within.1
        have := within.2
        omega
  have dataAt : ∀ info ∈ inv.infos, info.dataPtr.toNat = info.lamportsPtr.toNat + 16 := fun info member => by
    have slot := at_.slots info member
    have := slot.high
    have sixteen : (16 : UInt64).toNat = 16 := rfl
    rw [slot.data, u64_add_toNat_noWrap (by omega), sixteen]
  -- the header of every account, apart from the lamports, is off the data and the lamports of every account
  have header : ∀ info ∈ inv.infos, ∀ q : Ptr, info.lamportsPtr.toNat - 32 ≤ q.toNat →
      q.toNat + 8 ≤ info.lamportsPtr.toNat + 16 →
      (q.toNat + 8 ≤ info.lamportsPtr.toNat ∨ info.lamportsPtr.toNat + 8 ≤ q.toNat) → ∀ other ∈ inv.infos,
      (q.toNat + 8 ≤ other.dataPtr.toNat ∨ other.dataPtr.toNat + other.dataLen.toNat ≤ q.toNat) ∧
        (q.toNat + 8 ≤ other.lamportsPtr.toNat ∨ other.lamportsPtr.toNat + 8 ≤ q.toNat) :=
    fun info member q low end_ off other listed => by
      rw [dataAt other listed]
      by_cases same : info.lamportsPtr = other.lamportsPtr
      · rw [← same]
        omega
      have := at_.apart info member other listed same
      have := (at_.slots info member).low
      omega
  have entry : ∀ info ∈ inv.infos, memReadU64 mem' (info.infoPtr + 16) = info.dataLen := fun info member => by
    have slot := at_.slots info member
    have fit := slot.entry
    have sixteen : (16 : UInt64).toNat = 16 := rfl
    have at16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
      rw [u64_add_toNat_noWrap (by omega), sixteen]
    rw [word _ (by omega) fun other listed => by
      have := dataAt other listed
      have := (at_.slots other listed).low
      omega]
    exact at_.stored info member
  have length : ∀ info ∈ inv.infos, memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen := fun info member => by
    have slot := at_.slots info member
    have := slot.high
    have eight : (8 : UInt64).toNat = 8 := rfl
    have at8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), eight]
    rw [word _ (by omega) (header info member _ (by omega) (by omega) (by omega))]
    exact (at_.lengths info member).symm
  have owner : ∀ info ∈ inv.infos, memEq32Across mem' mem info.ownerPtr info.ownerPtr = true := fun info member => by
    have slot := at_.slots info member
    have low := slot.low
    have := slot.high
    have far : 32 ≤ ACC_MEM_LO.toNat := by decide
    have size : (32 : UInt64).toNat = 32 := rfl
    have at_32 : info.ownerPtr.toNat = info.lamportsPtr.toNat - 32 := by
      rw [slot.owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), size]
    have part : ∀ (d : Ptr) (k : Nat), d.toNat = k → k ≤ 24 →
        memReadU64 mem' (info.ownerPtr + d) = memReadU64 mem (info.ownerPtr + d) := fun d k is le => by
      have at_d : (info.ownerPtr + d).toNat = info.lamportsPtr.toNat - 32 + k := by
        rw [u64_add_toNat_noWrap (by omega), at_32, is]
      exact word _ (by omega) (header info member _ (by omega) (by omega) (by omega))
    have first : memReadU64 mem' info.ownerPtr = memReadU64 mem info.ownerPtr :=
      word _ (by omega) (header info member _ (by omega) (by omega) (by omega))
    unfold memEq32Across
    rw [first, part 8 8 rfl (by omega), part 16 16 rfl (by omega), part 24 24 rfl (by omega)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · refine List.all_eq_true.mpr fun info active => ?_
    have member := cpiActiveInfos_mem active
    split
    · rfl
    rename_i allows
    split
    · simp [← at_.lengths info member]
    have writable : cpiMetaAllowsWrite mem inv info = true := by simpa using allows
    simp [← at_.lengths info member, small info member writable, entry info member, length info member]
  · unfold cpiCommittedWritebackOk
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨sum, List.all_eq_true.mpr fun info active => ?_⟩
    simp [owner info (cpiActiveInfos_mem active)]
  · rw [CpiInvokeAuto.cpiTotalDataIncrease_eq_zero_of_le _ _ _ _ fun info active _ _ => by
      rw [entry info (cpiActiveInfos_mem active)]
      exact UInt64.le_refl _]
    exact Nat.zero_le _

/-- A called program that changed only data bytes of the accounts it was given stayed within the limits that
`Accepts` asks for: account lengths, lamports, owners and allocated data. `small`: the accounts passed writable are
not over the size limit of an account. -/
theorem Presents.within_limits {mem mem' : Ptr → UInt8} {inv : CpiInvocation} {program : Pubkey} {data : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {c : Chain} (at_ : Presents mem inv program data accounts c)
    (small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (only : ∀ x : Ptr, (∀ info ∈ inv.infos, ¬ inSpanNat info.dataPtr info.dataLen.toNat x) → mem' x = mem x) :
    cpiDataLensValid mem mem' inv (cpiActiveInfos mem inv) = true ∧
      cpiCommittedWritebackOk mem mem' inv = true ∧
      (cpiTotalDataIncrease mem mem' inv (cpiActiveInfos mem inv)).toNat ≤ MAX_TX_DATA_ALLOC.toNat := by
  have eight : (8 : UInt64).toNat = 8 := rfl
  have kept : ∀ info ∈ inv.infos, memReadU64 mem' info.lamportsPtr = memReadU64 mem info.lamportsPtr :=
    fun info member => by
      have slot := at_.slots info member
      have high := slot.high
      refine SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => only x fun other listed within => ?_
      have sixteen : (16 : UInt64).toNat = 16 := rfl
      have data : other.dataPtr.toNat = other.lamportsPtr.toNat + 16 := by
        have fits := (at_.slots other listed).high
        rw [(at_.slots other listed).data, u64_add_toNat_noWrap (by omega), sixteen]
      have := inside.1
      have := inside.2
      have := within.1
      have := within.2
      by_cases same : info.lamportsPtr = other.lamportsPtr
      · rw [← same] at data
        omega
      have := at_.apart info member other listed same
      omega
  refine at_.within_limits_moving small (fun x outside => only x fun info member => (outside info member).1) ?_
  have sum : ∀ infos : List CpiAccountInfo, (∀ info ∈ infos, info ∈ inv.infos) →
      cpiLamportsSumDedup mem mem' inv mem infos = cpiLamportsSumDedup mem mem' inv mem' infos := fun infos => by
    induction infos with
    | nil => exact fun _ => rfl
    | cons info rest ih =>
      intro all
      simp only [cpiLamportsSumDedup, ih fun x member => all x (List.mem_cons_of_mem _ member),
        kept info (all info List.mem_cons_self)]
  exact sum _ fun _ => cpiActiveInfos_mem

namespace Handler

open LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslSplForward LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CpiInvokeAuto (MetaEntry AccWindow)
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

private theorem nodup_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl _
  | 0, x :: _, _, small => absurd (small x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, l, unique, small => by
    have rest := nodup_length_le n (l.erase n) (unique.erase n) fun x member => by
      obtain ⟨other, inside⟩ := unique.mem_erase_iff.mp member
      have := small x inside
      omega
    have := List.length_erase (a := n) (l := l)
    split at this
    all_goals omega

theorem bytes_ofFn (mem : Ptr → UInt8) : ∀ (n : Nat) (p : Ptr),
    memReadBytes mem p n = List.ofFn fun i : Fin n => mem (p + UInt64.ofNat i.val)
  | 0, _ => rfl
  | n + 1, p => by
    rw [List.ofFn_succ, memReadBytes, bytes_ofFn mem n (p + 1)]
    simp only [Fin.val_zero, Fin.val_succ, show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
    refine congrArg (fun l => mem p :: l) (congrArg List.ofFn (funext fun i => congrArg mem ?_))
    rw [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, u64_add_assoc_ext, UInt64.add_comm 1]

private theorem bytes_of_read (mem : Ptr → UInt8) (p : Ptr) (d : ByteArray)
    (same : ∀ off : Nat, off < d.size → mem (p + UInt64.ofNat off) = byteArrayRead d off) :
    memReadBytes mem p d.size = d.data.toList := by
  rw [bytes_ofFn]
  refine List.ext_getElem (by
    rw [List.length_ofFn, Array.length_toList]
    rfl) fun i h _ => ?_
  have inside : i < d.size := by rwa [List.length_ofFn] at h
  rw [List.getElem_ofFn, same i inside]
  simp only [byteArrayRead, inside, ↓reduceDIte]
  rfl

theorem metas_shown (es : List MetaEntry) :
    expectedCpiMetasList es = es.map fun m => expectedCpiMeta m.1 m.2.1 m.2.2 := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (_ :: ·) ih

theorem infos_member (s : SvmState) : ∀ (views : List AccountView) (q : Ptr),
    ∀ info ∈ expectedCpiInfosList s q views, ∃ a ∈ views, ∃ r, info = expectedCpiInfo s r a
  | [], _, _, member => nomatch member
  | a :: views, q, info, member => by
    rcases List.mem_cons.mp member with first | later
    · exact ⟨a, List.mem_cons_self, q, first⟩
    obtain ⟨other, inside, r, same⟩ := infos_member s views (q + 56) info later
    exact ⟨other, List.mem_cons_of_mem _ inside, r, same⟩

private theorem infos_shown {γ : Type} (s : SvmState) (mem : Ptr → UInt8) (view : γ → AccountView)
    (shown : γ → CpiAccountSnapshot) : ∀ (l : List γ) (q : Ptr),
    (∀ e ∈ l, ∀ r, cpiSnapshot mem (expectedCpiInfo s r (view e)) = shown e) →
    (expectedCpiInfosList s q (l.map view)).map (cpiSnapshot mem) = l.map shown
  | [], _, _ => rfl
  | e :: l, q, each => by
    simp only [List.map_cons, expectedCpiInfosList]
    rw [each e List.mem_cons_self q,
      infos_shown s mem view shown l (q + 56) fun other member => each other (List.mem_cons_of_mem _ member)]

/-- What a called program reads at the slot of an account is that account as the handler's writes left it. -/
private theorem slot_snapshot {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length) (i : Fin ms.length)
    (full : b.nonDup i = true) {dirty : List (Fin ms.length)} {s w : SvmState} {mem : Ptr → UInt8}
    (memory : MemStackOr b.sPre s (b.inDirtyDataSlots (dirty.map Fin.val)))
    (clean : metaIsWritable ms (b.key i) = false → i ∉ dirty)
    (sameW : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = s.mem a)
    (same : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → mem a = s.mem a) (r : Ptr) :
    cpiSnapshot mem (expectedCpiInfo w r (b.slotPtr i.val)) =
      CpiAccountSnapshot.of ((commitIx c ms sg s).acctOrEmpty (b.key i)) := by
  have info := b.slot_info full
  have far : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat := info.1
  have bound : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    info.2.1
  have small : (b.slotPtr i.val).toNat + 88 < 2 ^ 64 := by omega
  have size : (b.acct i).data.size < 2 ^ 64 := by omega
  have header : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88 := b.hdr_unchanged_of_inDirtyDataSlots memory full
  have facts := b.slot_hdr_info_of_unchanged full header
  have length : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    rw [facts.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt size]
  have lengthW : (w.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    rw [(SplTokenSpecs.accHeader_eq_of_above far small sameW).1, length]
  have at8 : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have at40 : (AccountView.ownerPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 40 :=
    ownerPtr_toNat_of_lt (by omega)
  have at72 : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 := by
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), h72]
  have at88 : (AccountView.dataPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have read : ∀ (a : Ptr) (m : Nat), ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + m < 2 ^ 64 →
      memReadBytes mem a m = memReadBytes s.mem a m := fun a m far fit =>
    memReadBytes_congr_ext fit fun k inside => same _ (by
      rw [add_ofNat_toNat_ext (by omega)]
      omega)
  have word : memReadU64 mem (b.slotPtr i.val + ABI.accLamportsOffset) =
      s.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) :=
    SplTokenSpecs.memReadU64_eq_of_span (by omega) fun k inside => same k (by
      have := inside.1
      omega)
  have pubkey : ∀ a : Ptr, memReadBytes s.mem a 32 = pubkeyToBytes (readPubkey s a) := fun a => by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadPubkey_eq_readPubkey]
  unfold cpiSnapshot expectedCpiInfo
  dsimp only
  rw [read _ 32 (by omega) (by omega), read _ 32 (by omega) (by omega), word, read _ _ (by omega) (by omega),
    lengthW, pubkey, pubkey, show readPubkey s (AccountView.keyPtr (b.slotPtr i.val)) = b.key i from facts.1]
  cases writes_ : metaIsWritable ms (b.key i) with
  | true =>
    obtain ⟨j, hj, key, nodup, committed⟩ := DslCreateRecord.commitIx_writable_slot c ms sg s writes_
    have here : (⟨j, hj⟩ : Fin ms.length) = i := Classical.byContradiction fun differ =>
      txAccSpecs_nonDup_key_ne c ms sg hj i.isLt (fun h => differ (Fin.ext h)) nodup (b.hNonDup i full) key
    have slot_ : accPtr ACC_MEM_LO (txAccSpecs c ms sg) j = b.slotPtr i.val :=
      congrArg (fun k : Fin ms.length => b.slotPtr k.val) here
    unfold Chain.acctOrEmpty
    rw [committed, slot_]
    simp only [CpiAccountSnapshot.of, readChainAcctFromSlot, readByteArray]
    rw [length, bytes_ofFn, Array.toList_ofFn]
  | false =>
    have kept_ : (commitIx c ms sg s).accts (b.key i) = c.accts (b.key i) := by
      rcases commitIx_accts_cases c ms sg s (b.key i) with same | ⟨_, _, _, yes, _⟩
      · exact same
      · rw [writes_] at yes
        cases yes
    have original : (commitIx c ms sg s).acctOrEmpty (b.key i) = b.acct i := by
      unfold Chain.acctOrEmpty
      rw [kept_]
      rfl
    have named : (b.acct i).key = b.key i := by
      change (c.acctOrEmpty (b.key i)).key = b.key i
      unfold Chain.acctOrEmpty
      cases found : c.accts (b.key i) with
      | none => rfl
      | some a => exact c.keysConsistent _ a found
    have valid : SpanValid (b.slotPtr i.val) 88 := ⟨by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega, by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      omega⟩
    have lamports : s.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = (b.acct i).lamports := by
      rw [← header.readU64 valid (by decide)]
      exact info.2.2.2.2.2.1
    have data_ : memReadBytes s.mem (AccountView.dataPtr (b.slotPtr i.val)) (b.acct i).data.size =
        (b.acct i).data.data.toList :=
      bytes_of_read _ _ _ (clean_slot_mem_eq b full (clean writes_) memory)
    rw [original, lamports, show readPubkey s (AccountView.ownerPtr (b.slotPtr i.val)) = (b.acct i).owner from
      facts.2.1, data_]
    unfold CpiAccountSnapshot.of
    rw [named]

theorem infos_at (s : SvmState) : ∀ (views : List AccountView) (q : Ptr) (i : Nat) (info : CpiAccountInfo),
    (expectedCpiInfosList s q views)[i]? = some info → ∃ a r, views[i]? = some a ∧ info = expectedCpiInfo s r a
  | [], _, _, _, found => nomatch found
  | a :: _, q, 0, _, found => ⟨a, q, rfl, (Option.some.inj found).symm⟩
  | _ :: views, q, i + 1, info, found => infos_at s views (q + 56) i info found

private theorem infos_entry (s : SvmState) : ∀ (views : List AccountView) (q : Ptr),
    q.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat →
      ∀ info ∈ expectedCpiInfosList s q views, info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat
  | [], _, _, _, member => nomatch member
  | a :: views, q, fit, info, member => by
    rw [List.length_cons] at fit
    rcases List.mem_cons.mp member with rfl | later
    · change q.toNat + 56 ≤ _
      omega
    have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have next : (q + 56).toNat = q.toNat + 56 := by
      have size : (56 : UInt64).toNat = 56 := rfl
      rw [u64_add_toNat_noWrap (by omega), size]
    exact infos_entry s views (q + 56) (by omega) info later

private theorem infos_stored (mem : Ptr → UInt8) : ∀ (n : Nat) (p : Ptr), ∀ info ∈ decodeCpiInfos mem p n,
    memReadU64 mem (info.infoPtr + 16) = info.dataLen
  | 0, _, _, member => nomatch member
  | n + 1, p, info, member => by
    rcases List.mem_cons.mp member with rfl | later
    · rfl
    exact infos_stored mem n (p + 56) info later

/-- A marshalled call shows the called program exactly the instruction, given what each pointer of it reads. -/
private theorem presented {ι : Type} (w : SvmState) (mem : Ptr → UInt8) (inv : CpiInvocation)
    (view : ι → AccountView) (key : ι → Pubkey) (now : Chain) (es : List (ι × Bool × Bool)) (q : Ptr)
    {program : Pubkey} {data : List UInt8}
    (named : memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes program)
    (bytes : memReadBytes mem inv.dataPtr inv.dataLen.toNat = data)
    (metas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (es.map fun e => (view e.1, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0)))
    (infos : inv.infos = expectedCpiInfosList w q (es.map fun e => view e.1))
    (keys : ∀ e ∈ es, memReadBytes mem (AccountView.keyPtr (view e.1)) 32 = pubkeyToBytes (key e.1))
    (free : ∀ e ∈ es, (now.acctOrEmpty (key e.1)).executable = false →
      cpiIsExecutableKey mem inv (AccountView.keyPtr (view e.1)) = false)
    (shown : ∀ e ∈ es, ∀ r, cpiSnapshot mem (expectedCpiInfo w r (view e.1)) =
      CpiAccountSnapshot.of (now.acctOrEmpty (key e.1)))
    (caller : ∀ e ∈ es, CallerAccount w (view e.1))
    (lengths : ∀ e ∈ es, w.readU64 (view e.1 + ABI.accDataLenOffset) =
      memReadU64 mem (view e.1 + ABI.accLamportsOffset + 8))
    (stored : ∀ info ∈ inv.infos, memReadU64 mem (info.infoPtr + 16) = info.dataLen)
    (pointer : es ≠ [] → inv.metasPtr ≠ 0)
    (rights : ∀ e ∈ es, ∀ r,
      (e.2.1 = true → (cpiCallerPrivileges inv.callerSlotPrivileges mem (expectedCpiInfo w r (view e.1))).2 = true) ∧
      (e.2.2 = true → (cpiCallerPrivileges inv.callerSlotPrivileges mem (expectedCpiInfo w r (view e.1))).1 = true ∨
        cpiSignedBySeeds mem inv.callerProgramId (AccountView.keyPtr (view e.1)) inv.seedsPtr inv.seedsLen = true))
    (slots : ∀ info ∈ inv.infos, InSlot info)
    (apart : ∀ a ∈ inv.infos, ∀ b ∈ inv.infos, a.lamportsPtr ≠ b.lamportsPtr →
      a.lamportsPtr.toNat + 16 + a.dataLen.toNat + 72 ≤ b.lamportsPtr.toNat ∨
        b.lamportsPtr.toNat + 16 + b.dataLen.toNat + 72 ≤ a.lamportsPtr.toNat) :
    Presents mem inv program data (es.map fun e => (key e.1, e.2)) now := by
  have member : ∀ info ∈ inv.infos, ∃ e ∈ es, ∃ r, info = expectedCpiInfo w r (view e.1) := by
    intro info inside
    rw [infos] at inside
    obtain ⟨a, listed, r, same⟩ := infos_member w _ _ info inside
    obtain ⟨e, among, rfl⟩ := List.mem_map.mp listed
    exact ⟨e, among, r, same⟩
  refine ⟨named, bytes, ?_, ?_, ?_, ?_, stored, ?_, slots, ?_, apart⟩
  · rw [metas, metas_shown, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun e among => ?_
    refine Prod.ext (keys e among) ?_
    obtain ⟨i, writes_, signs⟩ := e
    cases writes_
    all_goals
      cases signs
      all_goals rfl
  · rw [infos, infos_shown w mem (fun e => view e.1) (fun e => CpiAccountSnapshot.of (now.acctOrEmpty (key e.1)))
      es q shown, List.map_map]
    rfl
  · intro info inside
    obtain ⟨e, among, r, rfl⟩ := member info inside
    exact expectedCpiInfo_pinned w r _ (caller e among)
  · intro info inside
    obtain ⟨e, among, r, rfl⟩ := member info inside
    exact lengths e among
  · intro i a info declared found
    rw [List.getElem?_map] at declared
    obtain ⟨e, here, rfl⟩ := Option.map_eq_some_iff.mp declared
    have among : e ∈ es := List.mem_of_getElem? here
    rw [infos] at found
    obtain ⟨view_, r, at_, rfl⟩ := infos_at w _ _ i info found
    rw [List.getElem?_map, here] at at_
    obtain rfl := Option.some.inj at_
    have meta_ : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]? =
        some (expectedCpiMeta (view e.1) (if e.2.1 then 1 else 0) (if e.2.2 then 1 else 0)) := by
      rw [metas, metas_shown, List.getElem?_map, List.getElem?_map, here]
      rfl
    have length : inv.metasLen ≠ 0 := fun zero => by
      rw [zero] at meta_
      cases meta_
    have some_ := pointer (List.ne_nil_of_mem among)
    refine ⟨fun wants => ?_, fun wants => ?_⟩
    · exact (cpiCalleeIsWritable_of_expected length some_ ((rights e among r).1 wants) meta_ (by
        rw [wants]
        decide)).1
    · exact (cpiCalleeIsSigner_of_expected length some_ ((rights e among r).2 wants) meta_ (by
        rw [wants]
        decide)).1
  · intro i a info declared found plain
    rw [List.getElem?_map] at declared
    obtain ⟨e, here, rfl⟩ := Option.map_eq_some_iff.mp declared
    rw [infos] at found
    obtain ⟨view_, r, at_, rfl⟩ := infos_at w _ _ i info found
    rw [List.getElem?_map, here] at at_
    obtain rfl := Option.some.inj at_
    exact free e (List.mem_of_getElem? here) plain

/-- What a call shows the called program, from the arrays that the handler marshalled. `s` is the state after the
handler's writes, `w` the state that built the arrays, which differs from `s` in the stack only, and `u` the state
at the call. `rights`: each account is passed with privileges that the runtime grants it. -/
theorem presents_of_wire {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} {pid program : Pubkey}
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count_ : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    (slotKey : (trailingInputs c ms sg ix pid (prefixIndex n count_) n).key spec.progSlot = program)
    {s w u : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = s.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wPriv : w.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (nonExec : ∀ i, ((trailingInputs c ms sg ix pid (prefixIndex n count_) n).acct i).executable = false →
      AgaveAuto.CallerSlotConsistent w
        ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n).slot i) true)
    {buf : Ptr} {ixSlice : ByteSlice} {groups count : Ptr}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u
      (CpiInvokeAuto.callArgs buf
        (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list)
        (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list) groups count)
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n).slot spec.progSlot)
      ixSlice
      (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
        (spec.entries v slot new).list)
      (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
        (spec.entries v slot new).list))
    {data : List UInt8}
    (bytes : memReadBytes u.mem ixSlice.ptr ixSlice.len.toNat = data)
    (valid : cpiPrivilegesValid u.mem ((CpiInvokeAuto.callArgs buf
        (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list)
        (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list) groups count).inv u) = true)
    (rights : let p := trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n
      let inv := (CpiInvokeAuto.callArgs buf (toMetaEntries p (spec.entries v slot new).list)
        (toAccountViews p (spec.entries v slot new).list) groups count).inv u
      ∀ e ∈ (spec.entries v slot new).list, ∀ r,
        (e.2.1 = true → (cpiCallerPrivileges inv.callerSlotPrivileges u.mem
          (expectedCpiInfo w r (p.slot e.1))).2 = true) ∧
        (e.2.2 = true → (cpiCallerPrivileges inv.callerSlotPrivileges u.mem
            (expectedCpiInfo w r (p.slot e.1))).1 = true ∨
          cpiSignedBySeeds u.mem inv.callerProgramId (AccountView.keyPtr (p.slot e.1)) inv.seedsPtr inv.seedsLen =
            true)) :
    Presents u.mem ((CpiInvokeAuto.callArgs buf
        (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list)
        (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list) groups count).inv u) program data
      ((spec.entries v slot new).list.map fun e =>
        ((trailingInputs c ms sg ix pid (prefixIndex n count_) n).key e.1, e.2))
      (commitIx c ms sg s) := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count_
  let x := trailingInputs c ms sg ix pid idx n
  let p : Query.Cursor (Fin n) := trailingCursor b idx n
  let es := (spec.entries v slot new).list
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have above : ∀ i, ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 ≤ 2 ^ 64 := fun i => by
    have info := b.slot_info (full i)
    refine ⟨info.1, ?_⟩
    have := info.2.1
    change (b.slotPtr (idx i).val).toNat + 88 ≤ 2 ^ 64
    omega
  have keyHere : ∀ i, accKey s (p.slot i) = x.key i := fun i =>
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots memory (full i))).1
  have size : ∀ i, (b.acct (idx i)).data.size < 2 ^ 64 := fun i => slot_size_lt64 b (idx i)
  have small : ∀ i, (p.slot i).toNat + 88 < 2 ^ 64 := fun i => by
    have := (b.slot_info (full i)).2.1
    change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
    omega
  have caller : ∀ i, CallerAccount w (p.slot i) := fun i => by
    refine ⟨(above i).1, (above i).2, ?_⟩
    have held : w.callerSlotPrivileges (p.slot i + ABI.accLamportsOffset) =
        some (decide (x.key i ∈ sg), metaIsWritable ms (x.key i)) := by
      rw [wPriv]
      exact b.bundle_callerSlotPrivileges_at (full i)
    rw [held]
    simp
  have high_ : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → u.mem a = s.mem a := fun a far =>
    (wire.above a (by omega)).trans (keep a (by omega))
  have read : ∀ (a : Ptr) (m : Nat), ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + m < 2 ^ 64 →
      memReadBytes u.mem a m = memReadBytes s.mem a m := fun a m far fit =>
    memReadBytes_congr_ext fit fun k inside => high_ _ (by
      rw [add_ofNat_toNat_ext (by omega)]
      omega)
  have word : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      memReadU64 u.mem a = s.readU64 a := fun a far fit =>
    SplTokenSpecs.memReadU64_eq_of_span (by omega) fun k inside => high_ k (by
      have := inside.1
      omega)
  have pubkey : ∀ a : Ptr, memReadBytes s.mem a 32 = pubkeyToBytes (readPubkey s a) := fun a => by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadPubkey_eq_readPubkey]
  have field : ∀ i (off : Ptr) (k : Nat), off.toNat = k → k ≤ 88 →
      (p.slot i + off).toNat = (p.slot i).toNat + k := fun i off k is fit => by
    have := small i
    rw [u64_add_toNat_noWrap (by omega), is]
  have dataAt : ∀ i, (AccountView.dataPtr (p.slot i)).toNat = (p.slot i).toNat + 88 := fun i =>
    dataPtr_toNat_of_lt (by
      have := (b.slot_info (full i)).2.1
      change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
      omega)
  have header : ∀ i, AccMemUnchanged b.sPre s (p.slot i) 88 := fun i =>
    b.hdr_unchanged_of_inDirtyDataSlots memory (full i)
  have length : ∀ i, s.readU64 (p.slot i + ABI.accDataLenOffset) = UInt64.ofNat (b.acct (idx i)).data.size :=
    fun i => (b.slot_hdr_info_of_unchanged (full i) (header i)).2.2.1
  have dataLen_ : ∀ i, w.readU64 (p.slot i + ABI.accDataLenOffset) =
      s.readU64 (p.slot i + ABI.accDataLenOffset) := fun i =>
    (SplTokenSpecs.accHeader_eq_of_above (above i).1 (small i) fun a far => keep a (by omega)).1
  have shown : ∀ e ∈ es, ∀ r, cpiSnapshot u.mem (expectedCpiInfo w r (p.slot e.1)) =
      CpiAccountSnapshot.of ((commitIx c ms sg s).acctOrEmpty (x.key e.1)) := fun e _ r =>
    slot_snapshot b (idx e.1) (full e.1) memory
      (fun readonly member => absurd (readonly.symm.trans (writable _ member)) (by decide))
      (fun a far => keep a (by omega)) high_ r
  have keyOf : ∀ i, memReadBytes u.mem (AccountView.keyPtr (p.slot i)) 32 = pubkeyToBytes (x.key i) := fun i => by
    have far := (above i).1
    have := small i
    have at8 : (AccountView.keyPtr (p.slot i)).toNat = (p.slot i).toNat + 8 := keyPtr_toNat_of_lt (by omega)
    rw [read _ 32 (by omega) (by omega), pubkey]
    exact congrArg pubkeyToBytes (keyHere i)
  have lengthsShown : ∀ e ∈ es, w.readU64 (p.slot e.1 + ABI.accDataLenOffset) =
      memReadU64 u.mem (p.slot e.1 + ABI.accLamportsOffset + 8) := fun e _ => by
    have far := (above e.1).1
    have := small e.1
    have at80 : (p.slot e.1 + ABI.accDataLenOffset).toNat = (p.slot e.1).toNat + 80 :=
      field e.1 _ 80 rfl (by omega)
    rw [show p.slot e.1 + ABI.accLamportsOffset + 8 = p.slot e.1 + ABI.accDataLenOffset by
      rw [u64_add_assoc_ext]
      rfl, word _ (by omega) (by omega), dataLen_]
  have lamportsAt : ∀ i, (p.slot i + ABI.accLamportsOffset).toNat = (p.slot i).toNat + 72 := fun i =>
    field i _ 72 rfl (by omega)
  have sizeAt : ∀ i r, (expectedCpiInfo w r (p.slot i)).dataLen.toNat = (b.acct (idx i)).data.size := fun i r => by
    change (w.readU64 (p.slot i + ABI.accDataLenOffset)).toNat = _
    rw [dataLen_, length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (size i)]
  have shownAt : ∀ info ∈ ((CpiInvokeAuto.callArgs buf (toMetaEntries p es)
      (toAccountViews p es) groups count).inv u).infos, ∃ i r, info = expectedCpiInfo w r (p.slot i) ∧
        info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat := fun info inside => by
    rw [wire.infos] at inside
    have entry := infos_entry w _ _ wire.infosEnd info inside
    obtain ⟨a, listed, r, same⟩ := infos_member w _ _ info inside
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp listed
    exact ⟨e.1, r, same, entry⟩
  have inSlot : ∀ info ∈ ((CpiInvokeAuto.callArgs buf (toMetaEntries p es)
      (toAccountViews p es) groups count).inv u).infos, InSlot info := fun info inside => by
    obtain ⟨i, r, rfl, entry⟩ := shownAt info inside
    have far := (above i).1
    have := small i
    have at72 := lamportsAt i
    have end_ := (b.slot_info (full i)).2.1
    change (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at end_
    change (p.slot i).toNat + 88 + (b.acct (idx i)).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at end_
    have back : ∀ (d : Ptr) (k : Nat), d.toNat = k → k ≤ 72 →
        (p.slot i + ABI.accLamportsOffset - d).toNat = (p.slot i).toNat + 72 - k := fun d k is le => by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), at72, is]
    refine ⟨?_, UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_, ?_, entry⟩
    · change _ ≤ (p.slot i + ABI.accLamportsOffset).toNat
      omega
    · change (AccountView.keyPtr (p.slot i)).toNat = (p.slot i + ABI.accLamportsOffset - 64).toNat
      rw [show (AccountView.keyPtr (p.slot i)).toNat = (p.slot i).toNat + 8 from keyPtr_toNat_of_lt (by omega),
        back 64 64 rfl (by omega)]
      omega
    · change (AccountView.ownerPtr (p.slot i)).toNat = (p.slot i + ABI.accLamportsOffset - 32).toNat
      rw [show (AccountView.ownerPtr (p.slot i)).toNat = (p.slot i).toNat + 40 from ownerPtr_toNat_of_lt
        (by omega), back 32 32 rfl (by omega)]
      omega
    · change (AccountView.dataPtr (p.slot i)).toNat = (p.slot i + ABI.accLamportsOffset + 16).toNat
      have sixteen : (16 : UInt64).toNat = 16 := rfl
      rw [dataAt, u64_add_toNat_noWrap (by omega), at72, sixteen]
    · change (p.slot i + ABI.accLamportsOffset).toNat + 16 + _ < _
      rw [at72, sizeAt]
      omega
  have slotsApart : ∀ a ∈ ((CpiInvokeAuto.callArgs buf (toMetaEntries p es)
      (toAccountViews p es) groups count).inv u).infos, ∀ c ∈ ((CpiInvokeAuto.callArgs buf
      (toMetaEntries p es) (toAccountViews p es) groups count).inv u).infos, a.lamportsPtr ≠ c.lamportsPtr →
      a.lamportsPtr.toNat + 16 + a.dataLen.toNat + 72 ≤ c.lamportsPtr.toNat ∨
        c.lamportsPtr.toNat + 16 + c.dataLen.toNat + 72 ≤ a.lamportsPtr.toNat := fun a first c' second differ => by
    obtain ⟨i, r, rfl, -⟩ := shownAt a first
    obtain ⟨j, t, rfl, -⟩ := shownAt c' second
    change _ ≠ _ at differ
    have other : (idx i).val ≠ (idx j).val := fun same => differ (by
      change b.slotPtr (idx i).val + ABI.accLamportsOffset = b.slotPtr (idx j).val + ABI.accLamportsOffset
      rw [same])
    have gap := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB
      (Nat.lt_of_lt_of_le (idx i).isLt b.hLen) (Nat.lt_of_lt_of_le (idx j).isLt b.hLen) other
      (b.hNonDup _ (full i)) (b.hNonDup _ (full j))
    change (p.slot i).toNat + 88 + (b.acct (idx i)).data.size + _ ≤ (p.slot j).toNat ∨
      (p.slot j).toNat + 88 + (b.acct (idx j)).data.size + _ ≤ (p.slot i).toNat at gap
    rw [sizeAt, sizeAt]
    change (p.slot i + ABI.accLamportsOffset).toNat + 16 + _ + 72 ≤ (p.slot j + ABI.accLamportsOffset).toNat ∨
      (p.slot j + ABI.accLamportsOffset).toNat + 16 + _ + 72 ≤ (p.slot i + ABI.accLamportsOffset).toNat
    rw [lamportsAt, lamportsAt]
    omega
  have free : ∀ e ∈ es, ((commitIx c ms sg s).acctOrEmpty (x.key e.1)).executable = false →
      cpiIsExecutableKey u.mem ((CpiInvokeAuto.callArgs buf (toMetaEntries p es)
        (toAccountViews p es) groups count).inv u) (AccountView.keyPtr (p.slot e.1)) = false := fun e _ plain => by
    have held : ((commitIx c ms sg s).acctOrEmpty (x.key e.1)).executable = (x.acct e.1).executable := by
      change ((commitIx c ms sg s).acctOrEmpty (b.key (idx e.1))).executable = (b.acct (idx e.1)).executable
      cases writes_ : metaIsWritable ms (b.key (idx e.1)) with
      | true =>
        obtain ⟨j, hj, -, -, committed⟩ := DslCreateRecord.commitIx_writable_slot c ms sg s writes_
        unfold Chain.acctOrEmpty
        rw [committed]
        rfl
      | false =>
        have kept_ : (commitIx c ms sg s).accts (b.key (idx e.1)) = c.accts (b.key (idx e.1)) := by
          rcases commitIx_accts_cases c ms sg s (b.key (idx e.1)) with same | ⟨_, _, _, yes, _⟩
          · exact same
          · rw [writes_] at yes
            cases yes
        unfold Chain.acctOrEmpty
        rw [kept_]
        rfl
    rcases (nonExec e.1 (held.symm.trans plain)).to_match (u := u) (inv := (CpiInvokeAuto.callArgs buf
          (toMetaEntries p es) (toAccountViews p es) groups count).inv u)
          (info := expectedCpiInfo w 0 (p.slot e.1)) (fun a far => wire.above a (by omega))
          (by simp [CpiCallArgs.inv, decodeCpiInvocation, wire.origDataLens]) rfl rfl with empty | ⟨cs, look, ok, -⟩
    · unfold cpiIsExecutableKey cpiCallerSlotLookup
      rw [empty]
      rfl
    · unfold cpiIsExecutableKey
      rw [look]
      simpa using ok
  exact presented w u.mem ((CpiInvokeAuto.callArgs buf (toMetaEntries p es)
      (toAccountViews p es) groups count).inv u) p.slot x.key (commitIx c ms sg s) es
    (CpiInvokeAuto.callArgs buf (toMetaEntries p es)
      (toAccountViews p es) groups count).infosPtr (program := program) (data := data)
    (by
      have far := (above spec.progSlot).1
      have := small spec.progSlot
      have at32 : (AccountView.keyPtr (p.slot spec.progSlot)).toNat = (p.slot spec.progSlot).toNat + 8 :=
        keyPtr_toNat_of_lt (by omega)
      rw [wire.programPtr, read (AccountView.keyPtr (p.slot spec.progSlot)) 32 (by omega) (by omega), pubkey]
      exact congrArg pubkeyToBytes ((keyHere _).trans slotKey))
    (by
      rw [wire.dataPtr, wire.dataLen]
      exact bytes)
    wire.metas wire.infos (fun e _ => keyOf e.1) free shown (fun e _ => caller e.1) lengthsShown
    (infos_stored u.mem _ _) (fun some_ zero => by
      have nonzero : ((CpiInvokeAuto.callArgs buf (toMetaEntries p es)
          (toAccountViews p es) groups count).inv u).metasLen ≠ 0 := fun none => by
        have metas_ := congrArg List.length wire.metas
        rw [none, metas_shown, List.length_map] at metas_
        unfold toMetaEntries at metas_
        rw [List.length_map] at metas_
        exact some_ (List.length_eq_zero_iff.mp metas_.symm)
      change cpiPrivilegesValid u.mem ((CpiInvokeAuto.callArgs buf (toMetaEntries p es)
        (toAccountViews p es) groups count).inv u) = true at valid
      unfold cpiPrivilegesValid at valid
      rw [zero] at valid
      simp [nonzero] at valid)
    rights
    inSlot slotsApart

/-- The invocation of a declared call succeeds from a state `w` that holds the instruction data at `buf`, when the
called program accepts the call. `s` is the state after the handler's writes: `w` differs from it in the stack only.
The signer group, if any, is given by `groups` and `count`: it must be valid, and it must sign for every account that
the call passes as signer and that did not sign the transaction. -/
theorem invoke_step {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec)
    {pid program : Pubkey} {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (count_ : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    {writes : List (Pubkey × Contract.Words)} {cpi : VerifyCpiHandler}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    (slotKey : (trailingInputs c ms sg ix pid (prefixIndex n count_) n).key spec.progSlot = program)
    (distinct : ((spec.entries v slot new).list.map fun e =>
      (trailingInputs c ms sg ix pid (prefixIndex n count_) n).key e.1).Nodup)
    (privileges : ∀ e ∈ (spec.entries v slot new).list, e.2.1 = true →
      (trailingInputs c ms sg ix pid (prefixIndex n count_) n).writable e.1 = true ∧
        ((trailingInputs c ms sg ix pid (prefixIndex n count_) n).acct e.1).executable = false)
    (accepts : ∀ c₁, Wrote c c₁ pid writes → Accepts cpi program (spec.data v slot new).toBytes
      ((spec.entries v slot new).list.map fun e =>
        ((trailingInputs c ms sg ix pid (prefixIndex n count_) n).key e.1, e.2)) c₁)
    {s w : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (wrote : Wrote c (commitIx c ms sg s) pid writes)
    (sLens : s.callerSlotOrigDataLens = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens)
    (handler : w.cpiHandler = cpi) (allocated : w.txDataAllocated = 0) (wBase : w.cpiBaselineMem = none)
    (wPriv : w.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (wLens : w.callerSlotOrigDataLens = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens)
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = s.mem a)
    (stackLow : STACK_MEM_LO.toNat + spec.reserve.toNat ≤ w.stackSp.toNat)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {buf : Ptr} (bufAbove : w.stackSp.toNat ≤ buf.toNat)
    (bufTop : buf.toNat + (spec.data v slot new).byteLen ≤ STACK_MEM_HI.toNat)
    (bytes : memReadBytes w.mem buf (spec.data v slot new).byteLen = (spec.data v slot new).toBytes)
    {groups count : Ptr}
    (seedsValid : ∀ u, CpiInvokeAuto.CpiInvokeSpec w u
        (CpiInvokeAuto.callArgs (w.stackSp - spec.reserve)
          (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
            (spec.entries v slot new).list)
          (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
            (spec.entries v slot new).list) groups count)
        ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n).slot spec.progSlot)
        ⟨buf, (spec.data v slot new).len⟩
        (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list)
        (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list) →
      cpiSignerSeedsValid u.mem ((CpiInvokeAuto.callArgs (w.stackSp - spec.reserve)
        (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list)
        (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
          (spec.entries v slot new).list) groups count).inv u) = true)
    (signs : ∀ u : SvmState, (∀ a : Ptr, w.stackSp.toNat ≤ a.toNat → u.mem a = w.mem a) →
      u.callerProgramId = w.callerProgramId → ∀ e ∈ (spec.entries v slot new).list, e.2.2 = true →
        (trailingInputs c ms sg ix pid (prefixIndex n count_) n).key e.1 ∈ sg ∨
          cpiSignedBySeeds u.mem u.callerProgramId
            ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n).slot e.1).keyPtr
            groups count = true) :
    ∃ t, CpiInvokeAuto.invokeSigned spec.reserve
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n).slot spec.progSlot)
      ⟨buf, (spec.data v slot new).len⟩
      (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
        (spec.entries v slot new).list)
      (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n)
        (spec.entries v slot new).list) groups count w = .ok () t := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count_
  let x := trailingInputs c ms sg ix pid idx n
  let p : Query.Cursor (Fin n) := trailingCursor b idx n
  let es := (spec.entries v slot new).list
  let data := spec.data v slot new
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have few : es.length ≤ 255 := by
    have indices : (es.map fun e => e.1.val).Nodup := by
      have keys : (es.map fun e => x.key e.1).Nodup := distinct
      refine List.pairwise_map.mpr ((List.pairwise_map.mp keys).imp fun differ same => differ ?_)
      rw [Fin.ext same]
    have := nodup_length_le n _ indices fun a member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      exact e.1.isLt
    rw [List.length_map] at this
    have := bounds.1
    omega
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have stackSmall : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have low : 0 < STACK_MEM_LO.toNat := by decide
  have above : ∀ i, ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 ≤ 2 ^ 64 := fun i => by
    have info := b.slot_info (full i)
    refine ⟨info.1, ?_⟩
    have := info.2.1
    change (b.slotPtr (idx i).val).toNat + 88 ≤ 2 ^ 64
    omega
  have window : ∀ i, AccWindow (p.slot i) := fun i => (slot_accPtrOk b (full i)).toWindow
  have keyHere : ∀ i, accKey s (p.slot i) = x.key i := fun i =>
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots memory (full i))).1
  have size : ∀ i, (b.acct (idx i)).data.size < 2 ^ 64 := fun i => slot_size_lt64 b (idx i)
  have priv_ : ∀ i, w.callerSlotPrivileges (p.slot i + ABI.accLamportsOffset) =
      some (decide (x.key i ∈ sg), metaIsWritable ms (x.key i)) := fun i => by
    rw [wPriv]
    exact b.bundle_callerSlotPrivileges_at (full i)
  have caller : ∀ i, CallerAccount w (p.slot i) := fun i => by
    refine ⟨(above i).1, (above i).2, ?_⟩
    rw [priv_ i]
    simp
  have consistent : ∀ i (flag : Bool), (!flag || !(x.acct i).executable) = true →
      AgaveAuto.CallerSlotConsistent w (p.slot i) flag := fun i flag free => by
    have before : AgaveAuto.CallerSlotConsistent s (p.slot i) flag :=
      (CpiCallerTransport.callerSlotCert_of_serialized b (full i) free).of_memStackOr sLens memory
        fun _ inside => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b inside
    unfold AgaveAuto.CallerSlotConsistent at before ⊢
    rw [wLens, ← sLens]
    change _ ∨ _
    rcases before with ⟨_, none⟩ | ⟨slot_, _, free_, key, lamports, found⟩
    · exact Or.inl ⟨none w.mem keep, fun mem same => none mem fun a far => (same a far).trans (keep a far)⟩
    · exact Or.inr ⟨slot_, found w.mem keep, free_, key, lamports, fun mem same =>
        found mem fun a far => (same a far).trans (keep a far)⟩
  have viewsKeys : (toAccountViews p es).map (accKey w) = es.map fun e => x.key e.1 := by
    unfold toAccountViews
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    refine (SplTokenSpecs.key_eq_abv _ (above e.1).1 ?_ fun a far => keep a (by omega)).trans (keyHere e.1)
    have := (b.slot_info (full e.1)).2.1
    change (b.slotPtr (idx e.1).val).toNat + 88 < 2 ^ 64
    omega
  have small : ∀ i, (p.slot i).toNat + 88 < 2 ^ 64 := fun i => by
    have := (b.slot_info (full i)).2.1
    change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
    omega
  obtain ⟨u, t, run, -⟩ := CpiInvokeAuto.CpiMarshalForward.invokeSigned_forward (reserve := spec.reserve) (s := w)
    (program := p.slot spec.progSlot) (ix := ⟨buf, data.len⟩)
    (entries := toMetaEntries p es) (views := toAccountViews p es) (groups := groups) (count := count)
    sized.aligned (by
      have := sized.sized v slot new
      simp only [toMetaEntries, toAccountViews, List.length_map]
      change 40 + 16 * es.length + 56 * es.length ≤ spec.reserve.toNat
      change 40 + 72 * es.length ≤ spec.reserve.toNat at this
      omega) ⟨by omega, by omega⟩ (UInt64.lt_iff_toNat_lt.mpr (by omega)) (by
      simp only [toMetaEntries, List.length_map]
      exact few) (by
      simp only [toAccountViews, List.length_map]
      exact few) (fun m member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      dsimp only
      constructor
      all_goals
        split
        all_goals decide) seedsValid (fun m member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      exact window e.1) (fun a member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      exact window e.1) (viewsKeys.symm ▸ distinct) (fun q wire m member => by
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      have view : p.slot e.1 ∈ toAccountViews p es := List.mem_map.mpr ⟨e, inside, rfl⟩
      have allowed := privileges e inside
      refine ⟨p.slot e.1, view, rfl, consistent e.1 _ ?_, fun wants => ?_, fun wants => ?_⟩
      · cases flag : e.2.1 with
        | false => rfl
        | true =>
          rw [(allowed flag).2]
          rfl
      · cases flag : e.2.1 with
        | false =>
          dsimp only at wants
          rw [flag] at wants
          exact absurd rfl wants
        | true =>
          unfold SplTokenSpecs.accCallerWritable
          rw [priv_ e.1]
          exact (allowed flag).1
      · cases flag : e.2.2 with
        | false =>
          dsimp only at wants
          rw [flag] at wants
          exact absurd rfl wants
        | true =>
          refine (signs q wire.above wire.caller e inside flag).imp_left fun signed => ?_
          unfold SplTokenSpecs.accCallerSigner
          rw [priv_ e.1]
          exact decide_eq_true signed)
    (fun q _ _ _ some_ => by
      rename_i held _
      rw [held, wBase] at some_
      cases some_) (fun q wire => by
      intro valid
      have dataShown : memReadBytes q.mem buf data.len.toNat = data.toBytes := by
        have dataTop : buf.toNat + data.byteLen ≤ STACK_MEM_HI.toNat := bufTop
        have lengths_ : data.len.toNat = data.byteLen := by
          rw [data.lenEq]
          change (UInt64.ofNat data.byteLen).toNat = data.byteLen
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
          omega
        rw [lengths_]
        refine (memReadBytes_congr_ext ?_ fun k inside => wire.above _ ?_).trans bytes
        · omega
        · rw [add_ofNat_toNat_ext (by omega)]
          omega
      have presents := presents_of_wire (pid := pid) (bounds := bounds) (count_ := count_) (unique := unique)
        (nonExec := fun i plain => consistent i true (by
          change (!true || !(x.acct i).executable) = true
          rw [show (x.acct i).executable = false from plain]
          rfl))
        (writable := writable)
        (memory := memory) (keep := keep) (stackHigh := stackHigh) (wPriv := wPriv) (wire := wire)
        (slotKey := slotKey) (ixSlice := ⟨buf, data.len⟩) (bytes := dataShown) (data := data.toBytes)
        (program := program) (valid := valid) (rights := fun e among r => by
          have known : ((CpiInvokeAuto.callArgs (w.stackSp - spec.reserve) (toMetaEntries p es)
              (toAccountViews p es) groups count).inv q).callerSlotPrivileges
                (expectedCpiInfo w r (p.slot e.1)).lamportsPtr =
              some (decide (x.key e.1 ∈ sg), metaIsWritable ms (x.key e.1)) := by
            change q.callerSlotPrivileges (p.slot e.1 + ABI.accLamportsOffset) = _
            rw [wire.privileges, wPriv]
            exact b.bundle_callerSlotPrivileges_at (full e.1)
          unfold cpiCallerPrivileges
          rw [known]
          refine ⟨fun wants => (privileges e among wants).1, fun wants => ?_⟩
          exact (signs q wire.above wire.caller e among wants).imp_left decide_eq_true)
      obtain ⟨mem', accepted, lengths, committed, budget⟩ :=
        accepts _ wrote q.mem _ presents
      refine ⟨mem', lengths, ?_, fun _ _ => committed, ?_⟩
      · change w.cpiHandler q.mem _ = _
        rw [handler]
        exact accepted
      · change w.txDataAllocated ≤ w.txDataAllocated + _ ∧ w.txDataAllocated + _ ≤ _
        rw [allocated, UInt64.zero_add]
        exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), UInt64.le_iff_toNat_le.mpr budget⟩)
    (fun a member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      exact caller e.1)
  exact ⟨t, run⟩

/-- The 32 bytes of a target that is read from the accounts, as a seed. -/
def _root_.LeanSVM.Verify.DslBoundCpiExt.TargetKey.seeds {ι : Type} : TargetKey ι → PdaSeeds ι
  | .const _ => { tag := 0 }
  | .key k => { tag := 0, seed1 := .key k }

/-- 8-byte writes to account `i` at the offsets `offs` do not overlap the key that names the target. A constant, an
account key and an owner always do not. `rfl` proves this for constant offsets. -/
def _root_.LeanSVM.Verify.DslBoundCpiExt.TargetKey.apartFrom {ι : Type} [DecidableEq ι] (target : TargetKey ι) (i : ι)
    (offs : List UInt64) : Bool :=
  target.seeds.apartFrom i offs

/-- After writes that leave the key alone, the check of the program slot reads the target of the inputs. -/
theorem target_read {k n : Nat} {target : TargetKey (Fin n)} {pid : Pubkey} (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (inside : target.fits (trailingInputs c ms sg ix pid (prefixIndex n count) n)) {targets : Fin k → Fin n}
    {fields : Fin k → Contract.Words} {w : SvmState}
    (frame : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre w (fun _ => False))
    (fit : ∀ i, Contract.Fits
      ((canonical (ix := ix) (sg := sg) bounds pid).acct (prefixIndex n count (targets i))).data.size (fields i))
    (kept : ∀ i, target.apartFrom (targets i) ((fields i).map Prod.fst) = true)
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre
      (writeWordsN k (fun i => (canonical (ix := ix) (sg := sg) bounds pid).dataPtr (prefixIndex n count (targets i)))
        fields w)
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid)
        (slotsListN k fun i => prefixIndex n count (targets i)))) :
    target.read
      (writeWordsN k (fun i => (canonical (ix := ix) (sg := sg) bounds pid).dataPtr (prefixIndex n count (targets i)))
        fields w)
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) =
      target.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) := by
  cases target with
  | const _ => rfl
  | key key =>
    let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
    let idx := prefixIndex n count
    have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
    have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
    let before := writeWordsN k (fun i => b.dataPtr (idx (targets i))) fields w
    let y := midInputs b idx before
    have size : ∀ i, (y.acct i).data.size = ((Query.inputs c ms sg ix pid idx).acct i).data.size :=
      fun i => midAcct_data_size b before (idx i)
    let seeds : PdaSeeds (Fin n) := (TargetKey.key key).seeds
    have seedsFit : seeds.fits (Query.inputs c ms sg ix pid idx) := ⟨trivial, inside, trivial, trivial⟩
    have same : seeds.flatBytes y = seeds.flatBytes (Query.inputs c ms sg ix pid idx) := by
      rw [seeds.flatBytes_writeWordsN b idx (fun _ _ => prefixIndex_injective) full seedsFit k targets fields w fit
        kept, midInputs_clean b idx full frame]
    have keys : key.get y = key.get (Query.inputs c ms sg ix pid idx) := by
      apply pubkeyToBytes_injective
      simpa [seeds, TargetKey.seeds, PdaSeeds.flatBytes, PdaSeedItem.bytes] using same
    have decodes : Query.Decodes 0 y (Query.slotCursor b idx) before :=
      decodes_mid b idx full memory fun _ _ => rfl
    have fitsY : key.fits y := Query.Key.fits_congr key size inside
    exact (decodes.key key fitsY).trans keys

/-- The call step succeeds in the state `works` leaves `after` in, when the called program accepts the call. -/
private theorem call_step {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec)
    (plain : spec.passed = none)
    {pid program : Pubkey} {v : α} {new : β} {slot : UInt64}
    (unsigned : spec.signer v slot new = none) (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    {writes : List (Pubkey × Contract.Words)} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : ReturnData}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    (slotKey : (trailingInputs c ms sg ix pid (prefixIndex n count) n).key spec.progSlot = program)
    (distinct : ((spec.entries v slot new).list.map fun e =>
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key e.1).Nodup)
    (privileges : ∀ e ∈ (spec.entries v slot new).list,
      (e.2.1 = true → (trailingInputs c ms sg ix pid (prefixIndex n count) n).writable e.1 = true ∧
        ((trailingInputs c ms sg ix pid (prefixIndex n count) n).acct e.1).executable = false) ∧
      (e.2.2 = true → (trailingInputs c ms sg ix pid (prefixIndex n count) n).key e.1 ∈ sg))
    (accepts : ∀ c₁, Wrote c c₁ pid writes → Accepts cpi program (spec.data v slot new).toBytes
      ((spec.entries v slot new).list.map fun e =>
        ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key e.1, e.2)) c₁)
    {s : SvmState}
    (targetOk : requireProgTarget
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).slot spec.progSlot)
      spec.target (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) spec.err s =
      .ok () s)
    (at_ : AtCall (canonical bounds pid) dirty writes cpi linked returns s) :
    ∃ done, spec.toAfter v slot new (trailingCursor (canonical bounds pid) (prefixIndex n count) n) s =
      .ok () done := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let x := trailingInputs c ms sg ix pid idx n
  let p : Query.Cursor (Fin n) := trailingCursor b idx n
  let es := (spec.entries v slot new).list
  let data := spec.data v slot new
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have few : es.length ≤ 255 := by
    have indices : (es.map fun e => e.1.val).Nodup := by
      have keys : (es.map fun e => x.key e.1).Nodup := distinct
      refine List.pairwise_map.mpr ((List.pairwise_map.mp keys).imp fun differ same => differ ?_)
      rw [Fin.ext same]
    have := nodup_length_le n _ indices fun a member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      exact e.1.isLt
    rw [List.length_map] at this
    have := bounds.1
    omega
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have stackSmall : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have low : 0 < STACK_MEM_LO.toNat := by decide
  have stack : s.stackSp = STACK_MEM_HI - 40 := at_.stack
  have stackNat : s.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    rw [stack]
    decide
  have room := sized.room v slot new
  rw [unsigned] at room
  have top : (STACK_MEM_HI - 40).toNat = STACK_MEM_HI.toNat - 40 := by decide
  have none_ : (PdaSpecN.optReserve (none : Option (PdaSpecN (Fin n)))).toNat = 0 := rfl
  rw [top, none_] at room
  have keyHere : ∀ i, accKey s (p.slot i) = x.key i := fun i =>
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots at_.memory (full i))).1
  let s1 : SvmState := { s with stackSp := s.stackSp - spec.ixReserve }
  have first : stackAlloc spec.ixReserve s = .ok (s.stackSp - spec.ixReserve) s1 :=
    stackAlloc_ok_ext s spec.ixReserve sized.ixAligned
  have bufNat : (s.stackSp - spec.ixReserve).toNat = s.stackSp.toNat - spec.ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have fits := sized.ixFits v slot new
  have len : data.byteLen ≤ spec.ixReserve.toNat := fits
  obtain ⟨w, emitted, bytes, kept, sp, handler, -, -, privs, base, links, alloc, lens⟩ :=
    IxBytes.write_spec (s.stackSp - spec.ixReserve) 0 data
      (CpiInvokeAuto.invokeSigned spec.reserve (p.slot spec.progSlot) ⟨s.stackSp - spec.ixReserve, data.len⟩
        (toMetaEntries p es) (toAccountViews p es) 0 0) s1 (by
      rw [u64_add_0]
      omega) (by
      have := spec.ixReserve.toNat_lt
      change 0 + data.byteLen < 2 ^ 64
      omega)
  rw [u64_add_0] at bytes kept
  have wNat : w.stackSp.toNat = STACK_MEM_HI.toNat - 40 - spec.ixReserve.toNat := by
    rw [sp]
    change (s.stackSp - spec.ixReserve).toNat = _
    rw [bufNat, stackNat]
  have keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = s.mem a := fun a far => by
    refine kept a (Or.inr ?_)
    omega
  obtain ⟨t, run⟩ := invoke_step sized bounds count unique writable slotKey distinct
    (fun e inside => (privileges e inside).1) accepts at_.memory at_.wrote at_.lens (w := w)
    (handler.trans at_.handler) (alloc.trans at_.allocated) (base.trans at_.baseline)
    (privs.trans at_.privileges) (lens.trans at_.lens) keep (by omega) (by omega)
    (buf := s.stackSp - spec.ixReserve) (by omega) (by
      have := sized.ixFits v slot new
      omega) bytes (groups := 0) (count := 0) (fun _ _ => cpiSignerSeedsValid_of_zero _ _ rfl)
    (fun _ _ _ e inside signs => Or.inl ((privileges e inside).2 signs))
  refine ⟨t, ?_⟩
  have body : spec.toAfter v slot new p s =
      (requireProgTarget (p.slot spec.progSlot) spec.target p spec.err >>= fun _ =>
        stackAlloc spec.ixReserve >>= fun buf => data.emit buf 0
          (CpiInvokeAuto.invokeSigned spec.reserve (p.slot spec.progSlot) ⟨buf, data.len⟩ (toMetaEntries p es)
            (toAccountViews p es) 0 0)) s := by
    simp only [BoundCpiSpecExt.toAfter, plain]
    unfold invokeBoundExt
    rw [unsigned]
    simp only [invokeBody_eq_invokeSigned]
    rfl
  change spec.toAfter v slot new p s = .ok () t
  rw [body, CheckedDispatch.bind_ok targetOk, CheckedDispatch.bind_ok first]
  exact emitted.trans run

/-- What the instruction must grant a declared call, on the accounts as they were: the program slot holds the
target, the accounts passed are different, those passed writable are writable in the transaction and not programs,
and those passed as signers signed it. -/
structure CanCall {ι α β : Type} (x : Query.Inputs ι) (sg : List Pubkey) (program : Pubkey)
    (spec : BoundCpiSpecExt ι α β) (v : α) (slot : UInt64) (new : β) : Prop where
  program : x.key spec.progSlot = program
  different : ((spec.entries v slot new).list.map fun e => x.key e.1).Nodup
  writable : ∀ e ∈ (spec.entries v slot new).list, e.2.1 = true →
    x.writable e.1 = true ∧ (x.acct e.1).executable = false
  signed : ∀ e ∈ (spec.entries v slot new).list, e.2.2 = true → x.key e.1 ∈ sg

/-- `works` for a handler whose `after` is the declared call `spec`, made only when `when_` holds. The call goes to
`spec.target`, a fixed program or a key read from the accounts, and is not signed by the calling program. If the
instruction grants what the call passes (`CanCall`) and the called program accepts this data and these accounts as
the handler's writes left them (`Accepts`), the instruction is a step of the transaction model, it made that call,
and it wrote the declared words on every account that was not passed writable to the callee.

`inside` says that a target read from account data lies within it, and `kept` that the handler does not write over it.
The call reads the target after the writes. `kept` is found automatically for a handler with constant offsets.

Not covered: the same account passed twice in one call. For a call signed for an address of the program see
`works_signed`. -/
theorem works_call {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool} (sized : WellSized spec)
    (declared : ∀ a slot new p,
      (h c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (unsigned : ∀ a slot new, spec.signer a slot new = none)
    {dupErr : UInt64} (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (can : when_ v c.slot new = true →
      CanCall (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) sg
        (spec.target.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n)) spec v c.slot new)
    (accepts : when_ v c.slot new = true → ∀ c₁, Wrote c c₁ d.progId
        (List.ofFn fun i => ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) →
      Accepts cpi (spec.target.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n))
        (spec.data v c.slot new).toBytes ((spec.entries v c.slot new).list.map fun e =>
        ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key e.1, e.2)) c₁)
    (inside : spec.target.fits (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) := by trivial)
    (kept : ∀ i a slot new, spec.target.apartFrom ((h c.slot).targets i)
      (((h c.slot).fields i a slot new).words.map Prod.fst) = true := by seeds_apart)
    (fits : n < 2 ^ 64 := by decide)
    (plain : spec.passed = none := by rfl) :
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    let writes := List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)
    ∃ calls c', EntryStep d c (.ours ms sg ix calls) c' ∧
      Called x (if when_ v c.slot new then some spec else none) v c.slot new calls ∧
      WroteBut c c' d.progId writes (passedTo x (if when_ v c.slot new then some spec else none) v c.slot new) ∧
      ∃ post, entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
        post.cpiCalls = calls ∧ c' = commitIx c ms sg post := by
  intro x writes
  have done := works_stored h safe bound d policy unlinked entryIs signed bounds count unique long sat apart read
    computed (dupErr := dupErr) (fun w frame at_ => by
      rw [declared]
      cases yes : when_ v c.slot new with
      | false => exact ⟨_, rfl⟩
      | true =>
        have evaluated : (h c.slot).toUpdateN.eval x c.slot =
            .ok (fun i => ((h c.slot).fields i v c.slot new).words) :=
          ((h c.slot).toUpdateN.eval_ok x c.slot _).mpr
            ⟨long, v, (guardedRead_eval_ok_iff _ _ _ _ x v).mpr ⟨sat, apart, read⟩, new, computed, rfl⟩
        obtain ⟨-, each⟩ := safe x c.slot _ evaluated
        have target := target_read bounds count unique inside (targets := (h c.slot).targets)
          (fields := fun i => ((h c.slot).fields i v c.slot new).words) frame (fun i => (each i).2.2)
          (fun i => kept i v c.slot new) at_.memory
        have targetOk := (requireProgTarget_ok_iff _ spec.target _ spec.err _ _).mpr
          ⟨rfl, ((canonical (ix := ix) (sg := sg) bounds d.progId).slot_hdr_info_of_unchanged
            (StrictInput.Prefix.full (n := n) (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := d.progId)
              ⟨bounds, unique⟩ _ (spec.progSlot).isLt)
            ((canonical bounds d.progId).hdr_unchanged_of_inDirtyDataSlots at_.memory
              (StrictInput.Prefix.full (n := n) (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := d.progId)
                ⟨bounds, unique⟩ _ (spec.progSlot).isLt))).1.trans ((can yes).program.trans target.symm)⟩
        refine call_step sized plain (unsigned _ _ _) bounds count unique (fun i member => ?_) (can yes).program
          (can yes).different (fun e inside => ⟨(can yes).writable e inside, (can yes).signed e inside⟩)
          (accepts yes) targetOk at_
        obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
        exact (each j).1)
  obtain ⟨_, last, c', post, _, _, step, run, commit, success, _, _, sameCalls⟩ := done
  obtain ⟨_, v', new', _, _, read', computed', _, called, wrote, -⟩ :=
    ran_call h safe bound sized declared bounds success fits
  have value : v' = v := by
    have passes : (h c.slot).read.eval x = .ok v := read
    exact Except.ok.inj (read'.symm.trans passes)
  subst value
  have result : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst result
  exact ⟨last.cpiCalls, c', step, called, wrote, post, run, sameCalls, commit⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
