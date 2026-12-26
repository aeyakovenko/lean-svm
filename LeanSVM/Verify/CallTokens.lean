import LeanSVM.Verify.CallOurs
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.Transaction
import LeanSVM.Verify.MessageLayer
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.DslLedgerExt

/-!
# A called program moves no tokens that nobody signed for (`lean-svm#217`)

`CpiPolicyNested` says nothing about who may take tokens out of a token account: a called program that is nowhere
described may write any token account that it is handed. `CalleeKeepsTokenRule` is Solana's token program's rule for
it, for the call and all that it calls: an assumption about the programs that are deployed, the same one that
`EntryStep` makes of an instruction of another program (`TokenProgramRule`).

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
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslLedgerExt

/-- The account that `info` stands for, as memory holds it. -/
def cpiChainAcct (mem : UInt64 → UInt8) (info : CpiAccountInfo) : ChainAcct :=
  { key := memReadPubkey mem info.keyPtr, owner := memReadPubkey mem info.ownerPtr,
    lamports := memReadU64 mem info.lamportsPtr,
    data := ⟨Array.ofFn fun i : Fin (memReadU64 mem (info.lamportsPtr + 8)).toNat =>
      mem (info.dataPtr + UInt64.ofNat i.val)⟩ }

/-- A writeback to the length of a mint covers the byte that says it is one. -/
private theorem covers_45 {orig new : UInt64} (mint : new.toNat = 82) :
    45 < (cpiWritebackDataLen orig new).toNat := by
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := by decide
  have capped : 45 < (cpiCappedDataLen orig new).toNat := by
    unfold cpiCappedDataLen
    split
    case isFalse grows =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at grows
      omega
    case isTrue grows =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at grows
      split
      · omega
      · rw [UInt64.toNat_add, inc]
        omega
  unfold cpiWritebackDataLen
  split
  · exact capped
  · omega

/-- The call hands `s` to the called program as a signer. -/
def CallSigns (mem : UInt64 → UInt8) (inv : CpiInvocation) (s : Pubkey) : Prop :=
  ∃ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat, m.isSigner = true ∧ memReadPubkey mem m.pubkeyPtr = s

/-- The account at `k` as the call shows it: that of the first info with this key. -/
def cpiLook (mem : UInt64 → UInt8) (infos : List CpiAccountInfo) (k : Pubkey) : ChainAcct :=
  match infos.find? fun info => memReadPubkey mem info.keyPtr == k with
  | some info => cpiChainAcct mem info
  | none => { key := k, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty, executable := false }

private theorem cpiLook_cases (mem : UInt64 → UInt8) (infos : List CpiAccountInfo) (k : Pubkey) :
    (∃ info ∈ infos, memReadPubkey mem info.keyPtr = k ∧ cpiLook mem infos k = cpiChainAcct mem info) ∨
      (cpiLook mem infos k).data.size = 0 := by
  unfold cpiLook
  split
  next info found =>
    have keyed := List.find?_some found
    exact .inl ⟨info, List.mem_of_find?_eq_some found, eq_of_beq keyed, rfl⟩
  · exact .inr rfl

/-- The call passes `k` as writable. -/
def CallWrites (mem : UInt64 → UInt8) (inv : CpiInvocation) (k : Pubkey) : Prop :=
  ∃ info ∈ inv.infos, memReadPubkey mem info.keyPtr = k ∧ cpiMetaAllowsWrite mem inv info = true

/-- A called program that nobody has described, with all that it calls, obeys the token program's rule
(`TokenProgramRule`) on every account that it may write: without the signature of an authority it takes no tokens out
of a token account and changes neither its authorities nor its mint. A signature counts if the call passes it, or if a
program other than ours can give it. A called program can also make a multisig and use it at once, without any
signature of that address: an address that it may write, that is one of no PDA of ours and that it leaves as a
multisig, counts as signed. `rent` is the rent of the chain, for `SyncNative`. -/
def CalleeKeepsTokenRule (d : Deployment) (rent : RentSysvar) (cpi : VerifyCpiHandler) : Prop :=
  ∀ mem mem' inv, ¬ IsModelledCall mem inv → cpi mem inv = (0, mem') →
    ∃ signers : List Pubkey,
      (∀ s ∈ signers, CallSigns mem inv s ∨ ¬ ExternalCannotSign d.isOffCurve d.isProgPda d.userSigns s ∨
        CallWrites mem inv s ∧ MultisigShaped (cpiLook mem' inv.infos s) ∧ ¬ (d.isOffCurve s ∧ d.isProgPda s)) ∧
      ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        TokenProgramRule (cpiLook mem inv.infos) (rentExemptMinBalance rent 165) signers (cpiChainAcct mem info)
          (some (cpiChainAcct mem' info))

/-- The same of the record of a call and of the chain around it: what was not signed for is kept, and what the call
does not pass as writable is not changed at all. A signer may also be an address that the call passes as writable and
that is no PDA of ours, for a multisig that was made during the call. That it is a multisig is not said of `c'`: the
model may not copy the new owner back to the chain. -/
def TokensRuled (d : Deployment) (made : CpiCall) (c c' : Chain) : Prop :=
  (∃ signers : List Pubkey,
    (∀ s ∈ signers, (∃ w, (pubkeyToBytes s, w, true) ∈ made.accounts) ∨
      ¬ ExternalCannotSign d.isOffCurve d.isProgPda d.userSigns s ∨
      (∃ q, (pubkeyToBytes s, true, q) ∈ made.accounts) ∧ ¬ (d.isOffCurve s ∧ d.isProgPda s)) ∧
    ∀ k, TokenProgramRule c.acctOrEmpty (rentExemptMinBalance c.rent 165) signers (c.acctOrEmpty k)
      (some (c'.acctOrEmpty k))) ∧
  ∀ k, (∀ s, (pubkeyToBytes k, true, s) ∉ made.accounts) → c'.acctOrEmpty k = c.acctOrEmpty k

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

private theorem length_covered {orig new : UInt64} {n k : Nat} (is : orig.toNat = n) (bounded : n ≤ 165)
    (small : k < n) :
    k < (cpiWritebackDataLen orig new).toNat := by
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := by decide
  have capped : n ≤ (cpiCappedDataLen orig new).toNat := by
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

/-- The bytes of a slot that no handler wrote to are still the account's. -/
private theorem data_unwritten {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)}
    {before : SvmState} (memory : MemStackOr b.sPre before (dirtyData b dirty)) {I : Fin ms.length}
    (full : b.nonDup I = true) (clean : I ∉ dirty) (fits : (b.slotPtr I.val).toNat + 88 + (b.acct I).data.size +
      10240 < 2 ^ 64) (high : STACK_MEM_HI.toNat ≤ (b.slotPtr I.val).toNat) :
    readByteArray before (AccountView.dataPtr (b.slotPtr I.val)) (b.acct I).data.size = (b.acct I).data := by
  have at88 := dataPtr_toNat_of_lt (a := b.slotPtr I.val) (by omega)
  refine ByteArray.ext (Array.ext (Array.size_ofFn ..) fun m _ small => ?_)
  change m < (b.acct I).data.size at small
  have here : (AccountView.dataPtr (b.slotPtr I.val) + UInt64.ofNat m).toNat = (b.slotPtr I.val).toNat + 88 + m := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), at88]
  have kept : before.mem (AccountView.dataPtr (b.slotPtr I.val) + UInt64.ofNat m) =
      b.sPre.mem (AccountView.dataPtr (b.slotPtr I.val) + UInt64.ofNat m) := by
    refine memory _ fun written => ?_
    rcases written with stack | ⟨j, listed, nd, inside⟩
    · omega
    obtain ⟨J, member, same⟩ := List.mem_map.mp listed
    obtain rfl : J = j := Fin.ext same
    have two : SlotDisjoint b I J := slotDisjoint (fun same => clean (same ▸ member)) full nd
    have other := b.slot_info nd
    have otherFits : (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240 < 2 ^ 64 := other.2.1
    have otherData := dataPtr_toNat_of_lt (a := b.slotPtr J.val) (by omega)
    have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    change inSpanNat (AccountView.dataPtr (b.slotPtr J.val)) _ _ at inside
    unfold inSpanNat at inside
    unfold SlotDisjoint at two
    rw [otherData] at inside
    omega
  have byte := serializeTx_data_byte c ms sg ix pid b.hB.2.1 b.hB.2.2 (k := I.val)
    (Nat.lt_of_lt_of_le I.isLt b.hLen) (b.hNonDup I full) (i := m) small
  simp only [readByteArray, Array.getElem_ofFn]
  refine kept.trans (byte.trans ?_)
  unfold byteArrayRead
  exact dite_eq_left small

/-- The handler wrote only to accounts that the instruction gives as writable. -/
private theorem writes_writable {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : entryPda check h dupErr owned ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64) (count : n ≤ ms.length) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    ∀ i, x.writable ((h (check.signer x) c.slot).targets i) = true := by
  obtain ⟨count', b, w, _, _, full, _, _, _, fresh, _, _, _, _, _, run, -⟩ :=
    entryPda_checked h bounds same stack now run fits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, writable, _⟩ :=
    ran_parsed _ (safe _) (bound _) b count' full fresh run
  exact writable

/-- `TokensRuled` for the call that the tables of `views` describe. -/
private theorem tokens_of_tables {d : Deployment} (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) {dirty : List (Fin ms.length)} {before w u done : SvmState}
    (writes : ∀ j ∈ dirty, metaIsWritable ms (b.key j) = true)
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val)
    (signed : SignedCpiCallSpec call u done) (good : CalleeKeepsTokenRule d c.rent u.cpiHandler)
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
  -- what an info shows of the multisigs and mints is so on the chain
  have committed (j : Fin ms.length) (nd : b.nonDup j = true) :
      let a := (commitIx c ms sg before).acctOrEmpty (b.key j)
      a.owner = (b.acct j).owner ∧ a.data.size = (b.acct j).data.size ∧
        a.data = readByteArray before (AccountView.dataPtr (b.slotPtr j.val)) (b.acct j).data.size := by
    have S := at_ j nd
    have W := was j nd
    cases writable : metaIsWritable ms (b.key j) with
    | false =>
      have same : (commitIx c ms sg before).acctOrEmpty (b.key j) = b.acct j := by
        unfold TxSlotBundle.acct Chain.acctOrEmpty
        rw [commitIx_untouched _ _ writable]
      have clean : j ∉ dirty := fun member => by
        have := writes j member
        rw [writable] at this
        cases this
      dsimp only
      rw [same]
      exact ⟨rfl, rfl, (data_unwritten memory nd clean W.fits W.high).symm⟩
    | true =>
    have get := commitIx_slot (c := c) (ms := ms) (sg := sg) before (b.key j) writable
      (readChainAcctFromSlot before (b.key j) (b.slotPtr j.val) (c.acctOrEmpty (b.key j)).executable)
      fun m hm mkey mnodup => by
        have one : m = j.val := Classical.byContradiction fun ne =>
          absurd (mkey : (ms[m]'hm).key = b.key j)
            (txAccSpecs_nonDup_key_ne c ms sg hm (Nat.lt_of_lt_of_le j.isLt b.hLen) ne mnodup (b.hNonDup j nd))
        subst one
        rfl
    have record : (commitIx c ms sg before).acctOrEmpty (b.key j) =
        readChainAcctFromSlot before (b.key j) (b.slotPtr j.val) (c.acctOrEmpty (b.key j)).executable := by
      unfold Chain.acctOrEmpty at get ⊢
      rw [get]
    dsimp only
    rw [record]
    have size := W.size
    refine ⟨W.owner, ?_, ?_⟩
    · rw [readChainAcctFromSlot_size]
      exact size
    · change readByteArray before _ (before.readU64 _).toNat = _
      rw [size]
  have shown (k : Pubkey) :
      (MultisigShaped (cpiLook u.mem (call.inv u).infos k) →
        MultisigShaped ((commitIx c ms sg before).acctOrEmpty k)) ∧
      (IsLiveSplMint (cpiLook u.mem (call.inv u).infos k) →
        IsLiveSplMint ((commitIx c ms sg before).acctOrEmpty k) ∧
          ((commitIx c ms sg before).acctOrEmpty k).data = (cpiLook u.mem (call.inv u).infos k).data) := by
    rcases cpiLook_cases u.mem (call.inv u).infos k with ⟨info, listed, keyed, is_⟩ | none_
    case inr =>
      refine ⟨fun shaped => ?_, fun mint => ?_⟩
      · exact absurd shaped.2 (by rw [none_]; decide)
      · exact absurd mint.2.1 (by rw [none_]; decide)
    rw [is_]
    obtain ⟨j, nd, hOwner, hLam, hData, hLen, hStack, hKey⟩ := sent info listed
    have S := at_ j nd
    have W := was j nd
    have s1 := S.fits
    have s7 := S.high
    change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 at s1
    change STACK_MEM_HI.toNat ≤ (b.slotPtr j.val).toNat at s7
    have is : b.key j = k := by
      rw [← keyed, hKey]
      exact ((b.slot_hdr_info_of_unchanged nd (s := u) fun y hit =>
        (b.hdr_unchanged_of_inDirtyDataSlots memory nd y hit).trans
          (keepU y (Nat.le_trans s7 hit.1)).symm).1).symm
    have owner : (cpiChainAcct u.mem info).owner = (b.acct j).owner := by
      change memReadPubkey u.mem info.ownerPtr = _
      rw [hOwner]
      exact S.owner
    have length : memReadU64 u.mem (info.lamportsPtr + 8) = u.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) := by
      rw [hLam, UInt64.toNat_inj.mp (S.lengthAt.trans S.lengthAt'.symm)]
      rfl
    have size : (cpiChainAcct u.mem info).data.size = (b.acct j).data.size := by
      change (Array.ofFn _).size = _
      rw [Array.size_ofFn, length]
      exact S.size
    obtain ⟨cOwner, cSize, cData⟩ := committed j nd
    rw [← is]
    refine ⟨fun shaped => ?_, fun mint => ?_⟩
    · unfold MultisigShaped at shaped ⊢
      rw [owner, size] at shaped
      rw [cOwner, cSize]
      exact shaped
    · have tokenOwner : (b.acct j).owner = splTokenProgId := owner.symm.trans mint.1
      have same : (cpiChainAcct u.mem info).data =
          readByteArray before (AccountView.dataPtr (b.slotPtr j.val)) (b.acct j).data.size := by
        have s1 := W.fits
        have s7 := W.high
        change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 at s1
        change STACK_MEM_HI.toNat ≤ (b.slotPtr j.val).toNat at s7
        change (⟨Array.ofFn _⟩ : ByteArray) = ⟨Array.ofFn _⟩
        have count : (memReadU64 u.mem (info.lamportsPtr + 8)).toNat = (b.acct j).data.size :=
          (congrArg UInt64.toNat length).trans S.size
        refine congrArg _ (Array.ext (by simp [count]) fun m h1 h2 => ?_)
        simp only [Array.getElem_ofFn]
        rw [hData]
        refine keepU _ ?_
        rw [Array.size_ofFn] at h2
        have at88 := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
        rw [u64_add_ofNat_toNat_noWrap (by omega), at88]
        omega
      have both := cData.trans same.symm
      refine ⟨⟨cOwner.trans tokenOwner, ?_, ?_⟩, both⟩
      · rw [cSize, ← size]
        exact mint.2.1
      · rw [both]
        exact mint.2.2
  -- what one account is after the call
  have each (k : Pubkey) :
      TokenProgramRule (commitIx c ms sg before).acctOrEmpty (rentExemptMinBalance c.rent 165) signers
        ((commitIx c ms sg before).acctOrEmpty k) (some ((commitIx c ms sg done).acctOrEmpty k)) ∧
      ((∀ s, (pubkeyToBytes k, true, s) ∉ (cpiCallOf u.mem done.mem (call.inv u)).accounts) →
        (commitIx c ms sg done).acctOrEmpty k = (commitIx c ms sg before).acctOrEmpty k) := by
    cases writable : metaIsWritable ms k with
    | false =>
      have same : (commitIx c ms sg done).acctOrEmpty k = (commitIx c ms sg before).acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [commitIx_untouched _ _ writable, commitIx_untouched _ _ writable]
      exact ⟨by
        rw [same]
        exact .same_data rfl (Nat.le_refl _) rfl, fun _ => same⟩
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
    refine ⟨?_, fun unnamed => ?_⟩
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
    -- a mint that the call made has the lamports that the rule gives the proposed one
    have newMint : ¬ IsLiveSplMint (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable) →
        ∀ B, some (readChainAcctFromSlot done k (b.slotPtr i) (c.acctOrEmpty k).executable) = some B →
          IsLiveSplMint B → B.lamports ≠ 0 := by
      intro notMint B isB mint
      cases isB
      -- an info of this account whose owner's fields are copied back
      by_cases copied : ∃ o ∈ cpiActiveInfos u.mem (call.inv u), cpiMetaAllowsWrite u.mem (call.inv u) o = true ∧
          o.ownerPtr = AccountView.ownerPtr (b.slotPtr i) ∧ o.lamportsPtr = b.slotPtr i + ABI.accLamportsOffset ∧
          o.dataPtr = AccountView.dataPtr (b.slotPtr i) ∧ (cpiModeOf u (call.inv u) == .committed ∨
            memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true)
      case neg =>
        -- then only its lamports may have changed
        have kept (x : Ptr) (inside : Bytes b I x)
            (notLamports : x.toNat < (b.slotPtr i).toNat + 72 ∨ (b.slotPtr i).toNat + 80 ≤ x.toNat) :
            done.mem x = before.mem x := by
          have far : (b.slotPtr i).toNat ≤ x.toNat := Nat.le_trans (Nat.le_add_right _ 40) inside.1
          rw [← beforeAt x far, effect]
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
          have wrap := flat o member
          have lam := wrap.lamports
          simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at access
          rcases mine member with mineO | away
          case inr =>
            have no := away _ inside
            rcases access with lamports | ⟨own, cells⟩
            · refine absurd ?_ no.1
              exact span_of_sub_lt (p := o.lamportsPtr) (k := 8) (by rw [h8]; omega) lamports
            · refine absurd (ownerBytes_of_window wrap (new := memReadU64 (proposal call u) (o.infoPtr + 16)) ?_) no.2.1
              have either_ : (cpiModeOf u (call.inv u) == .committed) = true ∨
                  memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true := own.symm
              simp only [either_, ↓reduceIte] at cells
              rcases cells with (c | ⟨-, c | c⟩) | c
              · exact .inl c
              · exact .inr (.inl c)
              · exact .inr (.inr (.inl c))
              · exact .inr (.inr (.inr c))
          case inl =>
            rcases access with lamports | ⟨own, _⟩
            · have := span_of_sub_lt (p := o.lamportsPtr) (k := 8) (by rw [h8]; omega) lamports
              rw [mineO.2.1, s3, h8] at this
              omega
            · exact absurd ⟨o, active, allowed, mineO.1, mineO.2.1, mineO.2.2.1, own.symm⟩ copied
        refine absurd ?_ notMint
        have ownerSame : readPubkey done (AccountView.ownerPtr (b.slotPtr i)) =
            readPubkey before (AccountView.ownerPtr (b.slotPtr i)) :=
          readPubkey_eq_of_memEqRange (by omega) fun x hit => by
            have h1 := hit.1
            have h2 := hit.2
            refine kept x ?_ (.inl (by omega))
            change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
            omega
        have lengthSame : done.readU64 (b.slotPtr i + ABI.accDataLenOffset) =
            before.readU64 (b.slotPtr i + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by omega) fun x hit => by
            have h1 := hit.1
            have h2 := hit.2
            refine kept x ?_ (.inr (by omega))
            change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
            omega
        have dataSame : readByteArray done (AccountView.dataPtr (b.slotPtr i)) (b.acct I).data.size =
            readByteArray before (AccountView.dataPtr (b.slotPtr i)) (b.acct I).data.size := by
          unfold readByteArray
          refine congrArg _ (congrArg _ (funext fun m => ?_))
          have := m.isLt
          have := at_addr (AccountView.dataPtr (b.slotPtr i)) m.val (by omega)
          refine kept _ ?_ (.inr (by omega))
          change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
          omega
        unfold IsLiveSplMint readChainAcctFromSlot at mint ⊢
        dsimp only at mint ⊢
        rw [ownerSame, lengthSame, sizeWas, dataSame] at mint
        rw [sizeWas]
        exact mint
      case pos =>
        obtain ⟨o, active, allowed, oOwner, oLam, oData, mode⟩ := copied
        have member := cpiActiveInfos_mem active
        have atLength : o.lamportsPtr + 8 = b.slotPtr i + ABI.accDataLenOffset := by
          rw [oLam]
          exact UInt64.toNat_inj.mp (s4.trans s6.symm)
        -- the length that the call was made with is the account's
        have here := (mine (cpiActiveInfos_mem active)).resolve_right fun away =>
          (away (b.slotPtr i + ABI.accLamportsOffset) (by
            change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + (b.acct I).data.size
            omega)).1 (by
              rw [oLam]
              unfold inSpan
              omega)
        have unmoved : memReadU64 u.mem (o.lamportsPtr + 8) = o.dataLen := by
          have same : u.readU64 (b.slotPtr i + ABI.accDataLenOffset) =
              before.readU64 (b.slotPtr i + ABI.accDataLenOffset) :=
            readU64_eq_of_memEqRange (by omega) fun x hit => by
              have := hit.1
              exact beforeAt x (by omega)
          rw [atLength, memReadU64_eq_readU64, same]
          exact UInt64.toNat_inj.mp (sizeWas.trans here.2.2.2.1.symm)
        have given : memReadU64 (proposal call u) (o.infoPtr + 16) =
            memReadU64 (proposal call u) (o.lamportsPtr + 8) := by
          have valid := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp signed.dataLens o active)).2
          dsimp only at valid
          simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at valid
          have agree : cpiLensAgree u.mem (proposal call u) o = true := by
            split at valid
            · cases valid
            split at valid
            · exact valid
            · simp only [Bool.and_eq_true] at valid
              exact valid.1.1.2
          simp only [cpiLensAgree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at agree
          rcases agree with equal | ⟨stays, kept_⟩
          · exact equal
          · rw [stays, kept_, unmoved]
        have written (x : Ptr) (cells : x - o.lamportsPtr < 8 ∨ x - o.ownerPtr < 32 ∨ x - (o.lamportsPtr + 8) < 8 ∨
            x - o.dataPtr < cpiWritebackDataLen o.dataLen (memReadU64 (proposal call u) (o.infoPtr + 16))) :
            done.mem x = proposal call u x := by
          by_cases still : memReadU64 (proposal call u) (o.infoPtr + 16) = o.dataLen ∧ x - (o.lamportsPtr + 8) < 8
          · have byte : proposal call u x = u.mem x := by
              have at_ : (o.lamportsPtr + 8).toNat = (b.slotPtr i).toNat + 80 := by rw [atLength, s6]
              have within := span_of_sub_lt (p := o.lamportsPtr + 8) (k := 8) (by rw [h8, at_]; omega) still.2
              exact ReadBytesInverse.memEqRange_of_readU64 (s := { SvmState.empty with mem := proposal call u })
                (s' := { SvmState.empty with mem := u.mem }) (a := o.lamportsPtr + 8) (by omega)
                (by
                  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
                  change memReadU64 (proposal call u) _ = memReadU64 u.mem _
                  rw [← given, still.1, unmoved]) x ⟨within.1, by rw [h8] at within; exact within.2⟩
            rcases either x with new | old
            · exact new
            · rw [old, byte]
          have open_ : cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) = true := by
            refine List.any_eq_true.mpr ⟨o, active, ?_⟩
            unfold cpiAccountWritable cpiWriteWindowOf
            simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            have either_ : (cpiModeOf u (call.inv u) == .committed) = true ∨
                memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true := mode
            simp only [either_, ↓reduceIte]
            rcases cells with c | c | c | c
            · exact .inl c
            · exact .inr ⟨either_.symm, .inl (.inl c)⟩
            · exact .inr ⟨either_.symm, .inl (.inr ⟨bne_iff_ne.mpr fun h => still ⟨h, c⟩, .inr c⟩)⟩
            · exact .inr ⟨either_.symm, .inr c⟩
          rw [effect, open_]
          rfl
        have below (p : UInt64) (m n : Nat) (small : m < n) (fits : n < 2 ^ 64) :
            (p + UInt64.ofNat m) - p < UInt64.ofNat n := by
          rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
            UInt64.toNat_ofNat_of_lt' (by omega : m < 2 ^ 64), UInt64.toNat_ofNat_of_lt' fits]
          exact small
        have ownerNew : readPubkey done (AccountView.ownerPtr (b.slotPtr i)) =
            memReadPubkey (proposal call u) o.ownerPtr := by
          rw [← oOwner]
          refine (readPubkey_eq_of_memEqRange (s1 := { done with mem := proposal call u }) (s2 := done)
            (by rw [oOwner]; omega) fun x hit => ?_).symm
          have h1 := hit.1
          have h2 := hit.2
          obtain ⟨m, rfl, small⟩ : ∃ m, x = o.ownerPtr + UInt64.ofNat m ∧ m < 32 := by
            refine ⟨x.toNat - o.ownerPtr.toNat, ?_, by omega⟩
            apply UInt64.toNat_inj.mp
            rw [at_addr _ _ (by rw [oOwner] at *; omega)]
            omega
          exact (written _ (.inr (.inl (below _ m 32 small (by decide))))).symm
        have lamportsNew : done.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
            memReadU64 (proposal call u) o.lamportsPtr := by
          rw [oLam]
          refine CpiCommitted.word_eq fun m small => written _ (.inl ?_)
          rw [oLam]
          exact below _ m 8 small (by decide)
        have lengthNew : done.readU64 (b.slotPtr i + ABI.accDataLenOffset) =
            memReadU64 (proposal call u) (o.lamportsPtr + 8) := by
          rw [← atLength]
          refine CpiCommitted.word_eq fun m small => written _ (.inr (.inr (.inl ?_)))
          exact below _ m 8 small (by decide)
        -- the mint that is committed is the one that the call proposes
        obtain ⟨mintOwner, mintSize, mintSet⟩ := mint
        unfold readChainAcctFromSlot at mintOwner mintSize mintSet
        dsimp only at mintOwner mintSize mintSet
        have size82 : (memReadU64 (proposal call u) (o.lamportsPtr + 8)).toNat = 82 := by
          rw [← lengthNew]
          simpa [readByteArray, ByteArray.size] using mintSize
        have covered : 45 < (cpiWritebackDataLen o.dataLen (memReadU64 (proposal call u) (o.infoPtr + 16))).toNat :=
          covers_45 (by rw [given]; exact size82)
        have byte45 : done.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat 45) =
            proposal call u (o.dataPtr + UInt64.ofNat 45) := by
          rw [← oData]
          refine written _ (.inr (.inr (.inr ?_)))
          rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
            UInt64.toNat_ofNat_of_lt' (by decide : 45 < 2 ^ 64)]
          exact covered
        have proposed : IsLiveSplMint (cpiChainAcct (proposal call u) o) := by
          refine ⟨ownerNew.symm.trans mintOwner, ?_, ?_⟩
          · simpa [cpiChainAcct, ByteArray.size] using size82
          · have inDone := byteArrayRead_readByteArray done (AccountView.dataPtr (b.slotPtr i)) 82 45 (by decide)
            have inCall := byteArrayRead_readByteArray { done with mem := proposal call u } o.dataPtr 82 45
              (by decide)
            have len : (done.readU64 (b.slotPtr i + ABI.accDataLenOffset)).toNat = 82 := by rw [lengthNew, size82]
            rw [len] at mintSet
            rw [inDone, byte45] at mintSet
            have same : (cpiChainAcct (proposal call u) o).data =
                readByteArray { done with mem := proposal call u } o.dataPtr 82 := by
              unfold cpiChainAcct readByteArray
              dsimp only
              rw [size82]
            rw [same, inCall]
            exact mintSet
        have old_ : ¬ IsLiveSplMint (cpiChainAcct u.mem o) := fun was_ => by
          refine notMint ?_
          have far (p : Ptr) (at_ : (b.slotPtr i).toNat ≤ p.toNat) (fits : p.toNat + 32 ≤ 2 ^ 64) :
              memReadPubkey u.mem p = readPubkey before p :=
            readPubkey_eq_of_memEqRange fits fun x hit => beforeAt x (Nat.le_trans at_ hit.1)
          have lengthOld : memReadU64 u.mem (o.lamportsPtr + 8) =
              before.readU64 (b.slotPtr i + ABI.accDataLenOffset) := by
            rw [atLength]
            exact readU64_eq_of_mem_eq fun m small => by
              refine beforeAt _ ?_
              have := at_addr (b.slotPtr i + ABI.accDataLenOffset) m (by omega)
              omega
          obtain ⟨wasOwner, wasSize, wasSet⟩ := was_
          have n82 : (memReadU64 u.mem (o.lamportsPtr + 8)).toNat = 82 := by
            simpa [cpiChainAcct, ByteArray.size] using wasSize
          have n_ : (b.acct I).data.size = 82 := by rw [← sizeWas, ← lengthOld, n82]
          have same : (cpiChainAcct u.mem o).data =
              readByteArray before (AccountView.dataPtr (b.slotPtr i)) 82 := by
            unfold cpiChainAcct readByteArray
            dsimp only
            rw [n82, oData]
            refine congrArg _ (congrArg _ (funext fun m => beforeAt _ ?_))
            have := m.isLt
            have := at_addr (AccountView.dataPtr (b.slotPtr i)) m.val (by omega)
            omega
          unfold IsLiveSplMint readChainAcctFromSlot
          dsimp only
          rw [sizeWas, n_]
          refine ⟨?_, by simp [readByteArray, ByteArray.size], by rw [← same]; exact wasSet⟩
          rw [← far _ (by omega) (by omega), ← oOwner]
          exact wasOwner
        have lamports := ((rule o member allowed).look (fun q => (shown q).1) fun q => (shown q).2).newMint old_ _ rfl
          proposed
        change done.readU64 (b.slotPtr i + ABI.accLamportsOffset) ≠ 0
        rw [lamportsNew]
        exact lamports
    by_cases live : IsLiveSplAccount (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable) ∨
        IsLiveSplMint (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable)
    case neg =>
      exact ⟨fun token => absurd (.inl token) live, fun mint => absurd (.inr mint) live, newMint⟩
    have sizeA : (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable).data.size =
        (b.acct I).data.size := by
      rw [readChainAcctFromSlot_size]
      exact sizeWas
    have large : (b.acct I).data.size ≤ 165 := by
      rcases live with token | mint
      · have := token.2.1
        omega
      · have := mint.2.1
        omega
    generalize width : (b.acct I).data.size = n at sizeWas sizeA large
    have inData (m : Nat) (small : m < n) : Bytes b I (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m) := by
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
        have dataKept : readByteArray done (AccountView.dataPtr (b.slotPtr i)) n =
            readByteArray before (AccountView.dataPtr (b.slotPtr i)) n := by
          unfold readByteArray
          exact congrArg _ (congrArg _ (funext fun m => kept _ (inData m.val m.isLt)))
        unfold readChainAcctFromSlot
        dsimp only
        rw [ownerKept, lamportsKept, lengthKept, sizeWas, dataKept]
      rw [equal]
      exact .same_data rfl (Nat.le_refl _) rfl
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
        have small : m.val < n := by
          have := m.isLt
          omega
        have := at_addr (AccountView.dataPtr (b.slotPtr i)) m.val (by omega)
        omega)))
    have ruled := (rule info listed allows).look (fun q => (shown q).1) fun q => (shown q).2
    -- what is so when the called program kept the owner and the length
    have mixed (stays : (cpiChainAcct (proposal call u) info).owner = (cpiChainAcct u.mem info).owner)
        (lengthNew : (memReadU64 (proposal call u) (info.lamportsPtr + 8)).toNat = n) :
        let A := readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable
        let B := readChainAcctFromSlot done k (b.slotPtr i) (c.acctOrEmpty k).executable
        let P := cpiChainAcct (proposal call u) info
        B.owner = A.owner ∧ P.owner = A.owner ∧
          ((B.data = P.data ∧ B.lamports = P.lamports) ∨
            (B.data = A.data ∧ (B.lamports = A.lamports ∨ B.lamports = P.lamports))) := by
      have ownerSame : ∀ m, m < 32 → proposal call u (info.ownerPtr + UInt64.ofNat m) =
          u.mem (info.ownerPtr + UInt64.ofNat m) := by
        intro m small
        have equal : memReadPubkey (proposal call u) info.ownerPtr = memReadPubkey u.mem info.ownerPtr := stays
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
        rw [lengthNew, lengthWas, sizeWas]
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
      -- the lamports are those before or the proposed ones
      have lamportsDone : done.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
            before.readU64 (b.slotPtr i + ABI.accLamportsOffset) ∨
          done.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
            memReadU64 (proposal call u) info.lamportsPtr := by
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
            rcases access with lamports | ⟨own, cells⟩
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
              rcases cells with (c | ⟨-, c | c⟩) | c
              · exact .inl c
              · exact .inr (.inl c)
              · exact .inr (.inr (.inl c))
              · exact .inr (.inr (.inr c))
          case inl =>
            have offset : (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat j) - o.lamportsPtr < 8 := by
              rw [mineO.2.1, UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
                UInt64.toNat_ofNat_of_lt' (by omega : j < 2 ^ 64)]
              exact jsmall
            rcases access with _ | ⟨own, cells⟩
            · exact .inl offset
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
                n + 10240 := by
              have sum : (o.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat = n + 10240 := by
                rw [UInt64.toNat_add, mineO.2.2.2.1.trans width, inc, Nat.mod_eq_of_lt (by omega)]
              have := cpiWritebackDataLen_le (origLen := o.dataLen)
                (newLen := memReadU64 (proposal call u) (o.infoPtr + 16)) (by
                  rw [UInt64.le_iff_toNat_le, sum, mineO.2.2.2.1.trans width]
                  omega)
              rw [UInt64.le_iff_toNat_le, sum] at this
              exact this
            rcases cells with (c | ⟨-, c | c⟩) | c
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
        rcases uniform with new | kept
        · refine .inr ?_
          rw [hLam]
          exact CpiCommitted.word_eq new
        · exact .inl ((readU64_eq_of_mem_eq kept).trans was_)
      -- the data is all the old or all the proposed
      have dataDone : ((∀ m, m < n → done.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m) =
              proposal call u (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m)) ∧
            done.readU64 (b.slotPtr i + ABI.accLamportsOffset) = memReadU64 (proposal call u) info.lamportsPtr) ∨
          (∀ m, m < n → done.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m) =
            u.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m)) := by
        -- an active writable info of this account whose owner's fields are copied back
        by_cases copied : ∃ o ∈ cpiActiveInfos u.mem (call.inv u), cpiMetaAllowsWrite u.mem (call.inv u) o = true ∧
            o.ownerPtr = AccountView.ownerPtr (b.slotPtr i) ∧ o.dataPtr = AccountView.dataPtr (b.slotPtr i) ∧
            o.lamportsPtr = b.slotPtr i + ABI.accLamportsOffset ∧ o.dataLen.toNat = n ∧ (cpiModeOf u (call.inv u) == .committed ∨
              memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true)
        · obtain ⟨o, active, allowed, -, oData, oLam, oLen, mode⟩ := copied
          have lamNew : ∀ m, m < 8 → done.mem (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m) =
              proposal call u (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m) := by
            intro m small
            have written : cpiAddrWritable u.mem (proposal call u) (call.inv u)
                (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m) (cpiModeOf u (call.inv u)) = true := by
              refine List.any_eq_true.mpr ⟨o, active, ?_⟩
              unfold cpiAccountWritable cpiWriteWindowOf
              simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              refine .inl ?_
              rw [oLam, UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
                UInt64.toNat_ofNat_of_lt' (by omega : m < 2 ^ 64)]
              exact small
            rw [effect, written]
            rfl
          refine .inl ⟨fun m small => ?_, by rw [hLam]; exact CpiCommitted.word_eq lamNew⟩
          have written : cpiAddrWritable u.mem (proposal call u) (call.inv u)
              (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m) (cpiModeOf u (call.inv u)) = true := by
            refine List.any_eq_true.mpr ⟨o, active, ?_⟩
            unfold cpiAccountWritable cpiWriteWindowOf
            simp only [allowed, mode, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            refine .inr ⟨mode.symm, .inr ?_⟩
            rw [oData, UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
              UInt64.toNat_ofNat_of_lt' (by omega : m < 2 ^ 64)]
            exact length_covered oLen large small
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
            rcases access with lamports | ⟨own, cells⟩
            · refine absurd ?_ no.1
              have := span_of_sub_lt (p := o.lamportsPtr) (k := 8) (by rw [h8]; omega) lamports
              exact this
            · refine absurd (ownerBytes_of_window wrap (new := memReadU64 (proposal call u) (o.infoPtr + 16)) ?_) no.2.1
              have either_ : (cpiModeOf u (call.inv u) == .committed) = true ∨
                  memEq32 u.mem o.ownerPtr (call.inv u).progKeyPtr = true := own.symm
              simp only [either_, ↓reduceIte] at cells
              rcases cells with (c | ⟨-, c | c⟩) | c
              · exact .inl c
              · exact .inr (.inl c)
              · exact .inr (.inr (.inl c))
              · exact .inr (.inr (.inr c))
          case inl =>
            rcases access with lamports | ⟨own, _⟩
            · have := span_of_sub_lt (p := o.lamportsPtr) (k := 8) (by rw [h8]; omega) lamports
              rw [mineO.2.1, s3, h8, at88, s5] at this
              omega
            · exact absurd ⟨o, active, allowed, mineO.1, mineO.2.2.1, mineO.2.1, mineO.2.2.2.1.trans width,
                own.symm⟩ copied
      have doneData : (readChainAcctFromSlot done k (b.slotPtr i) (c.acctOrEmpty k).executable).data =
          readByteArray done (AccountView.dataPtr (b.slotPtr i)) n := by
        unfold readChainAcctFromSlot
        dsimp only
        rw [lengthDone, sizeWas]
      refine ⟨ownerDone, stays.trans (by rw [old]), ?_⟩
      rcases dataDone with ⟨new, lam⟩ | same
      · refine .inl ⟨?_, lam⟩
        rw [doneData]
        unfold cpiChainAcct readByteArray
        dsimp only
        refine ByteArray.ext ?_
        refine Array.ext (by simp [lengthNew]) fun m h1 h2 => ?_
        simp only [Array.getElem_ofFn]
        rw [hData]
        exact new m (by simpa using h1)
      · refine .inr ⟨?_, lamportsDone⟩
        rw [doneData]
        unfold readChainAcctFromSlot
        dsimp only
        rw [sizeWas]
        unfold readByteArray
        refine congrArg _ (congrArg _ (funext fun m => ?_))
        refine (same m.val m.isLt).trans (beforeAt _ ?_)
        have := at_addr (AccountView.dataPtr (b.slotPtr i)) m.val (by omega)
        omega
    have aOwner : (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable).owner =
        (cpiChainAcct u.mem info).owner := by rw [old]
    have aData : (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable).data =
        (cpiChainAcct u.mem info).data := by rw [old]
    have aLamports : (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable).lamports =
        (cpiChainAcct u.mem info).lamports := by rw [old]
    have lengthOf (size : (cpiChainAcct (proposal call u) info).data.size = n) :
        (memReadU64 (proposal call u) (info.lamportsPtr + 8)).toNat = n := by
      refine Eq.trans ?_ size
      simp [cpiChainAcct, ByteArray.size]
    refine ⟨fun token => ?_, fun mint => ?_, newMint⟩
    · have width165 : n = 165 := sizeA.symm.trans token.2.1
      have tokenU : IsLiveSplAccount (cpiChainAcct u.mem info) := by
        rw [old]
        exact token
      rcases ruled.account tokenU with ⟨P, isP, keeps⟩ | signed_ | ⟨set, signed_⟩ | ⟨set, signed_⟩ | burnt
      case inr.inr.inr.inr =>
        rw [old] at burnt
        exact .inr (.inr (.inr (.inr burnt)))
      case inr.inr.inr.inl =>
        rw [old] at set signed_
        exact .inr (.inr (.inr (.inl ⟨set, signed_⟩)))
      case inr.inr.inl =>
        rw [old] at set signed_
        exact .inr (.inr (.inl ⟨set, signed_⟩))
      case inr.inl =>
        rw [old] at signed_
        exact .inr (.inl signed_)
      cases isP
      obtain ⟨bOwner, pOwner, either⟩ := mixed (keeps.still.1.trans tokenU.1.symm)
        (lengthOf (keeps.still.2.1.trans width165.symm))
      have keepsA := keeps.congr aOwner aData aLamports rfl rfl rfl
      refine .inl ⟨_, rfl, ?_⟩
      rcases either with ⟨data, lam⟩ | ⟨data, lam | lam⟩
      · exact keepsA.congr rfl rfl rfl (bOwner.trans pOwner.symm) data lam
      · exact .same_data token bOwner (Nat.le_of_eq (congrArg UInt64.toNat lam).symm) data
      · exact .same_data token bOwner (by rw [lam]; exact keepsA.lamports) data
    · have width82 : n = 82 := sizeA.symm.trans mint.2.1
      have mintU : IsLiveSplMint (cpiChainAcct u.mem info) := by
        rw [old]
        exact mint
      obtain ⟨P, isP, keeps⟩ := ruled.mint mintU
      cases isP
      obtain ⟨bOwner, -, either⟩ := mixed (keeps.still.1.trans mintU.1.symm)
        (lengthOf (keeps.still.2.1.trans width82.symm))
      have free (zero : byteArrayReadU32
          (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable).data 46 = 0) :
          byteArrayReadU32 (cpiChainAcct u.mem info).data 46 = 0 := aData ▸ zero
      have live (some_ : (readChainAcctFromSlot before k (b.slotPtr i) (c.acctOrEmpty k).executable).lamports ≠ 0) :
          (cpiChainAcct u.mem info).lamports ≠ 0 := aLamports ▸ some_
      refine ⟨_, rfl, ?_⟩
      rcases either with ⟨data, lam⟩ | ⟨data, lam⟩
      · refine ⟨⟨bOwner.trans mint.1, ?_, ?_⟩, fun some_ => ?_, fun zero => ?_⟩
        · rw [data]; exact keeps.still.2.1
        · rw [data]; exact keeps.still.2.2
        · rw [lam]; exact keeps.live (live some_)
        · rw [data]; exact keeps.noFreeze (free zero)
      · refine ⟨⟨bOwner.trans mint.1, ?_, ?_⟩, fun some_ => ?_, fun zero => ?_⟩
        · rw [data]; exact mint.2.1
        · rw [data]; exact mint.2.2
        · rcases lam with lam | lam
          · rw [lam]; exact some_
          · rw [lam]; exact keeps.live (live some_)
        · rw [data]; exact zero
  refine ⟨⟨signers, fun s listed => ?_, fun k => (each k).1⟩, fun k => (each k).2⟩
  rcases signs s listed with ⟨m, member, signer, is⟩ | cannot | ⟨⟨info, listed_, keyed, allows⟩, -, noPda⟩
  · refine .inl ⟨m.isWritable, ?_⟩
    rw [accounts]
    refine List.mem_map.mpr ⟨m, member, ?_⟩
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, is, signer]
  · exact .inr (.inl cannot)
  · refine .inr (.inr ⟨?_, noPda⟩)
    unfold cpiMetaAllowsWrite at allows
    split at allows
    · cases allows
    obtain ⟨m, member, is⟩ := List.any_eq_true.mp allows
    rw [Bool.and_eq_true] at is
    obtain ⟨j, nd, -, -, -, -, -, hKey⟩ := sent info listed_
    have same : memReadPubkey u.mem m.pubkeyPtr = s := by
      rw [← keyed]
      exact ((memEq32_iff_readPubkey u _ _).mp is.2).symm
    refine ⟨m.isSigner, ?_⟩
    rw [accounts]
    refine List.mem_map.mpr ⟨m, member, ?_⟩
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, same, is.1]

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
    (good : CalleeKeepsTokenRule d c.rent cpi)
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
  obtain ⟨count, v, new, b, before, done, -, saw, -, -, read, computed, -, at_, memory, low, -, -, silent, handler,
    linkedKept, -, -, -, slots, wrote, stepped, agree, made, -⟩ :=
    ran_pda_from _ (fun signer => safe signer) (fun signer => bound signer) bounds same stack now none run fits
  have writable := writes_writable _ (fun signer => safe signer) (fun signer => bound signer) bounds same stack now
    run fits count
  have written : ∀ j ∈ slotsListN k fun i => prefixIndex n count
      ((h (authority.signer (trailingInputs c ms sg ix pid (prefixIndex n count) n)) c.slot).targets i),
      metaIsWritable ms (b.key j) = true := fun j member => by
    obtain ⟨i, rfl⟩ := (mem_slotsListN_iff _ _).mp member
    rw [(at_ _).2, ← saw.writable]
    exact writable i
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
  have ruled := tokens_of_tables (d := d) b (fun j nodup => (slots j nodup).1) written memory keep low_ wire named signed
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
  refine ⟨⟨signers, signs, fun q => ?_⟩, fun q unnamed => ?_⟩
  · rw [chain]
    exact rules q
  · rw [chain]
    exact frame q unnamed

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."
end Handler
end LeanSVM.Verify
