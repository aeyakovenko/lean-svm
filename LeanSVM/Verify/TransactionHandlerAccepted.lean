import LeanSVM.Verify.CallLamports
import LeanSVM.Verify.CallOurs
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.DslBoundCpiSigner
import LeanSVM.Verify.TransactionHandlerSigned

/-!
What a successful call says about the called program: it accepted, and the accounts that it owns hold what it left.
This is the converse direction of `Handler.works_call`: there `Accepts` gives success, here success gives what was
accepted. The theorems are for proving corollaries about one called program (such as a token program). Memory and
`CpiInvocation` are in them, so they are not words for promises.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM

/-- What the chain `c'` holds afterwards, for the accounts that the call passed writable: if the called program owned
one (in `c₁`, the chain at the time of the call) and did not resize it, `c'` has its lamports, owner and data as the
program left them in `mem'`. An account that is passed twice is covered. Nothing is said of resized accounts, or of
writable accounts of another owner, whose lamports the program may have changed. -/
def Answered (mem' : UInt64 → UInt8) (inv : CpiInvocation) (program : Pubkey)
    (accounts : List (Pubkey × Bool × Bool)) (c₁ c' : Chain) : Prop :=
  ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info → a.2.1 = true →
    (c₁.acctOrEmpty a.1).owner = program → memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen →
    CpiAccountSnapshot.of (c'.acctOrEmpty a.1) = { cpiSnapshot mem' info with key := pubkeyToBytes a.1 }

/-- `c₂` is a chain that a call can leave, when it is made on the chain `c₁`: the called program, behaving as `cpi`,
answered success to exactly this data and these accounts. Only the accounts passed writable can differ, and those that
the program owns and did not resize are as it left them (`Answered`). -/
def AfterCall (cpi : VerifyCpiHandler) (program : Pubkey) (data : List UInt8) (accounts : List (Pubkey × Bool × Bool))
    (c₁ c₂ : Chain) : Prop :=
  ∃ mem inv mem', Presents mem inv program data accounts c₁ ∧ cpi mem inv = (0, mem') ∧
    (∀ key, (∀ signer, (key, true, signer) ∉ accounts) → c₂.acctOrEmpty key = c₁.acctOrEmpty key) ∧
    Answered mem' inv program accounts c₁ c₂

/-- The call gave `info`'s account back at the length it had when the call was made: in every account info of the call
that stands for this account. `info.dataLen` is that earlier length, and is at most the runtime's limit. -/
def KeptLength (mem' : UInt64 → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo) : Prop :=
  info.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧ memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen ∧
    ∀ other ∈ inv.infos, other.lamportsPtr = info.lamportsPtr → memReadU64 mem' (other.infoPtr + 16) = info.dataLen

/-- `Answered` without the ownership condition: the chain `c'` holds what the call returned in `mem'` for every account
passed writable that kept its length, whoever owns it. It is true of a call to a program that is listed as linked,
whose changes to accounts of other owners (made by the programs it calls) come back to the caller. -/
def WrittenBack (mem' : UInt64 → UInt8) (inv : CpiInvocation) (accounts : List (Pubkey × Bool × Bool)) (c' : Chain) :
    Prop :=
  ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info → a.2.1 = true → KeptLength mem' inv info →
    CpiAccountSnapshot.of (c'.acctOrEmpty a.1) = { cpiSnapshot mem' info with key := pubkeyToBytes a.1 }

/-- What the chain `c'` holds for the accounts that the call passed writable and that the called program does not own
(in `c₁`, the chain at the time of the call): their owner and data as they were. It is true of a call to a program that
is not linked. Their lamports may differ: the runtime's guard keeps the sum over the passed accounts
(`cpiLamportsBalanced`), and the model does not check which of them the called program may lower. For a System or SPL
Token instruction, `ForeignLamportsKept` adds that none of them falls. -/
def ForeignKept (program : Pubkey) (accounts : List (Pubkey × Bool × Bool)) (c₁ c' : Chain) : Prop :=
  ∀ a ∈ accounts, a.2.1 = true → (c₁.acctOrEmpty a.1).owner ≠ program →
    ∃ lamports : UInt64, c'.acctOrEmpty a.1 = { c₁.acctOrEmpty a.1 with lamports }

/-- The other half of `ForeignKept`: no account that the call passed writable and that the called program does not own
has fewer lamports afterwards. It holds for the instructions that the model states (`ModelledInstruction`), by what
`defaultCpiHandler` does (`defaultCpiHandler_keeps_lamports`); for another called program the model does not say it. -/
def ForeignLamportsKept (program : Pubkey) (accounts : List (Pubkey × Bool × Bool)) (c₁ c' : Chain) : Prop :=
  ∀ a ∈ accounts, a.2.1 = true → (c₁.acctOrEmpty a.1).owner ≠ program →
    (c₁.acctOrEmpty a.1).lamports.toNat ≤ (c'.acctOrEmpty a.1).lamports.toNat

/-- A System Program or classic SPL Token instruction that `defaultCpiHandler` implements (`modelledSystemOps`,
`modelledTokenOps`), told by the program and the data of the call. Every run of a handler gives such a call that
handler (`CpiPolicyNested`). -/
def ModelledInstruction (program : Pubkey) (data : List UInt8) : Prop :=
  (program = systemProgId ∧ ∃ op ∈ modelledSystemOps, ∃ rest, data = u32ToLeBytes op ++ rest) ∨
  (program = splTokenProgId ∧ ∃ op ∈ modelledTokenOps, data.head? = some op)

/-- A call that the called program is shown as a `ModelledInstruction` is a modelled call. -/
theorem ModelledInstruction.isModelledCall {mem : UInt64 → UInt8} {inv : CpiInvocation} {program : Pubkey}
    {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {c : Chain}
    (modelled : ModelledInstruction program data) (shown : Presents mem inv program data accounts c) :
    IsModelledCall mem inv := by
  have key : memReadPubkey mem inv.progKeyPtr = program := by
    have bytes := shown.program
    rw [memReadBytes_32_eq_pubkeyToBytes_mem] at bytes
    exact pubkeyToBytes_injective bytes
  have w0 := congrArg Pubkey.w0 key
  have w1 := congrArg Pubkey.w1 key
  have w2 := congrArg Pubkey.w2 key
  have w3 := congrArg Pubkey.w3 key
  simp only [memReadPubkey] at w0 w1 w2 w3
  have sent := shown.data
  have length : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n := fun n => by
    induction n with
    | zero => intro p; rfl
    | succ n ih => intro p; simp [memReadBytes, ih]
  rcases modelled with ⟨rfl, op, listed, rest, is⟩ | ⟨rfl, op, listed, is⟩
  · refine .inl ⟨?_, ?_⟩
    · unfold isSystemProgInv memIsZero32
      rw [w0, w1, w2, w3]
      rfl
    have long : inv.dataLen.toNat = 4 + rest.length := by
      have := congrArg List.length (sent.trans is)
      rwa [length, List.length_append] at this
    have head : memReadBytes mem inv.dataPtr 4 = u32ToLeBytes op := by
      rw [is, long, memReadBytes_add] at sent
      exact (List.append_inj sent (length ..)).1
    rw [memReadBytes_4_eq_u32ToLeBytes] at head
    exact u32ToLeBytes_injective head ▸ listed
  · refine .inr ⟨⟨w0, w1, w2, w3⟩, ?_⟩
    cases long : inv.dataLen.toNat with
    | zero =>
      rw [long] at sent
      subst sent
      cases is
    | succ n =>
      rw [long] at sent
      subst sent
      simp only [memReadBytes, List.head?_cons, Option.some.injEq] at is
      exact is ▸ listed

section SameAccounts
variable {cpi : VerifyCpiHandler} {program : Pubkey} {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)}
  {c₀ c₁ c₂ : Chain} (same : ∀ key, c₁.acctOrEmpty key = c₀.acctOrEmpty key) (clock : c₀.sysvars = c₁.sysvars)
include same clock

/-- What a called program is shown depends only on the accounts and the sysvars of the chain. -/
theorem Presents.of_same {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (shown : Presents mem inv program data accounts c₁) : Presents mem inv program data accounts c₀ :=
  { shown with
    sysvars := clock.trans shown.sysvars
    infos := by simpa only [same] using shown.infos
    executable := by simpa only [same] using shown.executable }

theorem Accepts.of_same (accepts : Accepts cpi program data accounts c₀) : Accepts cpi program data accounts c₁ :=
  fun mem inv shown => accepts mem inv (shown.of_same same clock)

theorem AfterCall.of_same (left : AfterCall cpi program data accounts c₁ c₂) :
    AfterCall cpi program data accounts c₀ c₂ := by
  obtain ⟨mem, inv, mem', shown, answered, others, passed⟩ := left
  refine ⟨mem, inv, mem', shown.of_same same clock, answered, fun key free => (others key free).trans (same key), ?_⟩
  unfold Answered at passed ⊢
  simpa only [same] using passed

end SameAccounts

/-- The called program accepted the call: after the handler's writes (`c₁`), it was shown the instruction, the
handler `cpi` of calls answered success on that, and `c'` holds what it left in the accounts that it owns. -/
def AcceptedCall (cpi : VerifyCpiHandler) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (pid : Pubkey) (writes : List (Pubkey × HandlerContract.Contract.Words))
    (c c' : Chain) : Prop :=
  ∃ c₁ mem inv mem', Wrote c c₁ pid writes ∧ Presents mem inv program data accounts c₁ ∧ cpi mem inv = (0, mem') ∧
    Answered mem' inv program accounts c₁ c'

/-- `AcceptedCall` for a called program that is listed as linked: `c'` holds what it left in every account passed
writable that kept its length, also in accounts of other owners, such as token accounts that it moved tokens between. -/
def AcceptedAll (cpi : VerifyCpiHandler) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (pid : Pubkey) (writes : List (Pubkey × HandlerContract.Contract.Words))
    (c c' : Chain) : Prop :=
  ∃ c₁ mem inv mem', Wrote c c₁ pid writes ∧ Presents mem inv program data accounts c₁ ∧ cpi mem inv = (0, mem') ∧
    WrittenBack mem' inv accounts c'

/-- `RanWith`, naming the programs that the instruction started with as linked. -/
def RanLinked (linked : List (List UInt8)) (cpi : VerifyCpiHandler) (entry : Ptr → SolanaM Unit) (c : Chain)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (c' : Chain) (calls : List CpiCall) :
    Prop :=
  ∃ st post : SvmState, st.linkedCalleeProgs = linked ∧ st.cpiHandler = cpi ∧
    st.mem = (serializeTx c ms sg ix pid).mem ∧ st.stackSp = STACK_MEM_HI ∧ st.slot = c.slot ∧
    st.unixTimestamp = c.unixTimestamp ∧ st.cpiCalls = [] ∧ st.callerProgramId = pubkeyToBytes pid ∧
    st.callerSlotPrivileges = (serializeTx c ms sg ix pid).callerSlotPrivileges ∧
    st.callerSlots = (serializeTx c ms sg ix pid).callerSlots ∧ st.rent = c.rent ∧
    CpiPolicyNested pid st.cpiHandler ∧ PinnedUnlinked st.linkedCalleeProgs ∧
    entry ACC_MEM_LO st = .ok () post ∧ c' = commitIx c ms sg post ∧ post.cpiCalls = calls

theorem RanLinked.ranWith {linked : List (List UInt8)} {cpi : VerifyCpiHandler} {entry : Ptr → SolanaM Unit}
    {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall}
    (ran : RanLinked linked cpi entry c ms sg ix pid c' calls) : RanWith cpi entry c ms sg ix pid c' calls := by
  obtain ⟨st, post, -, rest⟩ := ran
  exact ⟨st, post, rest⟩

namespace Handler

open LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslSplForward
open LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CpiInvokeAuto (MetaEntry AccWindow SignedCpiCallSpec)
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

private theorem infos_listed (s : SvmState) (a : AccountView) : ∀ (views : List AccountView) (q : Ptr), a ∈ views →
    ∃ r, expectedCpiInfo s r a ∈ expectedCpiInfosList s q views
  | [], _, member => nomatch member
  | _ :: views, q, member => by
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨q, List.mem_cons_self⟩
    obtain ⟨r, listed⟩ := infos_listed s a views (q + 56) later
    exact ⟨r, List.mem_cons_of_mem _ listed⟩

/-- An account that is no duplicate is a full one of the canonical bundle. -/
private theorem canonical_full (bounds : AgaveTxBounds c ms sg ix) (j : Fin ms.length)
    (dup : (trailingEntry c ms sg j).dup = false) :
    (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true := by
  have same := Query.isDup_eq (c := c) (sg := sg) j (by
    rw [txAccSpecs_length]
    exact j.isLt)
  change (!_) = true
  rw [same.trans dup]
  rfl

/-- A call that succeeded on the tables of the entries `es`: the called program was shown them and accepted. `before`
is the state after the handler's writes, `w` the state in which the tables were written and `done` the state after the
call. -/
theorem answered_of_tables {ι : Type} {program : Pubkey} (bounds : AgaveTxBounds c ms sg ix)
    (idx : ι → Fin ms.length) (injective : Function.Injective idx) (n : Nat)
    (full : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (idx i) = true)
    {es : List (ι × Bool × Bool)} {prog : ι} {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    (slotKey : (trailingInputs c ms sg ix pid idx n).key prog = program)
    {before w u done : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (lens : before.callerSlots =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wPriv : w.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (wLens : w.callerSlots = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : w.sysvars = c.sysvars)
    {call : CpiCallArgs} {ixSlice : ByteSlice}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u call
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) idx n).slot prog) ixSlice
      (toMetaEntries (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) idx n) es)
      (toAccountViews (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) idx n) es))
    (signed : SignedCpiCallSpec call u done)
    {data : List UInt8} (bytes : memReadBytes u.mem ixSlice.ptr ixSlice.len.toNat = data) :
    let x := trailingInputs c ms sg ix pid idx n
    let accounts := es.map fun e => (x.key e.1, e.2)
    ∃ mem', Presents u.mem (call.inv u) program data accounts (commitIx c ms sg before) ∧
      u.cpiHandler u.mem (call.inv u) = (0, mem') ∧
      Answered mem' (call.inv u) program accounts (commitIx c ms sg before) (commitIx c ms sg done) ∧
      FundsKept u.mem mem' (call.inv u) (ms.map (·.key)) c (commitIx c ms sg done) ∧
      (cpiModeOf u (call.inv u) = .committed →
        WrittenBack mem' (call.inv u) accounts (commitIx c ms sg done)) ∧
      (cpiModeOf u (call.inv u) = .direct →
        ForeignKept program accounts (commitIx c ms sg before) (commitIx c ms sg done) ∧
        (u.cpiHandler u.mem (call.inv u) = defaultCpiHandler u.mem (call.inv u) →
          ForeignLamportsKept program accounts (commitIx c ms sg before) (commitIx c ms sg done))) := by
  intro x accounts
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let p : Query.Cursor ι := trailingCursor b idx n
  let sPre := w
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have above : ∀ i, ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 ≤ 2 ^ 64 := fun i => by
    have info := b.slot_info (full i)
    refine ⟨info.1, ?_⟩
    have := info.2.1
    change (b.slotPtr (idx i).val).toNat + 88 ≤ 2 ^ 64
    omega
  have small : ∀ i, (p.slot i).toNat + 88 < 2 ^ 64 := fun i => by
    have := (b.slot_info (full i)).2.1
    change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
    omega
  have keyHere : ∀ i, accKey sPre (p.slot i) = x.key i := fun i => by
    have held : accKey before (p.slot i) = x.key i :=
      (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots memory (full i))).1
    refine (SplTokenSpecs.key_eq_abv _ (above i).1 ?_ fun a far => keep a (by omega)).trans held
    have := small i
    omega
  have own : ∀ i, OwnRecord sPre (p.slot i) := fun i => by
    refine (OwnRecord.of_bundle b (full i)).of_header wLens (above i).2 fun a from_ to_ _ => ?_
    have low := (above i).1
    change (p.slot i).toNat ≤ a.toNat at from_
    change a.toNat < (p.slot i).toNat + 88 at to_
    have size : (88 : UInt64).toNat = 88 := rfl
    exact (keep a (by omega)).trans (b.hdr_unchanged_of_inDirtyDataSlots memory (full i) a (by
      unfold inSpan
      change (p.slot i).toNat ≤ _ ∧ _ < (p.slot i).toNat + _
      omega)).symm
  have different : ∀ i j, x.key i = x.key j → i = j := fun i j same => by
    have equal : (idx i).val = (idx j).val := Classical.byContradiction fun apart =>
      txAccSpecs_nonDup_key_ne c ms sg (Nat.lt_of_lt_of_le (idx i).isLt b.hLen)
        (Nat.lt_of_lt_of_le (idx j).isLt b.hLen) apart (b.hNonDup _ (full i)) (b.hNonDup _ (full j)) same
    exact injective (Fin.ext equal)
  have rights : ∀ e ∈ es, ∀ r,
      (e.2.1 = true → (cpiCallerPrivileges u.callerSlotPrivileges u.mem (expectedCpiInfo sPre r (p.slot e.1))).2 =
        true) ∧
      (e.2.2 = true → (cpiCallerPrivileges u.callerSlotPrivileges u.mem (expectedCpiInfo sPre r (p.slot e.1))).1 =
          true ∨
        cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr (p.slot e.1)) (call.inv u).seedsPtr
          (call.inv u).seedsLen = true) := by
    intro e inside q
    obtain ⟨i, here⟩ := List.getElem?_of_mem inside
    have idx_ : (expectedCpiMetasList (toMetaEntries p es))[i]? =
        some (expectedCpiMeta (p.slot e.1) (if e.2.1 then 1 else 0) (if e.2.2 then 1 else 0)) := by
      rw [metas_shown]
      unfold toMetaEntries
      rw [List.getElem?_map, List.getElem?_map, here]
      rfl
    have view : p.slot e.1 ∈ toAccountViews p es := List.mem_map.mpr ⟨e, inside, rfl⟩
    have headers : ∀ a ∈ toAccountViews p es, CpiInvokeAuto.AccountHeader a := fun a member => by
      obtain ⟨e', -, rfl⟩ := List.mem_map.mp member
      exact above e'.1
    have consistent : AgaveAuto.CallerSlotConsistent sPre (p.slot e.1) false := by
      have first : AgaveAuto.CallerSlotConsistent before (p.slot e.1) false :=
        (CpiCallerTransport.callerSlotCert_of_serialized b (full e.1) (m := false) rfl).of_memStackOr lens memory
          fun _ member => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b member
      exact first.of_agree (wLens.trans lens.symm) keep
    obtain ⟨info, r, held, taken, lookup⟩ := wire.lookup stackHigh (above e.1) headers view idx_
    have found : ∃ info, resolveKey (cpiInfoKey sPre.mem)
        (expectedCpiInfosList sPre call.infosPtr (toAccountViews p es)) (accKey sPre (p.slot e.1)) = some info ∧
        ∃ r', info = expectedCpiInfo sPre r' (p.slot e.1) := by
      obtain ⟨q, listed⟩ := infos_listed sPre (p.slot e.1) (toAccountViews p es) call.infosPtr view
      have some_ : (resolveKey (cpiInfoKey sPre.mem)
          (expectedCpiInfosList sPre call.infosPtr (toAccountViews p es))
          (accKey sPre (p.slot e.1))).isSome = true := by
        unfold resolveKey
        exact List.find?_isSome.mpr ⟨_, listed, decide_eq_true rfl⟩
      obtain ⟨info, held⟩ := Option.isSome_iff_exists.mp some_
      refine ⟨info, held, ?_⟩
      unfold resolveKey at held
      have matched := List.find?_some held
      obtain ⟨a, member, r', rfl⟩ := infos_member sPre _ _ info (List.mem_of_find?_eq_some held)
      obtain ⟨e', -, rfl⟩ := List.mem_map.mp member
      have same : accKey sPre (p.slot e'.1) = accKey sPre (p.slot e.1) := of_decide_eq_true matched
      rw [keyHere, keyHere] at same
      exact ⟨r', by rw [different _ _ same]⟩
    obtain ⟨same, sameHeld, r', shape⟩ := found
    obtain rfl : same = info := Option.some.inj (sameHeld.symm.trans held)
    have keys : memReadBytes u.mem (AccountView.keyPtr (p.slot e.1)) 32 =
        memReadBytes sPre.mem (AccountView.keyPtr (p.slot e.1)) 32 :=
      SplTokenSpecs.keyBytes_of_above (above e.1).1 (small e.1) fun z far => wire.above z (by omega)
    have lamportsAt : same.lamportsPtr = p.slot e.1 + ABI.accLamportsOffset := by
      rw [shape]
      rfl
    have slots : (call.inv u).callerSlots = sPre.callerSlots := by
      simp [CpiCallArgs.inv, decodeCpiInvocation, wire.origDataLens, sPre]
    rw [slots] at taken
    have lamports := (own e.1).takenFor_lamports keys taken lamportsAt
    have rkey : r.keyPtr = AccountView.keyPtr (p.slot e.1) := by
      rcases taken with rfl | ⟨_, -, -, -, rfl⟩
      · rw [shape]
        rfl
      · rfl
    have metaAt : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[i]? =
        some (expectedCpiMeta (p.slot e.1) (if e.2.1 then 1 else 0) (if e.2.2 then 1 else 0)) := by
      rw [wire.metas]
      exact idx_
    obtain ⟨_, again, both⟩ := CpiInvokeAuto.resolveMeta signed.privileges metaAt (Or.inr ⟨r, lookup⟩)
      (fun info' other => by
        rw [lookup] at other
        obtain rfl := Option.some.inj other
        rcases consistent.to_match (u := u) (inv := call.inv u) (info := r)
            (fun a far => wire.above a (by omega)) slots rkey lamports with empty | ⟨cs, look, _, equal⟩
        · exact Or.inl empty
        · exact Or.inr ⟨cs, look, rfl, equal⟩)
    obtain rfl := Option.some.inj (lookup.symm.trans again)
    have privileges : cpiCallerPrivileges u.callerSlotPrivileges u.mem (expectedCpiInfo sPre q (p.slot e.1)) =
        cpiCallerPrivileges u.callerSlotPrivileges u.mem r := by
      unfold cpiCallerPrivileges
      rw [lamports]
      rfl
    refine ⟨fun wants => ?_, fun wants => ?_⟩
    · rw [privileges]
      exact both.writable (by
        change ((if e.2.1 then (1 : UInt8) else 0) != 0) = true
        rw [wants]
        rfl)
    · rw [privileges, ← rkey]
      exact both.signer (by
        change ((if e.2.2 then (1 : UInt8) else 0) != 0) = true
        rw [wants]
        rfl)
  have nonExec : ∀ i, (x.acct i).executable = false →
      AgaveAuto.CallerSlotConsistent sPre (p.slot i) true := fun i plain => by
    have first : AgaveAuto.CallerSlotConsistent before (p.slot i) true :=
      (CpiCallerTransport.callerSlotCert_of_serialized b (full i) (m := true) (by
        change (!true || !(x.acct i).executable) = true
        rw [plain]
        rfl)).of_memStackOr lens memory
          fun _ member => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b member
    exact first.of_agree (wLens.trans lens.symm) keep
  have presents := presents_of_tables (pid := pid) (bounds := bounds) (idx := idx) (n := n) (full := full)
    (nonExec := nonExec) (writable := writable) (memory := memory) (keep := keep) (stackHigh := stackHigh)
    (wPriv := wPriv) (wLens := wLens) (wire := wire) (clock := clock) (slotKey := slotKey) (bytes := bytes) (valid := signed.privileges)
    (rights := rights)
  have funds : FundsKept u.mem (CpiInvokeAuto.proposal call u) (call.inv u) (ms.map (·.key)) c
      (commitIx c ms sg done) :=
    funds_of_tables bounds memory keep stackHigh wire (fun a member => by
      obtain ⟨e', -, rfl⟩ := List.mem_map.mp member
      exact ⟨idx e'.1, full e'.1, rfl⟩) signed
  have foreign : cpiModeOf u (call.inv u) = .direct →
      ForeignKept program accounts (commitIx c ms sg before) (commitIx c ms sg done) ∧
      (u.cpiHandler u.mem (call.inv u) = defaultCpiHandler u.mem (call.inv u) →
        ForeignLamportsKept program accounts (commitIx c ms sg before) (commitIx c ms sg done)) := fun direct => by
    have both : ∀ a ∈ accounts, a.2.1 = true → ((commitIx c ms sg before).acctOrEmpty a.1).owner ≠ program →
        (∃ lamports : UInt64, (commitIx c ms sg done).acctOrEmpty a.1 =
          { (commitIx c ms sg before).acctOrEmpty a.1 with lamports }) ∧
        (u.cpiHandler u.mem (call.inv u) = defaultCpiHandler u.mem (call.inv u) →
          ((commitIx c ms sg before).acctOrEmpty a.1).lamports.toNat ≤
            ((commitIx c ms sg done).acctOrEmpty a.1).lamports.toNat) := fun a member wants own => by
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      have view : p.slot e.1 ∈ toAccountViews p es := List.mem_map.mpr ⟨e, inside, rfl⟩
      have metaWrite : metaIsWritable ms (x.key e.1) = true := by
        have held : u.callerSlotPrivileges (expectedCpiInfo sPre 0 (p.slot e.1)).lamportsPtr =
            some (decide (x.key e.1 ∈ sg), metaIsWritable ms (x.key e.1)) := by
          change u.callerSlotPrivileges (p.slot e.1 + ABI.accLamportsOffset) = _
          rw [wire.privileges, wPriv]
          exact b.bundle_callerSlotPrivileges_at (full e.1)
        have granted := (rights e inside 0).1 wants
        unfold cpiCallerPrivileges at granted
        rw [held] at granted
        exact granted
      have unowned : memEq32 u.mem (AccountView.ownerPtr (b.slotPtr (idx e.1).val)) (call.inv u).progKeyPtr = false := by
        refine Bool.eq_false_iff.mpr fun is => own ?_
        obtain ⟨j, hj, key, nodup, committed⟩ := DslCreateRecord.commitIx_writable_slot c ms sg before metaWrite
        have mine : (⟨j, hj⟩ : Fin ms.length) = idx e.1 := Classical.byContradiction fun differ =>
          txAccSpecs_nonDup_key_ne c ms sg hj (idx e.1).isLt (fun h => differ (Fin.ext h)) nodup
            (b.hNonDup _ (full e.1)) key
        have at_ : accPtr ACC_MEM_LO (txAccSpecs c ms sg) j = b.slotPtr (idx e.1).val :=
          congrArg (fun k : Fin ms.length => b.slotPtr k.val) mine
        have held : ((commitIx c ms sg before).acctOrEmpty (x.key e.1)).owner =
            readPubkey before (AccountView.ownerPtr (b.slotPtr (idx e.1).val)) := by
          unfold Chain.acctOrEmpty
          rw [committed, at_]
          rfl
        have far := (above e.1).1
        have small_ := small e.1
        change (p.slot e.1).toNat + 88 < 2 ^ 64 at small_
        have ownerAt : (AccountView.ownerPtr (p.slot e.1)).toNat = (p.slot e.1).toNat + 40 :=
          ownerPtr_toNat_of_lt (by omega)
        have now : readPubkey u (AccountView.ownerPtr (p.slot e.1)) =
            readPubkey before (AccountView.ownerPtr (p.slot e.1)) :=
          readPubkey_eq_of_memEqRange (by omega) fun y within => by
            have := within.1
            have : STACK_MEM_HI.toNat ≤ y.toNat := by omega
            exact (wire.above y (by omega)).trans (keep y this)
        have program_ : memReadPubkey u.mem (call.inv u).progKeyPtr = program := by
          have bytes_ := presents.program
          rw [memReadBytes_32_eq_pubkeyToBytes_mem] at bytes_
          exact pubkeyToBytes_injective bytes_
        rw [held]
        change readPubkey before (AccountView.ownerPtr (p.slot e.1)) = program
        rw [← now, ← memReadPubkey_eq_readPubkey, ← program_]
        exact (memEq32_iff_memReadPubkey ..).mp is
      have named : ∀ a ∈ toAccountViews p es, ∃ J : Fin ms.length, b.nonDup J = true ∧ a = b.slotPtr J.val :=
        fun a member => by
          obtain ⟨e', -, rfl⟩ := List.mem_map.mp member
          exact ⟨idx e'.1, full e'.1, rfl⟩
      have held := foreign_of_tables bounds memory keep stackHigh wire named signed direct (idx e.1) (full e.1)
        metaWrite unowned
      refine ⟨held.1, fun modelled => held.2 ?_⟩
      have run : defaultCpiHandler u.mem (call.inv u) = (0, CpiInvokeAuto.proposal call u) :=
        modelled ▸ signed.success
      have origin : u.callerSlots = b.sPre.callerSlots := wire.origDataLens.trans wLens
      exact foreign_cell_grows b (fun j dup => canonical_full bounds j ((Query.isDup_eq (c := c) (sg := sg) j (by
        rw [txAccSpecs_length]
        exact j.isLt)).symm.trans dup)) memory keep stackHigh wire named origin (idx e.1) (full e.1) unowned run
    exact ⟨fun a member wants own => (both a member wants own).1,
      fun modelled a member wants own => (both a member wants own).2 modelled⟩
  suffices each : ∀ (i : Nat) a info, (es.map fun e => (x.key e.1, e.2))[i]? = some a →
      (call.inv u).infos[i]? = some info → a.2.1 = true →
      (((commitIx c ms sg before).acctOrEmpty a.1).owner = program ∧
          memReadU64 (CpiInvokeAuto.proposal call u) (info.lamportsPtr + 8) = info.dataLen) ∨
        (cpiModeOf u (call.inv u) = .committed ∧ KeptLength (CpiInvokeAuto.proposal call u) (call.inv u) info) →
      CpiAccountSnapshot.of ((commitIx c ms sg done).acctOrEmpty a.1) =
        { cpiSnapshot (CpiInvokeAuto.proposal call u) info with key := pubkeyToBytes a.1 } by
    exact ⟨_, presents, signed.success,
      fun i a info declared here wants owned stays => each i a info declared here wants (Or.inl ⟨owned, stays⟩), funds,
      fun committed i a info declared here wants kept => each i a info declared here wants (Or.inr ⟨committed, kept⟩),
      foreign⟩
  intro i a info declared here wants whose
  have stays : memReadU64 (CpiInvokeAuto.proposal call u) (info.lamportsPtr + 8) = info.dataLen :=
    whose.elim (fun h => h.2) fun h => h.2.2.1
  have shown_ := presents
  obtain ⟨e, at_, rfl⟩ : ∃ e, es[i]? = some e ∧ a = (x.key e.1, e.2) := by
    change (es.map fun e => (x.key e.1, e.2))[i]? = some a at declared
    rw [List.getElem?_map] at declared
    obtain ⟨e, held, rfl⟩ := Option.map_eq_some_iff.mp declared
    exact ⟨e, held, rfl⟩
  have inside : e ∈ es := List.mem_of_getElem? at_
  obtain ⟨r, shape⟩ : ∃ r, info = expectedCpiInfo sPre r (p.slot e.1) := by
    have found := here
    rw [wire.infos] at found
    obtain ⟨view, r, listed, same⟩ := infos_at sPre _ _ i info found
    unfold toAccountViews at listed
    rw [List.getElem?_map] at listed
    change (es[i]?).map _ = some view at listed
    rw [at_] at listed
    obtain rfl := Option.some.inj listed
    exact ⟨r, same⟩
  -- The account's own length, before the call, is the info's.
  have unmoved : memReadU64 u.mem (info.lamportsPtr + 8) = info.dataLen := by
    have far := (above e.1).1
    have small_ := small e.1
    change (p.slot e.1).toNat + 88 < 2 ^ 64 at small_
    have lpIs : info.lamportsPtr + 8 = p.slot e.1 + ABI.accDataLenOffset := by
      rw [shape]
      change p.slot e.1 + ABI.accLamportsOffset + 8 = _
      rw [u64_add_assoc_ext]
      rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have cell : (p.slot e.1 + ABI.accDataLenOffset).toNat = (p.slot e.1).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have now : u.readU64 (p.slot e.1 + ABI.accDataLenOffset) =
        before.readU64 (p.slot e.1 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun y within => by
        have := within.1
        have : STACK_MEM_HI.toNat ≤ y.toNat := by omega
        exact (wire.above y (by omega)).trans (keep y this)
    have length_ : sPre.readU64 (p.slot e.1 + ABI.accDataLenOffset) =
        before.readU64 (p.slot e.1 + ABI.accDataLenOffset) :=
      (SplTokenSpecs.accHeader_eq_of_above (above e.1).1 (small e.1) fun a far_ => keep a (by omega)).1
    rw [lpIs, memReadU64_eq_readU64, now, ← length_, shape]
    rfl
  have member : info ∈ (call.inv u).infos := List.mem_of_getElem? here
  have allows := cpiCalleeIsWritable_implies_cpiMetaAllowsWrite _ _ _ _
    ((shown_.privileges i _ info declared here).1 wants)
  have keys := shown_.infos
  have self : memEq32 u.mem info.keyPtr info.keyPtr = true := memEq32_self ..
  have some_ : ((call.inv u).infos.find?
      (fun j => memEq32 u.mem j.keyPtr info.keyPtr)).isSome = true :=
    List.find?_isSome.mpr ⟨info, member, self⟩
  obtain ⟨other, held⟩ := Option.isSome_iff_exists.mp some_
  have twin : ∃ r', other = expectedCpiInfo sPre r' (p.slot e.1) := by
    have matched := List.find?_some held
    obtain ⟨j, there⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some held)
    have keyOf : ∀ (k : Nat) (one : CpiAccountInfo) (acc : Pubkey × Bool × Bool), accounts[k]? = some acc →
        (call.inv u).infos[k]? = some one →
        memReadBytes u.mem one.keyPtr 32 = pubkeyToBytes acc.1 := fun k one acc named got => by
      have := congrArg (fun l => l[k]?) keys
      rw [List.getElem?_map, List.getElem?_map, got] at this
      change some _ = (accounts[k]?).map _ at this
      rw [named] at this
      have key := congrArg CpiAccountSnapshot.key (Option.some.inj this)
      refine key.trans (congrArg pubkeyToBytes ?_)
      unfold Chain.acctOrEmpty
      cases found : (commitIx c ms sg before).accts acc.1 with
      | none => rfl
      | some account => exact (commitIx c ms sg before).keysConsistent _ account found
    obtain ⟨acc, named⟩ : ∃ acc, accounts[j]? = some acc := by
      have length_ := congrArg List.length keys
      rw [List.length_map, List.length_map] at length_
      obtain ⟨small_, -⟩ := List.getElem?_eq_some_iff.mp there
      exact ⟨_, List.getElem?_eq_getElem (length_ ▸ small_)⟩
    have equal : acc.1 = x.key e.1 := by
      refine pubkeyToBytes_injective ((keyOf j other acc named there).symm.trans (Eq.trans ?_
        (keyOf i info _ declared here)))
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
        (memEq32_iff_memReadPubkey ..).mp matched]
    have found := there
    rw [wire.infos] at found
    obtain ⟨view, r', listed, same⟩ := infos_at sPre _ _ j other found
    unfold toAccountViews at listed
    rw [List.getElem?_map] at listed
    change (es[j]?).map _ = some view at listed
    obtain ⟨e', at', rfl⟩ := Option.map_eq_some_iff.mp listed
    have named' : acc = (x.key e'.1, e'.2) := by
      change (es.map fun e => (x.key e.1, e.2))[j]? = some acc at named
      rw [List.getElem?_map, at'] at named
      exact (Option.some.inj named).symm
    rw [named'] at equal
    exact ⟨r', by rw [same, different _ _ equal]⟩
  obtain ⟨r', shapeOther⟩ := twin
  have allowsOther : cpiMetaAllowsWrite u.mem (call.inv u) other = true := by
    rw [shape] at allows
    rw [shapeOther]
    exact allows
  have first : (call.inv u).infos.find? (fun j => memEq32 u.mem j.keyPtr other.keyPtr) =
      some other := by
    have keys_ : other.keyPtr = info.keyPtr := by
      rw [shape, shapeOther]
      rfl
    rw [keys_]
    exact held
  have unrecorded : cpiNoProgramRecord u.mem (call.inv u).callerSlots other.keyPtr := by
    have windows : ∀ m ∈ toMetaEntries p es, CpiInvokeAuto.AccWindow m.1 := fun m listed => by
      obtain ⟨e', -, rfl⟩ := List.mem_map.mp listed
      have := (above e'.1).1
      exact ⟨by
        change STACK_MEM_HI.toNat ≤ (p.slot e'.1).toNat
        omega, (above e'.1).2⟩
    have written : (p.slot e.1, (if e.2.1 then (1 : UInt8) else 0), (if e.2.2 then (1 : UInt8) else 0)) ∈
        toMetaEntries p es := List.mem_map.mpr ⟨e, inside, rfl⟩
    have flag : e.2.1 = true := wants
    have plain0 := (wire.plain windows _ written).resolve_left (by
      change (if e.2.1 then (1 : UInt8) else 0) ≠ 0
      rw [flag]
      decide)
    have slots : (call.inv u).callerSlots = sPre.callerSlots := by
      simp [CpiCallArgs.inv, decodeCpiInvocation, wire.origDataLens, sPre]
    rw [slots, shapeOther]
    exact (own e.1).noProgramRecord plain0 (SplTokenSpecs.keyBytes_of_above (above e.1).1 (small e.1)
      fun z far => wire.above z (by omega))
  have active := mem_cpiActiveInfos_of_writable_find? u.mem _ other signed.privileges allowsOther first unrecorded
  have negated : ∀ flag : Bool, flag = true → ¬(!flag) = true := fun flag held => by simp [held]
  have sameLen : other.dataLen = info.dataLen := by
    rw [shape, shapeOther]
    rfl
  obtain ⟨limit, open_, staysOther⟩ : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
      (cpiModeOf u (call.inv u) == .committed ||
        memEq32 u.mem other.ownerPtr (call.inv u).progKeyPtr) = true ∧
      memReadU64 (CpiInvokeAuto.proposal call u) (other.infoPtr + 16) = info.dataLen := by
    rcases whose with ⟨owned, -⟩ | ⟨committed, small_, -, every⟩
    rotate_left
    · refine ⟨small_, by rw [committed]; rfl, every other (List.mem_of_find?_eq_some held) ?_⟩
      rw [shape, shapeOther]
      rfl
    have ownedBytes : memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true := by
      have := congrArg (fun l => l[i]?) keys
      rw [List.getElem?_map, List.getElem?_map, here] at this
      change some _ = (accounts[i]?).map _ at this
      rw [declared] at this
      have owner := congrArg CpiAccountSnapshot.owner (Option.some.inj this)
      change memReadBytes u.mem info.ownerPtr 32 =
        pubkeyToBytes ((commitIx c ms sg before).acctOrEmpty (x.key e.1)).owner at owner
      change ((commitIx c ms sg before).acctOrEmpty (x.key e.1)).owner = program at owned
      rw [owned, ← shown_.program, memReadBytes_32_eq_pubkeyToBytes_mem,
        memReadBytes_32_eq_pubkeyToBytes_mem] at owner
      exact (memEq32_iff_memReadPubkey ..).mpr (pubkeyToBytes_injective owner)
    have ownedOther : memEq32 u.mem other.ownerPtr (call.inv u).progKeyPtr = true := by
      rw [shape] at ownedBytes
      rw [shapeOther]
      exact ownedBytes
    have checked := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp signed.dataLens other active)).2
    dsimp only at checked
    rw [ite_eq_right (negated _ allowsOther)] at checked
    split at checked
    · cases checked
    rw [ite_eq_right (negated _ ownedOther)] at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨limit', both⟩, -⟩, -⟩ := checked
    refine ⟨sameLen ▸ limit', by rw [ownedOther, Bool.or_true], ?_⟩
    have slotPtr_ : other.lamportsPtr = info.lamportsPtr := by
      rw [shape, shapeOther]
      rfl
    simp only [cpiLensAgree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, slotPtr_] at both
    rcases both with equal | ⟨given, -⟩
    · exact equal.trans stays
    · exact given.trans sameLen
  have window : ∀ q : Ptr, ((q - info.lamportsPtr < 8) ∨ (q - info.ownerPtr < 32) ∨
      (q - (info.lamportsPtr + 8) < 8) ∨ (q - info.dataPtr < info.dataLen)) →
      done.mem q = CpiInvokeAuto.proposal call u q := fun q within => by
    by_cases word_ : q - (info.lamportsPtr + 8) < 8
    · have kept_ : CpiInvokeAuto.proposal call u q = u.mem q := by
        have far := (above e.1).1
        have small_ := small e.1
        change (p.slot e.1).toNat + 88 < 2 ^ 64 at small_
        have at80 : (info.lamportsPtr + 8).toNat = (p.slot e.1).toNat + 80 := by
          have lpIs : info.lamportsPtr + 8 = p.slot e.1 + ABI.accDataLenOffset := by
            rw [shape]
            change p.slot e.1 + ABI.accLamportsOffset + 8 = _
            rw [u64_add_assoc_ext]
            rfl
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          rw [lpIs, u64_add_toNat_noWrap (by omega), h80]
        have h8 : (8 : UInt64).toNat = 8 := rfl
        exact ReadBytesInverse.memEqRange_of_readU64 (s := { SvmState.empty with mem := CpiInvokeAuto.proposal call u })
          (s' := { SvmState.empty with mem := u.mem }) (a := info.lamportsPtr + 8) (by omega)
          (by rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]; exact stays.trans unmoved.symm) q
          (by
            have := CallRecord.span_of_sub_lt (by omega) word_
            exact ⟨this.1, by omega⟩)
      rw [signed.writeback q, kept_, ite_self]
    refine (signed.writeback q).trans (ite_eq_left ?_)
    refine List.any_eq_true.mpr ⟨other, active, ?_⟩
    have same : cpiWritebackDataLen info.dataLen info.dataLen = info.dataLen := by
      have capped : cpiCappedDataLen info.dataLen info.dataLen = info.dataLen := by
        unfold cpiCappedDataLen
        simp
      unfold cpiWritebackDataLen
      rw [capped, ite_eq_left limit]
    unfold cpiAccountWritable cpiWriteWindowOf
    rw [ite_eq_right (negated _ allowsOther)]
    dsimp only [CpiWriteWindow.contains]
    have open' : (memEq32 u.mem other.ownerPtr (call.inv u).progKeyPtr ||
        cpiModeOf u (call.inv u) == .committed) = true := by
      rw [Bool.or_comm]
      exact open_
    rw [open_, open', staysOther, sameLen, same]
    simp only [ite_true]
    have pointers : other.lamportsPtr = info.lamportsPtr ∧ other.ownerPtr = info.ownerPtr ∧
        other.dataPtr = info.dataPtr := by
      rw [shape, shapeOther]
      exact ⟨rfl, rfl, rfl⟩
    rw [pointers.1, pointers.2.1, pointers.2.2]
    rcases within with a1 | a2 | a3 | a4
    · simp [a1]
    · simp [a2]
    · exact absurd a3 word_
    · simp [a4]
  have metaWrite : metaIsWritable ms (x.key e.1) = true := by
    have held : u.callerSlotPrivileges (expectedCpiInfo sPre r (p.slot e.1)).lamportsPtr =
        some (decide (x.key e.1 ∈ sg), metaIsWritable ms (x.key e.1)) := by
      change u.callerSlotPrivileges (p.slot e.1 + ABI.accLamportsOffset) = _
      rw [wire.privileges, wPriv]
      exact b.bundle_callerSlotPrivileges_at (full e.1)
    have granted := (rights e inside r).1 wants
    unfold cpiCallerPrivileges at granted
    rw [held] at granted
    exact granted
  obtain ⟨j, hj, key, nodup, committed⟩ := DslCreateRecord.commitIx_writable_slot c ms sg done metaWrite
  have mine : (⟨j, hj⟩ : Fin ms.length) = idx e.1 := Classical.byContradiction fun differ =>
    txAccSpecs_nonDup_key_ne c ms sg hj (idx e.1).isLt (fun h => differ (Fin.ext h)) nodup
      (b.hNonDup _ (full e.1)) key
  have slot_ : accPtr ACC_MEM_LO (txAccSpecs c ms sg) j = p.slot e.1 :=
    congrArg (fun k : Fin ms.length => b.slotPtr k.val) mine
  have far := (above e.1).1
  have top := (b.slot_info (full e.1)).2.1
  change (p.slot e.1).toNat + 88 + (b.acct (idx e.1)).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at top
  have slotSmall := small e.1
  have lenIs : info.dataLen.toNat ≤ 10485760 := UInt64.le_iff_toNat_le.mp limit
  have field : ∀ (off : Ptr) (k : Nat), off.toNat = k → k ≤ 88 → (p.slot e.1 + off).toNat = (p.slot e.1).toNat + k :=
    fun off k is fit => by
      have := small e.1
      rw [u64_add_toNat_noWrap (by omega), is]
  have byte : ∀ (base : Ptr) (k m : Nat), k < m → base.toNat + m ≤ 2 ^ 64 → m < 2 ^ 64 →
      (base + UInt64.ofNat k - base).toNat < m := fun base k m lt fit bound_ => by
    have offset : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have : base + UInt64.ofNat k - base = UInt64.ofNat k := by
      rw [UInt64.add_comm, UInt64.add_sub_cancel]
    rw [this, offset]
    exact lt
  have lamportsPtr : info.lamportsPtr = p.slot e.1 + ABI.accLamportsOffset := by
    rw [shape]
    rfl
  have ownerPtr : info.ownerPtr = AccountView.ownerPtr (p.slot e.1) := by
    rw [shape]
    rfl
  have dataPtr : info.dataPtr = AccountView.dataPtr (p.slot e.1) := by
    rw [shape]
    rfl
  have lenPtr : p.slot e.1 + ABI.accDataLenOffset = info.lamportsPtr + 8 := by
    rw [lamportsPtr, u64_add_assoc_ext]
    rfl
  have lamportsAt : info.lamportsPtr.toNat = (p.slot e.1).toNat + 72 := by
    rw [lamportsPtr]
    exact field _ 72 rfl (by omega)
  have ownerAt : info.ownerPtr.toNat = (p.slot e.1).toNat + 40 := by
    rw [ownerPtr]
    exact ownerPtr_toNat_of_lt (by omega)
  have dataAt : info.dataPtr.toNat = (p.slot e.1).toNat + 88 := by
    rw [dataPtr]
    exact dataPtr_toNat_of_lt (by omega)
  have eight : (8 : UInt64).toNat = 8 := rfl
  have lengthAt : (info.lamportsPtr + 8).toNat = (p.slot e.1).toNat + 80 := by
    have := small e.1
    rw [u64_add_toNat_noWrap (by omega), eight, lamportsAt]
  have span : ∀ (base : Ptr) (m : Nat), m < 2 ^ 64 → base.toNat + m ≤ 2 ^ 64 →
      (∀ k < m, done.mem (base + UInt64.ofNat k) = CpiInvokeAuto.proposal call u (base + UInt64.ofNat k)) →
      memReadBytes done.mem base m = memReadBytes (CpiInvokeAuto.proposal call u) base m :=
    fun base m bound_ fit all => by
    rw [bytes_ofFn, bytes_ofFn]
    exact congrArg List.ofFn (funext fun k => all k.val k.isLt)
  have lamportsBytes := span info.lamportsPtr 8 (by omega) (by omega) fun k lt =>
    window _ (Or.inl (UInt64.lt_iff_toNat_lt.mpr (byte _ k 8 lt (by omega) (by omega))))
  have ownerBytes := span info.ownerPtr 32 (by omega) (by omega) fun k lt =>
    window _ (Or.inr (Or.inl (UInt64.lt_iff_toNat_lt.mpr (byte _ k 32 lt (by omega)
      (by omega)))))
  have lengthBytes := span (info.lamportsPtr + 8) 8 (by omega) (by omega) fun k lt =>
    window _ (Or.inr (Or.inr (Or.inl (UInt64.lt_iff_toNat_lt.mpr (byte _ k 8 lt (by omega)
      (by omega))))))
  have dataFits : info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64 := by
    have slotLen : info.dataLen.toNat = (b.acct (idx e.1)).data.size := by
      have length_ : sPre.readU64 (p.slot e.1 + ABI.accDataLenOffset) =
          before.readU64 (p.slot e.1 + ABI.accDataLenOffset) :=
        (SplTokenSpecs.accHeader_eq_of_above (above e.1).1 (small e.1) fun a far_ => keep a (by omega)).1
      have held := (b.slot_hdr_info_of_unchanged (full e.1)
        (b.hdr_unchanged_of_inDirtyDataSlots memory (full e.1))).2.2.1
      change before.readU64 (p.slot e.1 + ABI.accDataLenOffset) = _ at held
      rw [shape]
      change (sPre.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat = _
      rw [length_, held, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b (idx e.1))]
    omega
  have dataBytes := span info.dataPtr info.dataLen.toNat info.dataLen.toNat_lt dataFits fun k lt =>
    window _ (Or.inr (Or.inr (Or.inr (UInt64.lt_iff_toNat_lt.mpr (byte _ k _ lt dataFits info.dataLen.toNat_lt)))))
  have word : ∀ (m1 m2 : Ptr → UInt8) (q : Ptr), memReadBytes m1 q 8 = memReadBytes m2 q 8 →
      memReadU64 m1 q = memReadU64 m2 q := fun m1 m2 q same => by
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes] at same
    have both : pubkeyToBytes ⟨memReadU64 m1 q, 0, 0, 0⟩ = pubkeyToBytes ⟨memReadU64 m2 q, 0, 0, 0⟩ := by
      unfold pubkeyToBytes
      dsimp only
      rw [same]
    exact congrArg Pubkey.w0 (pubkeyToBytes_injective both)
  have length_ : (done.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat = info.dataLen.toNat := by
    rw [lenPtr]
    change (memReadU64 done.mem (info.lamportsPtr + 8)).toNat = _
    rw [word _ _ _ lengthBytes, stays]
  have data_ : (readByteArray done (AccountView.dataPtr (p.slot e.1)) info.dataLen.toNat).data.toList =
      memReadBytes done.mem info.dataPtr info.dataLen.toNat := by
    rw [dataPtr, bytes_ofFn]
    unfold readByteArray
    rw [Array.toList_ofFn]
  change CpiAccountSnapshot.of ((commitIx c ms sg done).acctOrEmpty (x.key e.1)) = _
  unfold Chain.acctOrEmpty
  rw [committed, slot_]
  unfold CpiAccountSnapshot.of cpiSnapshot readChainAcctFromSlot
  dsimp only
  congr 1
  · change memReadU64 done.mem (p.slot e.1 + ABI.accLamportsOffset) = _
    rw [← lamportsPtr]
    exact word _ _ _ lamportsBytes
  · rw [← ownerBytes, ownerPtr, memReadBytes_32_eq_pubkeyToBytes_mem, memReadPubkey_eq_readPubkey]
  · rw [length_, data_]
    exact dataBytes

private theorem committed_of_linked {s : SvmState} {inv : CpiInvocation} {program : Pubkey} {data : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {c₁ : Chain} (shown : Presents s.mem inv program data accounts c₁)
    (listed : pubkeyToBytes program ∈ s.linkedCalleeProgs) : cpiModeOf s inv = .committed := by
  unfold cpiModeOf
  rw [shown.program, List.contains_iff_mem.mpr listed]
  rfl

private theorem direct_of_unlinked {s : SvmState} {inv : CpiInvocation} {program : Pubkey} {data : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {c₁ : Chain} (shown : Presents s.mem inv program data accounts c₁)
    (unlisted : pubkeyToBytes program ∉ s.linkedCalleeProgs) : cpiModeOf s inv = .direct := by
  unfold cpiModeOf
  rw [shown.program, ite_eq_right (mt List.contains_iff_mem.mp unlisted)]

/-- The declared call of a handler succeeded, so the called program accepted it. `before` is the state after the
handler's writes and `done` the state after the call. -/
theorem answered_of_invoke {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec)
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count_ : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    {signer : Option (CallSigner (Fin n))} {before done : SvmState} {err : UInt64}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (privileges : before.callerSlotPrivileges =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : before.callerSlots =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : before.sysvars = c.sysvars)
    (run : invokeBoundExt spec.target spec.reserve spec.ixReserve
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n).slot spec.progSlot)
      (spec.data v slot new) (spec.entries v slot new) signer
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n) err before =
        .ok () done) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count_) n
    let accounts := (spec.entries v slot new).list.map fun e => (x.key e.1, e.2)
    ∃ mem inv mem',
      Presents mem inv (x.key spec.progSlot) (spec.data v slot new).toBytes accounts (commitIx c ms sg before) ∧
        before.cpiHandler mem inv = (0, mem') ∧
        Answered mem' inv (x.key spec.progSlot) accounts (commitIx c ms sg before) (commitIx c ms sg done) ∧
        FundsKept mem mem' inv (ms.map (·.key)) c (commitIx c ms sg done) ∧
        (pubkeyToBytes (x.key spec.progSlot) ∈ before.linkedCalleeProgs →
          WrittenBack mem' inv accounts (commitIx c ms sg done)) ∧
        (pubkeyToBytes (x.key spec.progSlot) ∉ before.linkedCalleeProgs →
          ForeignKept (x.key spec.progSlot) accounts (commitIx c ms sg before) (commitIx c ms sg done) ∧
            (before.cpiHandler mem inv = defaultCpiHandler mem inv →
              ForeignLamportsKept (x.key spec.progSlot) accounts (commitIx c ms sg before)
                (commitIx c ms sg done))) := by
  intro x accounts
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count_
  let p : Query.Cursor (Fin n) := trailingCursor b idx n
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have above : ∀ i, ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 ≤ 2 ^ 64 := fun i => by
    have info := b.slot_info (full i)
    refine ⟨info.1, ?_⟩
    have := info.2.1
    change (b.slotPtr (idx i).val).toNat + 88 ≤ 2 ^ 64
    omega
  have small : ∀ i, (p.slot i).toNat + 88 < 2 ^ 64 := fun i => by
    have := (b.slot_info (full i)).2.1
    change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
    omega
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have program := above spec.progSlot
  have programSmall := small spec.progSlot
  have programKey : (AccountView.keyPtr (p.slot spec.progSlot)).toNat = (p.slot spec.progSlot).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have keyFar : before.stackSp.toNat ≤ (AccountView.keyPtr (p.slot spec.progSlot)).toNat := by omega
  have keyFits : (AccountView.keyPtr (p.slot spec.progSlot)).toNat + 32 ≤ 2 ^ 64 := by omega
  obtain ⟨groups, count, sPre, u, trace, sent, length, -, -, -, handler, linkedU, -, -, -, privU, lensU, low, kept,
    sys⟩ :=
    invokeBoundExt_spec_signer (signer := signer) sized.ixAligned (sized.ixFits v slot new) sized.aligned
      (sized.sized v slot new) room (fun e _ => above e.1) keyFar keyFits run
  have wire := trace.wire
  have signed := trace.signed
  have stackHigh : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans low room.2
  have keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → sPre.mem a = before.mem a := fun a far =>
    kept a (by omega)
  have wPriv : sPre.callerSlotPrivileges = b.sPre.callerSlotPrivileges :=
    wire.privileges.symm.trans (privU.trans privileges)
  have wLens : sPre.callerSlots = b.sPre.callerSlots :=
    wire.origDataLens.symm.trans (lensU.trans lens)
  have size : (UInt64.ofNat (spec.data v slot new).byteLen).toNat = (spec.data v slot new).byteLen := by
    have fit := sized.ixFits v slot new
    have := spec.ixReserve.toNat_lt
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have bytes : memReadBytes u.mem (before.stackSp - spec.ixReserve)
      (UInt64.ofNat (spec.data v slot new).byteLen).toNat = (spec.data v slot new).toBytes := by
    have held := sent
    rw [wire.dataPtr] at held
    rw [size]
    exact held
  obtain ⟨mem', presents, accepted, answered, funds⟩ := answered_of_tables (before := before) (done := done)
    (program := x.key spec.progSlot) bounds idx (fun _ _ => prefixIndex_injective) n full writable rfl memory lens
    (fun a far => kept a (by omega)) (Nat.le_trans low room.2)
    (wire.privileges.symm.trans (privU.trans privileges)) (wire.origDataLens.symm.trans (lensU.trans lens))
    (sys.trans clock) wire signed bytes
  exact ⟨u.mem, _, _, presents, handler ▸ accepted, answered, funds.1,
    fun listed => funds.2.1 (committed_of_linked presents (linkedU ▸ listed)),
    fun unlisted => by
      have other := funds.2.2 (direct_of_unlinked presents (linkedU ▸ unlisted))
      exact ⟨other.1, fun modelled => other.2 (handler ▸ modelled)⟩⟩

/-- `answered_of_invoke` for the call of `spec`, with or without accounts passed on. The called program was shown
`calledWith`. A call that passes accounts on must be unsigned or signed for a checked address (`which`). -/
theorem answered_of_spec {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec)
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count_ : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    {signer : Option (CallSigner (Fin n))}
    (which : spec.passed ≠ none → signer = none ∨ ∃ g, signer = some (.checked g))
    {before done : SvmState} {err : UInt64}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (privileges : before.callerSlotPrivileges =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : before.callerSlots =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : before.sysvars = c.sysvars)
    (run : (match spec.passed with
      | none => invokeBoundExt spec.target spec.reserve spec.ixReserve
          ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n).slot spec.progSlot)
          (spec.data v slot new) (spec.entries v slot new) signer
          (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n) err
      | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve
          ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n).slot spec.progSlot)
          (spec.data v slot new) (spec.entries v slot new) signer
          (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count_) n) max err) before =
        .ok () done) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count_) n
    ∃ mem inv mem',
      Presents mem inv (x.key spec.progSlot) (spec.data v slot new).toBytes (calledWith x spec v slot new)
          (commitIx c ms sg before) ∧
        before.cpiHandler mem inv = (0, mem') ∧
        Answered mem' inv (x.key spec.progSlot) (calledWith x spec v slot new) (commitIx c ms sg before)
          (commitIx c ms sg done) ∧
        FundsKept mem mem' inv (ms.map (·.key)) c (commitIx c ms sg done) ∧
        (spec.passed = none → pubkeyToBytes (x.key spec.progSlot) ∈ before.linkedCalleeProgs →
          WrittenBack mem' inv (calledWith x spec v slot new) (commitIx c ms sg done)) ∧
        (spec.passed = none → pubkeyToBytes (x.key spec.progSlot) ∉ before.linkedCalleeProgs →
          ForeignKept (x.key spec.progSlot) (calledWith x spec v slot new) (commitIx c ms sg before)
            (commitIx c ms sg done) ∧
          (before.cpiHandler mem inv = defaultCpiHandler mem inv →
            ForeignLamportsKept (x.key spec.progSlot) (calledWith x spec v slot new) (commitIx c ms sg before)
              (commitIx c ms sg done))) := by
  intro x
  cases passing : spec.passed with
  | none =>
    simp only [passing] at run
    simp only [calledWith, passing]
    obtain ⟨mem, inv, mem', presents, accepted, answered, funds, holds, foreign⟩ :=
      answered_of_invoke sized bounds count_ unique writable memory room privileges lens clock run
    exact ⟨mem, inv, mem', presents, accepted, answered, funds, fun _ => holds, fun _ => foreign⟩
  | some max =>
    simp only [passing] at run
    let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
    let idx := prefixIndex n count_
    have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
    have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
    have lenOk : ms.length < 2 ^ 64 := by
      have := bounds.1
      omega
    obtain ⟨-, dups, call, w, u, low, kept, wire, signed, -, -, -, bytes, ⟨handlerW, plainW⟩, checkedW, sysW⟩ :=
      PassedCall.invokeBoundPassed_tables (dirty := dirty) (signer := signer) full lenOk sized.ixAligned
        (sized.ixFits v slot new) sized.aligned (sized.passedFits max passing v slot new) room memory run
    have rightsW : w.callerSlotPrivileges = before.callerSlotPrivileges ∧
        w.callerSlots = before.callerSlots := by
      rcases which (passing ▸ nofun) with none_ | ⟨g, checked⟩
      · exact (plainW none_).2
      · obtain ⟨_, _, -, -, -, -, -, -, -, priv, lens_⟩ := checkedW g checked
        exact ⟨priv, lens_⟩
    let all := PassedCall.allEntries idx n (spec.entries v slot new)
    have here : ∀ e ∈ all, b.nonDup e.1 = true := fun e member => by
      rcases List.mem_append.mp member with declared | later
      · obtain ⟨d, -, rfl⟩ := List.mem_map.mp declared
        exact full d.1
      · obtain ⟨j, listed, rfl⟩ := List.mem_map.mp later
        have dup := dups j listed
        exact canonical_full bounds j dup
    let es : List ({ j : Fin ms.length // b.nonDup j = true } × Bool × Bool) :=
      all.pmap (fun e full_ => (⟨e.1, full_⟩, e.2)) here
    let prog : { j : Fin ms.length // b.nonDup j = true } := ⟨idx spec.progSlot, full spec.progSlot⟩
    have views : toAccountViews (trailingCursor b Subtype.val n) es = all.map fun e => b.slotPtr e.1.val := by
      unfold toAccountViews
      rw [List.map_pmap]
      exact List.pmap_eq_map (f := fun e : Fin ms.length × Bool × Bool => b.slotPtr e.1.val) (H := here)
    have metas : toMetaEntries (trailingCursor b Subtype.val n) es = all.map fun e =>
        (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0) := by
      unfold toMetaEntries
      rw [List.map_pmap]
      exact List.pmap_eq_map (f := fun e : Fin ms.length × Bool × Bool =>
        (b.slotPtr e.1.val, (if e.2.1 then 1 else 0 : UInt8), (if e.2.2 then 1 else 0 : UInt8))) (H := here)
    rw [← views, ← metas] at wire
    obtain ⟨mem', presents, accepted, answered, funds⟩ := answered_of_tables (before := before) (done := done)
      (program := x.key spec.progSlot) bounds Subtype.val (fun _ _ h => Subtype.ext h) n (fun i => i.2) (es := es)
      (prog := prog) writable rfl memory lens
      (fun a far => kept a (by omega)) (Nat.le_trans low room.2) (rightsW.1.trans privileges)
      (rightsW.2.trans lens) (sysW.trans clock) wire signed bytes
    have accounts : (es.map fun e => ((trailingInputs c ms sg ix pid Subtype.val n).key e.1, e.2)) =
        calledWith x spec v slot new := by
      have same : (es.map fun e => ((trailingInputs c ms sg ix pid Subtype.val n).key e.1, e.2)) =
          all.map fun e => (b.key e.1, e.2) := by
        rw [List.map_pmap]
        exact List.pmap_eq_map (f := fun e : Fin ms.length × Bool × Bool => (b.key e.1, e.2)) (H := here)
      have rest : x.rest = (PassedCall.tail ms n).map (trailingEntry c ms sg) := rfl
      rw [same]
      simp only [calledWith, passing, rest, all, PassedCall.allEntries, List.map_append, List.map_map]
      rfl
    rw [accounts] at presents answered
    exact ⟨u.mem, _, _, presents, (wire.handler.trans handlerW) ▸ accepted, answered, funds.1,
      fun none_ => (nomatch none_), fun none_ => (nomatch none_)⟩

private theorem answered_congr {mem' : UInt64 → UInt8} {inv : CpiInvocation} {program : Pubkey}
    {accounts : List (Pubkey × Bool × Bool)} {c₁ d c' : Chain} (same : ∀ q, c'.accts q = d.accts q)
    (answered : Answered mem' inv program accounts c₁ d) : Answered mem' inv program accounts c₁ c' := by
  intro i a info declared here wants owned stays
  have equal : c'.acctOrEmpty a.1 = d.acctOrEmpty a.1 := by
    unfold Chain.acctOrEmpty
    rw [same]
  rw [equal]
  exact answered i a info declared here wants owned stays

private theorem dirty_writable {n k : Nat} {pid : Pubkey} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (targets : Fin k → Fin n)
    (writes : ∀ i, (trailingInputs c ms sg ix pid (prefixIndex n count) n).writable (targets i) = true)
    (keys : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).key (prefixIndex n count i) =
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i) :
    ∀ i ∈ slotsListN k fun j => prefixIndex n count (targets j),
      metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true := by
  intro i member
  obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
  rw [keys]
  exact writes j

/-- `ran_call`, saying also what the success of the call says about the called program: it accepted (`AcceptedCall`).
The call has no signer of the program's; for a call signed by the program use `accepted_signed`. -/
theorem accepted_call {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool} (sized : WellSized spec)
    (declared : ∀ a slot new p,
      (h c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (unsigned : ∀ a slot new, spec.signer a slot new = none)
    {dupErr : UInt64} {calls : List CpiCall} {cpi : VerifyCpiHandler} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanWith cpi (entry h getClockSlot dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        Called x (if when_ v c.slot new then some spec else none) v c.slot new calls ∧
        WroteBut c c' pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words))
          (passedTo x (if when_ v c.slot new then some spec else none) v c.slot new) ∧
        (when_ v c.slot new = true → ∀ key, spec.target = .const key → x.key spec.progSlot = key) ∧
        (when_ v c.slot new = true →
          AcceptedCall cpi (x.key spec.progSlot) (spec.data v c.slot new).toBytes
            (calledWith x spec v c.slot new) pid
            (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) c c') := by
  obtain ⟨count, v, new, saw, sat, read, computed, apart, called, but_, target, -⟩ :=
    ran_call h safe bound sized declared bounds success.ranCalling fits
  refine ⟨count, v, new, saw, sat, read, computed, apart, called, but_, target, fun yes => ?_⟩
  obtain ⟨_, v', new', b, before, done, -, -, read', computed', -, at_, memory, low, -, -, -, -, -, privileges, -,
    wrote, stepped, agree, -, -, handler, writes_, lens, is, unique, sys⟩ := ran_with h safe bound bounds success fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst is
  rw [declared, ite_eq_left yes] at stepped
  unfold BoundCpiSpecExt.toAfter at stepped
  have none_ : CallSigner.ofSeeds (spec.signer v' c.slot new') = none := CallSigner.ofSeeds_none (unsigned ..)
  have room : STACK_MEM_LO.toNat + spec.ixReserve.toNat +
      (CallSigner.optReserve (CallSigner.ofSeeds (spec.signer v' c.slot new'))).toNat + spec.reserve.toNat ≤
        before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low, CallSigner.optReserve_ofSeeds]
    exact ⟨sized.room v' c.slot new', by decide⟩
  obtain ⟨mem, inv, mem', presents, accepted, answered, -⟩ :=
    answered_of_spec (dirty := slotsListN k fun i => prefixIndex n count ((h c.slot).targets i)) sized
      bounds count unique (dirty_writable bounds count _ writes_ fun i => (at_ i).2) (fun _ => Or.inl none_) memory room
      privileges lens sys stepped
  exact ⟨_, mem, inv, mem', wrote, presents, handler ▸ accepted, answered_congr agree answered⟩

private theorem foreignLamportsKept_congr {program : Pubkey} {accounts : List (Pubkey × Bool × Bool)}
    {c₁ d c' : Chain} (same : ∀ q, c'.accts q = d.accts q) (kept : ForeignLamportsKept program accounts c₁ d) :
    ForeignLamportsKept program accounts c₁ c' := by
  intro a member wants own
  have equal : c'.acctOrEmpty a.1 = d.acctOrEmpty a.1 := by
    unfold Chain.acctOrEmpty
    rw [same]
  rw [equal]
  exact kept a member wants own

private theorem foreignKept_congr {program : Pubkey} {accounts : List (Pubkey × Bool × Bool)} {c₁ d c' : Chain}
    (same : ∀ q, c'.accts q = d.accts q) (kept : ForeignKept program accounts c₁ d) :
    ForeignKept program accounts c₁ c' := by
  intro a member wants other
  have equal : c'.acctOrEmpty a.1 = d.acctOrEmpty a.1 := by
    unfold Chain.acctOrEmpty
    rw [same]
  rw [equal]
  exact kept a member wants other

private theorem holds_congr {mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {accounts : List (Pubkey × Bool × Bool)} {d c' : Chain} (same : ∀ q, c'.accts q = d.accts q)
    (holds : WrittenBack mem' inv accounts d) : WrittenBack mem' inv accounts c' := by
  intro i a info declared here wants kept
  have equal : c'.acctOrEmpty a.1 = d.acctOrEmpty a.1 := by
    unfold Chain.acctOrEmpty
    rw [same]
  rw [equal]
  exact holds i a info declared here wants kept

/-- `untimed` for an instruction whose linked programs are known: what `accepted_all` asks for. -/
theorem untimed_linked {k n : Nat} {len : UInt64} {α β : Type} (h : ClockNow → Handler k (Fin n) len α β)
    {dupErr : UInt64} {calls : List CpiCall} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanLinked linked cpi (entryTimed h getClockNow dupErr) c ms sg ix pid c' calls)
    (fits : n < 2 ^ 64 := by decide) :
    RanLinked linked cpi (entry (fun slot => h ⟨slot, c.unixTimestamp⟩) getClockSlot dupErr) c ms sg ix pid c'
      calls := by
  obtain ⟨st, post, links, own, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run,
    done, recorded⟩ := ran
  exact ⟨st, post, links, own, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked,
    untimed_run h bounds same stack time run fits, done, recorded⟩

/-- `accepted_call`'s second conclusion, for a call to a program that the instruction started with as linked
(`AcceptedAll`). The call may be unsigned or signed by seeds that it names (`spec.signer`). Only for a call that
passes no accounts on. -/
theorem accepted_all {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {spec : BoundCpiSpecExt (Fin n) α β}
    (sized : WellSized spec) {when_ : α → UInt64 → β → Bool}
    (declared : ∀ a slot new p,
      (h c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (direct : spec.passed = none) {dupErr : UInt64} {calls : List CpiCall} {cpi : VerifyCpiHandler}
    {linked : List (List UInt8)} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanLinked linked cpi (entry h getClockSlot dupErr) c ms sg ix pid c' calls)
    (count : n ≤ ms.length) {v : α} {new : β}
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new) (yes : when_ v c.slot new = true)
    (listed : pubkeyToBytes ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key spec.progSlot) ∈ linked)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    AcceptedAll cpi (x.key spec.progSlot) (spec.data v c.slot new).toBytes (calledWith x spec v c.slot new) pid
      (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) c c' := by
  intro x
  obtain ⟨st, post, links, own, same, stack, now, unix, none, -, privilegesAre, lensAre, rent, -, -, run,
    rfl, -⟩ := success
  have clock : st.sysvars = c.sysvars := by simp only [SvmState.sysvars, Chain.sysvars, now, unix, rent]
  obtain ⟨_, v', new', b, before, done, -, -, -, read', computed', -, at_, memory, low, -, -, handler, linkedIs, -,
    privileges, -, wrote, stepped, agree, -, writes_, lens, is, unique, -, sys⟩ :=
    ran_from h safe bound bounds same stack now none run fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst is
  rw [declared, ite_eq_left yes] at stepped
  unfold BoundCpiSpecExt.toAfter at stepped
  have room : STACK_MEM_LO.toNat + spec.ixReserve.toNat +
      (CallSigner.optReserve (CallSigner.ofSeeds (spec.signer v' c.slot new'))).toNat + spec.reserve.toNat ≤
        before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low, CallSigner.optReserve_ofSeeds]
    exact ⟨sized.room v' c.slot new', by decide⟩
  obtain ⟨mem, inv, mem', presents, accepted, -, -, holds, -⟩ :=
    answered_of_spec (dirty := slotsListN k fun i => prefixIndex n count ((h c.slot).targets i)) sized
      bounds count unique (dirty_writable bounds count _ writes_ fun i => (at_ i).2)
      (fun passing => absurd direct passing)
      memory room (privileges.trans privilegesAre) (lens.trans lensAre) (sys.trans clock) stepped
  exact ⟨_, mem, inv, mem', wrote, presents, (handler.trans own) ▸ accepted,
    holds_congr agree (holds direct ((linkedIs.trans links).symm ▸ listed))⟩

/-- `accepted_signed`'s second conclusion, for a call to a program that the instruction started with as linked
(`AcceptedAll`). Only for a call that passes no accounts on. -/
theorem accepted_signed_all {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (sized : WellSized call) (direct : call.passed = none)
    {calls : List CpiCall} {cpi : VerifyCpiHandler} {linked : List (List UInt8)} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanLinked linked cpi (signedEntry authority h call when_ dupErr owned unsigned) c ms sg ix pid c'
      calls)
    (count : n ≤ ms.length) {v : α} {new : β}
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new) (yes : when_ v c.slot new = true)
    (listed : pubkeyToBytes ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key call.progSlot) ∈ linked)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    AcceptedAll cpi (x.key call.progSlot) (call.data v c.slot new).toBytes (calledWith x call v c.slot new) pid
      (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) c c' := by
  intro x
  obtain ⟨st, post, links, own, same, stack, now, unix, none, -, privilegesAre, lensAre, rent, -, -, run,
    rfl, -⟩ := success
  have clock : st.sysvars = c.sysvars := by simp only [SvmState.sysvars, Chain.sysvars, now, unix, rent]
  obtain ⟨_, v', new', b, w, before, done, is, unique, full, -, -, -, -, read', computed', -, -, -, -, memory, low, -,
    handler, linkedIs, -, privileges, lens, writes_, wrote, stepped, agree, -, sys⟩ :=
    signed_from h (dupErr := dupErr) (owned := owned) (unsigned := unsigned) safe bound bounds same stack now none
      run fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst is
  rw [ite_eq_left yes] at stepped
  unfold BoundCpiSpecExt.toAfterSigned at stepped
  have keys : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).key (prefixIndex n count i) =
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i := fun _ => rfl
  have at_ : STACK_MEM_LO.toNat + call.ixReserve.toNat +
      (CallSigner.optReserve (some (.checked (authority.signer
        (trailingInputs c ms sg ix pid (prefixIndex n count) n))))).toNat + call.reserve.toNat ≤
        before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
    have group : ∀ signer : PdaSigner (Fin n), (CallSigner.optReserve (some (.checked signer))).toNat = 160 :=
      fun _ => rfl
    rw [low, top, group]
    exact ⟨by omega, by omega⟩
  obtain ⟨mem, inv, mem', presents, accepted, -, -, holds, -⟩ :=
    answered_of_spec (dirty := slotsListN k fun i => prefixIndex n count ((h c.slot).targets i)) sized bounds
      count unique (dirty_writable bounds count _ writes_ keys) (fun _ => Or.inr ⟨_, rfl⟩) memory at_
      (privileges.trans privilegesAre) (lens.trans lensAre) (sys.trans clock) stepped
  exact ⟨_, mem, inv, mem', wrote, presents, (handler.trans own) ▸ accepted,
    holds_congr agree (holds direct ((linkedIs.trans links).symm ▸ listed))⟩

/-- `accepted_signed`'s second conclusion, for the accounts that a called program that is not linked does not own
(`ForeignKept`), and for a System or SPL Token instruction that none of them lost lamports (`ForeignLamportsKept`). -/
theorem kept_signed {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (sized : WellSized call) (direct : call.passed = none)
    {calls : List CpiCall} {cpi : VerifyCpiHandler} {linked : List (List UInt8)} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanLinked linked cpi (signedEntry authority h call when_ dupErr owned unsigned) c ms sg ix pid c'
      calls)
    (count : n ≤ ms.length) {v : α} {new : β}
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new) (yes : when_ v c.slot new = true)
    (unlisted : pubkeyToBytes ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key call.progSlot) ∉ linked)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    ∃ c₁, Wrote c c₁ pid
        (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) ∧
      ForeignKept (x.key call.progSlot) (calledWith x call v c.slot new) c₁ c' ∧
      (ModelledInstruction (x.key call.progSlot) (call.data v c.slot new).toBytes →
        ForeignLamportsKept (x.key call.progSlot) (calledWith x call v c.slot new) c₁ c') := by
  intro x
  obtain ⟨st, post, links, own, same, stack, now, unix, none, -, privilegesAre, lensAre, rent, policy, -, run,
    rfl, -⟩ := success
  have clock : st.sysvars = c.sysvars := by simp only [SvmState.sysvars, Chain.sysvars, now, unix, rent]
  obtain ⟨_, v', new', b, w, before, done, is, unique, full, -, -, -, -, read', computed', -, -, -, -, memory, low, -,
    handler, linkedIs, -, privileges, lens, writes_, wrote, stepped, agree, -, sys⟩ :=
    signed_from h (dupErr := dupErr) (owned := owned) (unsigned := unsigned) safe bound bounds same stack now none
      run fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst is
  rw [ite_eq_left yes] at stepped
  unfold BoundCpiSpecExt.toAfterSigned at stepped
  have keys : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).key (prefixIndex n count i) =
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i := fun _ => rfl
  have at_ : STACK_MEM_LO.toNat + call.ixReserve.toNat +
      (CallSigner.optReserve (some (.checked (authority.signer
        (trailingInputs c ms sg ix pid (prefixIndex n count) n))))).toNat + call.reserve.toNat ≤
        before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
    have group : ∀ signer : PdaSigner (Fin n), (CallSigner.optReserve (some (.checked signer))).toNat = 160 :=
      fun _ => rfl
    rw [low, top, group]
    exact ⟨by omega, by omega⟩
  obtain ⟨mem, inv, -, presents, -, -, -, -, foreign⟩ :=
    answered_of_spec (dirty := slotsListN k fun i => prefixIndex n count ((h c.slot).targets i)) sized bounds
      count unique (dirty_writable bounds count _ writes_ keys) (fun _ => Or.inr ⟨_, rfl⟩) memory at_
      (privileges.trans privilegesAre) (lens.trans lensAre) (sys.trans clock) stepped
  have kept := foreign direct ((linkedIs.trans links).symm ▸ unlisted)
  refine ⟨_, wrote, foreignKept_congr agree kept.1, fun modelled => foreignLamportsKept_congr agree (kept.2 ?_)⟩
  rw [handler.trans own]
  exact (own ▸ policy).1 mem inv (modelled.isModelledCall presents)

/-- `ran_signed`, saying also what the success of the call says about the called program: it accepted
(`AcceptedCall`). -/
theorem accepted_signed {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (sized : WellSized call)
    {calls : List CpiCall} {cpi : VerifyCpiHandler} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanWith cpi (signedEntry authority h call when_ dupErr owned unsigned) c ms sg ix pid c'
      calls)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((h c.slot).targets i)
      (((h c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ authority.matchesPda x = true ∧
        (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        Called x (if when_ v c.slot new then some call else none) v c.slot new calls ∧
        (∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true → key ∈ sg ∨ key = authority.key.get x) ∧
        WroteBut c c' pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words))
          (passedTo x (if when_ v c.slot new then some call else none) v c.slot new) ∧
        (when_ v c.slot new = true → ∀ key, call.target = .const key → x.key call.progSlot = key) ∧
        (when_ v c.slot new = true →
          AcceptedCall cpi (x.key call.progSlot) (call.data v c.slot new).toBytes
            (calledWith x call v c.slot new) pid
            (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) c c') := by
  obtain ⟨count, v, new, saw, matched, sat, read, computed, ne, called, signs, but_, target, -⟩ :=
    ran_signed h (dupErr := dupErr) (owned := owned) (unsigned := unsigned) safe bound sized bounds success.ranCalling
      apart room fits
  refine ⟨count, v, new, saw, matched, sat, read, computed, ne, called, signs, but_, target, fun yes => ?_⟩
  obtain ⟨st, post, own, same, stack, now, unix, none, -, privilegesAre, lensAre, rent, -, -, run, rfl, -⟩ := success
  have clock : st.sysvars = c.sysvars := by simp only [SvmState.sysvars, Chain.sysvars, now, unix, rent]
  obtain ⟨_, v', new', b, w, before, done, is, unique, full, -, -, -, -, read', computed', -, -, -, -, memory, low, -,
    handler, -, -, privileges, lens, writes_, wrote, stepped, agree, -, sys⟩ :=
    signed_from h (dupErr := dupErr) (owned := owned) (unsigned := unsigned) safe bound bounds same stack now none
      run fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst is
  rw [ite_eq_left yes] at stepped
  unfold BoundCpiSpecExt.toAfterSigned at stepped
  have keys : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).key (prefixIndex n count i) =
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i := fun _ => rfl
  have at_ : STACK_MEM_LO.toNat + call.ixReserve.toNat +
      (CallSigner.optReserve (some (.checked (authority.signer
        (trailingInputs c ms sg ix pid (prefixIndex n count) n))))).toNat + call.reserve.toNat ≤
        before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
    have group : ∀ signer : PdaSigner (Fin n), (CallSigner.optReserve (some (.checked signer))).toNat = 160 :=
      fun _ => rfl
    rw [low, top, group]
    exact ⟨by omega, by omega⟩
  obtain ⟨mem, inv, mem', presents, accepted, answered, -⟩ :=
    answered_of_spec (dirty := slotsListN k fun i => prefixIndex n count ((h c.slot).targets i)) sized bounds
      count unique (dirty_writable bounds count _ writes_ keys) (fun _ => Or.inr ⟨_, rfl⟩) memory at_
      (privileges.trans privilegesAre) (lens.trans lensAre) (sys.trans clock) stepped
  exact ⟨_, mem, inv, mem', wrote, presents, (handler.trans own) ▸ accepted, answered_congr agree answered⟩

/-- How many lamports two accounts of a signed instruction can hold when it has made its call: less than twice what
all its accounts held together before it. `accepts` is asked for only when the call is made. -/
theorem signed_funds {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (sized : WellSized call) {st post : SvmState}
    (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot) (none : st.cpiCalls = [])
    (privilegesAre : st.callerSlotPrivileges = (serializeTx c ms sg ix pid).callerSlotPrivileges)
    (lensAre : st.callerSlots = (serializeTx c ms sg ix pid).callerSlots)
    (clock : st.sysvars = c.sysvars)
    (run : signedEntry authority h call when_ dupErr owned unsigned ACC_MEM_LO st = .ok () post)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (count : n ≤ ms.length) {v : α} {new : β}
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (accepts : when_ v c.slot new = true →
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      x.key call.progSlot = call.target.eval x ∧
        ∀ c₁, Wrote c c₁ pid
            (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) →
          Accepts st.cpiHandler (call.target.eval x) (call.data v c.slot new).toBytes
            (calledWith x call v c.slot new) c₁)
    (fits : n < 2 ^ 64 := by decide) :
    ∀ limit : Nat, (∀ ks : List Pubkey, ks.Nodup → (∀ q ∈ ks, q ∈ ms.map (·.key)) →
        (ks.map fun q => (c.acctOrEmpty q).lamports.toNat).sum < limit) →
      ∀ a ∈ ms.map (·.key), ∀ a' ∈ ms.map (·.key), a ≠ a' →
        ((commitIx c ms sg post).acctOrEmpty a).lamports.toNat +
          ((commitIx c ms sg post).acctOrEmpty a').lamports.toNat < 2 * limit := by
  intro limit held a aIn a' a'In ne
  obtain ⟨_, v', new', b, w, before, done, is, unique, full, -, -, -, -, read', computed', -, -, -, -, memory, low, -,
    handler, -, -, privileges, lens, writes_, wrote, stepped, agree, -, sys⟩ :=
    signed_from h (dupErr := dupErr) (owned := owned) (unsigned := unsigned) safe bound bounds same stack now none
      run fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst is
  have here : ∀ q, (commitIx c ms sg post).acctOrEmpty q = (commitIx c ms sg done).acctOrEmpty q := fun q => by
    unfold Chain.acctOrEmpty
    rw [agree]
  rw [here, here]
  cases made : when_ v' c.slot new' with
  | false =>
    rw [made] at stepped
    obtain rfl : before = done := by
      cases stepped
      rfl
    rw [commitIx_lamports_of_data bounds memory, commitIx_lamports_of_data bounds memory]
    have two := held [a, a'] (by simp [ne]) (fun q member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact aIn
      · rw [List.mem_singleton.mp later]
        exact a'In)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at two
    omega
  | true =>
    rw [made] at stepped
    rw [ite_eq_left rfl] at stepped
    unfold BoundCpiSpecExt.toAfterSigned at stepped
    have keys : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).key (prefixIndex n count i) =
        (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i := fun _ => rfl
    have at_ : STACK_MEM_LO.toNat + call.ixReserve.toNat +
        (CallSigner.optReserve (some (.checked (authority.signer
          (trailingInputs c ms sg ix pid (prefixIndex n count) n))))).toNat + call.reserve.toNat ≤
          before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
      have group : ∀ signer : PdaSigner (Fin n), (CallSigner.optReserve (some (.checked signer))).toNat = 160 :=
        fun _ => rfl
      rw [low, top, group]
      exact ⟨by omega, by omega⟩
    obtain ⟨mem, inv, mem', presents, accepted, -, funds⟩ :=
      answered_of_spec (dirty := slotsListN k fun i => prefixIndex n count ((h c.slot).targets i)) sized bounds
        count unique (dirty_writable bounds count _ writes_ keys) (fun _ => Or.inr ⟨_, rfl⟩) memory at_
        (privileges.trans privilegesAre) (lens.trans lensAre) (sys.trans clock) stepped
    obtain ⟨program, takes⟩ := accepts made
    obtain ⟨answer, again, -, writeback, -⟩ := takes _ wrote mem inv (program ▸ presents)
    obtain rfl : answer = mem' := (Prod.mk.inj (again.symm.trans ((handler ▸ accepted)))).2
    exact funds.1 writeback limit held a aIn a' a'In ne

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
