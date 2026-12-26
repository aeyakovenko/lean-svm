import LeanSVM.Verify.CallLamports
import LeanSVM.Verify.CpiCallerResized
import LeanSVM.Verify.CallLinked
import LeanSVM.Verify.CpiKeepsOwned
import LeanSVM.Verify.HandlerMeets

/-!
# A call takes nothing from the accounts of the calling program

`WroteBut` says that accounts which a call did not get writable stay as they are. This file is about the others: an
account that the calling program owns keeps its owner and its data, and has no fewer lamports, also when it was passed
writable (`OursKept`). It holds for every declared call to another program, signed or not, with or without accounts
passed on. The reason is the runtime's rule that only the owner of an account may change its data or lower its lamports
(`CpiPolicyNested`, a part of `EntryStep`).

`Attempt.calls_keep_ours` and `Attempt.signed_calls_keep_ours` say it for a handler.

The other way round, an account that the program did not own and owns after the call holds zeros (`GivenZero`). So no
other program can hand over a record that it filled.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.CpiCallerFrame

/-- From `c` to `c'` no account that `pid` owns lost anything: all of it is the same but its lamports, and those did
not fall. -/
def OursKept (pid : Pubkey) (c c' : Chain) : Prop := ∀ k, (c.acctOrEmpty k).owner = pid →
  c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := (c'.acctOrEmpty k).lamports } ∧
    (c.acctOrEmpty k).lamports ≤ (c'.acctOrEmpty k).lamports

/-- An account that `pid` did not own at `c` and owns at `c'` holds zeros, as far as one call may grow an account. -/
def GivenZero (pid : Pubkey) (c c' : Chain) : Prop :=
  ∀ k, (c.acctOrEmpty k).owner ≠ pid → (c'.acctOrEmpty k).owner = pid →
    ∀ i, i < (c'.acctOrEmpty k).data.size → i < 10240 → (c'.acctOrEmpty k).data.get! i = 0

private theorem decoded_length (mem : UInt64 → UInt8) (p : UInt64) (n : Nat) :
    ∀ info ∈ decodeCpiInfos mem p n, info.dataLen = memReadU64 mem (info.infoPtr + 16) := by
  induction n generalizing p with
  | zero => exact fun _ member => absurd member List.not_mem_nil
  | succ n ih =>
    intro info member
    rcases List.mem_cons.mp member with rfl | later
    · rfl
    · exact ih _ info later

theorem unmodelled {u : SvmState} {inv : CpiInvocation} {callee : Pubkey}
    (is : readPubkey u inv.progKeyPtr = callee) (system : callee ≠ systemProgId) (token : callee ≠ splTokenProgId) :
    ¬ IsModelledCall u.mem inv := by
  subst is
  rintro (⟨zero, -⟩ | ⟨⟨t0, t1, t2, t3⟩, -⟩)
  · have zero : memIsZero32 u.mem inv.progKeyPtr = true := zero
    simp only [memIsZero32, beq_iff_eq, UInt64.or_eq_zero_iff] at zero
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := zero
    exact system ((isProgInv_iff_readPubkey systemProgId u inv).mp ⟨z0, z1, z2, z3⟩)
  · exact token ((isProgInv_iff_readPubkey splTokenProgId u inv).mp ⟨t0, t1, t2, t3⟩)

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Where a slot and its fields are, and what its header holds when the call is made. -/
structure Slot (b : TxSlotBundle c ms sg ix pid ms.length) (u : SvmState) (j : Fin ms.length) : Prop where
  high : STACK_MEM_HI.toNat ≤ (b.slotPtr j.val).toNat
  fits : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64
  ownerAt : (AccountView.ownerPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 40
  lamportsAt : (b.slotPtr j.val + ABI.accLamportsOffset).toNat = (b.slotPtr j.val).toNat + 72
  lengthAt : (b.slotPtr j.val + ABI.accLamportsOffset + 8).toNat = (b.slotPtr j.val).toNat + 80
  lengthAt' : (b.slotPtr j.val + ABI.accDataLenOffset).toNat = (b.slotPtr j.val).toNat + 80
  dataAt : (AccountView.dataPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 88
  owner : readPubkey u (AccountView.ownerPtr (b.slotPtr j.val)) = (b.acct j).owner
  size : (u.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size

theorem slot_at (b : TxSlotBundle c ms sg ix pid ms.length) {before u : SvmState} {dirty : List (Fin ms.length)}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → u.mem a = before.mem a) (j : Fin ms.length)
    (nd : b.nonDup j = true) : Slot b u j := by
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have info := b.slot_info nd
  have high : STACK_MEM_HI.toNat ≤ (b.slotPtr j.val).toNat := Nat.le_trans top info.1
  have fits : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 := info.2.1
  have header : AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 := fun x inside =>
    (b.hdr_unchanged_of_inDirtyDataSlots memory nd x inside).trans (keep x (Nat.le_trans high inside.1)).symm
  have here := b.slot_hdr_info_of_unchanged nd header
  have lam : (b.slotPtr j.val + ABI.accLamportsOffset).toNat = (b.slotPtr j.val).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  refine ⟨high, fits, ownerPtr_toNat_of_lt (by omega), lam,
    (u64_add_ofNat_toNat_noWrap (k := 8) (by omega)).trans (by omega),
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega), dataPtr_toNat_of_lt (by omega), here.2.1, ?_⟩
  rw [here.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The bytes of slot `i` that belong to the account: owner, lamports, length and data. -/
def Bytes (b : TxSlotBundle c ms sg ix pid ms.length) (i : Fin ms.length) (x : Ptr) : Prop :=
  (b.slotPtr i.val).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size

/-- Every info of the call is one of the slots, and none of its windows wraps. -/
theorem tables_sent (b : TxSlotBundle c ms sg ix pid ms.length) {dirty : List (Fin ms.length)}
    {before w u : SvmState} (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val) :
    (∀ info ∈ (call.inv u).infos, ∃ j : Fin ms.length, b.nonDup j = true ∧
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) ∧
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset ∧
      info.dataPtr = AccountView.dataPtr (b.slotPtr j.val) ∧ info.dataLen.toNat = (b.acct j).data.size ∧
      (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat ∧ info.keyPtr = AccountView.keyPtr (b.slotPtr j.val)) ∧
    ∀ info ∈ (call.inv u).infos, CpiNoWrap info := by
  have keepU (a : Ptr) (far : STACK_MEM_HI.toNat ≤ a.toNat) : u.mem a = before.mem a :=
    (wire.above a (Nat.le_trans low far)).trans (keep a far)
  have at_ := slot_at b memory keepU
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have inc' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have sent (info : CpiAccountInfo) (listed : info ∈ (call.inv u).infos) : ∃ j : Fin ms.length, b.nonDup j = true ∧
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) ∧
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset ∧
      info.dataPtr = AccountView.dataPtr (b.slotPtr j.val) ∧ info.dataLen.toNat = (b.acct j).data.size ∧
      (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat ∧ info.keyPtr = AccountView.keyPtr (b.slotPtr j.val) := by
    rw [wire.infos] at listed
    obtain ⟨view, inside, is, -, end_⟩ := info_of_mem _ views wire.infosEnd listed
    obtain ⟨j, nd, rfl⟩ := named view inside
    have hiStack : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have infosEnd := wire.infosEnd
    refine ⟨j, nd, congrArg CpiAccountInfo.ownerPtr is, congrArg CpiAccountInfo.lamportsPtr is,
      congrArg CpiAccountInfo.dataPtr is, ?_, ?_, congrArg CpiAccountInfo.keyPtr is⟩
    · have len : info.dataLen = w.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) := congrArg CpiAccountInfo.dataLen is
      have J := slot_at b memory (u := w) keep j nd
      rw [len]
      exact J.size
    · have shift : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
        u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
      omega
  have flat (info : CpiAccountInfo) (listed : info ∈ (call.inv u).infos) : CpiNoWrap info := by
    obtain ⟨j, nd, hOwner, hLam, hData, hLen, hStack, -⟩ := sent info listed
    have J := at_ j nd
    have a1 := J.fits
    have a2 := J.ownerAt
    have a3 := J.lamportsAt
    have a5 := J.dataAt
    have hiStack : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    exact ⟨by rw [hLam]; omega, by rw [hOwner]; omega, by omega, by omega, by rw [hData]; omega⟩
  exact ⟨sent, flat⟩

/-- Every account that the runtime can name, from the call or from the caller's table, is one of the slots. -/
private theorem slots_named (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) {dirty : List (Fin ms.length)} {before w u : SvmState}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val)
    (lens : u.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens) :
    ∀ o, (o ∈ (call.inv u).infos ∨
      ∃ cs ∈ (call.inv u).callerSlots, cs.isExecutable = true ∧ o = cs.info) →
      ∃ j : Fin ms.length, b.nonDup j = true ∧ o.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) ∧
        o.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset ∧ o.dataPtr = AccountView.dataPtr (b.slotPtr j.val) ∧
        o.dataLen.toNat = (b.acct j).data.size ∧ ((o.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat ∨
          (o.infoPtr + 16).toNat = (b.slotPtr j.val).toNat + 80) := by
  have keepU (a : Ptr) (far : STACK_MEM_HI.toNat ≤ a.toNat) : u.mem a = before.mem a :=
    (wire.above a (Nat.le_trans low far)).trans (keep a far)
  have at_ := slot_at b memory keepU
  obtain ⟨sent, -⟩ := tables_sent b memory keep low wire named
  rintro o (listed_ | ⟨cs, inTable, -, rfl⟩)
  · obtain ⟨j, nd, oOwner, oLam, oData, oLen, oStack, -⟩ := sent o listed_
    exact ⟨j, nd, oOwner, oLam, oData, oLen, .inl oStack⟩
  have keys : ∀ x, CallerKeyByte ACC_MEM_LO b.specs x → u.mem x = b.sPre.mem x := fun x hit => by
    have far : STACK_MEM_HI.toNat ≤ x.toNat :=
      Nat.le_trans (by decide) (CallerHeaderByte.input_le b.validInput hit.header)
    refine (keepU x far).trans (memory x fun written => written.elim (by omega) fun dirtied => ?_)
    exact not_callerHeaderByte_of_inDirtyDataSlots b dirtied hit.header
  have table : (call.inv u).callerSlots = decodeCpiCallerSlots u.mem u.callerSlotOrigDataLens := rfl
  rw [table, lens] at inTable
  obtain ⟨j, hj, full_, oOwner, oLam, oData, oInfo, oLen⟩ :=
    caller_slots_named (orig := b.sPre.callerSlotOrigDataLens) b.validInput
      ((txAccSpecs_length c ms sg).symm ▸ b.hB.1) (fun j hj nd => b.validInput.origDataLensOfSpecs_accPtr hj nd)
      keys cs inTable
  have inside : j < ms.length := (txAccSpecs_length c ms sg) ▸ hj
  have nd : b.nonDup ⟨j, inside⟩ = true := every ⟨j, inside⟩ full_
  have J := at_ ⟨j, inside⟩ nd
  have a1 := J.fits
  change (b.slotPtr j).toNat + 88 + (b.acct ⟨j, inside⟩).data.size + 10240 < 2 ^ 64 at a1
  have length : (cs.info.infoPtr + 16).toNat = (b.slotPtr j).toNat + 80 := by
    rw [oInfo, u64_add_assoc]
    exact u64_add_ofNat_toNat_noWrap (a := b.slotPtr j) (k := 80) (by omega)
  refine ⟨⟨j, inside⟩, nd, oOwner, oLam, oData, ?_, .inr length⟩
  rw [oLen, ← J.size]
  refine congrArg UInt64.toNat (congrArg u.readU64 (UInt64.toNat_inj.mp ?_) :)
  exact length.trans (J.lengthAt').symm

/-- The lamports of a slot that the called program does not own are no field of any account that the runtime can
name. -/
private theorem lamports_clear (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) {dirty : List (Fin ms.length)} {before w u : SvmState}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val)
    (lens : u.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (I : Fin ms.length) (full : b.nonDup I = true)
    (unowned : memEq32 u.mem (AccountView.ownerPtr (b.slotPtr I.val)) (call.inv u).progKeyPtr = false)
    {p : Ptr} (hLam : p = b.slotPtr I.val + ABI.accLamportsOffset) :
    ∀ o, (o ∈ (call.inv u).infos ∨
      ∃ cs ∈ (call.inv u).callerSlots, cs.isExecutable = true ∧ o = cs.info) →
      CpiClearOf u.mem (call.inv u) p o := by
  have keepU (a : Ptr) (far : STACK_MEM_HI.toNat ≤ a.toNat) : u.mem a = before.mem a :=
    (wire.above a (Nat.le_trans low far)).trans (keep a far)
  have at_ := slot_at b memory keepU
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have inc' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have S := at_ I full
  have at72 : p.toNat = (b.slotPtr I.val).toNat + 72 := by
    rw [hLam]
    exact S.lamportsAt
  intro o given
  obtain ⟨j, nd, oOwner, oLam, oData, oLen, oStack⟩ :=
    slots_named b every memory keep low wire named lens o given
  have J := at_ j nd
  have a1 := J.fits
  have a2 := J.ownerAt
  have a3 := J.lamportsAt
  have a5 := J.dataAt
  have high : STACK_MEM_HI.toNat ≤ (b.slotPtr I.val).toNat := S.high
  have a6 := S.fits
  change (b.slotPtr I.val).toNat + 88 + (b.acct I).data.size + 10240 < 2 ^ 64 at a6
  have two (ne : j ≠ I) : SlotDisjoint b I j := slotDisjoint (Ne.symm ne) full nd
  have here (m : Nat) (small : m < 8) :
      (p + UInt64.ofNat m).toNat = (b.slotPtr I.val).toNat + 72 + m := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), at72]
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hStackHi : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  refine ⟨by rw [oLam]; omega, by omega, by rw [oData]; omega, by rw [oOwner]; omega,
    fun k small => ?_, ?_, fun equal => ?_⟩
  · have x := here k small
    refine ⟨?_, ?_, ?_⟩
    · unfold inSpan
      rw [x, h8]
      rcases oStack with stack | atSlot
      · omega
      rw [atSlot]
      by_cases one : j = I
      · subst j
        change ¬ ((b.slotPtr I.val).toNat + 80 ≤ _ ∧ _ < (b.slotPtr I.val).toNat + 80 + 8)
        omega
      · have apart_ := two one
        unfold SlotDisjoint at apart_
        omega
    · unfold inSpanNat
      rw [x, oData, a5, oLen, inc]
      by_cases one : j = I
      · subst j
        change ¬ ((b.slotPtr I.val).toNat + 88 ≤ _ ∧ _)
        omega
      · have apart_ := two one
        unfold SlotDisjoint at apart_
        omega
    · unfold inSpan
      rw [x, oOwner, a2, h32]
      by_cases one : j = I
      · subst j
        change ¬ ((b.slotPtr I.val).toNat + 40 ≤ _ ∧ _ < (b.slotPtr I.val).toNat + 40 + 32)
        omega
      · have apart_ := two one
        unfold SlotDisjoint at apart_
        omega
  · by_cases one : j = I
    · subst j
      exact .inl (oLam.trans hLam.symm)
    · refine .inr fun k small => ?_
      have x := here k small
      unfold inSpan
      rw [x, oLam, a3, h16]
      have apart_ := two one
      unfold SlotDisjoint at apart_
      omega
  · have one : j = I := Classical.byContradiction fun ne => by
      have apart_ := two ne
      unfold SlotDisjoint at apart_
      have := congrArg UInt64.toNat equal
      rw [oLam, a3, at72] at this
      omega
    subst j
    exact oOwner ▸ unowned

/-- A System or SPL Token instruction that succeeds does not lower the lamports in a slot that the called program does
not own. -/
theorem foreign_cell_grows (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) {dirty : List (Fin ms.length)} {before w u : SvmState}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val)
    (lens : u.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (I : Fin ms.length) (full : b.nonDup I = true)
    (unowned : memEq32 u.mem (AccountView.ownerPtr (b.slotPtr I.val)) (call.inv u).progKeyPtr = false)
    {mem' : UInt64 → UInt8} (run : defaultCpiHandler u.mem (call.inv u) = (0, mem')) :
    memReadU64 u.mem (b.slotPtr I.val + ABI.accLamportsOffset) ≤
      memReadU64 mem' (b.slotPtr I.val + ABI.accLamportsOffset) := by
  have keepU (a : Ptr) (far : STACK_MEM_HI.toNat ≤ a.toNat) : u.mem a = before.mem a :=
    (wire.above a (Nat.le_trans low far)).trans (keep a far)
  have S := slot_at b memory keepU I full
  have at72 := S.lamportsAt
  have a1 := S.fits
  have high : STACK_MEM_HI.toNat ≤ (b.slotPtr I.val).toNat := S.high
  have hStackHi : 16 ≤ STACK_MEM_HI.toNat := by decide
  exact defaultCpiHandler_keeps_lamports run (by omega) (by omega)
    (lamports_clear b every memory keep low wire named lens I full unowned rfl)

/-- `OursKept` for the call that the tables of `views` describe, each view the slot of a first occurrence. -/
private theorem ours_of_tables (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) {dirty : List (Fin ms.length)} {before w u done : SvmState}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val)
    (signed : SignedCpiCallSpec call u done) (policy : CpiPolicyNested pid u.cpiHandler)
    (unlinked : PinnedUnlinked u.linkedCalleeProgs) (other : readPubkey u (AccountView.keyPtr program) ≠ pid)
    (lens : u.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens) :
    OursKept pid (commitIx c ms sg before) (commitIx c ms sg done) := by
  intro k own
  cases writable : metaIsWritable ms k with
  | false =>
    have same : (commitIx c ms sg done).acctOrEmpty k = (commitIx c ms sg before).acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [commitIx_untouched _ _ writable, commitIx_untouched _ _ writable]
    rw [same]
    exact ⟨rfl, UInt64.le_refl _⟩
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
  let I : Fin ms.length := ⟨i, hi⟩
  have full : b.nonDup I = true := every I nodup
  have keepU (a : Ptr) (far : STACK_MEM_HI.toNat ≤ a.toNat) : u.mem a = before.mem a :=
    (wire.above a (Nat.le_trans low far)).trans (keep a far)
  have at_ := slot_at b memory keepU
  have was := slot_at b memory (u := before) fun _ _ => rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have inc' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ours : (b.acct I).owner = pid :=
    (was I full).owner.symm.trans ((congrArg ChainAcct.owner (record before)).symm.trans own)
  have notSelf : ¬ isProgInv pid u.mem (call.inv u) := fun self =>
    other (wire.programPtr ▸ (isProgInv_iff_readPubkey pid u (call.inv u)).mp self)
  obtain ⟨sent, flat⟩ := tables_sent b memory keep low wire named
  have owned {info : CpiAccountInfo} (at40 : info.ownerPtr = AccountView.ownerPtr (b.slotPtr i)) :
      OwnedByProg pid u.mem info := by
    have held : memReadPubkey u.mem info.ownerPtr = pid := by
      rw [at40]
      exact (at_ I full).owner.trans ours
    exact ⟨congrArg Pubkey.w0 held, congrArg Pubkey.w1 held, congrArg Pubkey.w2 held, congrArg Pubkey.w3 held⟩
  have apart {info : CpiAccountInfo} {j : Fin ms.length} (nd : b.nonDup j = true) (ne : j ≠ I)
      (hOwner : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
      (hLam : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
      (hData : info.dataPtr = AccountView.dataPtr (b.slotPtr j.val)) (hLen : info.dataLen.toNat = (b.acct j).data.size)
      (hStack : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat) {x : Ptr} (inside : Bytes b I x) :
      ¬ inSpan info.lamportsPtr 8 x ∧ ¬ CpiOwnerBytes info x := by
    have J := at_ j nd
    have a2 := J.ownerAt
    have a3 := J.lamportsAt
    have a4 := J.lengthAt
    have a5 := J.dataAt
    have a7 := (at_ I full).high
    have two : SlotDisjoint b I j := slotDisjoint (Ne.symm ne) full nd
    unfold SlotDisjoint at two
    obtain ⟨x1, x2⟩ := inside
    unfold CpiOwnerBytes inSpan inSpanNat
    rw [hOwner, hLam, hData, hLen, a2, a3, a4, a5, inc, h8, h32]
    constructor
    all_goals omega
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
  have lamByte (m : Nat) (small : m < 8) : (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m).toNat =
      (b.slotPtr i).toNat + 72 + m := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), s3]
  have lamIn (m : Nat) (small : m < 8) : Bytes b I (b.slotPtr i + ABI.accLamportsOffset + UInt64.ofNat m) := by
    have at72 := lamByte m small
    exact ⟨by change (b.slotPtr i).toNat + 40 ≤ _; omega, by change _ < (b.slotPtr i).toNat + 88 + _; omega⟩
  have bytes (x : Ptr) (inside : Bytes b I x) (off : ¬ inSpan (b.slotPtr i + ABI.accLamportsOffset) 8 x) :
      done.mem x = before.mem x := by
    refine (call_keeps_bytes signed.run policy unlinked notSelf flat fun info listed _ => ?_).trans
      (keepU x (Nat.le_trans (Nat.le_trans s7 (Nat.le_add_right _ _)) inside.1))
    obtain ⟨j, nd, hOwner, hLam, hData, hLen, hStack, -⟩ := sent info listed
    by_cases one : j = I
    · subst one
      exact ⟨hLam ▸ off, fun no => absurd (owned hOwner) no⟩
    · have away := apart nd one hOwner hLam hData hLen hStack inside
      exact ⟨away.1, fun _ => away.2⟩
  have lamports : (u.readU64 (b.slotPtr i + ABI.accLamportsOffset)).toNat ≤
      (done.readU64 (b.slotPtr i + ABI.accLamportsOffset)).toNat := by
    by_cases passed : ∃ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true ∧
        info.lamportsPtr = b.slotPtr i + ABI.accLamportsOffset ∧ info.ownerPtr = AccountView.ownerPtr (b.slotPtr i)
    · obtain ⟨info, listed, allows, hLam, hOwn⟩ := passed
      have layout := lamports_clear b every memory keep low wire named lens I full
        (hOwn ▸ progOwned_not_calleeOwned notSelf (owned hOwn)) hLam
      have at72 : info.lamportsPtr.toNat = (b.slotPtr i).toNat + 72 := by
        rw [hLam]
        exact (at_ I full).lamportsAt
      have kept := call_keeps_lamports signed.run policy notSelf flat listed allows (owned hOwn) (by omega) layout
        ?_ ?_ ?_
      · rw [hLam] at kept
        exact kept
      · intro o member _ m small
        rw [hLam]
        obtain ⟨j, nd, oOwner, oLam, oData, oLen, oStack, -⟩ := sent o member
        by_cases one : j = I
        · subst one
          have at72 := lamByte m small
          unfold CpiOwnerBytes inSpan inSpanNat
          rw [oOwner, oLam, oData, s2, s4, s5, at72, h8, h32]
          change ¬ ((b.slotPtr i).toNat + 88 ≤ _ ∧ _ ∨ _ ∨
            (b.slotPtr i).toNat + 80 ≤ _ ∧ _ < (b.slotPtr i).toNat + 80 + 8 ∨
            (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 40 + 32)
          omega
        · exact (apart nd one oOwner oLam oData oLen oStack (lamIn m small)).2
      · intro o member _ differ m small
        rw [hLam] at differ ⊢
        obtain ⟨j, nd, oOwner, oLam, oData, oLen, oStack, -⟩ := sent o member
        by_cases one : j = I
        · subst one
          exact absurd oLam differ
        · exact (apart nd one oOwner oLam oData oLen oStack (lamIn m small)).1
      · intro o member _ equal
        rw [hLam] at equal
        obtain ⟨j, nd, oOwner, oLam, oData, oLen, oStack, -⟩ := sent o member
        by_cases one : j = I
        · subst one
          exact owned oOwner
        · refine absurd ?_ (apart nd one oOwner oLam oData oLen oStack (lamIn 0 (by decide))).1
          have at72 := lamByte 0 (by decide)
          unfold inSpan
          rw [equal, at72, s3, h8]
          omega
    · refine Nat.le_of_eq (congrArg UInt64.toNat (readU64_eq_of_mem_eq fun m small => ?_).symm)
      refine call_keeps_bytes signed.run policy unlinked notSelf flat fun info listed allows => ?_
      obtain ⟨j, nd, hOwner, hLam, hData, hLen, hStack, -⟩ := sent info listed
      by_cases one : j = I
      · subst one
        exact absurd ⟨info, listed, allows, hLam, hOwner⟩ passed
      · have away := apart nd one hOwner hLam hData hLen hStack (lamIn m small)
        exact ⟨away.1, fun _ => away.2⟩
  have lamportsWere : u.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
      before.readU64 (b.slotPtr i + ABI.accLamportsOffset) := readU64_eq_of_mem_eq fun m small => by
    have at72 := lamByte m small
    exact keepU _ (by omega)
  have inside {x : Ptr} (lo : (b.slotPtr i).toNat + 40 ≤ x.toNat)
      (hi : x.toNat < (b.slotPtr i).toNat + 88 + (b.acct I).data.size)
      (off : x.toNat < (b.slotPtr i).toNat + 72 ∨ (b.slotPtr i).toNat + 80 ≤ x.toNat) :
      done.mem x = before.mem x := bytes x ⟨lo, hi⟩ fun hit => by
    have h1 := hit.1
    have h2 := hit.2
    omega
  have ownerKept : readPubkey done (AccountView.ownerPtr (b.slotPtr i)) =
      readPubkey before (AccountView.ownerPtr (b.slotPtr i)) :=
    readPubkey_eq_of_memEqRange (by omega) fun x hit => by
      have h1 := hit.1
      have h2 := hit.2
      exact inside (by omega) (by omega) (by omega)
  have lengthKept : done.readU64 (b.slotPtr i + ABI.accDataLenOffset) =
      before.readU64 (b.slotPtr i + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hit => by
      have h1 := hit.1
      have h2 := hit.2
      exact inside (by omega) (by omega) (by omega)
  have size : (before.readU64 (b.slotPtr i + ABI.accDataLenOffset)).toNat = (b.acct I).data.size := (was I full).size
  have dataKept : readByteArray done (AccountView.dataPtr (b.slotPtr i)) (b.acct I).data.size =
      readByteArray before (AccountView.dataPtr (b.slotPtr i)) (b.acct I).data.size := by
    unfold readByteArray
    refine congrArg _ (congrArg _ (funext fun m => ?_))
    have at88 : (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat m.val).toNat = (b.slotPtr i).toNat + 88 + m.val := by
      have := m.isLt
      rw [u64_add_ofNat_toNat_noWrap (by omega), s5]
    have := m.isLt
    exact inside (by omega) (by omega) (by omega)
  rw [record, record]
  refine ⟨?_, ?_⟩
  · unfold readChainAcctFromSlot
    dsimp only
    rw [ownerKept, lengthKept, size, dataKept]
  · rw [lamportsWere] at lamports
    exact UInt64.le_iff_toNat_le.mpr lamports

/-- `GivenZero` for the call that the tables of `views` describe. -/
private theorem given_of_tables (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) {dirty : List (Fin ms.length)} {before w u done : SvmState}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val)
    (signed : SignedCpiCallSpec call u done) (policy : CpiPolicyNested pid u.cpiHandler)
    (unlinked : PinnedUnlinked u.linkedCalleeProgs) (other : readPubkey u (AccountView.keyPtr program) ≠ pid)
    (lens : u.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens) :
    GivenZero pid (commitIx c ms sg before) (commitIx c ms sg done) := by
  intro k notOurs ours
  cases writable : metaIsWritable ms k with
  | false =>
    refine absurd ours ?_
    have same : (commitIx c ms sg done).acctOrEmpty k = (commitIx c ms sg before).acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [commitIx_untouched _ _ writable, commitIx_untouched _ _ writable]
    rw [same]
    exact notOurs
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
  rw [record] at notOurs ours ⊢
  change readPubkey before (AccountView.ownerPtr (b.slotPtr i)) ≠ pid at notOurs
  change readPubkey done (AccountView.ownerPtr (b.slotPtr i)) = pid at ours
  let I : Fin ms.length := ⟨i, hi⟩
  have full : b.nonDup I = true := every I nodup
  have keepU (a : Ptr) (far : STACK_MEM_HI.toNat ≤ a.toNat) : u.mem a = before.mem a :=
    (wire.above a (Nat.le_trans low far)).trans (keep a far)
  have at_ := slot_at b memory keepU
  have was := slot_at b memory (u := before) fun _ _ => rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have inc' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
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
  have notSelf : ¬ isProgInv pid u.mem (call.inv u) := fun self =>
    other (wire.programPtr ▸ (isProgInv_iff_readPubkey pid u (call.inv u)).mp self)
  obtain ⟨sent, flat⟩ := tables_sent b memory keep low wire named
  have ownerByte (m : Nat) (small : m < 32) : (AccountView.ownerPtr (b.slotPtr i) + UInt64.ofNat m).toNat =
      (b.slotPtr i).toNat + 40 + m := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), s2]
  have ownerIn (m : Nat) (small : m < 32) : Bytes b I (AccountView.ownerPtr (b.slotPtr i) + UInt64.ofNat m) := by
    have at40 := ownerByte m small
    change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + _
    omega
  -- another slot's info covers no byte of this account
  have apart {info : CpiAccountInfo} (listed : info ∈ (call.inv u).infos)
      (ne : info.ownerPtr ≠ AccountView.ownerPtr (b.slotPtr i)) {x : Ptr} (inside : Bytes b I x) :
      ¬ inSpan info.lamportsPtr 8 x ∧ ¬ CpiOwnerBytes info x := by
    obtain ⟨j, nd, hOwner, hLam, hData, hLen, a6, -⟩ := sent info listed
    have differ : j ≠ I := fun one => ne (by rw [hOwner, one])
    have J := at_ j nd
    have a2 := J.ownerAt
    have a3 := J.lamportsAt
    have a4 := J.lengthAt
    have a5 := J.dataAt
    have a7 := S.high
    have two : SlotDisjoint b I j := slotDisjoint (Ne.symm differ) full nd
    unfold SlotDisjoint at two
    obtain ⟨x1, x2⟩ := inside
    unfold CpiOwnerBytes inSpan inSpanNat
    rw [hOwner, hLam, hData, hLen, a2, a3, a4, a5, inc, h8, h32]
    constructor
    all_goals omega
  have ownedBy (t : SvmState) {info : CpiAccountInfo} (at40 : info.ownerPtr = AccountView.ownerPtr (b.slotPtr i)) :
      OwnedByProg pid t.mem info ↔ readPubkey t (AccountView.ownerPtr (b.slotPtr i)) = pid := by
    unfold OwnedByProg
    rw [at40]
    constructor
    · rintro ⟨o0, o1, o2, o3⟩
      exact show memReadPubkey t.mem _ = pid by
        unfold memReadPubkey
        rw [o0, o1, o2, o3]
    · intro held
      have held : memReadPubkey t.mem (AccountView.ownerPtr (b.slotPtr i)) = pid := held
      exact ⟨congrArg Pubkey.w0 held, congrArg Pubkey.w1 held, congrArg Pubkey.w2 held, congrArg Pubkey.w3 held⟩
  have ownerU : readPubkey u (AccountView.ownerPtr (b.slotPtr i)) =
      readPubkey before (AccountView.ownerPtr (b.slotPtr i)) :=
    readPubkey_eq_of_memEqRange (by omega) fun x hit => keepU x (by
      have := hit.1
      omega)
  have passed : ∃ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true ∧
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr i) := by
    refine Classical.byContradiction fun none_ => notOurs (ownerU.symm.trans (Eq.trans ?_ ours))
    refine readPubkey_eq_of_memEqRange (by omega) fun x hit => ?_
    have inside : Bytes b I x := by
      have h1 := hit.1
      have h2 := hit.2
      change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + _
      omega
    refine (call_keeps_bytes signed.run policy unlinked notSelf flat fun info listed allows => ?_).symm
    have away := apart listed (fun same => none_ ⟨info, listed, allows, same⟩) inside
    exact ⟨away.1, fun _ => away.2⟩
  obtain ⟨info, listed, allows, hOwn⟩ := passed
  obtain ⟨j, nd, hOwner, hLam, hData, hLen, -, -⟩ := sent info listed
  have one : j = I := Classical.byContradiction fun ne => by
    have J := at_ j nd
    have two : SlotDisjoint b I j := slotDisjoint (Ne.symm ne) full nd
    unfold SlotDisjoint at two
    have := congrArg UInt64.toNat (hOwner.symm.trans hOwn)
    rw [J.ownerAt, S.ownerAt] at this
    omega
  subst one
  change info.lamportsPtr = b.slotPtr i + ABI.accLamportsOffset at hLam
  change info.dataPtr = AccountView.dataPtr (b.slotPtr i) at hData
  change info.dataLen.toNat = (b.acct I).data.size at hLen
  have lengths (o : CpiAccountInfo) (member : o ∈ (call.inv u).infos) (same : CpiSameAccount o info) :
      memReadU64 u.mem (o.infoPtr + 16) = memReadU64 u.mem (o.lamportsPtr + 8) := by
    rw [← decoded_length u.mem _ _ o member, same.2.1, hLam]
    refine UInt64.toNat_inj.mp ?_
    rw [same.2.2.2, hLen]
    have length : u.readU64 (b.slotPtr i + ABI.accLamportsOffset + 8) =
        u.readU64 (b.slotPtr i + ABI.accDataLenOffset) := by
      rw [UInt64.toNat_inj.mp (s4.trans s6.symm)]
    exact (S.size.symm.trans (congrArg UInt64.toNat length.symm))
  have slotted := slots_named b every memory keep low wire named lens
  have layout : ∀ o, (o ∈ (call.inv u).infos ∨
      ∃ cs ∈ (call.inv u).callerSlots, cs.isExecutable = true ∧ o = cs.info) → o.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
      (∀ m : Nat, m < 32 → CpiAway o (info.ownerPtr + UInt64.ofNat m)) ∧
      ∀ m : Nat, m < 32 → inSpan o.ownerPtr 32 (info.ownerPtr + UInt64.ofNat m) → CpiSameAccount o info := by
    intro o given
    obtain ⟨j, nd, oOwner, oLam, oData, oLen, oStack⟩ := slotted o given
    have J := at_ j nd
    have a1 := J.fits
    have a2 := J.ownerAt
    have a3 := J.lamportsAt
    have a5 := J.dataAt
    have high : STACK_MEM_HI.toNat ≤ (b.slotPtr I.val).toNat := S.high
    have two (ne : j ≠ I) : SlotDisjoint b I j := slotDisjoint (Ne.symm ne) full nd
    have here (m : Nat) (small : m < 32) :
        (info.ownerPtr + UInt64.ofNat m).toNat = (b.slotPtr I.val).toNat + 40 + m := by
      rw [hOwn]
      exact ownerByte m small
    refine ⟨by rw [oOwner]; omega, fun m small => ?_, fun m small within => ?_⟩
    · have x := here m small
      refine ⟨by rw [oLam]; omega, ?_, by omega, ?_, by rw [oData]; omega, ?_⟩
      · unfold inSpan
        rw [x, oLam, a3, show (16 : UInt64).toNat = 16 from rfl]
        by_cases one : j = I
        · subst one
          change ¬ ((b.slotPtr I.val).toNat + 72 ≤ _ ∧ _ < (b.slotPtr I.val).toNat + 72 + 16)
          omega
        · have apart_ := two one
          unfold SlotDisjoint at apart_
          omega
      · unfold inSpan
        rw [x, h8]
        rcases oStack with stack | atSlot
        · omega
        rw [atSlot]
        by_cases one : j = I
        · subst one
          change ¬ ((b.slotPtr I.val).toNat + 80 ≤ _ ∧ _ < (b.slotPtr I.val).toNat + 80 + 8)
          omega
        · have apart_ := two one
          unfold SlotDisjoint at apart_
          omega
      · unfold inSpanNat
        rw [x, oData, a5, oLen, inc]
        by_cases one : j = I
        · subst one
          change ¬ ((b.slotPtr I.val).toNat + 88 ≤ _ ∧ _)
          omega
        · have apart_ := two one
          unfold SlotDisjoint at apart_
          omega
    · have x := here m small
      unfold inSpan at within
      rw [x, oOwner, a2, h32] at within
      have one : j = I := Classical.byContradiction fun ne => by
        have apart_ := two ne
        unfold SlotDisjoint at apart_
        omega
      subst one
      exact ⟨oOwner.trans hOwn.symm, oLam.trans hLam.symm, oData.trans hData.symm,
        UInt64.toNat_inj.mp (oLen.trans hLen.symm)⟩
  have zero := call_hands_zeroed signed.run policy notSelf flat listed
    (fun owned => notOurs (ownerU.symm.trans ((ownedBy u hOwn).mp owned))) ((ownedBy done hOwn).mpr ours) lengths
    (fun m small => by
      have at40 := ownerByte m small
      rw [hOwn, hLam, hData, hLen, inc]
      unfold inSpan inSpanNat
      rw [s3, s5, at40, h8]
      omega)
    (fun o member _ different x inside => by
      refine apart member (fun same => different ?_) ?_
      · obtain ⟨j', nd', oOwner, oLam, oData, oLen, -, -⟩ := sent o member
        have one : j' = I := Classical.byContradiction fun ne => by
          have J := at_ j' nd'
          have two : SlotDisjoint b I j' := slotDisjoint (Ne.symm ne) full nd'
          unfold SlotDisjoint at two
          have := congrArg UInt64.toNat (oOwner.symm.trans same)
          rw [J.ownerAt, S.ownerAt] at this
          omega
        subst one
        exact ⟨same.trans hOwn.symm, oLam.trans hLam.symm, oData.trans hData.symm,
          UInt64.toNat_inj.mp (oLen.trans hLen.symm)⟩
      · rw [hOwn] at inside
        have h1 := inside.1
        have h2 := inside.2
        change (b.slotPtr i).toNat + 40 ≤ _ ∧ _ < (b.slotPtr i).toNat + 88 + _
        omega)
    (decoded_length u.mem _ _ info listed) layout
  intro m inside small
  have length : memReadU64 done.mem (info.lamportsPtr + 8) = done.readU64 (b.slotPtr i + ABI.accDataLenOffset) := by
    rw [hLam, UInt64.toNat_inj.mp (s4.trans s6.symm)]
    rfl
  change m < (readByteArray done (AccountView.dataPtr (b.slotPtr i))
    (done.readU64 (b.slotPtr i + ABI.accDataLenOffset)).toNat).size at inside
  change (readByteArray done (AccountView.dataPtr (b.slotPtr i))
    (done.readU64 (b.slotPtr i + ABI.accDataLenOffset)).toNat).get! m = 0
  have size : (readByteArray done (AccountView.dataPtr (b.slotPtr i))
      (done.readU64 (b.slotPtr i + ABI.accDataLenOffset)).toNat).size =
      (done.readU64 (b.slotPtr i + ABI.accDataLenOffset)).toNat := by
    simp [readByteArray, ByteArray.size]
  rw [size] at inside
  have byte := zero m (length ▸ inside) small
  rw [hData] at byte
  simp only [readByteArray, ByteArray.get!]
  rw [getElem!_pos _ _ (by simpa using inside)]
  simpa using byte

/-- The state in which a declared call is made, and what is known of it: for a statement about that call. -/
theorem by_call {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec) {v : α}
    {new : β} {slot : UInt64} (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) (count : n ≤ ms.length) (full : ∀ j, b.nonDup (prefixIndex n count j) = true)
    {dirty : List (Fin ms.length)} {signer : Option (CallSigner (Fin n))} {before done : SvmState} {err : UInt64}
    {Q : Prop}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (match spec.passed with
      | none => invokeBoundExt spec.target spec.reserve spec.ixReserve
          ((trailingCursor b (prefixIndex n count) n).slot spec.progSlot) (spec.data v slot new)
          (spec.entries v slot new) signer (trailingCursor b (prefixIndex n count) n) err
      | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve
          ((trailingCursor b (prefixIndex n count) n).slot spec.progSlot) (spec.data v slot new)
          (spec.entries v slot new) signer (trailingCursor b (prefixIndex n count) n) max err) before =
        .ok () done)
    (given : ∀ {w u : SvmState} {call : CpiCallArgs} {program : AccountView} {data : ByteSlice}
      {entries : List MetaEntry} {views : List AccountView},
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a) → w.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      CpiInvokeSpec w u call program data entries views →
      (∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val) → SignedCpiCallSpec call u done →
      u.cpiHandler = before.cpiHandler → u.linkedCalleeProgs = before.linkedCalleeProgs →
      u.callerSlotOrigDataLens = before.callerSlotOrigDataLens →
      readPubkey u (AccountView.keyPtr program) = b.key (prefixIndex n count spec.progSlot) → Q) : Q := by
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have callee {w u : SvmState} (keep : ∀ a : Ptr, before.stackSp.toNat ≤ a.toNat → w.mem a = before.mem a)
      (above : ∀ a : Ptr, w.stackSp.toNat ≤ a.toNat → u.mem a = w.mem a)
      (low : w.stackSp.toNat ≤ before.stackSp.toNat) :
      readPubkey u (AccountView.keyPtr (b.slotPtr (prefixIndex n count spec.progSlot).val)) =
        b.key (prefixIndex n count spec.progSlot) := by
    have info := b.slot_info (full spec.progSlot)
    refine (b.slot_hdr_info_of_unchanged (full spec.progSlot) (s := u) fun x inside => ?_).1
    have far : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (Nat.le_trans top info.1) inside.1
    exact (b.hdr_unchanged_of_inDirtyDataSlots memory (full spec.progSlot) x inside).trans
      ((above x (by omega)).trans (keep x (by omega))).symm
  cases passing : spec.passed with
  | none =>
    simp only [passing] at run
    have at_ (i : Fin n) : ACC_MEM_LO.toNat ≤ (b.slotPtr (prefixIndex n count i).val).toNat ∧
        (b.slotPtr (prefixIndex n count i).val).toNat + 88 < 2 ^ 64 := by
      have info := b.slot_info (full i)
      have := info.2.1
      exact ⟨info.1, by omega⟩
    have program := at_ spec.progSlot
    have keyAt : (AccountView.keyPtr (b.slotPtr (prefixIndex n count spec.progSlot).val)).toNat =
        (b.slotPtr (prefixIndex n count spec.progSlot).val).toNat + 8 := keyPtr_toNat_of_lt (by omega)
    obtain ⟨groups, _, w, u, trace, -, -, -, -, -, handler, -, -, -, -, -, -, low, kept, -⟩ :=
      invokeBoundExt_spec_signer (signer := signer) sized.ixAligned (sized.ixFits v slot new) sized.aligned
        (sized.sized v slot new) room (fun e _ => ⟨(at_ e.1).1, Nat.le_of_lt (at_ e.1).2⟩)
        (by
          change before.stackSp.toNat ≤ (AccountView.keyPtr (b.slotPtr (prefixIndex n count spec.progSlot).val)).toNat
          omega)
        (by
          change (AccountView.keyPtr (b.slotPtr (prefixIndex n count spec.progSlot).val)).toNat + 32 ≤ 2 ^ 64
          omega) run
    have linked : u.linkedCalleeProgs = before.linkedCalleeProgs :=
      (CallLinked.linked_of_step trace.signed.run).symm.trans
        (CallLinked.linked_invokeBoundExt _ _ _ _ _ _ _ _ _ _ _ _ run)
    have lens : u.callerSlotOrigDataLens = before.callerSlotOrigDataLens :=
      (CallLinked.lens_of_step trace.signed.run).symm.trans (CallLinked.lens_invokeBoundExt _ _ _ _ _ _ _ _ _ run)
    have is := callee kept trace.wire.above low
    exact given (fun a far => kept a (Nat.le_trans room.2 far)) (Nat.le_trans low room.2) trace.wire
      (fun a member => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
        exact ⟨prefixIndex n count e.1, full e.1, rfl⟩) trace.signed handler linked lens is
  | some max =>
    simp only [passing] at run
    have lenOk : ms.length < 2 ^ 64 := by
      have := b.hB.1
      omega
    obtain ⟨-, dups, call, w, u, low, kept, wire, signed, -, -, -, -, ⟨handler, -⟩, -, -⟩ :=
      PassedCall.invokeBoundPassed_tables (dirty := dirty) (signer := signer) full lenOk sized.ixAligned
        (sized.ixFits v slot new) sized.aligned (sized.passedFits max passing v slot new) room memory run
    have linked : u.linkedCalleeProgs = before.linkedCalleeProgs :=
      (CallLinked.linked_of_step signed.run).symm.trans
        (CallLinked.linked_invokeBoundPassed _ _ _ _ _ _ _ _ _ _ _ _ _ run)
    have lens : u.callerSlotOrigDataLens = before.callerSlotOrigDataLens :=
      (CallLinked.lens_of_step signed.run).symm.trans
        (CallLinked.lens_invokeBoundPassed _ _ _ _ _ _ _ _ _ _ run)
    have is := callee kept wire.above low
    refine given (fun a far => kept a (Nat.le_trans room.2 far)) (Nat.le_trans low room.2) wire ?named signed
      (wire.handler.trans handler) linked lens is
    case named =>
      intro a member
      obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
      refine ⟨e.1, ?_, rfl⟩
      rcases List.mem_append.mp listed with first | later
      · obtain ⟨d, -, rfl⟩ := List.mem_map.mp first
        exact full d.1
      · obtain ⟨j, inside, rfl⟩ := List.mem_map.mp later
        exact every j ((Query.isDup_eq (c := c) (sg := sg) j (by
          rw [txAccSpecs_length]
          exact j.isLt)).trans (dups j inside))

/-- `OursKept` and `GivenZero` for one declared call, from the state before it to the state after it. -/
theorem ours_kept_by_call {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec) {v : α}
    {new : β} {slot : UInt64} (b : TxSlotBundle c ms sg ix pid ms.length)
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true) (count : n ≤ ms.length) (full : ∀ j, b.nonDup (prefixIndex n count j) = true)
    {dirty : List (Fin ms.length)} {signer : Option (CallSigner (Fin n))} {before done : SvmState} {err : UInt64}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (policy : CpiPolicyNested pid before.cpiHandler) (unlinked : PinnedUnlinked before.linkedCalleeProgs)
    (other : b.key (prefixIndex n count spec.progSlot) ≠ pid)
    (lens : before.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (run : (match spec.passed with
      | none => invokeBoundExt spec.target spec.reserve spec.ixReserve
          ((trailingCursor b (prefixIndex n count) n).slot spec.progSlot) (spec.data v slot new)
          (spec.entries v slot new) signer (trailingCursor b (prefixIndex n count) n) err
      | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve
          ((trailingCursor b (prefixIndex n count) n).slot spec.progSlot) (spec.data v slot new)
          (spec.entries v slot new) signer (trailingCursor b (prefixIndex n count) n) max err) before =
        .ok () done) : OursKept pid (commitIx c ms sg before) (commitIx c ms sg done) ∧
      GivenZero pid (commitIx c ms sg before) (commitIx c ms sg done) :=
  by_call sized b every count full memory room run fun keep low wire named signed handler linked same is =>
    ⟨ours_of_tables b every memory keep low wire named signed (handler ▸ policy) (linked ▸ unlinked) (is ▸ other)
        (same.trans lens),
      given_of_tables b every memory keep low wire named signed (handler ▸ policy) (linked ▸ unlinked) (is ▸ other)
        (same.trans lens)⟩

private theorem both_congr {a c₁ c₂ : Chain} (both : OursKept pid a c₁ ∧ GivenZero pid a c₁)
    (same : ∀ q, c₂.accts q = c₁.accts q) : OursKept pid a c₂ ∧ GivenZero pid a c₂ := by
  have equal (k : Pubkey) : c₂.acctOrEmpty k = c₁.acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [same]
  refine ⟨fun k own => ?_, fun k notOurs ours => ?_⟩
  · rw [equal]
    exact both.1 k own
  · rw [equal] at ours ⊢
    exact both.2 k notOurs ours

/-- After the writes of the handler (`c₁`), its call takes nothing from an account of the program. The called program
must be another one. -/
theorem ran_call_ours {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {spec : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} (sized : WellSized spec)
    (declared : ∀ a slot new p,
      (h c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (x.key spec.progSlot ≠ pid → ∃ c₁, Wrote c c₁ pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) ∧
          OursKept pid c₁ c' ∧ GivenZero pid c₁ c') := by
  obtain ⟨st, post, rest⟩ := success
  obtain ⟨count, v, new, b, before, done, -, -, read, computed, -, at_, memory, low, -, -, policy, unlinked, -, -,
    slots, wrote, stepped, agree, -, -, -, -, lens, -⟩ := ran_with h safe bound bounds ⟨st, post, rfl, rest⟩ fits
  refine ⟨count, v, new, read, computed, fun other => ⟨_, wrote, both_congr ?_ agree⟩⟩
  rw [declared] at stepped
  split at stepped
  · unfold BoundCpiSpecExt.toAfter at stepped
    refine ours_kept_by_call sized b (fun j nodup => (slots j nodup).1) count (fun j => (at_ j).1) memory ?_ policy
      unlinked (fun self => other ((at_ spec.progSlot).2.symm.trans self)) lens stepped
    rw [low, CallSigner.optReserve_ofSeeds]
    exact ⟨sized.room v c.slot new, by decide⟩
  · cases stepped
    exact ⟨fun _ _ => ⟨rfl, UInt64.le_refl _⟩, fun _ notOurs ours => absurd ours notOurs⟩

/-- `ran_call_ours` for a call that the program signs. -/
theorem ran_signed_ours {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) (sized : WellSized call) {calls : List CpiCall}
    (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (signedEntryWith authority h call when_ dupErr owned unsigned) c ms sg ix pid c' calls)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let g := h (authority.signer x) c.slot
      ∃ (v : α) (new : β), g.read.eval x = .ok v ∧ (g.compute v c.slot).eval = .ok new ∧
        (x.key call.progSlot ≠ pid → (∃ c₁, Wrote c c₁ pid
          (List.ofFn fun i => (x.key (g.targets i), (g.fields i v c.slot new).words)) ∧ OursKept pid c₁ c' ∧
          GivenZero pid c₁ c') ∧ ∀ i, (c'.acctOrEmpty (x.key (g.targets i))).owner = pid) := by
  unfold signedEntryWith at success
  obtain ⟨count, v, new, b, before, done, -, -, -, read, computed, -, at_, memory, low, -, -, -, policy, unlinked, -,
    -, lens, slots, wrote, stepped, agree, -⟩ :=
    ran_pda _ (fun signer => safe signer) (fun signer => bound signer) bounds
      success fits
  -- the call takes nothing from what the handler's writes left
  have kept (other : (trailingInputs c ms sg ix pid (prefixIndex n count) n).key call.progSlot ≠ pid) :
      OursKept pid (commitIx c ms sg before) c' ∧ GivenZero pid (commitIx c ms sg before) c' := by
    refine both_congr ?_ agree
    dsimp only at stepped
    split at stepped
    · unfold BoundCpiSpecExt.toAfterSigned at stepped
      refine ours_kept_by_call sized b (fun j nodup => (slots j nodup).1) count (fun j => (at_ j).1) memory ?_ policy
        unlinked (fun self => other ((at_ call.progSlot).2.symm.trans self)) lens stepped
      have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
      rw [low, top]
      change STACK_MEM_LO.toNat + call.ixReserve.toNat + 160 + call.reserve.toNat ≤ _ ∧ _
      exact ⟨by omega, by omega⟩
    · cases stepped
      exact ⟨fun _ _ => ⟨rfl, UInt64.le_refl _⟩, fun _ notOurs ours => absurd ours notOurs⟩
  refine ⟨count, v, new, read, computed, fun other => ⟨⟨_, wrote, kept other⟩, fun i => ?_⟩⟩
  have owned := wrote.owned _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have was : ((commitIx c ms sg before).acctOrEmpty
      ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key
        ((h (authority.signer (trailingInputs c ms sg ix pid (prefixIndex n count) n)) c.slot).targets i))).owner =
      pid := by
    unfold Chain.acctOrEmpty at owned ⊢
    rcases commitIx_accts_cases c ms sg before _ with same | ⟨j, hj, key, -, first, entry⟩
    · rw [same]
      exact owned
    · rw [entry]
      obtain ⟨nd, is⟩ := slots ⟨j, hj⟩ first
      refine (slot_at b memory (fun _ _ => rfl) ⟨j, hj⟩ nd).owner.trans ?_
      refine (congrArg (·.owner) is).trans ?_
      change (c.acctOrEmpty (ms[j]'hj).key).owner = pid
      rw [key]
      exact owned
  exact (congrArg (·.owner) ((kept other).1 _ was).1).trans was

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."
end Handler

namespace Attempt
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n) {k : Nat} {len : UInt64}
  {α β : Type} {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}

/-- What the attempt left of the accounts of its program: `c₁` is the chain after the handler's own writes, and from
there on none of them lost anything. -/
def KeepsOurs (H : Handler k (Fin n) len α β) (v : α) (new : β) : Prop :=
  ∃ c₁, Wrote d.c c₁ d.pid (d.writes H v new) ∧ OursKept d.pid c₁ d.committed ∧
    GivenZero d.pid c₁ d.committed

/-- An account of the program that the handler did not write kept its owner and data, and has no fewer lamports. -/
theorem KeepsOurs.others {H : Handler k (Fin n) len α β} {v : α} {new : β}
    (kept : d.KeepsOurs H v new) {q : Pubkey}
    (apart : ∀ i, q ≠ d.inputs.key (H.targets i)) (own : (d.c.acctOrEmpty q).owner = d.pid) :
    d.committed.acctOrEmpty q =
        { d.c.acctOrEmpty q with lamports := (d.committed.acctOrEmpty q).lamports } ∧
      (d.c.acctOrEmpty q).lamports ≤ (d.committed.acctOrEmpty q).lamports := by
  obtain ⟨c₁, wrote, kept, -⟩ := kept
  have same : c₁.acctOrEmpty q = d.c.acctOrEmpty q := wrote.others q fun listed => by
    obtain ⟨p, member, is⟩ := List.mem_map.mp listed
    obtain ⟨i, rfl⟩ := (List.mem_ofFn ..).mp member
    exact apart i is.symm
  exact same ▸ kept q (same.symm ▸ own)

/-- An account that the program did not own before and the handler did not write holds zeros if the program owns it
now. -/
theorem KeepsOurs.given {H : Handler k (Fin n) len α β} {v : α} {new : β}
    (kept : d.KeepsOurs H v new) {q : Pubkey} (apart : ∀ i, q ≠ d.inputs.key (H.targets i))
    (notOurs : (d.c.acctOrEmpty q).owner ≠ d.pid)
    (ours : (d.committed.acctOrEmpty q).owner = d.pid) {i : Nat} (inside : i < (d.committed.acctOrEmpty q).data.size)
    (small : i < 10240) : (d.committed.acctOrEmpty q).data.get! i = 0 := by
  obtain ⟨c₁, wrote, -, zero⟩ := kept
  have same : c₁.acctOrEmpty q = d.c.acctOrEmpty q := wrote.others q fun listed => by
    obtain ⟨p, member, is⟩ := List.mem_map.mp listed
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    exact apart j is.symm
  exact zero q (same.symm ▸ notOurs) ours i inside small

/-- The declared call of a successful attempt takes nothing from the accounts of its program, also not from those that
it got writable. The called program must be another one. -/
theorem calls_keep_ours (h : UInt64 → Handler k (Fin n) len α β) {spec : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (sized : Handler.WellSized spec)
    (declared : ∀ a slot new p,
      (h d.c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (other : d.inputs.key spec.progSlot ≠ d.pid) (ok : d.ok) {v : α} {new : β}
    (read : (h d.c.slot).read.eval d.inputs = .ok v) (computed : ((h d.c.slot).compute v d.c.slot).eval = .ok new)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.KeepsOurs (h d.c.slot) v new := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Routes.of_rows table member unique) ok) fits
  obtain ⟨_, v', new', read', computed', kept⟩ := Handler.ran_call_ours h safe bound sized declared d.fits ran fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  exact kept other

/-- `calls_keep_ours` for a call that the program signs. -/
theorem signed_calls_keep_ours (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β)
    {authority : PdaGate (Fin n)} {call : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    {owned : authority.seeds.prog = .program} {unsigned : ∀ a slot b, call.signer a slot b = none}
    (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.signedEntryWith authority h call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (sized : Handler.WellSized call) (other : d.inputs.key call.progSlot ≠ d.pid) (ok : d.ok) {v : α} {new : β}
    (read : (h (authority.signer d.inputs) d.c.slot).read.eval d.inputs = .ok v)
    (computed : ((h (authority.signer d.inputs) d.c.slot).compute v d.c.slot).eval = .ok new)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.KeepsOurs { h (authority.signer d.inputs) d.c.slot with } v new := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Routes.of_rows table member unique) ok) fits
  obtain ⟨_, v', new', read', computed', kept⟩ := Handler.ran_signed_ours h safe bound sized d.fits ran room fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  exact (kept other).1

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."
end Attempt
end LeanSVM.Verify
