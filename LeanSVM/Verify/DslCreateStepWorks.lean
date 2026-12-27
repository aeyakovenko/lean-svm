import LeanSVM.Verify.DslCreateStep
import LeanSVM.Verify.DslCreateRecordWorks
import LeanSVM.Verify.DslCreateTokenAccepted
import LeanSVM.Verify.DslPdaSignerApart
import LeanSVM.Verify.DslPdaSignerRun

/-!
# LeanSVM.Verify.DslCreateStepWorks

`CreateCall.run` succeeds when the chain allows the creation (`CreateCall.CanCreate`), from the state in which it
starts, and `CreateTokenCall.run` when it also has a mint to use (`CreateTokenCall.CanCreate`). For a whole instruction
see `Handler.works_create` and `Handler.works_create_token`. What a successful run did is in `DslCreateStepRun`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslCreateRecord
open LeanSVM.Verify.SystemCall LeanSVM.Verify.CallAccepted LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslStageRunKit
open LeanSVM.Verify.CpiCallerTransport

/-- What it takes to create an account of `size` bytes at an address of the program. -/
structure CanAllocate {ι : Type} (address : PdaCheck ι) (payer system : ι) (size : UInt64) (x : Inputs ι)
    (sg : List Pubkey) (rent : RentSysvar) : Prop where
  /-- The new account is at the one address of its seeds. -/
  atItsAddress : address.matchesPda x = true
  /-- Seeds that are read from accounts or from the instruction lie inside them. -/
  seedsInside : address.bounded x
  system : x.key system = systemProgId
  signs : x.key payer ∈ sg
  different : x.key payer ≠ x.key address.account
  writable : x.writable payer = true ∧ x.writable address.account = true
  /-- Nothing is at the address yet, except perhaps lamports. -/
  unused : (x.acct address.account).owner = systemProgId ∧ (x.acct address.account).data.size = 0 ∧
    (x.acct address.account).executable = false
  /-- If the address lacks lamports, the payer has them. Only the System program can take them from the payer, and only
  if it is a wallet: an account of the System program without data. -/
  pays : (x.acct address.account).lamports.toNat < rentExemptMinBalance rent size.toNat →
    (x.acct payer).owner = systemProgId ∧ (x.acct payer).data.size = 0 ∧
    (x.acct payer).executable = false ∧ rentExemptMinBalance rent size.toNat ≤
      (x.acct address.account).lamports.toNat + (x.acct payer).lamports.toNat
  rent : UsualRent rent

/-- What a creation needs, besides the checks and reads of the handler. -/
abbrev CreateCall.CanCreate {ι α β : Type} (create : CreateCall ι α β) (x : Inputs ι) (sg : List Pubkey)
    (rent : RentSysvar) : Prop :=
  CanAllocate create.address create.payer create.system create.size x sg rent

/-- What the creation of a token account needs: that of an account of 165 bytes, and a mint of the classic token
program. Lamports sent to the address before do not stand in the way. -/
structure CreateTokenCall.CanCreate {ι : Type} (create : CreateTokenCall ι) (x : Inputs ι) (sg : List Pubkey)
    (rent : RentSysvar) : Prop extends CanAllocate create.address create.payer create.system 165 x sg rent where
  tokenProgram : x.key create.tokenProgram = splTokenProgId
  mintOwned : (x.acct create.mint).owner = splTokenProgId
  mintSize : (x.acct create.mint).data.size = 82
  /-- The mint is initialised. -/
  mintReady : byteArrayRead (x.acct create.mint).data 45 = 1
  /-- It is not the mint of wrapped SOL. -/
  plain : x.key create.mint ≠ nativeMintPubkey

namespace CreateCall
variable {ι α β : Type}

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-! ### The seeds are where the calls change nothing -/

section Seeds
variable (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
  (full : ∀ i, b.nonDup (idx i) = true)

/-- While only data of accounts and the stack were written, the call records are those of the accounts. -/
private theorem records (full : ∀ i, b.nonDup (idx i) = true) {dirty : List (Fin ms.length)} {r : SvmState}
    (memory : MemStackOr b.sPre r (dirtyData b dirty)) (lens : r.callerSlots = b.sPre.callerSlots) (i : ι) :
    OwnRecord r (b.slotPtr (idx i).val) := by
  have bounds := slot_bounds b (full i)
  refine (OwnRecord.of_bundle b (full i)).of_header lens (by omega) fun x from_ to_ _ =>
    (b.hdr_unchanged_of_inDirtyDataSlots memory (full i) x ?_).symm
  have size : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan
  omega

/-- Everything that lies in the address, owner or data of an account, or after the accounts, stays as it was. -/
private theorem not_moved {i k : Fin ms.length} (fullI : b.nonDup i = true) (fullK : b.nonDup k = true)
    (empty : (b.acct k).data.size = 0) {space : UInt64} (small : space.toNat ≤ 10240) {x : Ptr}
    (place : (∃ l, b.nonDup l = true ∧ ((b.slotPtr l.val).toNat + 8 ≤ x.toNat ∧ x.toNat < (b.slotPtr l.val).toNat + 72 ∨
        (b.slotPtr l.val).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr l.val).toNat + 88 + (b.acct l).data.size)) ∨
      (afterAccsPtr ACC_MEM_LO b.specs).toNat ≤ x.toNat) :
    ¬ Moved (b.slotPtr i.val) (b.slotPtr k.val) space x := by
  have boundsI := slot_bounds b fullI
  have boundsK := slot_bounds b fullK
  have i72 := SplTokenSpecs.ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
  have k72 := SplTokenSpecs.ptr_add (b := b.slotPtr k.val) ABI.accLamportsOffset 72 (by omega)
  have k80 := SplTokenSpecs.ptr_add (b := b.slotPtr k.val) ABI.accDataLenOffset 80 (by omega)
  have kData := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  -- `x` is outside bytes 72 to 88 + 10240 of `k`, and outside bytes 72 to 80 of `i`.
  have apart (m : Fin ms.length) (hm : b.nonDup m = true) : x.toNat < (b.slotPtr m.val).toNat + 72 ∨
      (b.slotPtr m.val).toNat + 88 ≤ x.toNat ∧ (m = k → (b.slotPtr m.val).toNat + 88 + 10240 ≤ x.toNat) := by
    rcases place with ⟨l, hl, at_⟩ | after
    · by_cases same : l = m
      · subst same
        by_cases isK : l = k
        · subst isK
          omega
        · omega
      · have d := slots_apart b same hl hm
        omega
    · have listed : m.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ m.isLt
      have valid := b.validInput
      have stride := nonDup_stride_ge valid listed (b.hNonDup m hm)
      have total := accOffsetNat_add_stride_le_total listed
      have here : (b.slotPtr m.val).toNat = _ := valid.accPtr_toNat (Nat.le_of_lt listed)
      have end_ := afterAccsPtr_toNat valid
      have cap : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega
  have one := apart i fullI
  have two := apart k fullK
  unfold Moved inSpan inSpanNat
  omega

private theorem key_not_data {dirty : List (Fin ms.length)} {x : Ptr} (key : CallerKeyByte ACC_MEM_LO b.specs x) :
    ¬ dirtyData b dirty x := by
  rintro ⟨j, _, fullJ, h⟩
  have listed : j.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ j.isLt
  have bounds := slot_bounds b fullJ
  have data := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have len : (b.specs[j.val]'listed).dataLen.toNat = (b.acct j).data.size := by
    have valid := b.validInput.slotsValid j.val listed
    have notDup : (b.specs[j.val]'listed).isDup = false := b.hNonDup j fullJ
    unfold ValidAccSlot at valid
    simp only [notDup, Bool.false_eq_true, ↓reduceIte] at valid
    rw [valid.2.2.2.2.2.2.2.1.symm.trans (b.slot_info fullJ).2.2.2.2.2.2.1, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (slot_size_lt b j)]
  change inSpanNat (AccountView.dataPtr (b.slotPtr j.val)) ((b.acct j).data.size + 10240) x at h
  unfold inSpanNat at h
  rw [data] at h
  have cap : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have here : (accPtr ACC_MEM_LO b.specs j.val).toNat = (b.slotPtr j.val).toNat := rfl
  refine CallerHeaderByte.not_body b.validInput listed (b.hNonDup j fullJ) (.inr ?_) key.header
  rw [here, len, cap]
  exact ⟨h.1, Nat.lt_of_lt_of_eq h.2 (Nat.add_assoc _ _ _).symm⟩

private theorem ix_after : (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 = b.ixSlice.ptr.toNat ∧
    b.progIdPtr.toNat = b.ixSlice.ptr.toNat + ix.size := by
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have bound := b.validInput.noWrap
  have after := afterAccsPtr_toNat b.validInput
  have len : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have start : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
    change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), e8]
  refine ⟨start.symm, ?_⟩
  change (b.ixSlice.ptr + UInt64.ofNat ix.size).toNat = _
  rw [u64_add_toNat_noWrap (by omega), len]

include full in
/-- A seed reads alike in two memories that differ only where the calls of the creation write. -/
private theorem seed_same {payer target : ι} (empty : (b.acct (idx target)).data.size = 0) {space : UInt64}
    (small : space.toNat ≤ 10240) {m₁ m₂ : Ptr → UInt8} (same : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ Moved (b.slotPtr (idx payer).val) (b.slotPtr (idx target).val) space x → m₁ x = m₂ x)
    (item : PdaSeedItem ι) (fits : item.fits (Query.inputs c ms sg ix pid idx)) :
    item.SameIn (Query.slotCursor b idx) m₁ m₂ := by
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have after := ix_after b
  have afterLow := afterAccsPtr_toNat b.validInput
  have free {x : Ptr} := not_moved b (full payer) (full target) empty small (x := x)
  have field (i : ι) (off : UInt64) (n : Nat) (h : Query.Fits (Query.inputs c ms sg ix pid idx) i off n) :
      off.toNat + n ≤ (b.acct (idx i)).data.size ∧ (AccountView.dataPtr (b.slotPtr (idx i).val) + off).toNat =
        (b.slotPtr (idx i).val).toNat + 88 + off.toNat := by
    have bounds := slot_bounds b (full i)
    have h' : off.toNat + n ≤ (UInt64.ofNat (b.acct (idx i)).data.size).toNat := h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)] at h'
    have data := dataPtr_toNat_of_lt (a := b.slotPtr (idx i).val) (by omega)
    exact ⟨h', by rw [u64_add_toNat_noWrap (by omega), data]⟩
  cases item with
  | none => trivial
  | u64Const _ => trivial
  | u64Ix off =>
    intro a ha
    have h' : off.toNat + 8 ≤ (UInt64.ofNat ix.size).toNat := fits
    have len : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
    have bound := b.validInput.noWrap
    have at_ : (b.ixSlice.ptr + off).toNat = b.ixSlice.ptr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    change inSpan (b.ixSlice.ptr + off) 8 a at ha
    unfold inSpan at ha
    exact same a (by omega) (free (.inr (by omega)))
  | u64Field i off =>
    intro a ha
    obtain ⟨inside, at_⟩ := field i off 8 fits
    have bounds := slot_bounds b (full i)
    change inSpan (AccountView.dataPtr (b.slotPtr (idx i).val) + off) 8 a at ha
    unfold inSpan at ha
    exact same a (by omega) (free (.inl ⟨idx i, full i, .inr (by omega)⟩))
  | key key =>
    cases key with
    | program =>
      intro a ha
      change inSpan b.progIdPtr 32 a at ha
      unfold inSpan at ha
      exact same a (by omega) (free (.inr (by omega)))
    | account i =>
      intro a ha
      have bounds := slot_bounds b (full i)
      have at_ := keyPtr_toNat_of_lt (a := b.slotPtr (idx i).val) (by omega)
      change inSpan (AccountView.keyPtr (b.slotPtr (idx i).val)) 32 a at ha
      unfold inSpan at ha
      exact same a (by omega) (free (.inl ⟨idx i, full i, .inl (by omega)⟩))
    | owner i =>
      intro a ha
      have bounds := slot_bounds b (full i)
      have at_ := ownerPtr_toNat_of_lt (a := b.slotPtr (idx i).val) (by omega)
      change inSpan (AccountView.ownerPtr (b.slotPtr (idx i).val)) 32 a at ha
      unfold inSpan at ha
      exact same a (by omega) (free (.inl ⟨idx i, full i, .inl (by omega)⟩))
    | field i off =>
      intro a ha
      obtain ⟨inside, at_⟩ := field i off 32 fits
      have bounds := slot_bounds b (full i)
      change inSpan (AccountView.dataPtr (b.slotPtr (idx i).val) + off) 32 a at ha
      unfold inSpan at ha
      exact same a (by omega) (free (.inl ⟨idx i, full i, .inr (by omega)⟩))

end Seeds

/-! ### The step -/

private theorem emit_works (w : Writes) (p : Ptr) (s : SvmState) :
    w.emit p (pure ()) s = .ok () (Contract.writeWords p s w.words) := by
  rw [w.valid]
  generalize w.words = fs
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

/-- The group on the stack signs for the new account, in every memory `m` that differs from the one after
`signer.write` only below the stack pointer and where the calls of the creation write. -/
private theorem signs (address : PdaCheck ι) (owned : address.prog = .program) (payer : ι) (space : UInt64)
    (small : space.toNat ≤ 10240) (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : ι → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true) {dirty : List (Fin ms.length)} {s w : SvmState}
    (memory : MemStackOr b.sPre s (dirtyData b dirty))
    (room : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {x : Inputs ι} (pidIs : x.pid = pid)
    (keyIs : x.key address.account = b.key (idx address.account))
    (inside : address.toPdaSeeds.fits (Query.inputs c ms sg ix pid idx))
    (seeds : address.toPdaSeeds.flatBytes (midInputs b idx s) = address.toPdaSeeds.flatBytes x)
    (atIts : address.matchesPda x = true) (empty : (b.acct (idx address.account)).data.size = 0)
    {group : Ptr} (write : (address.gate.signer x).write (Query.slotCursor b idx) s = .ok group w)
    (sp : w.stackSp.toNat ≤ s.stackSp.toNat) (above : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → w.mem a = s.mem a)
    (m : Ptr → UInt8) (same : ∀ a : Ptr, w.stackSp.toNat ≤ a.toNat →
      ¬ Moved (b.slotPtr (idx payer).val) (b.slotPtr (idx address.account).val) space a →
      m a = w.mem a) :
    cpiSignedBySeeds m (pubkeyToBytes pid)
      (AccountView.keyPtr (b.slotPtr (idx address.account).val)) group 1 = true := by
  let signer := address.gate.signer x
  let y := midInputs b idx s
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have insideY : address.toPdaSeeds.fits y :=
    address.toPdaSeeds.fits_congr (x := Query.inputs c ms sg ix pid idx)
      (fun i => midAcct_data_size b s (idx i)) rfl inside
  have ptrs : signer.toPdaSeeds.ptrsAbove (Query.slotCursor b idx) s.stackSp :=
    address.toPdaSeeds.ptrsAbove_slotCursor b idx full room.2 inside
  have free {a : Ptr} := not_moved b (full payer) (full address.account) empty small (x := a)
  have onStack (a : Ptr) (low : w.stackSp.toNat ≤ a.toNat) (up : a.toNat < s.stackSp.toNat) : m a = w.mem a := by
    refine same a low fun h => ?_
    have boundsI := slot_bounds b (full payer)
    have boundsK := slot_bounds b (full address.account)
    have i72 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx payer).val) ABI.accLamportsOffset 72 (by omega)
    have k72 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx address.account).val) ABI.accLamportsOffset 72
      (by omega)
    have k80 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx address.account).val) ABI.accDataLenOffset 80
      (by omega)
    have kData := dataPtr_toNat_of_lt (a := b.slotPtr (idx address.account).val) (by omega)
    unfold Moved inSpan inSpanNat at h
    omega
  have onSeeds (a : Ptr) (low : ACC_MEM_LO.toNat ≤ a.toNat) (h : ¬ Moved (b.slotPtr (idx payer).val)
      (b.slotPtr (idx address.account).val) space a) : m a = w.mem a := same a (by omega) h
  have item := seed_same b idx full (payer := payer) (target := address.account) empty small onSeeds
  have bounds := slot_bounds b (full address.account)
  have keyAt := keyPtr_toNat_of_lt (a := b.slotPtr (idx address.account).val) (by omega)
  have addressRead : memReadBytes m (AccountView.keyPtr (b.slotPtr (idx address.account).val)) 32 =
      memReadBytes w.mem (AccountView.keyPtr (b.slotPtr (idx address.account).val)) 32 :=
    memReadBytes_congr 32 fun i hi => by
      have at_ := u64_add_ofNat_toNat_noWrap
        (a := AccountView.keyPtr (b.slotPtr (idx address.account).val)) (k := i) (by omega)
      exact same _ (by omega) (free (.inl ⟨_, full address.account, .inl (by omega)⟩))
  rw [signer.signs_apart ⟨by omega, room.2⟩ ptrs write onStack (fun _ _ _ => rfl) (item _ inside.2.1)
    (item _ inside.2.2.1) (item _ inside.2.2.2) addressRead]
  have own : signer.prog.get y = pid := by
    change address.prog.get y = pid
    rw [owned]
    rfl
  have ownX : address.prog.get x = pid := by
    rw [owned]
    exact pidIs
  have accepts := signer.write_signs (decodes_mid b idx full memory fun _ _ => rfl) insideY
    ⟨by omega, room.2⟩ ptrs write (fun _ _ => rfl) (AccountView.keyPtr (b.slotPtr (idx address.account).val))
  rw [own] at accepts
  have memoryW : MemStackOr b.sPre w (dirtyData b dirty) := fun a ha =>
    (above a (Nat.le_trans room.2 (Nat.le_of_not_lt fun h => ha (.inl h)))).trans (memory a ha)
  have read : memReadPubkey w.mem (AccountView.keyPtr (b.slotPtr (idx address.account).val)) =
      b.key (idx address.account) :=
    (b.slot_hdr_info_of_unchanged (full address.account)
      (b.hdr_unchanged_of_inDirtyDataSlots memoryW (full address.account))).1
  rw [accepts, read]
  have checked := (address.gate.signer_only atIts (b.key (idx address.account))).mpr keyIs.symm
  rw [pdaMatchesBytes_eq_true_iff, PdaSeedSpecExt.flattenSeedBytes_seedList] at checked ⊢
  have flat : signer.spec.flatBytes y = signer.spec.flatBytes x :=
    congrArg (· ++ [address.gate.bump x]) seeds
  rw [flat]
  change _ ∧ _ at checked
  rwa [show address.gate.seeds.prog.get x = pid from ownX] at checked

/-- The signature of the payer, the seeds on the stack, the rent and the calls of the System program succeed. `w` is
the state after the seeds, `r` the one after the rent, `t` the one in which the account exists. -/
theorem allocated_works (address : PdaCheck ι) (owned : address.prog = .program) (payer system : ι) (size : UInt64)
    (fitsSize : size ≤ 10240) (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) {dirty : List (Fin ms.length)} {s : SvmState}
    (memory : MemStackOr b.sPre s (dirtyData b dirty)) (caller : s.callerProgramId = pubkeyToBytes pid)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : s.callerSlots = b.sPre.callerSlots) (unlinked : PinnedUnlinked s.linkedCalleeProgs)
    (baseline : s.cpiBaselineMem = none) (allocated : s.txDataAllocated = 0)
    (policy : CpiPolicyNested pid s.cpiHandler) (rent : s.rent = c.rent)
    (room : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) {x : Inputs ι} (pidIs : x.pid = pid)
    (keyIs : x.key address.account = b.key (idx address.account))
    (seeds : address.toPdaSeeds.flatBytes (midInputs b idx s) = address.toPdaSeeds.flatBytes x)
    (insideIs : address.toPdaSeeds.fits (Query.inputs c ms sg ix pid idx))
    (atIts : address.matchesPda x = true) (isSystem : b.key (idx system) = systemProgId)
    (signed : b.key (idx payer) ∈ sg) (different : b.key (idx payer) ≠ b.key (idx address.account))
    (writable : metaIsWritable ms (b.key (idx payer)) = true ∧
      metaIsWritable ms (b.key (idx address.account)) = true)
    (unused : (b.acct (idx address.account)).owner = systemProgId ∧ (b.acct (idx address.account)).data.size = 0 ∧
      (b.acct (idx address.account)).executable = false)
    (pays : (b.acct (idx address.account)).lamports.toNat < rentExemptMinBalance c.rent size.toNat →
      (b.acct (idx payer)).owner = systemProgId ∧ (b.acct (idx payer)).data.size = 0 ∧
      (b.acct (idx payer)).executable = false ∧ rentExemptMinBalance c.rent size.toNat ≤
        (b.acct (idx address.account)).lamports.toNat + (b.acct (idx payer)).lamports.toNat)
    (usual : UsualRent c.rent) :
    AccountView.isSigner (b.slotPtr (idx payer).val) s = .ok true s ∧
    ∃ w lamports r t, (address.gate.signer x).write (Query.slotCursor b idx) s = .ok (s.stackSp - 160) w ∧
      rentMinimum size fitsSize w = .ok lamports r ∧
      allocateRecord (b.slotPtr (idx system).val) (b.slotPtr (idx payer).val) (b.slotPtr (idx address.account).val)
        b.progIdPtr lamports size (s.stackSp - 160) r = .ok () t ∧
      (∀ owner : Ptr, DslCreateRecord.KeySafe (b.slotPtr (idx payer).val) (b.slotPtr (idx address.account).val)
          owner →
        ∃ t', allocateRecord (b.slotPtr (idx system).val) (b.slotPtr (idx payer).val)
          (b.slotPtr (idx address.account).val) owner lamports size (s.stackSp - 160) r = .ok () t' ∧
          SameCaller 40960 r t') ∧
      Ready b r ∧ MemStackOr b.sPre r (dirtyData b dirty) ∧ r.cpiHandler = s.cpiHandler ∧
      r.txDataAllocated.toNat = 0 ∧ STACK_MEM_LO.toNat + 480 < r.stackSp.toNat ∧
      r.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ lamports.toNat = rentExemptMinBalance r.rent size.toNat := by
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have low : STACK_MEM_LO.toNat = 8589934592 := rfl
  have h160 : (160 : UInt64).toNat = 160 := rfl
  have max : MAX_TX_DATA_ALLOC.toNat = 20971520 := rfl
  have small : size.toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp fitsSize
  have payerFull := full payer
  have targetFull := full address.account
  have empty : (b.acct (idx address.account)).data.size = 0 := unused.2.1
  -- The signature of the payer.
  have flag : AccountView.isSigner (b.slotPtr (idx payer).val) s = .ok true s := by
    have kept := b.hdr_unchanged_of_inDirtyDataSlots memory payerFull
    have info := b.slot_info payerFull
    have at1 : (b.slotPtr (idx payer) + ABI.accIsSignerOffset).toNat =
        (b.slotPtr (idx payer)).toNat + 1 := u64_add_toNat_noWrap (by
      change _ + 1 < _
      omega)
    have nonzero := info.2.2.2.2.2.2.2.1.mpr signed
    rw [kept _ (by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      unfold inSpan
      omega)] at nonzero
    exact congrArg (SvmStep.ok · s) (bne_iff_ne.mpr nonzero)
  refine ⟨flag, ?_⟩
  -- The seeds on the stack.
  obtain ⟨w, write, shape, above⟩ := (address.gate.signer x).write_frame (Query.slotCursor b idx) s
    ⟨by omega, room.2⟩
  have sp : w.stackSp.toNat = s.stackSp.toNat - 160 := by
    rw [shape]
    exact (u64_sub_toNat_noWrap (by omega)).trans (by rw [h160])
  have rentW : w.rent = c.rent := (congrArg SvmState.rent shape).trans rent
  -- The rent.
  obtain ⟨lamports, r, read, stack⟩ := rentMinimum_works fitsSize (s := w) ⟨by omega, by omega⟩ (by omega)
    (rentW ▸ usual)
  obtain ⟨amount, -, spR, handler, frame⟩ := rentMinimum_ok fitsSize ⟨by omega, by omega⟩ (by omega) read
  have keeps := keeps_rentMinimum fitsSize _ _ _ read
  have grown := keeps.grown
  have allocatedW : w.txDataAllocated.toNat = 0 := by
    rw [shape]
    exact congrArg UInt64.toNat allocated
  have roomR : STACK_MEM_LO.toNat + 480 < r.stackSp.toNat := by
    have start := room.1
    rw [spR, sp]
    generalize s.stackSp.toNat = n at start
    generalize STACK_MEM_LO.toNat = m at start
    omega
  have allocatedR : r.txDataAllocated.toNat + 40960 ≤ MAX_TX_DATA_ALLOC.toNat := by
    rw [max]
    clear amount small
    omega
  have memory' : MemStackOr b.sPre r (dirtyData b dirty) := fun y hy => by
    have hy' : STACK_MEM_HI.toNat ≤ y.toNat := Nat.le_of_not_lt fun h => hy (.inl h)
    exact (frame y fun h => h.elim (fun h => absurd h (Nat.not_lt.mpr hy')) id).trans
      ((above y (by omega)).trans (memory y hy))
  have toW (a : Ptr) (h : w.stackSp.toNat ≤ a.toNat) : r.mem a = w.mem a := by
    by_cases below : a.toNat < STACK_MEM_HI.toNat
    · exact stack a h below
    · exact frame a fun h => h.elim below id
  have ready : Ready b r := by
    refine ⟨by omega, fun y hy => ?_, keeps.caller.trans ((congrArg SvmState.callerProgramId shape).trans caller),
      keeps.privileges.trans ((congrArg SvmState.callerSlotPrivileges shape).trans privileges),
      keeps.lens.trans ((congrArg SvmState.callerSlots shape).trans lens), ?_,
      keeps.baseline ((congrArg SvmState.cpiBaselineMem shape).trans baseline), fun l lfull => ?_⟩
    · have := CallerHeaderByte.input_le b.validInput hy.header
      exact memory' y fun h => h.elim (fun h => by omega) fun h => key_not_data b hy h
    · rw [keeps.linked, shape]
      exact unlinked
    · have held := (b.slot_hdr_info_of_unchanged lfull (b.hdr_unchanged_of_inDirtyDataSlots memory' lfull)).2.2.1
      have := (b.slot_info lfull).2.1
      have : (b.acct l).data.size < 2 ^ 64 := by omega
      rw [held, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]
      exact Nat.le_add_right _ _
  -- What the accounts hold.
  have header (i : ι) := b.hdr_unchanged_of_inDirtyDataSlots memory' (full i)
  have info (i : ι) := b.slot_hdr_info_of_unchanged (full i) (header i)
  have balance (i : ι) : r.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) = (b.acct (idx i)).lamports := by
    have facts := b.slot_info (full i)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact ((header i).readU64 ⟨by omega, by omega⟩ (by decide)).symm.trans facts.2.2.2.2.2.1
  have run := fun (owner : Ptr) (safe : DslCreateRecord.KeySafe (b.slotPtr (idx payer).val)
      (b.slotPtr (idx address.account).val) owner) =>
    allocateRecord_works (group := s.stackSp - 160) ready (full system) isSystem
    payerFull writable.1 ⟨targetFull, Nat.le_trans (Nat.le_of_eq empty) (Nat.zero_le _),
      fun _ => ⟨writable.2, unused.2.2⟩, nofun⟩ different (records b idx full memory' ready.lens payer)
    (lamports := lamports) (space := size) safe roomR (by
      rw [handler, shape]
      exact policy) ((info address.account).2.2.1.trans (congrArg UInt64.ofNat empty))
    ((info address.account).2.1.trans unused.1) (fun less => by
      rw [balance] at less
      have less' := UInt64.lt_iff_toNat_lt.mp less
      rw [amount, rentW] at less'
      obtain ⟨owner, none, plain, enough⟩ := pays less'
      have none' : (b.acct (idx payer)).data.size = 0 := none
      refine ⟨⟨payerFull, Nat.le_trans (Nat.le_of_eq none') (Nat.zero_le _), fun _ => ⟨writable.1, plain⟩,
        fun _ => signed⟩, ?_, (info payer).2.1.trans owner, ?_⟩
      · exact (info payer).2.2.1.trans (congrArg UInt64.ofNat none')
      · rw [balance, balance, amount, rentW]
        exact enough) fitsSize allocatedR fun m same =>
    signs address owned payer size small b idx full memory room pidIs keyIs insideIs seeds atIts empty write (by
      omega) above m
      fun a h still => (same a (by omega) still).trans (toW a h)
  have safe := (layout_of_slots b (full system) payerFull targetFull
    fun h => different (congrArg b.key h)).ownerSafe
  obtain ⟨t, create_, -⟩ := run _ safe
  exact ⟨w, lamports, r, t, write, read, create_, run, ready, memory', handler.trans (by rw [shape]),
    by omega, roomR, by omega, keeps.rent ▸ amount⟩

/-- **The step succeeds.** `s` is the state after the writes of the handler to the data of its own accounts, `x` what
the instruction was given. `seeds`: the writes left the seeds of the new address as they were. -/
theorem works (create : CreateCall ι α β) (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) {dirty : List (Fin ms.length)} {s : SvmState}
    (memory : MemStackOr b.sPre s (dirtyData b dirty)) (caller : s.callerProgramId = pubkeyToBytes pid)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : s.callerSlots = b.sPre.callerSlots) (unlinked : PinnedUnlinked s.linkedCalleeProgs)
    (baseline : s.cpiBaselineMem = none) (allocated : s.txDataAllocated = 0)
    (policy : CpiPolicyNested pid s.cpiHandler) (rent : s.rent = c.rent)
    (room : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) {rest : List Query.TrailEntry} :
    let x : Inputs ι := { Query.inputs c ms sg ix pid idx with rest := rest }
    create.address.toPdaSeeds.flatBytes (midInputs b idx s) = create.address.toPdaSeeds.flatBytes x →
    create.CanCreate x sg c.rent → ∀ (v : α) (slot : UInt64) (new : β),
      ∃ done, create.run (create.address.gate.signer x) v slot new (Query.slotCursor b idx) s = .ok () done := by
  intro x seeds can v slot new
  have small : create.size.toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp create.small
  obtain ⟨flag, w, lamports, r, t, write, read, create_, -⟩ := allocated_works create.address create.owned create.payer
    create.system create.size create.small b idx full memory caller privileges lens unlinked baseline allocated policy
    rent room aligned (x := x) rfl rfl seeds can.seedsInside can.atItsAddress can.system can.signs can.different
    can.writable can.unused can.pays can.rent
  refine ⟨Contract.writeWords (AccountView.dataPtr (b.slotPtr (idx create.address.account).val)) t
    (create.contents v slot new (create.address.bump x)).words, ?_⟩
  unfold CreateCall.run
  have need (t : SvmState) : SolanaM.require true Err.missingRequiredSignature t = .ok () t := rfl
  have made : allocateRentExempt (b.slotPtr (idx create.system).val) (b.slotPtr (idx create.payer).val)
      (b.slotPtr (idx create.address.account).val) b.progIdPtr create.size create.small (s.stackSp - 160) w =
      .ok () t := by
    unfold allocateRentExempt
    rw [CheckedDispatch.bind_ok read]
    exact create_
  exact (CheckedDispatch.bind_ok flag).trans ((CheckedDispatch.bind_ok (need s)).trans
    ((CheckedDispatch.bind_ok write).trans ((CheckedDispatch.bind_ok made).trans (emit_works ..))))

end CreateCall
namespace CreateTokenCall
variable {ι : Type}
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

private theorem classic_ok {token : AccountView} {s : SvmState} (is : accKey s token = splTokenProgId) :
    CPI.checkTokenProg token s = .ok () s := by
  unfold accKey readPubkey splTokenProgId at is
  simp only [Pubkey.mk.injEq] at is
  have words : (s.readU64 (AccountView.keyPtr token + 0) == CPI.TOKEN_PROG_W0 &&
      s.readU64 (AccountView.keyPtr token + 8) == CPI.TOKEN_PROG_W1 &&
      s.readU64 (AccountView.keyPtr token + 16) == CPI.TOKEN_PROG_W2 &&
      s.readU64 (AccountView.keyPtr token + 24) == CPI.TOKEN_PROG_W3) = true := by
    rw [u64_add_0, is.1, is.2.1, is.2.2.1, is.2.2.2]
    simp
  change SolanaM.require _ Err.incorrectProgramId s = .ok () s
  exact (require_ok_iff ..).mpr ⟨words, rfl⟩

private theorem plain_ok {mint : AccountView} {s : SvmState} (plain : accKey s mint ≠ nativeMintPubkey) :
    requireNotWrappedSol mint s = .ok () s := by
  have words : (!(s.readU64 (AccountView.keyPtr mint + 0) == SPL_NATIVE_MINT_W0 &&
      s.readU64 (AccountView.keyPtr mint + 8) == SPL_NATIVE_MINT_W1 &&
      s.readU64 (AccountView.keyPtr mint + 16) == SPL_NATIVE_MINT_W2 &&
      s.readU64 (AccountView.keyPtr mint + 24) == SPL_NATIVE_MINT_W3)) = true := by
    rw [Bool.not_eq_true']
    refine Bool.eq_false_iff.mpr fun all => plain ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at all
    rw [u64_add_0] at all
    unfold accKey readPubkey nativeMintPubkey
    rw [all.1.1.1, all.1.1.2, all.1.2, all.2]
  change SolanaM.require _ Err.invalidArgument s = .ok () s
  exact (require_ok_iff ..).mpr ⟨words, rfl⟩

/-- **The step succeeds.** `s` is the state after the writes of the handler to the data of the accounts in `dirty`, `x`
what the instruction was given. `seeds`: the writes left the seeds of the new address as they were. `apart`: they did
not go to the mint. -/
theorem works (create : CreateTokenCall ι) (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) {dirty : List (Fin ms.length)} {s : SvmState}
    (memory : MemStackOr b.sPre s (dirtyData b dirty)) (caller : s.callerProgramId = pubkeyToBytes pid)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : s.callerSlots = b.sPre.callerSlots) (unlinked : PinnedUnlinked s.linkedCalleeProgs)
    (baseline : s.cpiBaselineMem = none) (allocated : s.txDataAllocated = 0)
    (policy : CpiPolicyNested pid s.cpiHandler) (rent : s.rent = c.rent)
    (room : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) (apart : ∀ j ∈ dirty, b.key j ≠ b.key (idx create.mint))
    {rest : List Query.TrailEntry} :
    let x : Inputs ι := { Query.inputs c ms sg ix pid idx with rest := rest }
    create.address.toPdaSeeds.flatBytes (midInputs b idx s) = create.address.toPdaSeeds.flatBytes x →
    create.CanCreate x sg c.rent →
      ∃ done, create.run (create.address.gate.signer x) (Query.slotCursor b idx) s = .ok () done := by
  intro x seeds can
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have low : STACK_MEM_LO.toNat = 8589934592 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have max : MAX_TX_DATA_ALLOC.toNat = 20971520 := rfl
  have P := full create.payer
  have T := full create.address.account
  have K := full create.tokenProgram
  have M := full create.mint
  have A := full create.authority
  have empty : (b.acct (idx create.address.account)).data.size = 0 := can.unused.2.1
  have mintOwned : (b.acct (idx create.mint)).owner = splTokenProgId := can.mintOwned
  have mintSize : (b.acct (idx create.mint)).data.size = 82 := can.mintSize
  -- The mint is neither the new account nor the payer's data.
  have mintNew : idx create.mint ≠ idx create.address.account := fun same => by
    have system : (b.acct (idx create.address.account)).owner = systemProgId := can.unused.1
    rw [← same, mintOwned] at system
    exact absurd system (by decide)
  obtain ⟨flag, w, lamports, r, t, write, read, -, run, ready, memoryR, handler, allocatedR, roomR, topR, priced⟩ :=
    CreateCall.allocated_works create.address create.owned create.payer create.system 165 (by decide) b idx full memory
      caller privileges lens unlinked baseline allocated policy rent room aligned (x := x) rfl rfl seeds
      can.seedsInside can.atItsAddress can.system can.signs can.different can.writable can.unused can.pays can.rent
  have boundsP := slot_bounds b P
  have boundsT := slot_bounds b T
  have boundsK := slot_bounds b K
  have boundsM := slot_bounds b M
  have boundsA := slot_bounds b A
  have keyK := keyPtr_toNat_of_lt (a := b.slotPtr (idx create.tokenProgram).val) (by omega)
  have keyA := keyPtr_toNat_of_lt (a := b.slotPtr (idx create.authority).val) (by omega)
  have different : idx create.payer ≠ idx create.address.account := fun h => can.different (congrArg b.key h)
  have safe : KeySafe (b.slotPtr (idx create.payer).val) (b.slotPtr (idx create.address.account).val)
      (AccountView.keyPtr (b.slotPtr (idx create.tokenProgram).val)) := keySafe_slot b P T K (by omega)
  obtain ⟨t', allocate, same⟩ := run _ safe
  have R := allocateRecord_ok (by
        rw [handler]
        exact policy) rfl ⟨by omega, topR⟩
    { layout_of_slots b (full create.system) P T different with ownerSafe := safe }
    (CreateCall.records b idx full memoryR ready.lens create.payer)
    (CreateCall.records b idx full memoryR ready.lens create.address.account)
    allocate
  have stack := R.stack
  have footprint (x : Ptr) (here : ACC_MEM_LO.toNat ≤ x.toNat)
      (h : createFootprint (b.slotPtr (idx create.payer).val) (b.slotPtr (idx create.address.account).val) 165 x) :
      ((b.slotPtr (idx create.payer).val).toNat + 72 ≤ x.toNat ∧
          x.toNat < (b.slotPtr (idx create.payer).val).toNat + 80) ∨
        ((b.slotPtr (idx create.address.account).val).toNat + 40 ≤ x.toNat ∧
          x.toNat < (b.slotPtr (idx create.address.account).val).toNat + 88 + 165) := by
    have i72 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx create.payer).val) ABI.accLamportsOffset 72 (by omega)
    have k72 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx create.address.account).val) ABI.accLamportsOffset 72
      (by omega)
    have k80 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx create.address.account).val) ABI.accDataLenOffset 80
      (by omega)
    have kOwner := ownerPtr_toNat_of_lt (a := b.slotPtr (idx create.address.account).val) (by omega)
    have kData := dataPtr_toNat_of_lt (a := b.slotPtr (idx create.address.account).val) (by omega)
    have e165 : (165 : UInt64).toNat = 165 := rfl
    unfold createFootprint inSpan inSpanNat at h
    omega
  have readyT : Ready b t' := by
    refine ready.next same (by omega) (fun x hx => ?_) fun l lfull => ?_
    · have above := CallerHeaderByte.input_le b.validInput hx.header
      refine R.frame x (by omega) fun h => ?_
      rcases footprint x above h with h | h
      · exact key_not_rest P (by omega) (by omega) hx
      · exact key_not_rest T (by omega) (by omega) hx
    · by_cases is : l = idx create.address.account
      · subst is
        rw [R.length]
        exact Nat.le_trans (show (165 : UInt64).toNat ≤ MAX_PERMITTED_DATA_INCREASE.toNat by decide)
          (Nat.le_add_left _ _)
      have boundsL := slot_bounds b lfull
      have h80 := SplTokenSpecs.ptr_add (b := b.slotPtr l.val) ABI.accDataLenOffset 80 (by omega)
      have kept : t'.readU64 (b.slotPtr l.val + ABI.accDataLenOffset) =
          r.readU64 (b.slotPtr l.val + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          have lo := hx.1
          have hi := hx.2
          refine R.frame x (by omega) fun h => ?_
          rcases footprint x (by omega) h with h | h
          · by_cases isPayer : l = idx create.payer
            · rw [← isPayer] at h
              omega
            · have d := slots_apart b isPayer lfull P
              omega
          · have d := slots_apart b is lfull T
            omega
      rw [kept]
      exact ready.sizes l lfull
  -- The mint is as it was given.
  have untouched (x : Ptr) (lo : (b.slotPtr (idx create.mint).val).toNat + 8 ≤ x.toNat)
      (hi : x.toNat < (b.slotPtr (idx create.mint).val).toNat + 88 + 82)
      (off : ¬ (72 + (b.slotPtr (idx create.mint).val).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr (idx create.mint).val).toNat + 80))
      (clean : ¬ dirtyData b dirty x) : t'.mem x = b.sPre.mem x := by
    have above : ACC_MEM_LO.toNat ≤ x.toNat := by omega
    refine (R.frame x (by omega) fun h => ?_).trans (memoryR x fun h => h.elim (fun h => by omega) clean)
    rcases footprint x above h with h | h
    · by_cases isPayer : idx create.mint = idx create.payer
      · rw [isPayer] at lo hi off
        omega
      · have d := slots_apart b isPayer M P
        omega
    · have d := slots_apart b mintNew M T
      omega
  have headerClean (x : Ptr) (lo : (b.slotPtr (idx create.mint).val).toNat + 8 ≤ x.toNat)
      (hi : x.toNat < (b.slotPtr (idx create.mint).val).toNat + 88) : ¬ dirtyData b dirty x := by
    rintro ⟨j, _, fullJ, h⟩
    have boundsJ := slot_bounds b fullJ
    have data := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    change inSpanNat (AccountView.dataPtr (b.slotPtr j.val)) ((b.acct j).data.size + 10240) x at h
    unfold inSpanNat at h
    by_cases isJ : idx create.mint = j
    · rw [← isJ] at h data
      omega
    · have d := slots_apart b isJ M fullJ
      omega
  have dataClean (x : Ptr) (lo : (b.slotPtr (idx create.mint).val).toNat + 88 ≤ x.toNat)
      (hi : x.toNat < (b.slotPtr (idx create.mint).val).toNat + 88 + 82) : ¬ dirtyData b dirty x := by
    rintro ⟨j, inDirty, fullJ, h⟩
    have boundsJ := slot_bounds b fullJ
    have data := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    change inSpanNat (AccountView.dataPtr (b.slotPtr j.val)) ((b.acct j).data.size + 10240) x at h
    unfold inSpanNat at h
    by_cases isJ : idx create.mint = j
    · obtain ⟨j', listed, e⟩ := List.mem_map.mp inDirty
      exact apart j (Fin.ext e ▸ listed) (congrArg b.key isJ.symm)
    · have d := slots_apart b isJ M fullJ
      omega
  have info := b.slot_info M
  have ownerAt := ownerPtr_toNat_of_lt (a := b.slotPtr (idx create.mint).val) (by omega)
  have dataAt := dataPtr_toNat_of_lt (a := b.slotPtr (idx create.mint).val) (by omega)
  have lenAt := SplTokenSpecs.ptr_add (b := b.slotPtr (idx create.mint).val) ABI.accDataLenOffset 80 (by omega)
  have mintOwner : accOwner t' (b.slotPtr (idx create.mint).val) = splTokenProgId := by
    refine Eq.trans (readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx => ?_)
      (info.2.2.2.2.1.trans mintOwned)
    have h1 := hx.1
    have h2 := hx.2
    exact untouched x (by omega) (by omega) (by omega) (headerClean x (by omega) (by omega))
  have mintLen : t'.readU64 (b.slotPtr (idx create.mint).val + ABI.accDataLenOffset) = 82 := by
    refine (readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx => ?_).trans
      (info.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat mintSize))
    unfold inSpan at hx
    exact untouched x (by omega) (by omega) (by omega) (headerClean x (by omega) (by omega))
  have mintByte : t'.mem (AccountView.dataPtr (b.slotPtr (idx create.mint).val) + 45) = 1 := by
    have at45 : (AccountView.dataPtr (b.slotPtr (idx create.mint).val) + 45).toNat =
        (b.slotPtr (idx create.mint).val).toNat + 88 + 45 := by
      rw [SplTokenSpecs.ptr_add 45 45 (by omega), dataAt]
    refine (untouched _ (by omega) (by omega) (by omega) (dataClean _ (by omega) (by omega))).trans
      ((info.2.2.2.2.2.2.2.2.2 45 (by omega)).trans can.mintReady)
  have blank (n : Nat) (hn : n < 165) :
      t'.mem (AccountView.dataPtr (b.slotPtr (idx create.address.account).val) + UInt64.ofNat n) = 0 :=
    R.zeroed _ (by
      have kData := dataPtr_toNat_of_lt (a := b.slotPtr (idx create.address.account).val) (by omega)
      have e165 : (165 : UInt64).toNat = 165 := rfl
      have at_ : (AccountView.dataPtr (b.slotPtr (idx create.address.account).val) + UInt64.ofNat n).toNat =
          (AccountView.dataPtr (b.slotPtr (idx create.address.account).val)).toNat + n :=
        u64_add_ofNat_toNat_noWrap (by omega)
      unfold inSpanNat
      omega)
  have funded : rentExemptMinBalance t'.rent 165 ≤
      (t'.readU64 (b.slotPtr (idx create.address.account).val + ABI.accLamportsOffset)).toNat := by
    have rentT : t'.rent = r.rent := same.rent
    have e165 : (165 : UInt64).toNat = 165 := rfl
    rw [e165] at priced
    rw [rentT, ← priced, R.targetLamports, UInt64.toNat_add, topUp_toNat, Nat.mod_eq_of_lt]
    · exact Nat.le_max_right ..
    · rw [← topUp_toNat]
      exact R.noOverflow
  have ready_ : Initializable t' (b.slotPtr (idx create.address.account).val) (b.slotPtr (idx create.mint).val) :=
    ⟨R.owner.trans (ready.slot K).1 |>.trans can.tokenProgram, R.length,
      R.zeroed _ (by
        have kData := dataPtr_toNat_of_lt (a := b.slotPtr (idx create.address.account).val) (by omega)
        have e165 : (165 : UInt64).toNat = 165 := rfl
        have at108 := SplTokenSpecs.ptr_add (b := AccountView.dataPtr
          (b.slotPtr (idx create.address.account).val)) 108 108 (by omega)
        unfold inSpanNat
        omega),
      mintOwner, mintLen, mintByte, fun native => can.plain ((readyT.slot M).1.symm.trans native),
      fun n hn => by
        rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, u64_add_assoc, ← UInt64.ofNat_add]
        exact blank _ (by omega),
      funded⟩
  have mintRec : OwnRecord t' (b.slotPtr (idx create.mint).val) := by
    refine (OwnRecord.of_bundle b M).of_header readyT.lens (by omega) fun x from_ to_ header => ?_
    rcases header with low | high
    · refine readyT.keys x (.inr ⟨(idx create.mint).val, (txAccSpecs_length c ms sg).symm ▸ (idx create.mint).isLt, ?_⟩)
      rw [ite_eq_right (by simp [show (b.specs[(idx create.mint).val]'_).isDup = false from b.hNonDup _ M])]
      unfold inSpanNat
      exact ⟨from_, low⟩
    · exact untouched x (by omega) (by omega) (by omega) (headerClean x (by omega) (by omega))
  have growth := same.grown
  obtain ⟨done, init⟩ := initialize_works (owner := AccountView.keyPtr (b.slotPtr (idx create.authority).val))
    readyT K ((readyT.slot K).1.trans can.tokenProgram)
    (k := idx create.address.account) (m := idx create.mint)
    ⟨T, Nat.le_trans (Nat.le_of_eq empty) (Nat.zero_le _), fun _ => ⟨can.writable.2, can.unused.2.2⟩, nofun⟩
    ⟨M, by
          rw [mintSize]
          decide, nofun, nofun⟩ mintRec (fun h => mintNew (by
      have keys := (readyT.slot T).1.trans (h.trans (readyT.slot M).1.symm)
      have owners : (b.acct (idx create.address.account)).owner = (b.acct (idx create.mint)).owner := by
        rw [show b.acct (idx create.address.account) = b.acct (idx create.mint) from congrArg c.acctOrEmpty h]
      have system : (b.acct (idx create.address.account)).owner = systemProgId := can.unused.1
      rw [system, mintOwned] at owners
      exact absurd owners (by decide))) (by omega) (same.handler.trans handler ▸ policy) ready_
    (by omega) (by omega) (by omega)
  refine ⟨done, ?_⟩
  -- What the step reads before the seeds.
  have kept (i : ι) := b.hdr_unchanged_of_inDirtyDataSlots memory (full i)
  have keyNow (i : ι) : accKey s (b.slotPtr (idx i).val) = b.key (idx i) :=
    (b.slot_hdr_info_of_unchanged (full i) (kept i)).1
  have program := classic_ok ((keyNow create.tokenProgram).trans can.tokenProgram)
  have notNative := plain_ok (s := s) (mint := b.slotPtr (idx create.mint).val) fun native =>
    can.plain ((keyNow create.mint).symm.trans native)
  unfold CreateTokenCall.run
  have need (t : SvmState) : SolanaM.require true Err.missingRequiredSignature t = .ok () t := rfl
  have made : allocateRentExempt (b.slotPtr (idx create.system).val) (b.slotPtr (idx create.payer).val)
      (b.slotPtr (idx create.address.account).val) (AccountView.keyPtr (b.slotPtr (idx create.tokenProgram).val)) 165
      (by decide) (s.stackSp - 160) w = .ok () t' := by
    unfold allocateRentExempt
    rw [CheckedDispatch.bind_ok read]
    exact allocate
  exact (CheckedDispatch.bind_ok flag).trans ((CheckedDispatch.bind_ok (need s)).trans
    ((CheckedDispatch.bind_ok program).trans ((CheckedDispatch.bind_ok notNative).trans
      ((CheckedDispatch.bind_ok write).trans ((CheckedDispatch.bind_ok made).trans init)))))

end CreateTokenCall
end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreateCall."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreateTokenCall."
