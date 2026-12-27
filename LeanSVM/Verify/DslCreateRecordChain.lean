import LeanSVM.Verify.DslCreateRecordSlots
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.QueryDecode
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCreateRecordChain

The accounts after a successful `createRecord`, between two instructions of a transaction (`commitIx`).
`createRecordEffect` is the declared result, and `createRecord_commit` proves that every successful run gives
exactly that. Slot geometry comes from `TxSlotBundle`, so a caller proves nothing about CPIs or addresses.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerCpiWriteback
open LeanSVM.Verify.DslLifecycle LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SvmPeel TxCommitFrame

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `space` zero bytes. -/
def zeroData (space : UInt64) : ByteArray := ⟨Array.replicate space.toNat 0⟩

/-- Accounts after creating a record of `space` bytes at `target` for program `pid` and then writing
    the words `fields` into it. `payer` pays only what `target` lacks. Every other account reads the same.
    An account that does not exist reads as an empty one with 0 lamports. -/
def createRecordEffect (c : Chain) (pid payer target : Pubkey) (lamports space : UInt64)
    (fields : Contract.Words) : AccountDb :=
  let old := c.acctOrEmpty target
  let paid := topUp old.lamports lamports
  fun k =>
    if k = target then
      { old with
        owner := pid
        lamports := old.lamports + paid
        data := applyWordsBytes (zeroData space) fields }
    else if k = payer then { c.acctOrEmpty payer with lamports := (c.acctOrEmpty payer).lamports - paid }
    else c.acctOrEmpty k

private theorem zeroData_size (space : UInt64) : (zeroData space).size = space.toNat :=
  Array.size_replicate

private theorem zeroData_byte (space : UInt64) {j : Nat} (hj : j < space.toNat) :
    byteArrayRead (zeroData space) j = 0 := by
  have hj' : j < (zeroData space).size := by rwa [zeroData_size]
  rw [byteArrayRead, dite_eq_left hj']
  exact Array.getElem_replicate ..

private theorem acctOrEmpty_key (c : Chain) (k : Pubkey) : (c.acctOrEmpty k).key = k := by
  unfold Chain.acctOrEmpty
  cases h : c.accts k with
  | none => rfl
  | some a => exact c.keysConsistent k a h

/-! ### Trailing word writes -/

theorem writeWords_outside {p x : Ptr} {n : Nat} (hNW : p.toNat + n < 2 ^ 64)
    (hx : ¬ inSpanNat p n x) : ∀ (fs : Contract.Words) (s : SvmState), Contract.Fits n fs →
      (Contract.writeWords p s fs).mem x = s.mem x
  | [], _, _ => rfl
  | (off, v) :: rest, s, hFit => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hF : off.toNat + 8 ≤ n := hFit _ List.mem_cons_self
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine (writeWords_outside hNW hx rest _ fun _ h => hFit _ (List.mem_cons_of_mem _ h)).trans ?_
    refine mem_writeU64_outside_span _ _ x _ (by omega) fun h => hx ?_
    unfold inSpan at h
    unfold inSpanNat
    omega

theorem writeWords_read {p : Ptr} : ∀ (fs : Contract.Words) (s : SvmState) (ba : ByteArray),
    p.toNat + ba.size < 2 ^ 64 → Contract.Fits ba.size fs → readByteArray s p ba.size = ba →
    readByteArray (Contract.writeWords p s fs) p ba.size = applyWordsBytes ba fs
  | [], _, _, _, _, h => h
  | (off, v) :: rest, s, ba, hNW, hFit, h => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hF : off.toNat + 8 ≤ ba.size := hFit _ List.mem_cons_self
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hSz : (patch ba off.toNat (u64ToLeBytes v)).size = ba.size := patch_size ..
    have hStep : readByteArray (s.writeU64 (p + off) v) p ba.size = patch ba off.toNat (u64ToLeBytes v) := by
      refine readByteArray_patch_one (Nat.le_of_lt hNW) (SvmState.readU64_writeU64_same ..) fun j hj hOut => ?_
      have hJ : (p + UInt64.ofNat j).toNat = p.toNat + j := u64_add_ofNat_toNat_noWrap (by omega)
      rw [mem_writeU64_outside_span _ _ _ _ (by omega) (fun hIn => by
        unfold inSpan at hIn
        omega)]
      exact (byteArrayRead_readByteArray s p ba.size j hj).symm.trans (congrArg (byteArrayRead · j) h)
    have hRec := writeWords_read rest (s.writeU64 (p + off) v) (patch ba off.toNat (u64ToLeBytes v))
      (by omega) (fun _ hm => hSz.symm ▸ hFit _ (List.mem_cons_of_mem _ hm)) (hSz.symm ▸ hStep)
    rw [hSz] at hRec
    exact hRec

private theorem emit_ok {w : Writes} {p : Ptr} {s t : SvmState} (h : w.emit p (pure ()) s = .ok () t) :
    t = Contract.writeWords p s w.words := by
  rw [w.valid] at h
  revert h
  generalize w.words = fs
  induction fs generalizing s with
  | nil => exact fun h => ((pure_ok_iff ..).mp h).2
  | cons f rest ih => exact fun h => ih h

/-- `createRecordEffect` for any new owner and any data. -/
def createAccountEffect (c : Chain) (owner payer target : Pubkey) (lamports : UInt64) (data : ByteArray) :
    AccountDb :=
  let old := c.acctOrEmpty target
  let paid := topUp old.lamports lamports
  fun k =>
    if k = target then { old with owner := owner, lamports := old.lamports + paid, data := data }
    else if k = payer then { c.acctOrEmpty payer with lamports := (c.acctOrEmpty payer).lamports - paid }
    else c.acctOrEmpty k

theorem createRecordEffect_eq (c : Chain) (pid payer target : Pubkey) (lamports space : UInt64)
    (fields : Contract.Words) : createRecordEffect c pid payer target lamports space fields =
      createAccountEffect c pid payer target lamports (applyWordsBytes (zeroData space) fields) := rfl

/-- While only data of accounts and the stack were written, the call records are those of the accounts. -/
theorem records_of_frame (b : TxSlotBundle c ms sg ix pid ms.length) {dirty : List (Fin ms.length)} {s : SvmState}
    (frame : MemStackOr b.sPre s (dirtyData b dirty)) (lens : s.callerSlots = b.sPre.callerSlots)
    {i : Fin ms.length} (hi : b.nonDup i = true) : OwnRecord s (b.slotPtr i) := by
  have bounds := slot_bounds b hi
  refine (OwnRecord.of_bundle b hi).of_header lens (by omega) fun x from_ to_ _ =>
    (b.hdr_unchanged_of_inDirtyDataSlots frame hi x ?_).symm
  have size : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan
  omega

/-- **Chain result of `allocateRecord` and whatever then fills the new account.** `post` differs from the state `t`
after
the allocation only in the data of the new account (`postMem`), which reads as `data`. -/
theorem createAccount_commit_after {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyNested progId hCpi)
    (b : TxSlotBundle c ms sg ix pid ms.length) {S P T : Fin ms.length} (hS : b.nonDup S = true)
    (hP : b.nonDup P = true) (hT : b.nonDup T = true) {lamports space : UInt64} {sig ownerKey : Ptr}
    {owner : Pubkey} {data : ByteArray} {s t post : SvmState}
    {dirty : List (Fin ms.length)} (frame : MemStackOr b.sPre s (dirtyData b dirty))
    (hHand : s.cpiHandler = hCpi)
    (hRoom : 480 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ownerSafe : KeySafe (b.slotPtr P) (b.slotPtr T) ownerKey) (ownerIs : readPubkey s ownerKey = owner)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (hOk : allocateRecord (b.slotPtr S) (b.slotPtr P) (b.slotPtr T) ownerKey lamports space sig s = .ok () t)
    (postMem : ∀ y : Ptr, ACC_MEM_LO.toNat ≤ y.toNat →
      ¬ inSpanNat (AccountView.dataPtr (b.slotPtr T)) space.toNat y → post.mem y = t.mem y)
    (filled : readByteArray post (AccountView.dataPtr (b.slotPtr T)) space.toNat = data) :
    let mid := commitIx c ms sg s
    let effect := createAccountEffect mid owner (b.key P) (b.key T) lamports data
    let paid := topUp (b.acct T).lamports lamports
    (commitIx c ms sg post).acctOrEmpty = effect ∧
      (commitIx c ms sg post).accts (b.key T) = some (effect (b.key T)) ∧
      paid ≤ (b.acct P).lamports ∧ (b.acct T).lamports.toNat + paid.toNat < 2 ^ 64 ∧
      ((b.acct T).owner = systemProgId ∧ (b.acct T).data.size = 0) ∧
      (b.key S = systemProgId ∧ metaIsWritable ms (b.key P) = true ∧ metaIsWritable ms (b.key T) = true ∧
        b.key P ≠ b.key T) ∧ OnlySystemCalls s t ∧ (paid ≠ 0 → (b.acct P).data.size = 0) ∧
      (paid ≠ 0 → (b.acct P).owner = systemProgId) := by
  dsimp only
  have iT := b.slot_info hT
  have iP := b.slot_info hP
  have hBP := slot_bounds b hP
  have hBT := slot_bounds b hT
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have headMem : ∀ {j : Fin ms.length}, b.nonDup j = true → ∀ y : Ptr, (b.slotPtr j).toNat ≤ y.toNat →
      y.toNat < (b.slotPtr j).toNat + 88 → s.mem y = b.sPre.mem y := fun {j} hj y lo hi =>
    frame y fun h => h.elim (fun h' => by
      have := slot_bounds b hj
      omega) (header_kept b j.isLt (b.hNonDup j hj) lo hi)
  have flag : ∀ {j : Fin ms.length}, b.nonDup j = true →
      s.mem (b.slotPtr j + ABI.accIsWritableOffset) ≠ 0 → metaIsWritable ms (b.key j) = true :=
    fun {j} hj h => by
      have hB := slot_bounds b hj
      have h2 := ptr_add (b := b.slotPtr j) ABI.accIsWritableOffset 2 (by omega)
      rw [headMem hj _ (by omega) (by omega)] at h
      exact (b.slot_info hj).2.2.2.2.2.2.2.2.1.mp h
  have keyAt : ∀ {j : Fin ms.length}, b.nonDup j = true → accKey s (b.slotPtr j) = b.key j :=
    fun {j} hj => by
      have hB := slot_bounds b hj
      have hK := keyPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      refine (readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => ?_).trans
        (b.slot_info hj).2.2.2.1
      unfold inSpan at hy
      exact headMem hj y (by omega) (by omega)
  have hG := (requireCreatable_ok (bind_ok_iff .. |>.mp hOk).choose_spec.choose_spec.1).2
  have hNe : P ≠ T := fun e => hG.2.2.2 (by rw [e])
  have hWP := flag hP hG.2.1
  have hWT := flag hT hG.2.2.1
  have R := allocateRecord_ok hPol hHand hRoom { layout_of_slots b hS hP hT hNe with ownerSafe }
    (records_of_frame b frame lens hP) (records_of_frame b frame lens hT) hOk
  have hApart := slots_apart b hNe hP hT
  have hSp := UInt64.le_iff_toNat_le.mp R.spaceLe
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hPL := ptr_add (b := b.slotPtr P) ABI.accLamportsOffset 72 (by omega)
  have hTL := ptr_add (b := b.slotPtr T) ABI.accLamportsOffset 72 (by omega)
  have hTD := ptr_add (b := b.slotPtr T) ABI.accDataLenOffset 80 (by omega)
  have hTO := ownerPtr_toNat_of_lt (a := b.slotPtr T) (by omega)
  have hTB := dataPtr_toNat_of_lt (a := b.slotPtr T) (by omega)
  have lam0 : ∀ i, b.nonDup i = true → s.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
      (b.acct i).lamports := fun i hi => by
    have hB := slot_bounds b hi
    have hL := ptr_add (b := b.slotPtr i) ABI.accLamportsOffset 72 (by omega)
    refine (readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => ?_).trans
      (b.slot_info hi).2.2.2.2.2.1
    unfold inSpan at hy
    exact headMem hi y (by omega) (by omega)
  have hOwner0 : (b.acct T).owner = systemProgId := by
    have hB := slot_bounds b hT
    refine ((readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => ?_).trans
      (b.slot_info hT).2.2.2.2.1).symm.trans R.wasSystem
    unfold inSpan at hy
    exact headMem hT y (by omega) (by omega)
  have hData0 : (b.acct T).data.size = 0 := by
    have hB := slot_bounds b hT
    have hL : UInt64.ofNat (b.acct T).data.size = 0 :=
      ((readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => by
        unfold inSpan at hy
        exact headMem hT y (by omega) (by omega)).trans (b.slot_info hT).2.2.2.2.2.2.1).symm.trans R.wasEmpty
    have hN := congrArg UInt64.toNat hL
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
    exact hN
  have lamT : post.readU64 (b.slotPtr T + ABI.accLamportsOffset) =
      (b.acct T).lamports +
        topUp (b.acct T).lamports lamports := by
    rw [readU64_eq_of_memEqRange (s1 := post) (s2 := t) (by omega) (fun y hy => postMem y (by
          unfold inSpan at hy
          omega) fun h => by
      unfold inSpan at hy
      unfold inSpanNat at h
      omega)]
    rw [R.targetLamports, lam0 T hT]
  have lamP : post.readU64 (b.slotPtr P + ABI.accLamportsOffset) =
      (b.acct P).lamports -
        topUp (b.acct T).lamports lamports := by
    rw [readU64_eq_of_memEqRange (s1 := post) (s2 := t) (by omega) (fun y hy => postMem y (by
          unfold inSpan at hy
          omega) fun h => by
      unfold inSpan at hy
      unfold inSpanNat at h
      omega)]
    rw [R.payerLamports, lam0 P hP, lam0 T hT]
  have hFunds := R.funded
  have hOver := R.noOverflow
  rw [lam0 T hT, lam0 P hP] at hFunds
  rw [lam0 T hT] at hOver
  have heldT : ((commitIx c ms sg s).acctOrEmpty (b.key T)).lamports = (b.acct T).lamports := by
    have at_ := commit_slot c ms sg s T.isLt (b.hNonDup _ hT) hWT
    change (commitIx c ms sg s).accts (b.key T) = _ at at_
    unfold Chain.acctOrEmpty
    rw [at_]
    exact lam0 T hT
  have written : ∀ k, metaIsWritable ms k = true → (commitIx c ms sg post).accts k =
      some (createAccountEffect (commitIx c ms sg s) owner (b.key P) (b.key T) lamports data k) := fun k hw => by
    unfold createAccountEffect
    obtain ⟨j, hj, hkj, hnd, hC⟩ := commitIx_writable_slot c ms sg post hw
    rw [hC]
    subst hkj
    by_cases hJT : j = T.val
    · subst hJT
      have hK : ms[T.val].key = b.key T := rfl
      have before : (commitIx c ms sg s).acctOrEmpty (b.key T) = readChainAcctFromSlot s (b.key T) (b.slotPtr T)
          (c.acctOrEmpty (b.key T)).executable := by
        have at_ := commit_slot c ms sg s hj hnd hw
        change (commitIx c ms sg s).accts (b.key T) = _ at at_
        unfold Chain.acctOrEmpty at at_ ⊢
        rw [at_]
        rfl
      have held : (readChainAcctFromSlot s (b.key T) (b.slotPtr T) (c.acctOrEmpty (b.key T)).executable).lamports =
          (b.acct T).lamports := lam0 T hT
      rw [hK, ite_eq_left rfl, before, held]
      have hRead : readChainAcctFromSlot post (b.key T) (b.slotPtr T)
          (c.acctOrEmpty (b.key T)).executable =
          { readChainAcctFromSlot s (b.key T) (b.slotPtr T) (c.acctOrEmpty (b.key T)).executable with
            owner := owner
            lamports := (b.acct T).lamports + topUp (b.acct T).lamports lamports
            data := data } := by
        have eO : readPubkey post (AccountView.ownerPtr (b.slotPtr T)) = owner := by
          refine (readPubkey_eq_of_memEqRange (by omega) fun y hy =>
            postMem y (by
                  unfold inSpan at hy
                  omega) fun h => ?_).trans (R.owner.trans ownerIs)
          unfold inSpan at hy
          unfold inSpanNat at h
          omega
        have eL : post.readU64 (b.slotPtr T + ABI.accDataLenOffset) = space := by
          refine (readU64_eq_of_memEqRange (by omega) fun y hy =>
            postMem y (by
                  unfold inSpan at hy
                  omega) fun h => ?_).trans R.length
          unfold inSpan at hy
          unfold inSpanNat at h
          omega
        unfold readChainAcctFromSlot
        dsimp only
        rw [eO, eL, filled, lamT]
      exact congrArg some hRead
    · have hKT : ms[j].key ≠ b.key T := fun h =>
        txAccSpecs_nonDup_key_ne c ms sg hj T.isLt hJT hnd
          (b.hNonDup _ hT) h
      have hjT := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB hj T.isLt hJT hnd
        (b.hNonDup _ hT)
      have iJ := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
      have hMI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      dsimp only at hjT iJ
      change (b.slotPtr j).toNat + _ + _ + _ ≤ (b.slotPtr T).toNat ∨
        (b.slotPtr T).toNat + _ + (b.acct T).data.size + _ ≤
          (b.slotPtr j).toNat at hjT
      have hBJ : ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := iJ.1
      have hBJ2 : (b.slotPtr j).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size + 10240 < 2 ^ 64 := iJ.2.1
      have hJL := ptr_add (b := b.slotPtr j) ABI.accLamportsOffset 72 (by omega)
      have before : (commitIx c ms sg s).acctOrEmpty ms[j].key = readChainAcctFromSlot s ms[j].key (b.slotPtr j)
          (c.acctOrEmpty ms[j].key).executable := by
        have at_ := commit_slot c ms sg s hj hnd hw
        unfold Chain.acctOrEmpty at at_ ⊢
        rw [at_]
        rfl
      have hLen : b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty ms[j].key).data.size :=
        iJ.2.2.2.2.2.2.1
      have size : (s.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty ms[j].key).data.size := by
        have hL := ptr_add (b := b.slotPtr j) ABI.accDataLenOffset 80 (by omega)
        rw [readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) (fun y hy => by
          unfold inSpan at hy
          exact frame y fun h => h.elim (fun h' => by omega) (header_kept b hj hnd (by omega) (by omega))),
          hLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      -- Everything in slot `j` except, for the payer, its lamports is unchanged.
      have hUn : ∀ y : Ptr, inSpanNat (b.slotPtr j) (88 + (c.acctOrEmpty ms[j].key).data.size) y →
          ¬ inSpan (b.slotPtr P + ABI.accLamportsOffset) 8 y →
          post.mem y = s.mem y := fun y hy hyP => by
        unfold inSpanNat at hy
        refine (postMem y (by omega) fun h => ?_).trans (R.frame y (by omega) fun h => ?_)
        · unfold inSpanNat at h
          omega
        · rcases h with h | h | h | h | h
          · exact hyP h
          · unfold inSpan at h
            omega
          · unfold inSpan at h
            omega
          · unfold inSpanNat at h
            omega
          · unfold inSpanNat at h
            omega
      rw [ite_eq_right hKT]
      by_cases hJP : j = P.val
      · subst hJP
        have hR := read_kept b (k := b.key P) hBP.2 (post := post) (c.acctOrEmpty (b.key P)).executable size hUn
        have hK : ms[P.val].key = b.key P := rfl
        have held : (readChainAcctFromSlot s (b.key P) (b.slotPtr P) (c.acctOrEmpty (b.key P)).executable).lamports =
            (b.acct P).lamports := lam0 P hP
        rw [hK] at before
        rw [ite_eq_left hK, hK, before, held, heldT]
        refine congrArg some (hR.trans ?_)
        rw [lamP]
      · have hKP : ms[j].key ≠ b.key P := fun h =>
          txAccSpecs_nonDup_key_ne c ms sg hj P.isLt hJP hnd
            (b.hNonDup _ hP) h
        have hjP := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB hj P.isLt hJP hnd
          (b.hNonDup _ hP)
        dsimp only at hjP
        change (b.slotPtr j).toNat + _ + _ + _ ≤ (b.slotPtr P).toNat ∨
          (b.slotPtr P).toNat + _ + (b.acct P).data.size + _ ≤
            (b.slotPtr j).toNat at hjP
        have hAll : ∀ y : Ptr, inSpanNat (b.slotPtr j) (88 + (c.acctOrEmpty ms[j].key).data.size) y →
            post.mem y = s.mem y := fun y hy => hUn y hy fun h => by
          unfold inSpanNat at hy
          unfold inSpan at h
          omega
        have hR := read_kept b (k := ms[j].key) hBJ2 (post := post) (c.acctOrEmpty ms[j].key).executable size
          fun y h1 _ => hAll y h1
        have hL : post.readU64 (b.slotPtr j + ABI.accLamportsOffset) =
            s.readU64 (b.slotPtr j + ABI.accLamportsOffset) :=
          readU64_eq_of_memEqRange (by omega) fun y hy => hAll y (by
            unfold inSpan at hy
            unfold inSpanNat
            omega)
        rw [ite_eq_right hKP, before]
        refine congrArg some (hR.trans ?_)
        rw [hL]
        rfl
  refine ⟨funext fun k => ?_, written _ hWT, UInt64.le_iff_toNat_le.mpr hFunds, hOver,
    ⟨hOwner0, hData0⟩, ⟨(keyAt hS).symm.trans hG.1, hWP, hWT, fun h => hG.2.2.2 ((keyAt hP).trans (h.trans
      (keyAt hT).symm))⟩, R.calls, fun short => ?_, fun short => ?_⟩
  by_cases hw : metaIsWritable ms k = true
  · unfold Chain.acctOrEmpty
    rw [written k hw]
  · have hKT : k ≠ b.key T := fun h => hw (h ▸ hWT)
    have hKP : k ≠ b.key P := fun h => hw (h ▸ hWP)
    unfold createAccountEffect
    dsimp only
    rw [ite_eq_right hKT, ite_eq_right hKP]
    unfold Chain.acctOrEmpty
    rw [commitIx_readOnly_eq c ms sg post (Bool.eq_false_iff.mpr hw), commitIx_readOnly_eq c ms sg s
      (Bool.eq_false_iff.mpr hw)]
  · have hB := slot_bounds b hP
    have hPD := ptr_add (b := b.slotPtr P) ABI.accDataLenOffset 80 (by omega)
    have hL : UInt64.ofNat (b.acct P).data.size = 0 := by
      refine ((readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => by
        unfold inSpan at hy
        exact headMem hP y (by omega) (by omega)).trans (b.slot_info hP).2.2.2.2.2.2.1).symm.trans
        (R.payerEmpty ?_)
      rw [lam0 T hT]
      exact short
    have hN := congrArg UInt64.toNat hL
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
    exact hN
  · have hB := slot_bounds b hP
    have hPO := ownerPtr_toNat_of_lt (a := b.slotPtr P) (by omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine ((b.slot_info hP).2.2.2.2.1.symm.trans (readPubkey_eq_of_memEqRange (s2 := s) (by omega) fun y hy => by
      unfold inSpan at hy
      exact (headMem hP y (by omega) (by omega)).symm)).trans (R.payerSystem ?_)
    rw [lam0 T hT]
    exact short

/-- **Chain result of `createRecord`.** Before it, the handler may have written the data of the accounts `dirty`.
    `mid` is the chain with those writes. After every successful run the accounts read exactly as
    `createRecordEffect` on `mid`, and the record exists. The next two facts say that its lamport arithmetic is
    exact: `payer` had what it paid, and the target's sum does not wrap. The rest is what the step checked:
    before, the target belonged to the System program and had no data. The first slot is the System program,
    and `payer` and target are writable and differ. `lens` says that the runtime's records of the accounts are those of the
    input, as after any writes of the handler.

    It creates a record at the account in slot `T`. It does not say which address that is: nothing here
    relates `b.key T` to the seeds. That needs a separate check before the step.

    An address that holds a record of the program, also one with 0 lamports, is refused. After a record was
    closed and removed, the address is free again.

    About other programs it assumes only `CpiPolicyNested`, so they may make calls themselves. It assumes
    nothing about the state's `linkedCalleeProgs`.

    `acctOrEmpty` does not tell a missing account from an empty one. If the transaction lists another
    writable account that does not exist, `commitIx` stores an empty entry for it until the end of the
    transaction. `createRecord_others` (`DslCreateRecordFacts`) says that nothing remains of it then.

    This is the state between two instructions, where accounts with 0 lamports still exist. A record with
    0 lamports is removed at the end of the transaction. The handler that takes `lamports` from the rent rule
    excludes that.

    Every call that it made was to the System program. -/
theorem createRecord_commit_after {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyNested progId hCpi)
    (b : TxSlotBundle c ms sg ix pid ms.length) {S P T : Fin ms.length} (hS : b.nonDup S = true)
    (hP : b.nonDup P = true) (hT : b.nonDup T = true) {lamports space : UInt64} {sig : Ptr}
    {fields : Writes}
    {fits : ∀ w ∈ fields.words, w.1.toNat + 8 ≤ space.toNat} {s post : SvmState}
    {dirty : List (Fin ms.length)} (frame : MemStackOr b.sPre s (dirtyData b dirty))
    (hHand : s.cpiHandler = hCpi)
    (hRoom : 480 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (hOk : createRecord (b.slotPtr S) (b.slotPtr P) (b.slotPtr T) b.progIdPtr lamports space sig
      fields fits s = .ok () post) :
    let mid := commitIx c ms sg s
    let effect := createRecordEffect mid pid (b.key P) (b.key T) lamports space fields.words
    let paid := topUp (b.acct T).lamports lamports
    (commitIx c ms sg post).acctOrEmpty = effect ∧
      (commitIx c ms sg post).accts (b.key T) = some (effect (b.key T)) ∧
      paid ≤ (b.acct P).lamports ∧ (b.acct T).lamports.toNat + paid.toNat < 2 ^ 64 ∧
      ((b.acct T).owner = systemProgId ∧ (b.acct T).data.size = 0) ∧
      (b.key S = systemProgId ∧ metaIsWritable ms (b.key P) = true ∧ metaIsWritable ms (b.key T) = true ∧
        b.key P ≠ b.key T) ∧ OnlySystemCalls s post ∧ (paid ≠ 0 → (b.acct P).data.size = 0) ∧
      (paid ≠ 0 → (b.acct P).owner = systemProgId) := by
  obtain ⟨_, t, hOk, hEmit⟩ := (bind_ok_iff ..).mp hOk
  have hPost := emit_ok hEmit
  have hFit : Contract.Fits space.toNat fields.words := fits
  dsimp only
  clear hEmit
  revert hFit hPost
  generalize fields.words = fields
  intro hPost hFit
  have hBP := slot_bounds b hP
  have hBT := slot_bounds b hT
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hNe : P ≠ T := fun e =>
    (requireCreatable_ok (bind_ok_iff .. |>.mp hOk).choose_spec.choose_spec.1).2.2.2.2 (by rw [e])
  have R := allocateRecord_ok hPol hHand hRoom (layout_of_slots b hS hP hT hNe)
    (records_of_frame b frame lens hP) (records_of_frame b frame lens hT) hOk
  have hOwnKey : readPubkey s b.progIdPtr = pid := by
    have hPid := b.disj_progId hP
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine (readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => ?_).trans b.lift_progId
    unfold inSpan at hy
    exact frame y fun h => h.elim (fun h' => by omega) (program_kept b (by omega))
  have hSp := UInt64.le_iff_toNat_le.mp R.spaceLe
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hTB := dataPtr_toNat_of_lt (a := b.slotPtr T) (by omega)
  have postMem : ∀ y : Ptr, ¬ inSpanNat (AccountView.dataPtr (b.slotPtr T))
      space.toNat y → post.mem y = t.mem y := fun y hy => by
    rw [hPost]
    exact writeWords_outside (by omega) hy fields t hFit
  have filled : readByteArray post (AccountView.dataPtr (b.slotPtr T)) space.toNat =
      applyWordsBytes (zeroData space) fields := by
    have hZ : readByteArray t (AccountView.dataPtr (b.slotPtr T)) (zeroData space).size = zeroData space :=
      readByteArray_eq_of_bytes rfl fun n hn => by
        rw [zeroData_size] at hn
        have hA : (AccountView.dataPtr (b.slotPtr T) + UInt64.ofNat n).toNat =
            (AccountView.dataPtr (b.slotPtr T)).toNat + n :=
          u64_add_ofNat_toNat_noWrap (by omega)
        exact (R.zeroed _ ⟨by omega, by omega⟩).trans (zeroData_byte _ hn).symm
    have hW := writeWords_read fields t (zeroData space)
      (by
        rw [zeroData_size]
        omega)
      (by rwa [zeroData_size]) hZ
    rwa [zeroData_size, ← hPost] at hW
  have done := createAccount_commit_after hPol b hS hP hT frame hHand hRoom
    (layout_of_slots b hS hP hT hNe).ownerSafe hOwnKey lens hOk (fun y _ => postMem y) filled
  obtain ⟨all, there, funded, noWrap, was, checked, calls, empty, wallet⟩ := done
  exact ⟨all, there, funded, noWrap, was, checked, fun call made => calls call (by
    rwa [hPost, CallRecord.writeWords_cpiCalls] at made), empty, wallet⟩

/-- `createRecord_commit_after` when nothing was written before: the effect is on `c` itself. -/
theorem createRecord_commit {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyNested progId hCpi)
    (b : TxSlotBundle c ms sg ix pid ms.length) {S P T : Fin ms.length} (hS : b.nonDup S = true)
    (hP : b.nonDup P = true) (hT : b.nonDup T = true) {lamports space : UInt64} {sig : Ptr}
    {fields : Writes}
    {fits : ∀ w ∈ fields.words, w.1.toNat + 8 ≤ space.toNat} {s post : SvmState}
    (frame : MemStackOr b.sPre s (fun _ => False))
    (hHand : s.cpiHandler = hCpi)
    (hRoom : 480 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (hOk : createRecord (b.slotPtr S) (b.slotPtr P) (b.slotPtr T) b.progIdPtr lamports space sig
      fields fits s = .ok () post) :
    let effect := createRecordEffect c pid (b.key P) (b.key T) lamports space fields.words
    let paid := topUp (b.acct T).lamports lamports
    (commitIx c ms sg post).acctOrEmpty = effect ∧
      (commitIx c ms sg post).accts (b.key T) = some (effect (b.key T)) ∧
      paid ≤ (b.acct P).lamports ∧ (b.acct T).lamports.toNat + paid.toNat < 2 ^ 64 ∧
      ((b.acct T).owner = systemProgId ∧ (b.acct T).data.size = 0) ∧
      (b.key S = systemProgId ∧ metaIsWritable ms (b.key P) = true ∧ metaIsWritable ms (b.key T) = true ∧
        b.key P ≠ b.key T) := by
  have untouched : (commitIx c ms sg s).acctOrEmpty = c.acctOrEmpty := funext fun k => by
    by_cases hw : metaIsWritable ms k = true
    · obtain ⟨j, hj, same, hnd, at_⟩ := commitIx_writable_slot c ms sg s hw
      subst same
      have at_' := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
      have kept : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = b.sPre.mem x := fun x hx =>
        frame x fun h => h.elim (fun h' => absurd h' (Nat.not_lt.mpr hx)) id
      have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have lo : ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := at_'.1
      have hi : (b.slotPtr j).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size + 10240 < 2 ^ 64 := at_'.2.1
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL := ptr_add (b := b.slotPtr j) ABI.accLamportsOffset 72 (by omega)
      have lam : s.readU64 (b.slotPtr j + ABI.accLamportsOffset) = (c.acctOrEmpty ms[j].key).lamports :=
        (readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx => kept x (by
          unfold inSpan at hx
          omega)).trans at_'.2.2.2.2.2.1
      have read := read_unchanged b hj hnd (post := s) fun x _ h2 _ => kept x (by omega)
      rw [lam] at read
      unfold Chain.acctOrEmpty at read ⊢
      rw [at_]
      exact read
    · unfold Chain.acctOrEmpty
      rw [commitIx_readOnly_eq c ms sg s (Bool.eq_false_iff.mpr hw)]
  have done := createRecord_commit_after hPol b hS hP hT (dirty := [])
    (fun x hx => frame x fun h => hx (h.imp id False.elim)) hHand hRoom lens hOk
  have same : createRecordEffect (commitIx c ms sg s) pid (b.key P) (b.key T) lamports space fields.words =
      createRecordEffect c pid (b.key P) (b.key T) lamports space fields.words := by
    unfold createRecordEffect
    rw [untouched]
  dsimp only at done ⊢
  rw [same] at done
  obtain ⟨all, record, funded, noWrap, was, checked, -⟩ := done
  exact ⟨all, record, funded, noWrap, was, checked⟩

/-- What the effect says about the record: owner, contents, size, and at least `lamports`. -/
theorem createRecordEffect_target (c : Chain) (pid payer target : Pubkey) (lamports space : UInt64)
    (fields : Contract.Words) :
    let a := createRecordEffect c pid payer target lamports space fields target
    a.owner = pid ∧ a.data = applyWordsBytes (zeroData space) fields ∧ a.data.size = space.toNat ∧
      a.lamports.toNat = max (c.acctOrEmpty target).lamports.toNat lamports.toNat := by
  have hMax := topUp_toNat (c.acctOrEmpty target).lamports lamports
  have hB1 := (c.acctOrEmpty target).lamports.toNat_lt
  have hB2 := lamports.toNat_lt
  have hEq : createRecordEffect c pid payer target lamports space fields target =
      { c.acctOrEmpty target with
        owner := pid
        lamports := (c.acctOrEmpty target).lamports + topUp (c.acctOrEmpty target).lamports lamports
        data := applyWordsBytes (zeroData space) fields } := by
    unfold createRecordEffect
    exact ite_eq_left rfl
  dsimp only
  rw [hEq]
  refine ⟨rfl, rfl, (applyWordsBytes_size ..).trans (zeroData_size space), ?_⟩
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), hMax]

end LeanSVM.Verify.DslCreateRecord

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCreateRecord."
