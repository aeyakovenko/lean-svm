import LeanSVM.Verify.AskHandlerCall

/-!
# What a successful instruction of an `AskHandler` did (`lean-svm#191`)

`AskHandler.Statement`, for a call that the program does not sign.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.AskHandler

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CpiInvokeAuto (MetaEntry SignedCpiCallSpec CpiInvokeSpec)
open LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslSplForward

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Each of the records written after the call holds its own writes. -/
private theorem read_written {n : Nat} {bounds : AgaveTxBounds c ms sg ix} :
    ∀ (m : Nat) (idx : Fin m → Fin ms.length) (fs : Fin m → Contract.Words) (s : SvmState),
      (∀ i, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (idx i) = true) →
      (∀ i j, i ≠ j → (idx i).val ≠ (idx j).val) →
      (∀ i, Contract.Fits ((canonical (ix := ix) (sg := sg) bounds pid).acct (idx i)).data.size (fs i)) →
      ∀ (i : Fin m) (ba : ByteArray),
        ba.size = ((canonical (ix := ix) (sg := sg) bounds pid).acct (idx i)).data.size →
        readByteArray s ((canonical (ix := ix) (sg := sg) bounds pid).dataPtr (idx i)) ba.size = ba →
        readByteArray (writeWordsN m (fun i => (canonical (ix := ix) (sg := sg) bounds pid).dataPtr (idx i)) fs s)
          ((canonical (ix := ix) (sg := sg) bounds pid).dataPtr (idx i)) ba.size =
            DslLifecycle.applyWordsBytes ba (fs i)
  | 0, _, _, _, _, _, _, i, _, _, _ => i.elim0
  | m + 1, idx, fs, s, full, apart, fits, i, ba, size, held => by
    let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
    have data (j : Fin (m + 1)) : (b.dataPtr (idx j)).toNat = (b.slotPtr (idx j).val).toNat + 88 ∧
        (b.slotPtr (idx j).val).toNat + 88 + (b.acct (idx j)).data.size + 10240 < 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ (b.slotPtr (idx j).val).toNat := by
      have info := b.slot_info (full j)
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have fit : (b.slotPtr (idx j).val).toNat + 88 + (b.acct (idx j)).data.size + 10240 < 2 ^ 64 := by
        have := info.2.1
        omega
      refine ⟨u64_add_toNat_noWrap (a := b.slotPtr (idx j).val) (b := 88) ?_, fit, info.1⟩
      change (b.slotPtr (idx j).val).toNat + 88 < 2 ^ 64
      omega
    /- A write to one record leaves the data of another. -/
    have other (j j' : Fin (m + 1)) (ne : (idx j).val ≠ (idx j').val) (u v : SvmState)
        (wrote : MemStackOr u v (dirtyData b [idx j'])) :
        ∀ k, k < (b.acct (idx j)).data.size →
          v.mem (b.dataPtr (idx j) + UInt64.ofNat k) = u.mem (b.dataPtr (idx j) + UInt64.ofNat k) := by
      intro k small
      obtain ⟨at_, fit, high⟩ := data j
      have at' := data j'
      have addr : (b.dataPtr (idx j) + UInt64.ofNat k).toNat = (b.slotPtr (idx j).val).toNat + 88 + k := by
        have nat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), at_, nat]
      refine wrote _ (fun h => h.elim (fun low => ?_) ?_)
      · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
      rintro ⟨d, listed, nd, inside⟩
      obtain rfl : d = idx j' := Fin.ext (by simpa using listed)
      have lo : (b.dataPtr (idx j')).toNat ≤ (b.dataPtr (idx j) + UInt64.ofNat k).toNat := inside.1
      have hi : (b.dataPtr (idx j) + UInt64.ofNat k).toNat < (b.dataPtr (idx j')).toNat +
          ((b.acct (idx j')).data.size + ABI.maxPermittedDataIncrease.toNat) := inside.2
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have dup (x : Fin (m + 1)) : ((txAccSpecs c ms sg)[(idx x).val]'(by
          rw [txAccSpecs_length]
          exact (idx x).isLt)).isDup = false := by
        simpa [b, canonical] using full x
      have one := at'.2.1
      have this := inSlotFull_disjoint_of_ne c ms sg ix pid bounds (idx j').isLt (idx j).isLt (Ne.symm ne)
        (dup j') (dup j) (x := b.dataPtr (idx j) + UInt64.ofNat k)
      refine this ?_ ?_
      · change (b.slotPtr (idx j).val).toNat ≤ _ ∧ _ < (b.slotPtr (idx j).val).toNat +
          (88 + (b.acct (idx j)).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega
      · change (b.slotPtr (idx j').val).toNat ≤ _ ∧ _ < (b.slotPtr (idx j').val).toNat +
          (88 + (b.acct (idx j')).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega
    have same (u v : SvmState) (p : Ptr) (l : Nat)
        (mem : ∀ k, k < l → v.mem (p + UInt64.ofNat k) = u.mem (p + UInt64.ofNat k)) :
        readByteArray v p l = readByteArray u p l := by
      unfold readByteArray
      exact congrArg _ (congrArg _ (funext fun k => mem k.val k.isLt))
    have step := DslPostStage.writeWords_memStackOr (b := b) s (full 0) (fits 0)
    change readByteArray (writeWordsN m (fun i => b.dataPtr (idx i.succ)) (fun i => fs i.succ)
      (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0))) (b.dataPtr (idx i)) ba.size = _
    refine Fin.cases ?_ (fun j => ?_) i ba size held
    · intro ba size held
      have rest := DslPostStage.writeWordsN_memStackOr (b := b) (fun i => idx i.succ) (fun i => fs i.succ)
        (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0)) (fun i => full i.succ) (fun i => fits i.succ)
      have kept : readByteArray (writeWordsN m (fun i => b.dataPtr (idx i.succ)) (fun i => fs i.succ)
          (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0))) (b.dataPtr (idx 0)) ba.size =
            readByteArray (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0)) (b.dataPtr (idx 0)) ba.size := by
        refine same _ _ _ _ (fun k small => ?_)
        refine rest _ (fun h => h.elim (fun low => ?_) ?_)
        · obtain ⟨at_, fit, high⟩ := data 0
          have : k < (b.acct (idx 0)).data.size := by
            change ba.size = (b.acct (idx 0)).data.size at size
            omega
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          have nat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by omega), at_, nat] at low
          omega
        rintro ⟨d, listed, nd, inside⟩
        obtain ⟨e, member, eq⟩ := List.mem_map.mp listed
        obtain rfl : e = d := Fin.ext eq
        obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
        have one : MemStackOr s { s with mem := (fun x =>
            if x = b.dataPtr (idx 0) + UInt64.ofNat k then s.mem x + 1 else s.mem x) }
              (fun x => x = b.dataPtr (idx 0) + UInt64.ofNat k) := fun x out => by
          change (if x = _ then _ else _) = _
          rw [ite_eq_right (fun is => out (Or.inr is))]
        have : ¬ dirtyData b [idx j.succ] (b.dataPtr (idx 0) + UInt64.ofNat k) := by
          intro inside'
          have changed := other 0 j.succ (apart 0 j.succ (Fin.succ_ne_zero j).symm) s
            { s with mem := fun x => if x = b.dataPtr (idx 0) + UInt64.ofNat k then s.mem x + 1 else s.mem x }
            (fun x out => one x fun h => h.elim (fun low => out (Or.inl low))
              (fun is => out (Or.inr (is ▸ inside')))) k (by
              change ba.size = (b.acct (idx 0)).data.size at size
              change k < (b.acct (idx 0)).data.size
              omega)
          change (if _ = _ then _ else _) = _ at changed
          rw [ite_eq_left rfl] at changed
          exact absurd changed (by
            generalize s.mem (b.dataPtr (idx 0) + UInt64.ofNat k) = v
            revert v
            decide)
        exact this ⟨idx j.succ, by simp, nd, inside⟩
      rw [kept]
      have small : (b.dataPtr (idx 0)).toNat + ba.size < 2 ^ 64 := by
        obtain ⟨at_, fit, -⟩ := data 0
        change ba.size = (b.acct (idx 0)).data.size at size
        omega
      exact DslCreateRecord.writeWords_read (fs 0) s ba small (size ▸ fits 0) held
    · intro ba size held
      refine read_written (n := n) (bounds := bounds) m (fun i => idx i.succ) (fun i => fs i.succ)
        (Contract.writeWords (b.dataPtr (idx 0)) s (fs 0)) (fun i => full i.succ)
        (fun i j ne => apart _ _ (fun is => ne (Fin.succ_inj.mp is))) (fun i => fits i.succ) j ba size ?_
      refine Eq.trans (same _ _ _ _ (fun k small => ?_)) held
      exact other j.succ 0 (apart _ _ (Fin.succ_ne_zero j)) _ _ step k (by
        change ba.size = (b.acct (idx j.succ)).data.size at size
        omega)

variable {k m n : Nat} {len : UInt64} {α β γ δ : Type}

/-- `run` after the writes before the call. -/
def rest {ι : Type} (h : AskHandler k m ι len α β γ δ) (a : α) (slot : UInt64) (b : β)
    (p : Query.Cursor ι) : SolanaM Unit := do
  let self ← pubkeyEq (AccountView.keyPtr (p.slot h.call.progSlot)) p.pid
  SolanaM.require (!self) Err.incorrectProgramId
  h.call.toAfter a slot b p
  let g ← (VerifiedHandler.guardedRead h.answerSpecs h.errAlias [] (h.answer a b)).run p
  let d ← (h.settle a slot b g).run
  emitTargets m h.replyTargets (fun i => h.replies i a slot b g d) p (h.event a slot b g d).emit

/-- The `Handler` whose step after the writes is the rest of `run`, and which logs one line more. -/
def whole {ι : Type} (h : AskHandler k m ι len α β γ δ) : Handler k ι len α β :=
  { h.toHandler with after := fun a slot b p => rest h a slot b p }

/-- `whole`, with all the checks of the read inside `read`, so that a theorem about it speaks of `distinct` too. -/
private def inside {ι : Type} (h : AskHandler k m ι len α β γ δ) : Handler k ι len α β :=
  { targets := h.targets, specs := [], errAlias := h.errAlias, compute := h.compute, fields := h.fields,
    read := VerifiedHandler.guardedRead h.specs h.errAlias h.distinct h.read,
    event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩, after := fun a slot b p => rest h a slot b p }

private theorem wordStores_bind (p : Ptr) (d : SolanaM Unit) (f : Unit → SolanaM Unit) :
    ∀ ws : Contract.Words, wordStores p ws (d >>= f) = wordStores p ws d >>= f
  | [] => rfl
  | (off, v) :: ws => by
    simp only [wordStores, wordStores_bind p d f ws, bind_assoc]

private theorem wordStoresN_bind (d : SolanaM Unit) (f : Unit → SolanaM Unit) :
    ∀ (q : Nat) (ps : Fin q → Ptr) (fs : Fin q → Contract.Words),
      wordStoresN q ps fs (d >>= f) = wordStoresN q ps fs d >>= f
  | 0, _, _ => rfl
  | q + 1, ps, fs => by
    simp only [wordStoresN]
    rw [wordStoresN_bind d f q, wordStores_bind]

theorem run_whole {ι : Type} (h : AskHandler k m ι len α β γ δ) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : (whole h).run clock p = h.run clock p >>= fun _ => (⟨0, 0, 0, 0, 0⟩ : Event).emit := by
  have tail (a : α) (slot : UInt64) (b : β) :
      emitTargets k h.targets (fun i => h.fields i a slot b) p
          (rest h a slot b p >>= fun _ => (⟨0, 0, 0, 0, 0⟩ : Event).emit) =
        emitTargets k h.targets (fun i => h.fields i a slot b) p (rest h a slot b p) >>=
          fun _ => (⟨0, 0, 0, 0, 0⟩ : Event).emit := by
    rw [emitTargets_valid, emitTargets_valid]
    exact wordStoresN_bind _ _ _ _ _
  unfold Handler.run AskHandler.run
  simp only [bind_assoc]
  refine bind_congr fun _ => bind_congr fun a => bind_congr fun slot => bind_congr fun b => ?_
  exact tail a slot b

private theorem writeWords_calls (p : Ptr) : ∀ (ws : Contract.Words) (s : SvmState),
    (Contract.writeWords p s ws).cpiCalls = s.cpiCalls
  | [], _ => rfl
  | f :: ws, s => writeWords_calls p ws (s.writeU64 (p + f.1) f.2)

private theorem writeWordsN_calls : ∀ (q : Nat) (ps : Fin q → Ptr) (fs : Fin q → Contract.Words) (s : SvmState),
    (writeWordsN q ps fs s).cpiCalls = s.cpiCalls
  | 0, _, _, _ => rfl
  | q + 1, _, _, _ => (writeWordsN_calls q _ _ _).trans (writeWords_calls _ _ _)

/-- A writable account is read from its record. -/
private theorem commit_record (bounds : AgaveTxBounds c ms sg ix) (t : SvmState) {j : Fin ms.length}
    (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true) {key : Pubkey}
    (keyIs : (canonical (ix := ix) (sg := sg) bounds pid).key j = key)
    (writable : metaIsWritable ms key = true) :
    (commitIx c ms sg t).accts key = some (readChainAcctFromSlot t key
      ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val) (c.acctOrEmpty key).executable) := by
  refine commitIx_slot (c := c) (ms := ms) (sg := sg) t key writable _ (fun i hi ikey inodup => ?_)
  have nodup : ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false := by
    simpa [canonical] using full
  have one : i = j.val := Classical.byContradiction fun ne =>
    absurd (ikey.trans keyIs.symm) (txAccSpecs_nonDup_key_ne c ms sg hi j.isLt ne inodup nodup)
  subst one
  rfl

/-- The writes before the call keep the owner and the size of an account. -/
private theorem owner_size_kept (bounds : AgaveTxBounds c ms sg ix) {before : SvmState} {dirty : List (Fin ms.length)}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty)) {j : Fin ms.length}
    (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true) {key : Pubkey}
    (keyIs : (canonical (ix := ix) (sg := sg) bounds pid).key j = key) (writable : metaIsWritable ms key = true) :
    ((commitIx c ms sg before).acctOrEmpty key).owner = (c.acctOrEmpty key).owner ∧
      ((commitIx c ms sg before).acctOrEmpty key).data.size = (c.acctOrEmpty key).data.size := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  obtain ⟨-, owner, len, -, -⟩ := b.slot_hdr_info_of_unchanged full (b.hdr_unchanged_of_inDirtyDataSlots memory full)
  have same : b.acct j = c.acctOrEmpty key := congrArg c.acctOrEmpty keyIs
  have small : (b.acct j).data.size < 2 ^ 64 := by
    have := (b.slot_info full).2.1
    omega
  rw [same] at owner len small
  have get := commit_record bounds before full keyIs writable
  have is : (commitIx c ms sg before).acctOrEmpty key = readChainAcctFromSlot before key (b.slotPtr j.val)
      (c.acctOrEmpty key).executable := by
    unfold Chain.acctOrEmpty at get ⊢
    rw [get]
  rw [is]
  refine ⟨owner, ?_⟩
  change (readByteArray before _ (before.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat).size = _
  rw [readByteArray_size, len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

/-- The writes after the call, on a state `t` in which the written records still have their size. -/
private theorem replied_of_writes (bounds : AgaveTxBounds c ms sg ix) (t : SvmState) (q : Nat)
    (idx : Fin q → Fin ms.length) (fs : Fin q → Contract.Words) (keys : Fin q → Pubkey)
    (keyIs : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).key (idx i) = keys i)
    (full : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (idx i) = true)
    (apart : ∀ i j, i ≠ j → keys i ≠ keys j) (writable : ∀ i, metaIsWritable ms (keys i) = true)
    (owned : ∀ i, ((commitIx c ms sg t).acctOrEmpty (keys i)).owner = pid)
    (size : ∀ i, ((commitIx c ms sg t).acctOrEmpty (keys i)).data.size =
      ((canonical (ix := ix) (sg := sg) bounds pid).acct (idx i)).data.size)
    (fits : ∀ i, Contract.Fits ((canonical (ix := ix) (sg := sg) bounds pid).acct (idx i)).data.size (fs i)) :
    Replied c (commitIx c ms sg t)
      (commitIx c ms sg
        (writeWordsN q (fun i => (canonical (ix := ix) (sg := sg) bounds pid).dataPtr (idx i)) fs t))
      pid (List.ofFn fun i => (keys i, fs i)) := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let last := writeWordsN q (fun i => b.dataPtr (idx i)) fs t
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have vals : ∀ i j, i ≠ j → (idx i).val ≠ (idx j).val := fun i j ne same => apart i j ne
    ((keyIs i).symm.trans ((congrArg b.key (Fin.ext same)).trans (keyIs j)))
  have wrote := DslPostStage.writeWordsN_memStackOr (b := b) idx fs t full fits
  have slotOf (j : Fin ms.length) (nd : b.nonDup j = true) : ACC_MEM_LO.toNat ≤ (b.slotPtr j.val).toNat ∧
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 < 2 ^ 64 := by
    have info := b.slot_info nd
    exact ⟨info.1, by
      have := info.2.1
      omega⟩
  have dataAt (j : Fin ms.length) (nd : b.nonDup j = true) :
      (b.dataPtr j).toNat = (b.slotPtr j.val).toNat + 88 := by
    have := (slotOf j nd).2
    exact u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := 88) (by
      change (b.slotPtr j.val).toNat + 88 < 2 ^ 64
      omega)
  /- Outside the data of the written records nothing changes. -/
  have kept (x : Ptr) (high : ACC_MEM_LO.toNat ≤ x.toNat)
      (out : ∀ i, x.toNat < (b.slotPtr (idx i).val).toNat + 88 ∨
        (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size + 10240 ≤ x.toNat) :
      last.mem x = t.mem x := by
    refine wrote x (fun h => h.elim (fun low => by omega) ?_)
    rintro ⟨d, listed, nd, inside⟩
    obtain ⟨e, member, eq⟩ := List.mem_map.mp listed
    obtain rfl : e = d := Fin.ext eq
    obtain ⟨i, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    have lo : (b.dataPtr (idx i)).toNat ≤ x.toNat := inside.1
    have top : x.toNat < (b.dataPtr (idx i)).toNat +
        ((b.acct (idx i)).data.size + ABI.maxPermittedDataIncrease.toNat) := inside.2
    have := dataAt (idx i) (full i)
    have := out i
    omega
  /- A record that is not written is outside of the data of the written ones, as far as it may have grown. -/
  have other (j : Fin ms.length) (nd : b.nonDup j = true) (i : Fin q) (ne : (idx i).val ≠ j.val) (x : Ptr)
      (lo : (b.slotPtr j.val).toNat ≤ x.toNat)
      (top : x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240) :
      x.toNat < (b.slotPtr (idx i).val).toNat + 88 ∨
        (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size + 10240 ≤ x.toNat := by
    have dup (e : Fin ms.length) (full_ : b.nonDup e = true) :
        ((txAccSpecs c ms sg)[e.val]'((txAccSpecs_length c ms sg).symm ▸ e.isLt)).isDup = false := by
      simpa [b, canonical] using full_
    have apart_ := inSlotFull_disjoint_of_ne c ms sg ix pid bounds (idx i).isLt j.isLt ne (dup _ (full i))
      (dup j nd) (x := x) (by
        change (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat +
          (88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega)
    change ¬ ((b.slotPtr (idx i).val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr (idx i).val).toNat +
      (88 + (b.acct (idx i)).data.size + ABI.maxPermittedDataIncrease.toNat)) at apart_
    omega
  have field (j : Fin ms.length) (nd : b.nonDup j = true) (off w : UInt64) (le : off.toNat + w.toNat ≤ 88)
      (x : Ptr) (inside : inSpan (b.slotPtr j.val + off) w x) : last.mem x = t.mem x := by
    have fit := slotOf j nd
    have at_ := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := off) (by omega)
    unfold inSpan at inside
    refine kept x (by omega) (fun i => ?_)
    by_cases same : (idx i).val = j.val
    · rw [same]
      omega
    exact other j nd i same x (by omega) (by omega)
  refine ⟨fun p member => ?_, fun p member a get => ?_, fun key out bound => ?_, rfl⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact owned i
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    have before := commit_record bounds t (full i) (keyIs i) (writable i)
    have after := commit_record bounds last (full i) (keyIs i) (writable i)
    obtain rfl : a = readChainAcctFromSlot t (keys i) (b.slotPtr (idx i).val) (c.acctOrEmpty (keys i)).executable :=
      Option.some.inj (get.symm.trans before)
    refine after.trans (congrArg some ?_)
    have fit := slotOf (idx i) (full i)
    have hdr : SpanValid (b.slotPtr (idx i).val) 88 := by
      refine ⟨Nat.le_trans hi fit.1, ?_⟩
      change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
      omega
    have frame : MemStackOr t last (fun x => ¬ ((b.slotPtr (idx i).val).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr (idx i).val).toNat + 88)) := fun x outside => by
      have inside : (b.slotPtr (idx i).val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr (idx i).val).toNat + 88 :=
        Classical.byContradiction fun no => outside (Or.inr no)
      refine field (idx i) (full i) 0 88 (by decide) x ?_
      unfold inSpan
      rw [u64_add_0]
      exact ⟨inside.1, inside.2⟩
    have disjoint (off w : UInt64) (le : off.toNat + w.toNat ≤ 88) :
        ∀ x, inSpan (b.slotPtr (idx i).val + off) w x →
          ¬ ¬ ((b.slotPtr (idx i).val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr (idx i).val).toNat + 88) := by
      intro x inside no
      have at_ := u64_add_toNat_noWrap (a := b.slotPtr (idx i).val) (b := off) (by omega)
      unfold inSpan at inside
      exact no (by omega)
    have owner : readPubkey last (AccountView.ownerPtr (b.slotPtr (idx i).val)) =
        readPubkey t (AccountView.ownerPtr (b.slotPtr (idx i).val)) :=
      frame.readPubkey_outside hdr (off := ABI.accOwnerOffset) (by decide) (disjoint _ _ (by decide))
    have lamports : last.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) =
        t.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) :=
      frame.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (disjoint _ _ (by decide))
    have len : last.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset) =
        t.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset) :=
      frame.readU64_outside hdr (off := ABI.accDataLenOffset) (by decide) (disjoint _ _ (by decide))
    have now : (t.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset)).toNat = (b.acct (idx i)).data.size := by
      have held := size i
      unfold Chain.acctOrEmpty at held
      rw [before] at held
      change (readByteArray t _ _).size = _ at held
      rwa [readByteArray_size] at held
    have data := read_written (bounds := bounds) (n := 0) q idx fs t full vals fits i
      (readByteArray t (b.dataPtr (idx i)) (b.acct (idx i)).data.size) (readByteArray_size _ _ _)
      (by rw [readByteArray_size])
    rw [readByteArray_size] at data
    unfold readChainAcctFromSlot
    simp only [b] at owner lamports len now data ⊢
    simp only [owner, lamports, len, now]
    congr 1
    refine data.trans ?_
    unfold afterWrites
    rw [DslLifecycle.contract_words_apply_data]
    rfl
  · have keysOf : (List.ofFn fun i => (keys i, fs i)).map Prod.fst = List.ofFn keys := by
      rw [List.map_ofFn]
      rfl
    cases writes : metaIsWritable ms key with
    | false =>
      have same (u : SvmState) : (commitIx c ms sg u).accts key = c.accts key := by
        rcases commitIx_accts_cases c ms sg u key with same | ⟨_, _, _, w, _⟩
        · exact same
        · rw [writes] at w
          cases w
      unfold Chain.acctOrEmpty
      rw [same, same]
    | true =>
      obtain ⟨j, hj, keyJ, nodup, _⟩ := commitTx_writable_slot c ms sg t writes
      have nd : b.nonDup ⟨j, hj⟩ = true := by simp [b, canonical, nodup]
      have keyB : b.key ⟨j, hj⟩ = key := keyJ
      have one := commit_record bounds t nd keyB writes
      have two := commit_record bounds last nd keyB writes
      have now : (t.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat ≤ (b.acct ⟨j, hj⟩).data.size + 10240 := by
        have held := bound
        unfold Chain.acctOrEmpty at held
        rw [one] at held
        change (readByteArray t _ _).size ≤ (c.acctOrEmpty key).data.size + 10240 at held
        rw [readByteArray_size] at held
        rwa [show b.acct ⟨j, hj⟩ = c.acctOrEmpty key from congrArg c.acctOrEmpty keyB]
      have same : readChainAcctFromSlot last key (b.slotPtr j) (c.acctOrEmpty key).executable =
          readChainAcctFromSlot t key (b.slotPtr j) (c.acctOrEmpty key).executable := by
        have fit : (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + 10240 < 2 ^ 64 :=
          (slotOf ⟨j, hj⟩ nd).2
        have high : ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := (slotOf ⟨j, hj⟩ nd).1
        refine HandlerCpiWriteback.readChainAcctFromSlot_eq_of_mem (by omega) (fun x lo top => ?_)
        refine kept x (by omega) (fun i => other ⟨j, hj⟩ nd i (fun eq => out ?_) x lo (by
          change x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + 10240
          omega))
        rw [keysOf, List.mem_ofFn]
        refine ⟨i, ?_⟩
        rw [← keyIs i, ← keyB]
        exact congrArg b.key (Fin.ext eq)
      unfold Chain.acctOrEmpty
      rw [one, two, same]

/-- `Statement` holds. -/
theorem ran (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) : Statement h := by
  intro c c' ms sg ix pid dupErr calls cpi bounds fits checked success
  obtain ⟨st, post, own, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, run,
    committed, recorded⟩ := success
  obtain ⟨count, distinct⟩ := VerifiedHandler2.prefixTrailing_of_ok dupErr bounds same fits run
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have full : ∀ j : Fin n, distinct.slots.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  let cursor : Query.Cursor (Fin n) := trailingCursor distinct.slots (prefixIndex n count) n
  have route (R : Query.Cursor (Fin n) → UInt64 → SolanaM Unit) :
      withPrefixTrailing n ACC_MEM_LO dupErr (fun cur => getClockSlot >>= fun t => R cur t) st =
        R cursor st.slot w := by
    rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count full]
    exact CheckedDispatch.bind_ok clock.run
  have first : (h st.slot).run (pure st.slot) cursor w = .ok () post :=
    (route (fun cur t => (h t).run (pure t) cur)).symm.trans run
  have logged : ∃ l, ((⟨0, 0, 0, 0, 0⟩ : Event).emit) post = .ok () { post with logs := l } := ⟨_, rfl⟩
  obtain ⟨l, logged⟩ := logged
  have again : Handler.entry (fun t => whole (h t)) getClockSlot dupErr ACC_MEM_LO st =
      .ok () { post with logs := l } := by
    refine (route (fun cur t => (whole (h t)).run (pure t) cur)).trans ?_
    change (whole (h st.slot)).run (pure st.slot) cursor w = _
    rw [run_whole]
    exact (CheckedDispatch.bind_ok first).trans logged
  have logs : ∀ q, (commitIx c ms sg { post with logs := l }).accts q = (commitIx c ms sg post).accts q := fun q =>
    congrFun (Handler.commitIxAcctsGo_logs ms (txAccSpecs c ms sg) post l 0 ms _ _) q
  have rerun : RanWith cpi (Handler.entry (fun t => whole (h t)) getClockSlot dupErr) c ms sg ix pid
      (commitIx c ms sg { post with logs := l }) calls :=
    ⟨st, _, own, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, again, rfl,
      recorded⟩
  have rerun' : RanWith cpi (Handler.entry (fun t => inside (h t)) getClockSlot dupErr) c ms sg ix pid
      (commitIx c ms sg { post with logs := l }) calls := rerun
  have safe : (whole (h c.slot)).toUpdateN.Safe := checked.safe
  have bound : (whole (h c.slot)).toUpdateN.Bounded := checked.bounded
  obtain ⟨_, v, new, b, before, done, saw, sat, read, computed, apart, at_, memory, low, clockSlot, silent, nested,
    pinned, by_, rights, slots, wrote, stepped, agree, slotKept, made, handler, writes_, held, is, unique⟩ :=
    Handler.ran_with (fun t => whole (h t)) safe bound bounds rerun fits
  obtain ⟨_, v', _, _, _, _, _, -, read', -⟩ :=
    Handler.ran_with (fun t => inside (h t)) (show (inside (h c.slot)).toUpdateN.Safe from checked.safe)
      (show (inside (h c.slot)).toUpdateN.Bounded from by
        intro x long
        exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => checked.bounded x long⟩⟩)
      bounds rerun' fits
  subst is
  let H := h c.slot
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let p : Query.Cursor (Fin n) := trailingCursor b idx n
  let x := trailingInputs c ms sg ix pid idx n
  have inner : (VerifiedHandler.guardedRead H.specs H.errAlias H.distinct H.read).eval x = .ok v' := read'
  obtain ⟨-, apartKeys, -⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ _).mp inner
  have sized : Handler.WellSized H.call := checked.sized
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => (at_ j).1
  change rest H v c.slot new p before = .ok () done at stepped
  unfold rest at stepped
  obtain ⟨self, s1, selfRun, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  obtain ⟨selfIs, same1⟩ := (pubkeyEq_ok_iff ..).mp selfRun
  rw [same1] at stepped
  obtain ⟨_, s2, notSelf, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  obtain ⟨checkSelf, same2⟩ := (require_ok_iff ..).mp notSelf
  rw [same2] at stepped
  obtain ⟨_, after, called, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  obtain ⟨g, s3, answered_, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  obtain ⟨d, s4, settled, stepped⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  rw [emitTargets_valid] at stepped
  have stored := wordStoresN_ok_tail stepped
  -- the instruction is as long as `len`
  have long : len.toNat ≤ ix.size := by
    have enough := first
    unfold AskHandler.run at enough
    obtain ⟨_, _, enough, -⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp enough
    have le := of_decide_eq_true ((require_ok_iff ..).mp enough).1
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at le
    exact distinct.slots.ixSlice_len_toNat ▸ le
  have dirtyOk : ∀ i ∈ slotsListN k fun j => idx (H.targets j), Touched bounds pid n i := by
    intro i member
    obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    refine ⟨full _, (H.targets j).isLt, ?_⟩
    rw [(at_ _).2]
    exact writes_ j
  have count_ : n ≤ ms.length := count
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have preKept : KeptAfterCall bounds pid n before := kept_of_writes bounds dirtyOk memory
  have preDecodes := decode_after_call (l := len.toNat) bounds preKept idx full long count
  have program : x.key H.call.progSlot ≠ pid := by
    have own_ : readPubkey before p.pid = pid := preDecodes.key .program trivial
    have prog : readPubkey before (AccountView.keyPtr (p.slot H.call.progSlot)) = x.key H.call.progSlot :=
      (preDecodes.key (.account H.call.progSlot) trivial).trans rfl
    intro equal
    have : self = true := selfIs.trans (decide_eq_true (prog.trans (equal.trans own_.symm)))
    rw [this] at checkSelf
    exact absurd checkSelf (by decide)
  obtain ⟨afterKept, left⟩ := after_call (dirty := slotsListN k fun j => idx (H.targets j)) sized bounds count unique
    dirtyOk (checked.unsigned v c.slot new) memory low rights held called
  let c₂ := commitIx c ms sg after
  let y := trailingInputs c₂ ms sg ix pid idx n
  have decodes := decode_after_call (l := len.toNat) bounds afterKept idx full long count
  rw [(VerifiedHandler.guardedRead H.answerSpecs H.errAlias [] (H.answer v new)).valid decodes
    (checked.answerBounded v new y long)] at answered_
  change Query.result after ((VerifiedHandler.guardedRead H.answerSpecs H.errAlias [] (H.answer v new)).eval y) =
    .ok g s3 at answered_
  cases answer : (VerifiedHandler.guardedRead H.answerSpecs H.errAlias [] (H.answer v new)).eval y with
  | error e =>
    rw [answer] at answered_
    cases answered_
  | ok got =>
    rw [answer] at answered_
    cases answered_
    obtain ⟨answerSat, -, answerRead⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ _).mp answer
    rw [Scalar.valid] at settled
    cases settle : (H.settle v c.slot new g).eval with
    | error e =>
      rw [settle] at settled
      cases settled
    | ok done_ =>
      rw [settle] at settled
      cases settled
      have acct : ∀ i : Fin n, b.acct (idx i) = x.acct i := fun _ => rfl
      obtain ⟨replyApart, replyEach⟩ := checked.replySafe x y v new g d rfl rfl rfl sat apartKeys read
        computed answerSat answerRead settle
      -- the call was not given the written accounts, so they are as before it
      have still : ∀ i, (c₂.acctOrEmpty (x.key (H.replyTargets i))).owner = pid ∧
          (c₂.acctOrEmpty (x.key (H.replyTargets i))).data.size = (x.acct (H.replyTargets i)).data.size := fun i => by
        obtain ⟨writable, owned, -, free⟩ := replyEach i
        obtain ⟨_, _, _, -, -, untouched, -⟩ := left
        have kept := owner_size_kept bounds memory (full (H.replyTargets i)) (at_ (H.replyTargets i)).2 writable
        have same : c₂.acctOrEmpty (x.key (H.replyTargets i)) =
            (commitIx c ms sg before).acctOrEmpty (x.key (H.replyTargets i)) := by
          unfold Chain.acctOrEmpty
          rw [untouched _ free]
        rw [same]
        exact ⟨kept.1.trans owned, kept.2⟩
      have replied := replied_of_writes bounds after m (fun i => idx (H.replyTargets i))
        (fun i => (H.replies i v c.slot new g d).words) (fun i => y.key (H.replyTargets i))
        (fun i => (at_ (H.replyTargets i)).2) (fun i => full _) replyApart (fun i => (replyEach i).1)
        (fun i => (still i).1) (fun i => (still i).2) (fun i => (replyEach i).2.2.1)
      let last := writeWordsN m (fun i => b.dataPtr (idx (H.replyTargets i)))
        (fun i => (H.replies i v c.slot new g d).words) after
      change (H.event v c.slot new g d).emit last = .ok () done at stored
      have quiet := (KeepsAccounts.log64 _ _ _ _ _ _ _ _ stored).1
      have finalLogs : ∃ l, done = { last with logs := l } := by
        cases stored
        exact ⟨_, rfl⟩
      have agreeLast : ∀ key, c'.accts key = (commitIx c ms sg last).accts key := by
        intro key
        obtain ⟨l', eq⟩ := finalLogs
        rw [committed, ← logs key, agree key, eq]
        exact congrFun (Handler.commitIxAcctsGo_logs ms (txAccSpecs c ms sg) last l' 0 ms _ _) key
      have final : Replied c (commitIx c ms sg after) c' pid
          (List.ofFn fun i => (y.key (H.replyTargets i), (H.replies i v c.slot new g d).words)) := by
        refine ⟨replied.owned, fun p member a get => (agreeLast _).trans (replied.written p member a get),
          fun key out bound => ?_, by
            rw [committed]
            rfl⟩
        refine Eq.trans ?_ (replied.others key out bound)
        unfold Chain.acctOrEmpty
        rw [agreeLast]
      have madeCalls : calls = after.cpiCalls := by
        exact made.trans (quiet.trans (writeWordsN_calls ..))
      have room : STACK_MEM_LO.toNat + H.call.ixReserve.toNat +
          (CallSigner.optReserve (CallSigner.ofSeeds (H.call.signer v c.slot new))).toNat + H.call.reserve.toNat ≤
            before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        rw [low, CallSigner.optReserve_ofSeeds]
        exact ⟨sized.room v c.slot new, by decide⟩
      have run_ := called
      unfold BoundCpiSpecExt.toAfter at run_
      obtain ⟨calledOk, but_, -⟩ := Handler.called_from (c' := commitIx c ms sg after) H.call sized.ixAligned
        sized.aligned (sized.ixFits v c.slot new) (sized.sized v c.slot new)
        (fun max is => sized.passedFits max is v c.slot new) b count (fun j => full j) room memory bounds wrote
        silent (fun _ => rfl) rfl run_
      refine ⟨count, v, new, commitIx c ms sg before, commitIx c ms sg after, g, d, sat, read,
        computed, wrote, madeCalls ▸ calledOk, program, handler ▸ left,
        answerSat, answerRead, settle, final⟩

end LeanSVM.Verify.AskHandler

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AskHandler."
