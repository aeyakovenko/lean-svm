import LeanSVM.Verify.HandlerGuard

/-!
# Closing an account (`lean-svm#199`)

After a close the address holds nothing: 0 lamports, no data, owned by the System program. `released` is this
effect on the account database, `closedState` the memory that `Query.Close.release` leaves, and `encode_close`
says that the second is the first.

A `Contract` never changes an owner or a length. It still describes a close at the end of the transaction, where an
account with 0 lamports is gone. `ValidatesTo` adds what is there before that, right after the instruction.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerContract
open TxCommitFrame TxForward

namespace Contract

/-- `db` with the account `key` given back to the System program, without data. -/
def released (key : Pubkey) (db : AccountDb) : AccountDb := fun k =>
  if k = key then { db k with owner := Pubkey.zero, data := ByteArray.empty } else db k

@[simp] theorem released_other {key k : Pubkey} (db : AccountDb) (ne : k ≠ key) : released key db k = db k :=
  ite_eq_right ne

@[simp] theorem released_lamports (key k : Pubkey) (db : AccountDb) :
    (released key db k).lamports = (db k).lamports := by
  unfold released
  split
  all_goals rfl

/-- Memory after a close: all lamports of `target` moved to `dest`, whose balance is now `total`, and `target` has
    length 0 and the System program as its owner. -/
def closedState (target dest : AccountView) (total : UInt64) (w : SvmState) : SvmState :=
  writePubkey (((w.writeU64 (dest + ABI.accLamportsOffset) total).writeU64 (target + ABI.accLamportsOffset) 0).writeU64
    (target + ABI.accDataLenOffset) 0) (target + ABI.accOwnerOffset) Pubkey.zero

/-- `Validates` with the account database `after` right after the instruction, before accounts with 0 lamports are
    removed. `Validates` is the case in which `after` is what the contract computes. -/
inductive ValidatesTo (a : Contract) (after : AccountDb) (pda : Pubkey → Pubkey → Prop) (s : Scope) (c : Chain) :
    SvmStep Unit → Prop where
  | ok {t : SvmState} : a.Enabled pda s c.acctOrEmpty → Encodes c s after t → ValidatesTo a after pda s c (.ok () t)
  | err {e : UInt64} {t : SvmState} : ¬ a.Enabled pda s c.acctOrEmpty → ValidatesTo a after pda s c (.err e t)

theorem validatesTo_apply {a : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope} {c : Chain} {r : SvmStep Unit} :
    a.ValidatesTo (a.apply c.acctOrEmpty) pda s c r ↔ a.Validates pda s c r :=
  ⟨fun v => by
    cases v with
    | ok en bytes => exact .ok en bytes
    | err no => exact .err no, fun v => by
    cases v with
    | ok en bytes => exact .ok en bytes
    | err no => exact .err no⟩

theorem ValidatesTo.success {a : Contract} {after : AccountDb} {pda : Pubkey → Pubkey → Prop} {s : Scope} {c : Chain}
    {r : SvmStep Unit} (v : a.ValidatesTo after pda s c r) (enabled : a.Enabled pda s c.acctOrEmpty) :
    ∃ t, r = .ok () t ∧ Encodes c s after t := by
  cases v with
  | ok _ bytes => exact ⟨_, rfl, bytes⟩
  | err h => exact absurd enabled h

/-- Two databases that the end of the transaction makes equal: they differ only where both balances are 0. -/
def SameLive (after result : AccountDb) : Prop :=
  ∀ k, after k = result k ∨ (after k).lamports = 0 ∧ (result k).lamports = 0

theorem SameLive.released {key : Pubkey} {db : AccountDb} (empty : (db key).lamports = 0) :
    SameLive (released key db) db := fun k => by
  by_cases eq : k = key
  · subst eq
    exact .inr ⟨(released_lamports k k db).trans empty, empty⟩
  · exact .inl (released_other db eq)

variable {a : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope} {c : Chain} {after : AccountDb}

/-- What the transaction leaves is what the contract says, also when `after` differs from it on empty accounts. -/
theorem commit_eq_to {t : SvmState} (same : SameLive after (a.apply c.acctOrEmpty)) (bytes : Encodes c s after t) :
    (commitTx c s.metas s.signers t).accts = a.commit s c := by
  funext k
  cases w : metaIsWritable s.metas k with
  | false => simpa [commit, w] using commitTx_readOnly_eq c s.metas s.signers t w
  | true =>
    obtain ⟨j, hj, rfl, nd, eq⟩ := commitTx_writable_slot c s.metas s.signers t w
    dsimp only at eq
    rw [bytes j hj w nd] at eq
    simp only [commit, w, ite_true]
    rcases same s.metas[j].key with live | ⟨zero, zero'⟩
    · rw [eq, live]
    · rw [eq]
      simp only [zero, zero', BEq.rfl, ite_true]

theorem ValidatesTo.refines {prog : Ptr → SolanaM Unit} {ix : ByteArray}
    (same : a.Enabled pda s c.acctOrEmpty → SameLive after (a.apply c.acctOrEmpty))
    (v : a.ValidatesTo after pda s c (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program))) :
    a.Outcome pda s c (succeeded (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program)))
      (executeChainTxn c s.program prog s.metas s.signers ix).accts := by
  dsimp only [executeChainTxn]
  generalize prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program) = result at v ⊢
  cases v with
  | ok en bytes => exact ⟨iff_of_true rfl en, commit_eq_to (same en) bytes⟩
  | err h => exact ⟨iff_of_false Bool.false_ne_true h, rfl⟩

/-- No account is longer afterwards than before, so its slot has room for it. -/
def NoLonger (after before : AccountDb) : Prop := ∀ k, (after k).data.size ≤ (before k).data.size

theorem NoLonger.released {key : Pubkey} {db before : AccountDb} (kept : NoLonger db before) :
    NoLonger (Contract.released key db) before := fun k => by
  by_cases eq : k = key
  · subst eq
    simp only [Contract.released, ↓reduceIte]
    exact Nat.zero_le _
  · rw [released_other db eq]
    exact kept k

/-- `Verified` with the account database `after` right after the instruction. -/
structure VerifiedTo (a : Contract) (after : AccountDb) (pda : Pubkey → Pubkey → Prop) (s : Scope) (c : Chain)
    (st : SvmState) (prog : SolanaM Unit) (W : Ptr → Prop) (view : SvmState → Prop) : Prop where
  valid : a.ValidatesTo after pda s c (prog st)
  forward : a.Enabled pda s c.acctOrEmpty → TxExecution W prog st (fun _ t => view t)

variable {ix : ByteArray}

private theorem not_in_lam {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {q r : Fin s.metas.length} (hq : b.nonDup q = true) (hr : b.nonDup r = true) {x : Ptr}
    (inQ : (b.slotPtr q).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr q).toNat + 88 + (b.acct q).data.size + ABI.maxPermittedDataIncrease.toNat)
    (off : q = r → x.toNat < (b.slotPtr q).toNat + 72 ∨ (b.slotPtr q).toNat + 80 ≤ x.toNat) :
    ¬ inSpan (b.slotPtr r + ABI.accLamportsOffset) 8 x := by
  have h72 := (lamports_bound (s := s) hr).1
  intro hx
  unfold inSpan at hx
  rw [h72] at hx
  change _ ≤ x.toNat ∧ x.toNat < _ + 8 at hx
  by_cases eq : q = r
  · have h := off eq
    subst eq
    omega
  · have disj := slotDisjoint eq hq hr
    unfold SlotDisjoint at disj
    omega

/-- Generalized close lamport-drain encoding theorem: lifts ANY intermediate `Encodes c s db1 t1`
    whose data lengths are unchanged across the two lamport writes `dest += lam`, `target := 0`. -/
theorem encode_lamports_close {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {i j : Fin s.metas.length} {db1 : AccountDb} {t1 post : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (neKey : b.key i ≠ b.key j)
    (enc1 : Encodes c s db1 t1)
    (hLenUnch : ∀ q : Fin s.metas.length,
      (canonical b.hB s.program).nonDup q = true →
      t1.readU64 ((canonical b.hB s.program).slotPtr q + ABI.accDataLenOffset) =
        UInt64.ofNat ((canonical b.hB s.program).acct q).data.size)
    (done : post.mem = ((t1.writeU64 (b.slotPtr j + ABI.accLamportsOffset)
      ((db1 (b.key j)).lamports + (db1 (b.key i)).lamports)).writeU64
      (b.slotPtr i + ABI.accLamportsOffset) 0).mem) :
    Encodes c s
      ((transfer (b.key i) (b.key j) (db1 (b.key i)).lamports).apply db1) post := by
  let all := canonical b.hB s.program
  have neFin : i ≠ j := fun h => neKey (congrArg b.key h)
  have allNdI : all.nonDup i = true := by simp [all, canonical, b.hNonDup i hi]
  have allNdJ : all.nonDup j = true := by simp [all, canonical, b.hNonDup j hj]
  have limI := (lamports_bound (s := s) hi).2
  have limJ := (lamports_bound (s := s) hj).2
  have agree (x) (ni : ¬ inSpan (b.slotPtr i + ABI.accLamportsOffset) 8 x)
      (nj : ¬ inSpan (b.slotPtr j + ABI.accLamportsOffset) 8 x) : post.mem x = t1.mem x := by
    rw [done, mem_writeU64_outside_span _ _ _ _ limI ni, mem_writeU64_outside_span _ _ _ _ limJ nj]
  intro qIdx hq _ wr full
  let q : Fin s.metas.length := ⟨qIdx, hq⟩
  have nd : all.nonDup q = true := by simp [all, canonical, q, full]
  have infoQ := (all.slot_info nd).2.1
  have eq1 : readChainAcctFromSlot t1 (all.key q) (all.slotPtr q) (all.acct q).executable =
      db1 (all.key q) := enc1 qIdx hq wr full
  have len1 : t1.readU64 (all.slotPtr q + ABI.accDataLenOffset) = UInt64.ofNat (all.acct q).data.size :=
    hLenUnch q nd
  have rangeEq (base w : UInt64) (disj : base.toNat + w.toNat ≤ 72 ∨ 80 ≤ base.toNat)
      (fit : base.toNat + w.toNat ≤ 88 + (all.acct q).data.size + ABI.maxPermittedDataIncrease.toNat) :
      memEqRange post.mem t1.mem (all.slotPtr q + base) w := by
    intro x hx
    unfold inSpan at hx
    rw [u64_add_toNat_noWrap (by omega)] at hx
    exact agree x (not_in_lam (s := s) nd allNdI ⟨by omega, by omega⟩ fun _ => by omega)
      (not_in_lam (s := s) nd allNdJ ⟨by omega, by omega⟩ fun _ => by omega)
  have addBound (base : UInt64) (w : Nat)
      (fit : base.toNat + w ≤ 88 + (all.acct q).data.size + ABI.maxPermittedDataIncrease.toNat) :
      (all.slotPtr q + base).toNat + w ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have ownerEq := readPubkey_eq_of_memEqRange
    (addBound ABI.accOwnerOffset 32 (by change 40 + 32 ≤ _
                                        omega))
    (rangeEq ABI.accOwnerOffset 32 (.inl (by decide)) (by change 40 + 32 ≤ _
                                                          omega))
  have lenEq := readU64_eq_of_memEqRange
    (addBound ABI.accDataLenOffset 8 (by change 80 + 8 ≤ _
                                         omega))
    (rangeEq ABI.accDataLenOffset 8 (.inr (by decide)) (by change 80 + 8 ≤ _
                                                           omega))
  have dataEq : readByteArray post (all.slotPtr q + ABI.accDataOffset)
      (post.readU64 (all.slotPtr q + ABI.accDataLenOffset)).toNat =
      readByteArray t1 (all.slotPtr q + ABI.accDataOffset)
      (t1.readU64 (all.slotPtr q + ABI.accDataLenOffset)).toNat := by
    rw [lenEq, len1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
    have hD : (all.slotPtr q + ABI.accDataOffset).toNat = (all.slotPtr q).toNat + 88 :=
      u64_add_toNat_noWrap (by change _ + 88 < _
                               omega)
    have h88 : (all.slotPtr q + ABI.accDataOffset + UInt64.ofNat k).toNat = (all.slotPtr q).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hD]
    exact agree _ (not_in_lam (s := s) nd allNdI ⟨by omega, by omega⟩ fun _ => by omega)
      (not_in_lam (s := s) nd allNdJ ⟨by omega, by omega⟩ fun _ => by omega)
  have lamEq : post.readU64 (all.slotPtr q + ABI.accLamportsOffset) =
      ((transfer (b.key i) (b.key j) (db1 (b.key i)).lamports).apply db1 (all.key q)).lamports := by
    by_cases hqi : q = i
    · subst hqi
      change post.readU64 (b.slotPtr q + ABI.accLamportsOffset) = _
      rw [(readU64_eq_of_mem_eq (fun _ _ => congrFun done _)).trans (readU64_writeU64_same' _ _ _)]
      simp [apply, TxSlotBundle.key, TxSlotBundle.accMeta]
    · have neKi : all.key q ≠ b.key i := fun e => hqi (Fin.ext
        (txAccSpecs_nonDup_unique c s.metas s.signers q.isLt i.isLt (all.hNonDup q nd) (b.hNonDup i hi) e))
      by_cases hqj : q = j
      · subst hqj
        have disj := slotDisjoint neFin allNdI nd
        have disjIJ : spansDisjoint (all.slotPtr i + ABI.accLamportsOffset) 8
            (all.slotPtr q + ABI.accLamportsOffset) 8 := by
          unfold spansDisjoint
          unfold SlotDisjoint at disj
          rw [(lamports_bound (s := s) allNdI).1, (lamports_bound (s := s) nd).1]
          change _ + 8 ≤ _ ∨ _ + 8 ≤ _
          omega
        change post.readU64 (b.slotPtr q + ABI.accLamportsOffset) = _
        rw [readU64_eq_of_mem_eq (fun _ _ => congrFun done _),
          readU64_writeU64_disjoint_span _ _ _ _ limI limJ disjIJ, readU64_writeU64_same' _ _ _]
        have hNeKey : s.metas[q.val].key ≠ s.metas[i.val].key := neKi
        simp [apply, hNeKey, TxSlotBundle.key, TxSlotBundle.accMeta]
      · have neKj : all.key q ≠ b.key j := fun e => hqj (Fin.ext
          (txAccSpecs_nonDup_unique c s.metas s.signers q.isLt j.isLt (all.hNonDup q nd) (b.hNonDup j hj) e))
        have rQ : post.readU64 (all.slotPtr q + ABI.accLamportsOffset) =
            t1.readU64 (all.slotPtr q + ABI.accLamportsOffset) :=
          readU64_eq_of_memEqRange (addBound ABI.accLamportsOffset 8 (by change 72 + 8 ≤ _
                                                                         omega))
            fun x hx => by
              unfold inSpan at hx
              rw [(lamports_bound (s := s) nd).1] at hx
              change _ ≤ x.toNat ∧ x.toNat < _ + 8 at hx
              exact agree x (not_in_lam (s := s) nd allNdI ⟨by omega, by omega⟩ fun e => (hqi e).elim)
                (not_in_lam (s := s) nd allNdJ ⟨by omega, by omega⟩ fun e => (hqj e).elim)
        have l1 : t1.readU64 (all.slotPtr q + ABI.accLamportsOffset) = (db1 (all.key q)).lamports :=
          congrArg ChainAcct.lamports eq1
        rw [rQ, l1]
        simp [apply, neKi, neKj]
  have sameFields : readChainAcctFromSlot post (all.key q) (all.slotPtr q) (all.acct q).executable =
      { readChainAcctFromSlot t1 (all.key q) (all.slotPtr q) (all.acct q).executable with
        lamports := post.readU64 (all.slotPtr q + ABI.accLamportsOffset) } := by
    unfold readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
    dsimp only
    rw [ownerEq, dataEq]
  change readChainAcctFromSlot post (all.key q) (all.slotPtr q) (all.acct q).executable =
    ((transfer (b.key i) (b.key j) (db1 (b.key i)).lamports).apply db1 (all.key q))
  rw [sameFields, eq1, lamEq]
  simp only [apply]
  split
  · rfl
  · split
    all_goals rfl

private theorem read_slot_eq {t u : SvmState} {key : Pubkey} {p : Ptr} {size : Nat} {exe : Bool}
    (room : p.toNat + 88 + size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (length : t.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat size)
    (agree : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + size → u.mem x = t.mem x) :
    readChainAcctFromSlot u key p exe = readChainAcctFromSlot t key p exe := by
  have at' (off : UInt64) (w : Nat) (fit : off.toNat + w ≤ 88) : (p + off).toNat = p.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have own : (p + ABI.accOwnerOffset).toNat = p.toNat + 40 := at' ABI.accOwnerOffset 32 (by decide)
  have lam : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := at' ABI.accLamportsOffset 8 (by decide)
  have len : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := at' ABI.accDataLenOffset 8 (by decide)
  have dat : (p + ABI.accDataOffset).toNat = p.toNat + 88 := at' ABI.accDataOffset 0 (by decide)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have sameOwner : readPubkey u (p + ABI.accOwnerOffset) = readPubkey t (p + ABI.accOwnerOffset) :=
    readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact agree x (by omega) (by omega)
  have sameLam : u.readU64 (p + ABI.accLamportsOffset) = t.readU64 (p + ABI.accLamportsOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact agree x (by omega) (by omega)
  have sameLen : u.readU64 (p + ABI.accDataLenOffset) = t.readU64 (p + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact agree x (by omega) (by omega)
  have sameData : readByteArray u (p + ABI.accDataOffset) size = readByteArray t (p + ABI.accDataOffset) size := by
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
    have byte : (p + ABI.accDataOffset + UInt64.ofNat k).toNat = p.toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), dat]
    exact agree _ (by omega) (by omega)
  unfold readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
  dsimp only
  rw [sameOwner, sameLam, sameLen, length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), sameData]

/-- Setting the length to 0 and the owner to the System program is `released`. -/
theorem encode_released {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {i : Fin s.metas.length} {db1 : AccountDb} {t1 post : SvmState} (hi : b.nonDup i = true)
    (enc1 : Encodes c s db1 t1)
    (lengths : ∀ q : Fin s.metas.length, (canonical b.hB s.program).nonDup q = true →
      t1.readU64 ((canonical b.hB s.program).slotPtr q + ABI.accDataLenOffset) =
        UInt64.ofNat ((canonical b.hB s.program).acct q).data.size)
    (done : post.mem = (writePubkey (t1.writeU64 (b.slotPtr i + ABI.accDataLenOffset) 0)
      (b.slotPtr i + ABI.accOwnerOffset) Pubkey.zero).mem) :
    Encodes c s (released (b.key i) db1) post := by
  let all := canonical b.hB s.program
  have allNdI : all.nonDup i = true := by simp [all, canonical, b.hNonDup i hi]
  have infoI := (b.slot_info hi).2.1
  have h40 : (b.slotPtr i + ABI.accOwnerOffset).toNat = (b.slotPtr i).toNat + 40 :=
    u64_add_toNat_noWrap (by change _ + 40 < _
                             omega)
  have h72 : (b.slotPtr i + ABI.accLamportsOffset).toNat = (b.slotPtr i).toNat + 72 := (lamports_bound (s := s) hi).1
  have h80 : (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 :=
    u64_add_toNat_noWrap (by change _ + 80 < _
                             omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have agree (x) (no : ¬ ((b.slotPtr i).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr i).toNat + 72))
      (nl : ¬ ((b.slotPtr i).toNat + 80 ≤ x.toNat ∧ x.toNat < (b.slotPtr i).toNat + 88)) :
      post.mem x = t1.mem x := by
    rw [done, mem_writePubkey_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                                  omega),
      mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                       omega)]
  intro qIdx hq _ wr full
  let q : Fin s.metas.length := ⟨qIdx, hq⟩
  have nd : all.nonDup q = true := by simp [all, canonical, q, full]
  have eq1 : readChainAcctFromSlot t1 (all.key q) (all.slotPtr q) (all.acct q).executable =
      db1 (all.key q) := enc1 qIdx hq wr full
  change readChainAcctFromSlot post (all.key q) (all.slotPtr q) (all.acct q).executable =
    released (b.key i) db1 (all.key q)
  by_cases hqi : q = i
  · subst hqi
    have owner : readPubkey post (b.slotPtr q + ABI.accOwnerOffset) = Pubkey.zero :=
      (readPubkey_eq_of_memEqRange (by omega) fun _ _ => congrFun done _).trans
        (readPubkey_writePubkey_same _ _ _ (by omega))
    have len : post.readU64 (b.slotPtr q + ABI.accDataLenOffset) = 0 := by
      rw [readU64_eq_of_mem_eq (fun _ _ => congrFun done _),
        readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
          unfold inSpan at hx ⊢
          omega),
        readU64_writeU64_same']
    have lam : post.readU64 (b.slotPtr q + ABI.accLamportsOffset) =
        t1.readU64 (b.slotPtr q + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact agree x (by omega) (by omega)
    change readChainAcctFromSlot post (b.key q) (b.slotPtr q) (b.acct q).executable = _
    change readChainAcctFromSlot t1 (b.key q) (b.slotPtr q) (b.acct q).executable = db1 (b.key q) at eq1
    change _ = released (b.key q) db1 (b.key q)
    unfold released
    rw [ite_eq_left rfl, ← eq1]
    unfold readChainAcctFromSlot AccountView.ownerPtr
    dsimp only
    rw [owner, len, lam]
    rfl
  · have ne : all.key q ≠ b.key i := fun e => hqi (Fin.ext
      (txAccSpecs_nonDup_unique c s.metas s.signers q.isLt i.isLt (all.hNonDup q nd) (b.hNonDup i hi) e))
    rw [released_other _ ne, ← eq1]
    have disj := slotDisjoint hqi nd allNdI
    unfold SlotDisjoint at disj
    change _ ≤ (b.slotPtr i).toNat ∨ (b.slotPtr i).toNat + 88 + _ + _ ≤ _ at disj
    exact read_slot_eq (all.slot_info nd).2.1 (lengths q nd) fun x lo hi => agree x (by omega) (by omega)

/-- What a close leaves in memory is what `transfer` says about the lamports, with `target` released. -/
theorem encode_close {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {i j : Fin s.metas.length} {db1 : AccountDb} {t1 post : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (neKey : b.key i ≠ b.key j)
    (enc1 : Encodes c s db1 t1)
    (lengths : ∀ q : Fin s.metas.length, (canonical b.hB s.program).nonDup q = true →
      t1.readU64 ((canonical b.hB s.program).slotPtr q + ABI.accDataLenOffset) =
        UInt64.ofNat ((canonical b.hB s.program).acct q).data.size)
    (done : post.mem = (closedState (b.slotPtr i) (b.slotPtr j)
      ((db1 (b.key j)).lamports + (db1 (b.key i)).lamports) t1).mem) :
    Encodes c s (released (b.key i)
      ((transfer (b.key i) (b.key j) (db1 (b.key i)).lamports).apply db1)) post := by
  refine encode_released hi (encode_lamports_close hi hj neKey enc1 lengths rfl) (fun q nd => ?_) done
  let all := canonical b.hB s.program
  have allNdI : all.nonDup i = true := by simp [all, canonical, b.hNonDup i hi]
  have allNdJ : all.nonDup j = true := by simp [all, canonical, b.hNonDup j hj]
  have info := (all.slot_info nd).2.1
  have at80 : (all.slotPtr q + ABI.accDataLenOffset).toNat = (all.slotPtr q).toNat + 80 :=
    u64_add_toNat_noWrap (by change _ + 80 < _
                             omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine Eq.trans (readU64_eq_of_memEqRange (a := all.slotPtr q + ABI.accDataLenOffset) (by omega) fun x hx => ?_)
    (lengths q nd)
  unfold inSpan at hx
  have inQ : (all.slotPtr q).toNat ≤ x.toNat ∧
      x.toNat < (all.slotPtr q).toNat + 88 + (all.acct q).data.size + ABI.maxPermittedDataIncrease.toNat :=
    ⟨by omega, by omega⟩
  have high : (all.slotPtr q).toNat + 80 ≤ x.toNat := by omega
  have notI := not_in_lam (s := s) (b := all) nd allNdI inQ fun _ => .inr high
  have notJ := not_in_lam (s := s) (b := all) nd allNdJ inQ fun _ => .inr high
  rw [mem_writeU64_outside_span _ _ _ _ (lamports_bound (s := s) hi).2 notI,
    mem_writeU64_outside_span _ _ _ _ (lamports_bound (s := s) hj).2 notJ]

/-- `encode_close` for a close that is the only thing the instruction writes. -/
theorem encode_closed_entry {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {i j : Fin s.metas.length} {w post : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (neKey : b.key i ≠ b.key j)
    (pre : MemStackOr b.sPre w (fun _ => False))
    (done : post.mem = (closedState (b.slotPtr i) (b.slotPtr j) ((b.acct j).lamports + (b.acct i).lamports) w).mem) :
    Encodes c s (released (b.key i)
      ((transfer (b.key i) (b.key j) (b.acct i).lamports).apply c.acctOrEmpty)) post := by
  refine encode_close (db1 := c.acctOrEmpty) hi hj neKey
    (encode_words (fields := []) hi (fun _ no => nomatch no) pre (pre.weaken fun _ => False.elim) rfl)
    (fun q nd => ?_) done
  have info := (canonical b.hB s.program).slot_info nd
  have span : SpanValid ((canonical b.hB s.program).slotPtr q) 88 := ⟨Nat.le_trans (by decide) info.1, by
    change _ + 88 < _
    omega⟩
  exact (pre.readU64_outside span (off := ABI.accDataLenOffset) (by decide) (fun _ _ => id)).trans
    info.2.2.2.2.2.2.1

end Contract
end LeanSVM.Verify.HandlerContract

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.Contract."
