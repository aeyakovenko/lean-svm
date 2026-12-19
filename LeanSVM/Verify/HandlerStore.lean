import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.TxForward

/-! Byte-exact validation of a field store in a serialized transaction. -/
namespace LeanSVM.Verify.HandlerContract
open TxCommitFrame

private theorem bytes_length (m : Ptr → UInt8) (p : Ptr) (n : Nat) :
    (memReadBytes m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ _ ih => simp [memReadBytes, ih]

private theorem read_at (m : Ptr → UInt8) (p : Ptr) {i n : Nat} (hi : i < n) :
    (memReadBytes m p n)[i]? = some (m (p + UInt64.ofNat i)) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [memReadBytes]
    | succ i =>
      rw [memReadBytes, List.getElem?_cons_succ, ih _ (by omega)]
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.add_comm 1]
      rfl

/-- A frame and a read of the field determine all bytes, including untyped padding. -/
theorem patch_eq {pre post : SvmState} {data : ByteArray} {p off width : Ptr} {bytes : List UInt8}
    (span : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + data.size < 2 ^ 64)
    (fit : off.toNat + width.toNat ≤ data.size)
    (orig : ∀ i, i < data.size → pre.mem (p + UInt64.ofNat i) = byteArrayRead data i)
    (frame : MemStackOr pre post (inSpan (p + off) width))
    (written : memReadBytes post.mem (p + off) width.toNat = bytes) :
    readByteArray post p data.size = patch data off.toNat bytes := by
  subst bytes
  apply byteArray_ext_of_read_eq (by rw [patch_size, readByteArray_size])
  intro i hi
  rw [readByteArray_size] at hi
  rw [byteArrayRead_readByteArray _ _ _ _ hi, patch_byte hi]
  by_cases inside : off.toNat ≤ i ∧ i < off.toNat + width.toNat
  · rw [ite_eq_left inside.1, read_at _ _ (by omega), u64_add_assoc, show off + UInt64.ofNat (i - off.toNat) =
      UInt64.ofNat i from (by
        conv =>
          lhs
          lhs
          rw [← (UInt64.ofNat_toNat : UInt64.ofNat off.toNat = off)]
        rw [← UInt64.ofNat_add, Nat.add_sub_of_le inside.1])]
    rfl
  have keep : post.mem (p + UInt64.ofNat i) = pre.mem (p + UInt64.ofNat i) := by
    apply frame
    unfold stackOrRegion inSpan
    rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]
    omega
  rw [keep, orig i hi, byteArrayRead, dite_eq_left hi]
  split
  · rw [List.getElem?_eq_none (by rw [bytes_length]
                                  omega)]
    rfl
  · rfl

variable {c : Chain} {s : Scope} {ix : ByteArray} {post : SvmState}
  {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length} {i : Fin s.metas.length}

private theorem slot_bytes (nd : b.nonDup i = true) :
    STACK_MEM_HI.toNat ≤ (b.dataPtr i).toNat ∧
    (b.dataPtr i).toNat + (b.acct i).data.size < 2 ^ 64 := by
  have lim := (b.slot_info nd).2.1
  have span := (b.slot_spanValid nd).1
  unfold SpanValid at span
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at span

private theorem raw_slot (nd : b.nonDup i = true)
    (hdr : AccMemUnchanged b.sPre post (b.slotPtr i) 88) :
    readChainAcctFromSlot post (b.key i) (b.slotPtr i) (b.acct i).executable =
      { b.acct i with data := readByteArray post (b.dataPtr i) (b.acct i).data.size } := by
  obtain ⟨_, owner, len, lo, hi⟩ := b.slot_hdr_info_of_unchanged nd hdr
  have valid : SpanValid (b.slotPtr i) 88 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact ⟨Nat.le_trans (by decide) lo, by omega⟩
  have lam := (hdr.readU64 valid (by decide : ABI.accLamportsOffset.toNat + 8 ≤ _)).symm.trans
    (b.slot_info nd).2.2.2.2.2.1
  have key : (b.acct i).key = b.key i := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty
    cases h : c.accts (b.key i) with
    | none => rfl
    | some a => exact c.keysConsistent _ _ h
  have bound := (slot_bytes nd).2
  unfold readChainAcctFromSlot
  unfold accOwner at owner
  rw [owner, lam, len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [key]
  rfl

def replaceData (db : AccountDb) (k : Pubkey) (data : ByteArray) : AccountDb :=
  fun x => if x = k then { db x with data } else db x

private theorem original (nd : b.nonDup i = true) :
    ∀ k, k < (b.acct i).data.size →
      b.sPre.mem (b.dataPtr i + UInt64.ofNat k) = byteArrayRead (b.acct i).data k :=
  (b.slot_info nd).2.2.2.2.2.2.2.2.2

/-- Mark exactly the full serialized slots. Aliases affect flags but never own a second record. -/
def canonical {ms sg} (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) :
    TxSlotBundle c ms sg ix pid ms.length :=
  ⟨bounds, Nat.le_refl _, fun j =>
    !((txAccSpecs c ms sg)[j.val]'(by simpa only [txAccSpecs_length] using j.isLt)).isDup,
    fun _ ok => by simpa using ok⟩

/-- Once the new data is known, slot separation and the header proof supply the rest
    of the transaction. No account has to be funded to validate its raw bytes. -/
theorem Contract.encode_data {data : ByteArray}
    (slots : b.nonDup i = true) (mem : MemStackOr b.sPre post (dirtyData b [i]))
    (sameData : readByteArray post (b.dataPtr i) (b.acct i).data.size = data) :
    Encodes c s (replaceData c.acctOrEmpty (b.key i) data) post := by
  intro j hj _ _ full
  let all := canonical b.hB s.program
  have frame : MemStackOr all.sPre post (dirtyData all [i]) := mem.weaken fun _ hit => by
    obtain ⟨k, hk, nd, span⟩ := hit
    exact ⟨k, hk, by simp [all, canonical, b.hNonDup k nd], span⟩
  let q : Fin s.metas.length := ⟨j, hj⟩
  have nd : all.nonDup q = true := by simp [all, canonical, q, full]
  change readChainAcctFromSlot post (all.key q) (all.slotPtr q) (all.acct q).executable = _
  rw [raw_slot nd (all.hdr_unchanged_of_inDirtyDataSlots frame nd)]
  change { b.acct q with data := readByteArray post (b.dataPtr q) (b.acct q).data.size } =
    replaceData c.acctOrEmpty (b.key i) data (b.key q)
  by_cases eq : q = i
  · subst i
    rw [sameData]
    simp [replaceData, TxSlotBundle.acct]
  have ne : b.key q ≠ b.key i := fun e => eq (Fin.ext
    (txAccSpecs_nonDup_unique c _ s.signers q.isLt i.isLt (all.hNonDup q nd) (b.hNonDup i slots) e))
  have clean := (all.slot_unchanged_of_memStackOr
    (frame.weaken fun _ => all.inDirtyDataSlots_sub_inDirtySlots) nd
    (by simpa using (show q.val ≠ i.val from fun e => eq (Fin.ext e)))).2
  have span := slot_bytes nd
  have same : readByteArray post (all.dataPtr q) (all.acct q).data.size = (all.acct q).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk, ← original nd k hk]
    symm
    apply clean
    unfold inSpan
    rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  change readByteArray post (b.dataPtr q) (b.acct q).data.size = (b.acct q).data at same
  rw [same]
  simp [replaceData, ne, TxSlotBundle.acct]

/-- Lift a field write at any canonical slot to the full transaction. The other accounts
    can be writable and unfunded. Their raw bytes are preserved and commit handles reaping. -/
theorem Contract.encode_store {off width : Ptr} {bytes : List UInt8}
    (slots : b.nonDup i = true)
    (fit : off.toNat + width.toNat ≤ (b.acct i).data.size)
    (frame : MemStackOr b.sPre post (inSpan (b.dataPtr i + off) width))
    (written : memReadBytes post.mem (b.dataPtr i + off) width.toNat = bytes) :
    Encodes c s ((store (b.key i) off.toNat bytes).apply c.acctOrEmpty) post := by
  have mem : MemStackOr b.sPre post (dirtyData b [i]) :=
    frame.weaken fun _ hx => in_dirtyData List.mem_cons_self slots fit hx
  have patching := patch_eq (slot_bytes slots) fit (original slots) frame written
  have repr := encode_data (s := s) slots mem patching
  have changeAt : (store (b.key i) off.toNat bytes).apply c.acctOrEmpty =
      replaceData c.acctOrEmpty (b.key i) (patch (b.acct i).data off.toNat bytes) := by
    funext x
    by_cases e : x = b.key i
    all_goals simp [apply, replaceData, e, TxSlotBundle.acct]
  rw [changeAt]
  exact repr

namespace Contract

abbrev Words := List (UInt64 × UInt64)

/-- A sequence of little-endian field assignments, in execution order. -/
def words (key : Pubkey) : Words → Contract
  | [] => .require true
  | (off, v) :: rest => .seq (.store key off.toNat (u64ToLeBytes v)) (words key rest)

def Fits (size : Nat) (fields : Words) : Prop := ∀ f ∈ fields, f.1.toNat + 8 ≤ size

theorem words_enabled {db : AccountDb} {k : Pubkey} {pda : Pubkey → Pubkey → Prop}
    {fields : Words} (wr : metaIsWritable s.metas k = true) (own : (db k).owner = s.program)
    (fits : Fits (db k).data.size fields) : (words k fields).Enabled pda s db := by
  induction fields generalizing db with
  | nil => rfl
  | cons f tail ih =>
    let put := store k f.1.toNat (u64ToLeBytes f.2)
    have shape := put.metadata db k
    refine ⟨⟨wr, own, fits _ List.mem_cons_self⟩, ih (shape.2.1.trans own) ?_⟩
    rw [shape.2.2.2]
    exact fun _ h => fits _ (List.mem_cons_of_mem _ h)

/-- Machine-side interpretation of a sequence of word stores. -/
def writeWords (p : Ptr) (st : SvmState) : Words → SvmState
  | [] => st
  | (off, v) :: rest => writeWords p (st.writeU64 (p + off) v) rest

private theorem words_image {st : SvmState} {db : AccountDb} {p : Ptr} {key : Pubkey} {fields : Words}
    (span : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + (db key).data.size < 2 ^ 64)
    (initial : ∀ j, j < (db key).data.size → st.mem (p + UInt64.ofNat j) = byteArrayRead (db key).data j)
    (fits : Fits (db key).data.size fields) :
    (words key fields).apply db = replaceData db key
      (readByteArray (writeWords p st fields) p (db key).data.size) := by
  induction fields generalizing db st with
  | nil =>
    have eq : readByteArray st p (db key).data.size = (db key).data := by
      apply byteArray_ext_of_read_eq (readByteArray_size ..)
      intro j hj
      rw [readByteArray_size] at hj
      rw [byteArrayRead_readByteArray _ _ _ _ hj, initial j hj]
    funext x
    by_cases e : x = key
    all_goals simp [words, apply, replaceData, writeWords, eq, e]
  | cons f tail ih =>
    obtain ⟨off, v⟩ := f
    let put := store key off.toNat (u64ToLeBytes v)
    let next := put.apply db
    let t := st.writeU64 (p + off) v
    have fit : off.toNat + 8 ≤ (db key).data.size := fits _ List.mem_cons_self
    have safe : (p + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    have frame : MemStackOr st t (inSpan (p + off) 8) :=
      fun x hx => mem_writeU64_outside_span st _ x v safe (fun h => hx (.inr h))
    have written : memReadBytes t.mem (p + off) 8 = u64ToLeBytes v :=
      (memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg u64ToLeBytes (readU64_writeU64_same' ..))
    have updated : readByteArray t p (db key).data.size = (next key).data := by
      rw [patch_eq span fit initial frame written]
      simp [next, put, apply]
    have size : (next key).data.size = (db key).data.size := (put.metadata db key).2.2.2
    have pre (j) (hj : j < (next key).data.size) :
        t.mem (p + UInt64.ofNat j) = byteArrayRead (next key).data j := by
      rw [← updated, byteArrayRead_readByteArray _ _ _ _ (size ▸ hj)]
    have rest : Fits (next key).data.size tail := size.symm ▸ fun _ h => fits _ (List.mem_cons_of_mem _ h)
    have run := ih (size.symm ▸ span) pre rest
    rw [size] at run
    change (words key tail).apply next = replaceData db key
      (readByteArray (writeWords p t tail) p (db key).data.size)
    rw [run]
    funext x
    by_cases e : x = key
    all_goals simp [replaceData, next, put, apply, e]

theorem encode_words {st : SvmState} {fields : Words}
    (slots : b.nonDup i = true) (fits : Fits (b.acct i).data.size fields)
    (pre : MemStackOr b.sPre st (fun _ => False)) (mem : MemStackOr b.sPre post (dirtyData b [i]))
    (done : post.mem = (writeWords (b.dataPtr i) st fields).mem) :
    Encodes c s ((words (b.key i) fields).apply c.acctOrEmpty) post := by
  have span := slot_bytes slots
  have input (j) (hj : j < (b.acct i).data.size) :
      st.mem (b.dataPtr i + UInt64.ofNat j) = byteArrayRead (b.acct i).data j := by
    rw [← original slots j hj]
    apply pre
    unfold stackOrRegion
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    simp only [or_false]
    omega
  rw [words_image (db := c.acctOrEmpty) (key := b.key i) span input fits]
  apply encode_data slots mem
  change readByteArray post (b.dataPtr i) (b.acct i).data.size =
    readByteArray (writeWords (b.dataPtr i) st fields) (b.dataPtr i) (b.acct i).data.size
  apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
  intro j hj
  rw [readByteArray_size] at hj
  rw [byteArrayRead_readByteArray _ _ _ _ hj, byteArrayRead_readByteArray _ _ _ _ hj, done]

theorem lamports_bound {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {r : Fin s.metas.length} (hr : b.nonDup r = true) :
    (b.slotPtr r + ABI.accLamportsOffset).toNat = (b.slotPtr r).toNat + 72 ∧
    (b.slotPtr r + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
  have info := (b.slot_info hr).2.1
  have h72 : (b.slotPtr r + ABI.accLamportsOffset).toNat = (b.slotPtr r).toNat + 72 :=
    u64_add_toNat_noWrap (by change _ + 72 < _
                             omega)
  exact ⟨h72, by omega⟩

theorem words_lamports (k : Pubkey) (fs : Words) (db : AccountDb) (x : Pubkey) :
    ((words k fs).apply db x).lamports = (db x).lamports := by
  induction fs generalizing db with
  | nil => rfl
  | cons _ _ ih =>
    refine (ih _).trans ?_
    simp only [apply]
    split
    all_goals rfl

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

/-- Lift a word-store + full-lamports-close update from raw memory to `Encodes`. -/
theorem encode_close {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {i j : Fin s.metas.length} {fields : Words} {t1 post : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (neKey : b.key i ≠ b.key j)
    (enc1 : Encodes c s ((words (b.key i) fields).apply c.acctOrEmpty) t1)
    (mem1 : MemStackOr b.sPre t1 (dirtyData b [i]))
    (done : post.mem = ((t1.writeU64 (b.slotPtr j + ABI.accLamportsOffset)
      ((b.acct j).lamports + (b.acct i).lamports)).writeU64
      (b.slotPtr i + ABI.accLamportsOffset) 0).mem) :
    Encodes c s
      ((seq (words (b.key i) fields) (transfer (b.key i) (b.key j) (b.acct i).lamports)).apply
        c.acctOrEmpty) post := by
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
      (words (b.key i) fields).apply c.acctOrEmpty (all.key q) := enc1 qIdx hq wr full
  have hdr1 := all.hdr_unchanged_of_inDirtyDataSlots (mem1.weaken fun _ hit => by
    obtain ⟨k, hk, hnd, span⟩ := hit
    exact ⟨k, hk, by simp [all, canonical, b.hNonDup k hnd], span⟩) nd
  have len1 : t1.readU64 (all.slotPtr q + ABI.accDataLenOffset) = UInt64.ofNat (all.acct q).data.size :=
    (hdr1.readU64 ⟨Nat.le_trans (by decide) (all.slot_info nd).1, by change _ + 88 < _
                                                                     omega⟩
      (by decide : ABI.accDataLenOffset.toNat + 8 ≤ 88)).symm.trans (all.slot_info nd).2.2.2.2.2.2.1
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
      ((seq (words (b.key i) fields)
        (transfer (b.key i) (b.key j) (b.acct i).lamports)).apply c.acctOrEmpty (all.key q)).lamports := by
    by_cases hqi : q = i
    · subst hqi
      change post.readU64 (b.slotPtr q + ABI.accLamportsOffset) = _
      rw [(readU64_eq_of_mem_eq (fun _ _ => congrFun done _)).trans (readU64_writeU64_same' _ _ _)]
      simp [apply, words_lamports, TxSlotBundle.key, TxSlotBundle.acct, TxSlotBundle.accMeta]
    · have neKi : all.key q ≠ b.key i := fun e => hqi (Fin.ext
        (txAccSpecs_nonDup_unique c s.metas s.signers q.isLt i.isLt (all.hNonDup q nd) (b.hNonDup i hi) e))
      by_cases hqj : q = j
      · subst hqj
        have disj := slotDisjoint neFin allNdI nd
        have hI := (lamports_bound (s := s) allNdI).1
        have hJ := (lamports_bound (s := s) nd).1
        have disjIJ : spansDisjoint (all.slotPtr i + ABI.accLamportsOffset) 8
            (all.slotPtr q + ABI.accLamportsOffset) 8 := by
          unfold spansDisjoint
          unfold SlotDisjoint at disj
          rw [hI, hJ]
          change _ + 8 ≤ _ ∨ _ + 8 ≤ _
          omega
        change post.readU64 (b.slotPtr q + ABI.accLamportsOffset) = _
        rw [readU64_eq_of_mem_eq (fun _ _ => congrFun done _),
          readU64_writeU64_disjoint_span _ _ _ _ limI limJ disjIJ,
          readU64_writeU64_same' _ _ _]
        have hNeKey : s.metas[q.val].key ≠ s.metas[i.val].key := neKi
        simp [apply, hNeKey, words_lamports, TxSlotBundle.key, TxSlotBundle.acct, TxSlotBundle.accMeta]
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
        have l1 : t1.readU64 (all.slotPtr q + ABI.accLamportsOffset) =
            ((words (b.key i) fields).apply c.acctOrEmpty (all.key q)).lamports :=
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
    ((seq (words (b.key i) fields) (transfer (b.key i) (b.key j) (b.acct i).lamports)).apply c.acctOrEmpty
      (all.key q))
  rw [sameFields, eq1, lamEq]
  simp only [apply]
  split
  · rfl
  · split
    all_goals rfl

open TxForward

/-- The same offsets describe the input at every initial stack pointer. -/
theorem stack8 (s : SvmState) (sp p : UInt64) :
    SvmState.readU8 { s with stackSp := sp } p = s.readU8 p := rfl
theorem stack32 (s : SvmState) (sp p : UInt64) :
    SvmState.readU32 { s with stackSp := sp } p = s.readU32 p := rfl
theorem stack64 (s : SvmState) (sp p : UInt64) :
    SvmState.readU64 { s with stackSp := sp } p = s.readU64 p := rfl
theorem stackKey (s : SvmState) (sp p : UInt64) :
    readPubkey { s with stackSp := sp } p = readPubkey s p := rfl

/-- Setting the deployment stack pointer does not change the input account layout. -/
theorem stack_input {st : SvmState} {ptr specs len} (sp : UInt64)
    (valid : ValidSerializedInput st ptr specs len) :
    ValidSerializedInput { st with stackSp := sp } ptr specs len := by
  refine ⟨valid.aboveAccLo, valid.noWrap, valid.lenLt64, valid.numAccsEq, ?_, valid.ixLenEq⟩
  intro k hk
  have old := valid.slotsValid k hk
  unfold ValidAccSlot at old ⊢
  split at old
  · rw [ite_eq_left (by assumption)]
    exact old
  · rw [ite_eq_right (by assumption)]
    exact old

/-- Verify a list of field writes during forward execution. The execution certificate
    supplies the frame for every other slot. The handler may also establish a typed view. -/
theorem execute_words_at (sp : UInt64) {m : SolanaM Unit} {Q : SvmState → Prop} {fields : Words}
    (slots : b.nonDup i = true) (fits : Fits (b.acct i).data.size fields)
    (run : TxExecution (dirtyData b [i]) m { b.sPre with stackSp := sp } fun _ t => Q t ∧
      ∃ w, MemStackOr { b.sPre with stackSp := sp } w (fun _ => False) ∧
        t.mem = (writeWords (b.dataPtr i) w fields).mem) :
    TxExecution (dirtyData b [i]) m { b.sPre with stackSp := sp } fun _ t =>
      Q t ∧ Encodes c s ((words (b.key i) fields).apply c.acctOrEmpty) t := by
  obtain ⟨u, t, cert, view, _, pre, writes⟩ := run
  exact ⟨u, t, cert, view, encode_words slots fits pre cert.mem writes⟩

/-- The canonical serializer starts at the top of the stack. -/
theorem execute_words {m : SolanaM Unit} {Q : SvmState → Prop} {fields : Words}
    (slots : b.nonDup i = true) (fits : Fits (b.acct i).data.size fields)
    (run : TxExecution (dirtyData b [i]) m b.sPre fun _ t => Q t ∧
      ∃ w, MemStackOr b.sPre w (fun _ => False) ∧ t.mem = (writeWords (b.dataPtr i) w fields).mem) :
    TxExecution (dirtyData b [i]) m b.sPre fun _ t =>
      Q t ∧ Encodes c s ((words (b.key i) fields).apply c.acctOrEmpty) t :=
  execute_words_at STACK_MEM_HI slots fits run

end Contract
end LeanSVM.Verify.HandlerContract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract."
