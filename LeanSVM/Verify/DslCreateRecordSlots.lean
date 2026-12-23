import LeanSVM.Verify.DslCreateRecordRun
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.QueryDecode
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCreateRecordSlots

Where the accounts of a transaction lie, and what `commitIx` reads back from them, for `DslCreateRecordChain`. The
handler may have written the data of some accounts (`dirty`). Everything else in the slots is as at the start.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerCpiWriteback
open LeanSVM.Verify.DslLifecycle LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SvmPeel TxCommitFrame

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem slots_apart (b : TxSlotBundle c ms sg ix pid ms.length) {i j : Fin ms.length}
    (hne : i ≠ j) (hi : b.nonDup i = true) (hj : b.nonDup j = true) :
    (b.slotPtr i).toNat + 88 + (b.acct i).data.size + 10240 ≤ (b.slotPtr j).toNat ∨
    (b.slotPtr j).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr i).toNat :=
  serializeTx_nonDup_disj_slots c ms sg ix pid b.hB i.isLt j.isLt (fun h => hne (Fin.ext h))
    (b.hNonDup i hi) (b.hNonDup j hj)

theorem slot_bounds (b : TxSlotBundle c ms sg ix pid ms.length) {i : Fin ms.length}
    (hi : b.nonDup i = true) :
    ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat ∧
    (b.slotPtr i).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 :=
  ⟨(b.slot_info hi).1, (b.slot_info hi).2.1⟩

/-- Creation never writes the key field of any slot. -/
theorem keySafe_slot (b : TxSlotBundle c ms sg ix pid ms.length) {P T j : Fin ms.length}
    (hP : b.nonDup P = true) (hT : b.nonDup T = true) (hj : b.nonDup j = true) {p : Ptr}
    (hp : p.toNat = (b.slotPtr j).toNat + 8) :
    KeySafe (b.slotPtr P) (b.slotPtr T) p := by
  have hBP := slot_bounds b hP
  have hBT := slot_bounds b hT
  have hBj := slot_bounds b hj
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hPL := ptr_add (b := b.slotPtr P) ABI.accLamportsOffset 72 (by omega)
  have hTL := ptr_add (b := b.slotPtr T) ABI.accLamportsOffset 72 (by omega)
  have hTD := ptr_add (b := b.slotPtr T) ABI.accDataLenOffset 80 (by omega)
  have hTB := dataPtr_toNat_of_lt (a := b.slotPtr T) (by omega)
  have hJP : j = P ∨ (b.slotPtr j).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr P).toNat ∨
      (b.slotPtr P).toNat + 88 + (b.acct P).data.size + 10240 ≤ (b.slotPtr j).toNat := by
    by_cases h : j = P
    · exact Or.inl h
    · exact Or.inr (slots_apart b h hj hP)
  have hJT : j = T ∨ (b.slotPtr j).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr T).toNat ∨
      (b.slotPtr T).toNat + 88 + (b.acct T).data.size + 10240 ≤ (b.slotPtr j).toNat := by
    by_cases h : j = T
    · exact Or.inl h
    · exact Or.inr (slots_apart b h hj hT)
  refine ⟨by omega, by omega, fun x hx => ?_⟩
  unfold inSpan at hx
  unfold inSpan inSpanNat
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hJP with rfl | h
    · omega
    · omega
  · rcases hJT with rfl | h
    · omega
    · omega
  · rcases hJT with rfl | h
    · omega
    · omega
  · rcases hJT with rfl | h
    · omega
    · omega

theorem layout_of_slots (b : TxSlotBundle c ms sg ix pid ms.length) {S P T : Fin ms.length}
    (hS : b.nonDup S = true) (hP : b.nonDup P = true) (hT : b.nonDup T = true) (hNe : P ≠ T) :
    CreateRecordLayout (b.slotPtr S) (b.slotPtr P) (b.slotPtr T) b.progIdPtr := by
  have hBS := slot_bounds b hS
  have hBP := slot_bounds b hP
  have hBT := slot_bounds b hT
  have hAp := slots_apart b hNe hP hT
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hM' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPid := b.disj_progId hP
  have hTid := b.disj_progId hT
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hPL := ptr_add (b := b.slotPtr P) ABI.accLamportsOffset 72 (by omega)
  have hTL := ptr_add (b := b.slotPtr T) ABI.accLamportsOffset 72 (by omega)
  have hTD := ptr_add (b := b.slotPtr T) ABI.accDataLenOffset 80 (by omega)
  have hTB := dataPtr_toNat_of_lt (a := b.slotPtr T) (by omega)
  refine ⟨⟨hBS.1, by omega⟩, keySafe_slot b hP hT hS (keyPtr_toNat_of_lt (by omega)), ⟨hBP.1, by omega⟩,
    ⟨hBT.1, by omega⟩, by omega, by omega, by omega, by omega, fun x hx => ?_⟩
  unfold inSpan at hx
  unfold inSpan inSpanNat
  omega

/-- Reading back a slot whose owner, length and data are unchanged. -/
theorem read_unchanged (b : TxSlotBundle c ms sg ix pid ms.length) {j : Nat} (hj : j < ms.length)
    (hnd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false) {post : SvmState}
    (h : ∀ x : Ptr, inSpanNat (b.slotPtr j) (88 + (c.acctOrEmpty ms[j].key).data.size) x →
      (b.slotPtr j).toNat + 40 ≤ x.toNat → ¬ inSpan (b.slotPtr j + ABI.accLamportsOffset) 8 x →
      post.mem x = b.sPre.mem x) :
    readChainAcctFromSlot post ms[j].key (b.slotPtr j) (c.acctOrEmpty ms[j].key).executable =
      { c.acctOrEmpty ms[j].key with
        lamports := post.readU64 (b.slotPtr j + ABI.accLamportsOffset) } := by
  obtain ⟨-, hNW, -, -, hOwn, -, hLen, -, -, hData⟩ := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
  change (b.slotPtr j).toNat + _ + _ + _ < _ at hNW
  change readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr j)) = _ at hOwn
  change b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset) = _ at hLen
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 := ptr_add (b := b.slotPtr j) ABI.accLamportsOffset 72 (by omega)
  have h80 := ptr_add (b := b.slotPtr j) ABI.accDataLenOffset 80 (by omega)
  have hO := ownerPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
  have g : ∀ x : Ptr, (b.slotPtr j).toNat + 40 ≤ x.toNat → x.toNat < (b.slotPtr j).toNat + 88 +
      (c.acctOrEmpty ms[j].key).data.size → (x.toNat < (b.slotPtr j).toNat + 72 ∨
      (b.slotPtr j).toNat + 80 ≤ x.toNat) → post.mem x = b.sPre.mem x := fun x h1 h2 h3 =>
    h x ⟨by omega, by omega⟩ h1 (fun hIn => by
      unfold inSpan at hIn
      omega)
  have eO : readPubkey post (AccountView.ownerPtr (b.slotPtr j)) = (c.acctOrEmpty ms[j].key).owner :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact g x (by omega) (by omega) (by omega)).trans hOwn
  have eL : (post.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty ms[j].key).data.size := by
    rw [readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) (fun x hx => by
      unfold inSpan at hx
      exact g x (by omega) (by omega) (by omega)), hLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have eD : readByteArray post (AccountView.dataPtr (b.slotPtr j)) (c.acctOrEmpty ms[j].key).data.size =
      (c.acctOrEmpty ms[j].key).data := readByteArray_eq_of_bytes rfl fun k hk => by
    have hK : (AccountView.dataPtr (b.slotPtr j) + UInt64.ofNat k).toNat =
        (AccountView.dataPtr (b.slotPtr j)).toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
    exact (g _ (by omega) (by omega) (by omega)).trans (hData k hk)
  unfold readChainAcctFromSlot
  dsimp only
  rw [eO, eL, eD]
  congr 1
  exact (acctOrEmpty_key c _).symm

private theorem commitIxAcctsGo_writable (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) {k : Pubkey} (hw : metaIsWritable allMetas k = true) :
    ∀ (ms : List TxAccMeta) (ss : List SerializedAccSpec) (idx : Nat) (acc : Pubkey → Option ChainAcct),
      (∃ (j : Nat) (h1 : j < ms.length) (h2 : j < ss.length), ms[j].key = k ∧ ss[j].isDup = false) →
      ∃ (j : Nat) (h1 : j < ms.length) (h2 : j < ss.length), ms[j].key = k ∧ ss[j].isDup = false ∧
        commitIxAcctsGo allMetas allSpecs sPost idx ms ss acc k =
          some (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO allSpecs (idx + j)) (ss[j].isExecutable != 0))
  | [], _, _, _, ⟨_, h1, _⟩ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], _, _, ⟨_, _, h2, _⟩ => absurd h2 (Nat.not_lt_zero _)
  | m :: ms, sp :: ss, idx, acc, hEx => by
    by_cases hHead : m.key = k ∧ sp.isDup = false
    · obtain ⟨rfl, hND⟩ := hHead
      unfold commitIxAcctsGo
      simp only [hw, hND, Bool.not_false, Bool.and_true, ↓reduceIte]
      rcases commitIxAcctsGo_lookup allMetas allSpecs sPost (idx + 1) ms ss
          (fun x => if x == m.key then some (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allSpecs idx)
            (sp.isExecutable != 0)) else acc x) m.key with h | ⟨j, h1, h2, hK, _, hD, h⟩
      · refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, hND, h.trans ?_⟩
        simp
      · refine ⟨j + 1, Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, hK, hD, ?_⟩
        rw [show idx + (j + 1) = idx + 1 + j by omega]
        exact h
    · have hTail : ∃ (j : Nat) (h1 : j < ms.length) (h2 : j < ss.length), ms[j].key = k ∧
          ss[j].isDup = false := by
        obtain ⟨j, h1, h2, hK, hD⟩ := hEx
        cases j with
        | zero => exact absurd ⟨hK, hD⟩ hHead
        | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ h1, Nat.lt_of_succ_lt_succ h2, hK, hD⟩
      unfold commitIxAcctsGo
      obtain ⟨j, h1, h2, hK, hD, h⟩ := commitIxAcctsGo_writable allMetas allSpecs sPost hw ms ss (idx + 1) _ hTail
      refine ⟨j + 1, Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, hK, hD, h.trans ?_⟩
      rw [show idx + (j + 1) = idx + 1 + j by omega]
      rfl

/-- A writable account is written back from its one full slot, also when it holds 0 lamports. -/
theorem commitIx_writable_slot (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (sPost : SvmState)
    {k : Pubkey} (hw : metaIsWritable ms k = true) :
    ∃ (j : Nat) (hj : j < ms.length), ms[j].key = k ∧
      ((txAccSpecs c ms sg)[j]'(by rwa [txAccSpecs_length])).isDup = false ∧
      (commitIx c ms sg sPost).accts k = some (readChainAcctFromSlot sPost k
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty k).executable) := by
  have hMem : ∃ m ∈ ms, m.key = k := by
    obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨m, hm, hc.1⟩
  obtain ⟨j, hj, hK, hD⟩ := txAccSpecs_exists_nonDup_of_mem c ms sg hMem
  obtain ⟨j, h1, h2, hK, hD, h⟩ := commitIxAcctsGo_writable ms (txAccSpecs c ms sg) sPost hw ms
    (txAccSpecs c ms sg) 0 c.accts ⟨j, hj, by rwa [txAccSpecs_length], hK, hD⟩
  have hExec : ((txAccSpecs c ms sg)[j].isExecutable != 0) = (c.acctOrEmpty k).executable := by
    have hF := (txAccSpecs_nonDup_fields c ms sg h1 hD).2.2.2.2.2.1
    rw [hF, hK]
    cases (c.acctOrEmpty k).executable
    · rfl
    · rfl
  rw [hExec, Nat.zero_add] at h
  exact ⟨j, h1, hK, hD, h⟩

/-- Every byte of the header of a slot is outside the data that a handler may have written. -/
theorem header_kept (b : TxSlotBundle c ms sg ix pid ms.length) {dirty : List (Fin ms.length)}
    {j : Nat} (hj : j < ms.length) (hnd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false)
    {y : Ptr} (lo : (b.slotPtr j).toNat ≤ y.toNat) (hi : y.toNat < (b.slotPtr j).toNat + 88) :
    ¬ dirtyData b dirty y := by
  rintro ⟨i, -, hI, hIn⟩
  have hBI := slot_bounds b hI
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i) (by omega)
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  change inSpanNat (AccountView.dataPtr (b.slotPtr i)) _ y at hIn
  unfold inSpanNat at hIn
  by_cases same : j = i.val
  · subst same
    omega
  · have apart := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB hj i.isLt same hnd (b.hNonDup i hI)
    dsimp only at apart
    change (b.slotPtr j).toNat + _ + _ + _ ≤ (b.slotPtr i).toNat ∨
      (b.slotPtr i).toNat + _ + (b.acct i).data.size + _ ≤ (b.slotPtr j).toNat at apart
    omega

/-- And so is the program id. -/
theorem program_kept (b : TxSlotBundle c ms sg ix pid ms.length) {dirty : List (Fin ms.length)} {y : Ptr}
    (lo : b.progIdPtr.toNat ≤ y.toNat) : ¬ dirtyData b dirty y := by
  rintro ⟨i, -, hI, hIn⟩
  have hBI := slot_bounds b hI
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i) (by omega)
  have hP := b.disj_progId hI
  change inSpanNat (AccountView.dataPtr (b.slotPtr i)) _ y at hIn
  unfold inSpanNat at hIn
  omega

/-- The slot from which `commitIx` takes a writable account is its one full slot. -/
theorem commit_slot (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (s : SvmState) {j : Nat}
    (hj : j < ms.length) (hnd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false)
    (hw : metaIsWritable ms ms[j].key = true) :
    (commitIx c ms sg s).accts ms[j].key = some (readChainAcctFromSlot s ms[j].key
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty ms[j].key).executable) := by
  obtain ⟨i, hi, same, hI, at_⟩ := commitIx_writable_slot c ms sg s hw
  by_cases eq : i = j
  · subst eq
    exact at_
  · exact absurd same (txAccSpecs_nonDup_key_ne c ms sg hi hj eq hI hnd)

/-- Two states in which a slot has the same owner, length and data give accounts that differ only in lamports. -/
theorem read_kept (b : TxSlotBundle c ms sg ix pid ms.length) {j n : Nat} {k : Pubkey}
    (hB : (b.slotPtr j).toNat + 88 + n + 10240 < 2 ^ 64) {s post : SvmState} (exec : Bool)
    (size : (s.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat = n)
    (h : ∀ x : Ptr, inSpanNat (b.slotPtr j) (88 + n) x →
      ¬ inSpan (b.slotPtr j + ABI.accLamportsOffset) 8 x → post.mem x = s.mem x) :
    readChainAcctFromSlot post k (b.slotPtr j) exec =
      { readChainAcctFromSlot s k (b.slotPtr j) exec with
        lamports := post.readU64 (b.slotPtr j + ABI.accLamportsOffset) } := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 := ptr_add (b := b.slotPtr j) ABI.accLamportsOffset 72 (by omega)
  have h80 := ptr_add (b := b.slotPtr j) ABI.accDataLenOffset 80 (by omega)
  have hO := ownerPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
  have g : ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat → x.toNat < (b.slotPtr j).toNat + 88 + n →
      (x.toNat < (b.slotPtr j).toNat + 72 ∨ (b.slotPtr j).toNat + 80 ≤ x.toNat) → post.mem x = s.mem x :=
    fun x h1 h2 h3 => h x ⟨by omega, by omega⟩ (fun hIn => by
      unfold inSpan at hIn
      omega)
  have eO : readPubkey post (AccountView.ownerPtr (b.slotPtr j)) =
      readPubkey s (AccountView.ownerPtr (b.slotPtr j)) :=
    readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact g x (by omega) (by omega) (by omega)
  have eL : post.readU64 (b.slotPtr j + ABI.accDataLenOffset) = s.readU64 (b.slotPtr j + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact g x (by omega) (by omega) (by omega)
  have eD : readByteArray post (AccountView.dataPtr (b.slotPtr j)) n =
      readByteArray s (AccountView.dataPtr (b.slotPtr j)) n := by
    refine readByteArray_eq_of_bytes (readByteArray_size ..) fun i hi => ?_
    have hK : (AccountView.dataPtr (b.slotPtr j) + UInt64.ofNat i).toNat =
        (AccountView.dataPtr (b.slotPtr j)).toNat + i := u64_add_ofNat_toNat_noWrap (by omega)
    exact (g _ (by omega) (by omega) (by omega)).trans (byteArrayRead_readByteArray s _ _ i hi).symm
  unfold readChainAcctFromSlot
  dsimp only
  rw [eO, eL, size, eD]

/-- What a handler leaves on the chain depends only on the memory of the accounts, not on its stack. -/
theorem commit_above (b : TxSlotBundle c ms sg ix pid ms.length) {dirty : List (Fin ms.length)} {s t : SvmState}
    (frame : MemStackOr b.sPre s (dirtyData b dirty))
    (same : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) (k : Pubkey) :
    (commitIx c ms sg t).acctOrEmpty k = (commitIx c ms sg s).acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  by_cases hw : metaIsWritable ms k = true
  · obtain ⟨j, hj, rfl, hnd, at_⟩ := commitIx_writable_slot c ms sg s hw
    have info := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
    have lo : ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := info.1
    have hi : (b.slotPtr j).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size + 10240 < 2 ^ 64 := info.2.1
    have hLen : b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty ms[j].key).data.size := info.2.2.2.2.2.2.1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hL := ptr_add (b := b.slotPtr j) ABI.accDataLenOffset 80 (by omega)
    have hB := ptr_add (b := b.slotPtr j) ABI.accLamportsOffset 72 (by omega)
    have size : (s.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty ms[j].key).data.size := by
      rw [readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) (fun y hy => by
        unfold inSpan at hy
        exact frame y fun h => h.elim (fun h' => by omega) (header_kept b hj hnd (by omega) (by omega))),
        hLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have lamports : t.readU64 (b.slotPtr j + ABI.accLamportsOffset) =
        s.readU64 (b.slotPtr j + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun y hy => same y (by
        unfold inSpan at hy
        omega)
    have read := read_kept b (k := ms[j].key) hi (post := t) (c.acctOrEmpty ms[j].key).executable size
      fun y hy _ => same y (Nat.le_trans lo hy.1)
    rw [lamports] at read
    rw [commit_slot c ms sg s hj hnd hw, commit_slot c ms sg t hj hnd hw]
    exact read
  · rw [commitIx_readOnly_eq c ms sg s (Bool.eq_false_iff.mpr hw), commitIx_readOnly_eq c ms sg t
      (Bool.eq_false_iff.mpr hw)]

end LeanSVM.Verify.DslCreateRecord

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCreateRecord."
