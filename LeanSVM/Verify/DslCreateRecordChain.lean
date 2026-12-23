import LeanSVM.Verify.DslCreateRecordRun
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
open LeanSVM.Verify.DslLifecycle LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SvmPeel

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

private theorem slots_apart (b : TxSlotBundle c ms sg ix pid ms.length) {i j : Fin ms.length}
    (hne : i ≠ j) (hi : b.nonDup i = true) (hj : b.nonDup j = true) :
    (b.slotPtr i).toNat + 88 + (b.acct i).data.size + 10240 ≤ (b.slotPtr j).toNat ∨
    (b.slotPtr j).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr i).toNat :=
  serializeTx_nonDup_disj_slots c ms sg ix pid b.hB i.isLt j.isLt (fun h => hne (Fin.ext h))
    (b.hNonDup i hi) (b.hNonDup j hj)

private theorem slot_bounds (b : TxSlotBundle c ms sg ix pid ms.length) {i : Fin ms.length}
    (hi : b.nonDup i = true) :
    ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat ∧
    (b.slotPtr i).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 :=
  ⟨(b.slot_info hi).1, (b.slot_info hi).2.1⟩

/-- Creation never writes the key field of any slot. -/
private theorem keySafe_slot (b : TxSlotBundle c ms sg ix pid ms.length) {P T j : Fin ms.length}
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

private theorem layout_of_slots (b : TxSlotBundle c ms sg ix pid ms.length) {S P T : Fin ms.length}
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

/-! ### Trailing word writes -/

private theorem writeWords_outside {p x : Ptr} {n : Nat} (hNW : p.toNat + n < 2 ^ 64)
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

private theorem writeWords_read {p : Ptr} : ∀ (fs : Contract.Words) (s : SvmState) (ba : ByteArray),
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

/-- Reading back a slot whose owner, length and data are unchanged. -/
private theorem read_unchanged (b : TxSlotBundle c ms sg ix pid ms.length) {j : Nat} (hj : j < ms.length)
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

private theorem emit_ok {w : Writes} {p : Ptr} {s t : SvmState} (h : w.emit p (pure ()) s = .ok () t) :
    t = Contract.writeWords p s w.words := by
  rw [w.valid] at h
  revert h
  generalize w.words = fs
  induction fs generalizing s with
  | nil => exact fun h => ((pure_ok_iff ..).mp h).2
  | cons f rest ih => exact fun h => ih h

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

/-- **Chain result of `createRecord`.** After every successful run the accounts read exactly as
    `createRecordEffect`, and the record exists. The next two facts say that its lamport arithmetic is
    exact: `payer` had what it paid, and the target's sum does not wrap. The rest is what the step checked:
    before, the target belonged to the System program and had no data. The first slot is the System program,
    and `payer` and target are writable and differ.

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
    excludes that. -/
theorem createRecord_commit {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyNested progId hCpi)
    (b : TxSlotBundle c ms sg ix pid ms.length) {S P T : Fin ms.length} (hS : b.nonDup S = true)
    (hP : b.nonDup P = true) (hT : b.nonDup T = true) {lamports space : UInt64} {sig : Ptr}
    {fields : Writes}
    {fits : ∀ w ∈ fields.words, w.1.toNat + 8 ≤ space.toNat} {s post : SvmState}
    (frame : MemStackOr b.sPre s (fun _ => False))
    (hHand : s.cpiHandler = hCpi)
    (hRoom : 480 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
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
  obtain ⟨_, t, hOk, hEmit⟩ := (bind_ok_iff ..).mp hOk
  have hPost := emit_ok hEmit
  have hFit : Contract.Fits space.toNat fields.words := fits
  dsimp only
  clear hEmit
  revert hFit hPost
  generalize fields.words = fields
  intro hPost hFit
  have iT := b.slot_info hT
  have iP := b.slot_info hP
  have hBP := slot_bounds b hP
  have hBT := slot_bounds b hT
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have sPreMem : ∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat → s.mem y = b.sPre.mem y := fun y hy =>
    frame y fun h => h.elim (fun h' => absurd h' (Nat.not_lt.mpr hy)) id
  have flag : ∀ {j : Fin ms.length}, b.nonDup j = true →
      s.mem (b.slotPtr j + ABI.accIsWritableOffset) ≠ 0 → metaIsWritable ms (b.key j) = true :=
    fun {j} hj h => by
      have hB := slot_bounds b hj
      have h2 := ptr_add (b := b.slotPtr j) ABI.accIsWritableOffset 2 (by omega)
      rw [sPreMem _ (by omega)] at h
      exact (b.slot_info hj).2.2.2.2.2.2.2.2.1.mp h
  have keyAt : ∀ {j : Fin ms.length}, b.nonDup j = true → accKey s (b.slotPtr j) = b.key j :=
    fun {j} hj => by
      have hB := slot_bounds b hj
      have hK := keyPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      refine (readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => sPreMem y ?_).trans
        (b.slot_info hj).2.2.2.1
      unfold inSpan at hy
      omega
  have hG := (requireCreatable_ok (bind_ok_iff .. |>.mp hOk).choose_spec.choose_spec.1).2
  have hNe : P ≠ T := fun e => hG.2.2.2 (by rw [e])
  have hWP := flag hP hG.2.1
  have hWT := flag hT hG.2.2.1
  have R := allocateRecord_ok hPol hHand hRoom (layout_of_slots b hS hP hT hNe) hOk
  have hApart := slots_apart b hNe hP hT
  have hOwnKey : readPubkey s b.progIdPtr = pid := by
    have hPid := b.disj_progId hP
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine (readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => sPreMem y ?_).trans b.lift_progId
    unfold inSpan at hy
    omega
  have hSp := UInt64.le_iff_toNat_le.mp R.spaceLe
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hPL := ptr_add (b := b.slotPtr P) ABI.accLamportsOffset 72 (by omega)
  have hTL := ptr_add (b := b.slotPtr T) ABI.accLamportsOffset 72 (by omega)
  have hTD := ptr_add (b := b.slotPtr T) ABI.accDataLenOffset 80 (by omega)
  have hTO := ownerPtr_toNat_of_lt (a := b.slotPtr T) (by omega)
  have hTB := dataPtr_toNat_of_lt (a := b.slotPtr T) (by omega)
  have postMem : ∀ y : Ptr, ¬ inSpanNat (AccountView.dataPtr (b.slotPtr T))
      space.toNat y → post.mem y = t.mem y := fun y hy => by
    rw [hPost]
    exact writeWords_outside (by omega) hy fields t hFit
  have lam0 : ∀ i, b.nonDup i = true → s.readU64 (b.slotPtr i + ABI.accLamportsOffset) =
      (b.acct i).lamports := fun i hi => by
    have hB := slot_bounds b hi
    have hL := ptr_add (b := b.slotPtr i) ABI.accLamportsOffset 72 (by omega)
    refine (readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => sPreMem y ?_).trans
      (b.slot_info hi).2.2.2.2.2.1
    unfold inSpan at hy
    omega
  have hOwner0 : (b.acct T).owner = systemProgId := by
    have hB := slot_bounds b hT
    refine ((readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => sPreMem y ?_).trans
      (b.slot_info hT).2.2.2.2.1).symm.trans R.wasSystem
    unfold inSpan at hy
    omega
  have hData0 : (b.acct T).data.size = 0 := by
    have hB := slot_bounds b hT
    have hL : UInt64.ofNat (b.acct T).data.size = 0 :=
      ((readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => sPreMem y (by
        unfold inSpan at hy
        omega)).trans (b.slot_info hT).2.2.2.2.2.2.1).symm.trans R.wasEmpty
    have hN := congrArg UInt64.toNat hL
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
    exact hN
  have lamT : post.readU64 (b.slotPtr T + ABI.accLamportsOffset) =
      (b.acct T).lamports +
        topUp (b.acct T).lamports lamports := by
    rw [readU64_eq_of_memEqRange (s1 := post) (s2 := t) (by omega) (fun y hy => postMem y fun h => by
      unfold inSpan at hy
      unfold inSpanNat at h
      omega)]
    rw [R.targetLamports, lam0 T hT]
  have lamP : post.readU64 (b.slotPtr P + ABI.accLamportsOffset) =
      (b.acct P).lamports -
        topUp (b.acct T).lamports lamports := by
    rw [readU64_eq_of_memEqRange (s1 := post) (s2 := t) (by omega) (fun y hy => postMem y fun h => by
      unfold inSpan at hy
      unfold inSpanNat at h
      omega)]
    rw [R.payerLamports, lam0 P hP, lam0 T hT]
  have hFunds := R.funded
  have hOver := R.noOverflow
  rw [lam0 T hT, lam0 P hP] at hFunds
  rw [lam0 T hT] at hOver
  have written : ∀ k, metaIsWritable ms k = true → (commitIx c ms sg post).accts k =
      some (createRecordEffect c pid (b.key P) (b.key T) lamports space fields k) := fun k hw => by
    unfold createRecordEffect
    obtain ⟨j, hj, hkj, hnd, hC⟩ := commitIx_writable_slot c ms sg post hw
    rw [hC]
    subst hkj
    by_cases hJT : j = T.val
    · subst hJT
      have hK : ms[T.val].key = b.key T := rfl
      rw [hK, ite_eq_left rfl]
      have hRead : readChainAcctFromSlot post (b.key T) (b.slotPtr T)
          (c.acctOrEmpty (b.key T)).executable =
          { c.acctOrEmpty (b.key T) with
            owner := pid
            lamports := (b.acct T).lamports + topUp (b.acct T).lamports lamports
            data := applyWordsBytes (zeroData space) fields } := by
        have eO : readPubkey post (AccountView.ownerPtr (b.slotPtr T)) = pid := by
          refine (readPubkey_eq_of_memEqRange (by omega) fun y hy => postMem y fun h => ?_).trans
            (R.owner.trans hOwnKey)
          unfold inSpan at hy
          unfold inSpanNat at h
          omega
        have eL : post.readU64 (b.slotPtr T + ABI.accDataLenOffset) = space := by
          refine (readU64_eq_of_memEqRange (by omega) fun y hy => postMem y fun h => ?_).trans R.length
          unfold inSpan at hy
          unfold inSpanNat at h
          omega
        have eD : readByteArray post (AccountView.dataPtr (b.slotPtr T))
            space.toNat = applyWordsBytes (zeroData space) fields := by
          have hZ : readByteArray t (AccountView.dataPtr (b.slotPtr T))
              (zeroData space).size = zeroData space :=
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
        unfold readChainAcctFromSlot
        dsimp only
        rw [eO, eL, eD, lamT]
        congr 1
        exact (acctOrEmpty_key c _).symm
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
      -- Everything in slot `j` except, for the payer, its lamports is unchanged.
      have hUn : ∀ y : Ptr, inSpanNat (b.slotPtr j) (88 + (c.acctOrEmpty ms[j].key).data.size) y →
          ¬ inSpan (b.slotPtr P + ABI.accLamportsOffset) 8 y →
          post.mem y = b.sPre.mem y := fun y hy hyP => by
        unfold inSpanNat at hy
        refine (postMem y fun h => ?_).trans ((R.frame y (by omega) fun h => ?_).trans (sPreMem y (by omega)))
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
        have hR := read_unchanged b hj hnd (post := post) fun y h1 _ h3 => hUn y h1 h3
        have hK : ms[P.val].key = b.key P := rfl
        rw [ite_eq_left hK, ← hK]
        refine congrArg some (hR.trans ?_)
        rw [lamP]
        rfl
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
            post.mem y = b.sPre.mem y := fun y hy => hUn y hy fun h => by
          unfold inSpanNat at hy
          unfold inSpan at h
          omega
        have hR := read_unchanged b hj hnd (post := post) fun y h1 _ _ => hAll y h1
        have hL : post.readU64 (b.slotPtr j + ABI.accLamportsOffset) = (c.acctOrEmpty ms[j].key).lamports :=
          (readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => hAll y (by
            unfold inSpan at hy
            unfold inSpanNat
            omega)).trans iJ.2.2.2.2.2.1
        rw [ite_eq_right hKP]
        refine congrArg some (hR.trans ?_)
        rw [hL]
  refine ⟨funext fun k => ?_, written _ hWT, UInt64.le_iff_toNat_le.mpr hFunds, hOver,
    ⟨hOwner0, hData0⟩, (keyAt hS).symm.trans hG.1, hWP, hWT, fun h => hG.2.2.2 ((keyAt hP).trans (h.trans
      (keyAt hT).symm))⟩
  by_cases hw : metaIsWritable ms k = true
  · unfold Chain.acctOrEmpty
    rw [written k hw]
  · have hKT : k ≠ b.key T := fun h => hw (h ▸ hWT)
    have hKP : k ≠ b.key P := fun h => hw (h ▸ hWP)
    unfold createRecordEffect
    dsimp only
    rw [ite_eq_right hKT, ite_eq_right hKP]
    unfold Chain.acctOrEmpty
    rw [commitIx_readOnly_eq c ms sg post (Bool.eq_false_iff.mpr hw)]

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
