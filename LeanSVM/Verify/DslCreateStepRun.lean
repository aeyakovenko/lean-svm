import LeanSVM.Verify.DslCreateStep
import LeanSVM.Verify.DslCreateRecordRent
import LeanSVM.Verify.DslCreateRecordFacts
import LeanSVM.Verify.HandlerCpiWriteback

/-!
# LeanSVM.Verify.DslCreateStepRun

What a successful `CreateCall.run` did, from the state in which it starts. Before it, the handler may have written the
data of its own accounts. For a whole instruction see `TransactionHandlerCreate`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.HandlerCpiWriteback
open LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.DslLifecycle

/-- `payer` created `record`: an account of the program `pid` with `size` bytes. -/
structure Created (c c' : Chain) (pid payer record : Pubkey) (size : UInt64) (contents : Contract.Words) : Prop where
  /-- It was unused: no data, and no program had it. -/
  unused : (c.acctOrEmpty record).owner = systemProgId ∧ (c.acctOrEmpty record).data.size = 0
  /-- It exists. Every byte is what `contents` says, or 0. -/
  there : c'.accts record = some { c.acctOrEmpty record with
    owner := pid, lamports := (c'.acctOrEmpty record).lamports, data := applyWordsBytes (zeroData size) contents }
  /-- It holds the rent-exempt minimum, or more if more was there. -/
  rent : (c'.acctOrEmpty record).lamports.toNat =
    max (c.acctOrEmpty record).lamports.toNat (rentExemptMinBalance c.rent size.toNat)
  /-- Never 0, so the account is not removed when the transaction ends. -/
  stays : (c'.acctOrEmpty record).lamports ≠ 0
  /-- The payer paid exactly what was missing. -/
  paid : (c'.acctOrEmpty record).lamports.toNat + (c'.acctOrEmpty payer).lamports.toNat =
    (c.acctOrEmpty record).lamports.toNat + (c.acctOrEmpty payer).lamports.toNat
  /-- Nothing else of the payer changed. -/
  payerKept : c'.acctOrEmpty payer = { c.acctOrEmpty payer with lamports := (c'.acctOrEmpty payer).lamports }
  different : payer ≠ record
  /-- Lamports are taken only from an account without data, so never from a record. -/
  payerEmpty : (c.acctOrEmpty record).lamports.toNat < rentExemptMinBalance c.rent size.toNat →
    (c.acctOrEmpty payer).data.size = 0
  /-- And only from an account of the System program, so never from another program's account. -/
  payerSystem : (c.acctOrEmpty record).lamports.toNat < rentExemptMinBalance c.rent size.toNat →
    (c.acctOrEmpty payer).owner = systemProgId

/-- `Created` for any new owner and any data. -/
structure CreatedAs (c c' : Chain) (owner payer record : Pubkey) (size : UInt64) (data : ByteArray) : Prop where
  unused : (c.acctOrEmpty record).owner = systemProgId ∧ (c.acctOrEmpty record).data.size = 0
  there : c'.accts record = some { c.acctOrEmpty record with
    owner := owner, lamports := (c'.acctOrEmpty record).lamports, data := data }
  rent : (c'.acctOrEmpty record).lamports.toNat =
    max (c.acctOrEmpty record).lamports.toNat (rentExemptMinBalance c.rent size.toNat)
  stays : (c'.acctOrEmpty record).lamports ≠ 0
  paid : (c'.acctOrEmpty record).lamports.toNat + (c'.acctOrEmpty payer).lamports.toNat =
    (c.acctOrEmpty record).lamports.toNat + (c.acctOrEmpty payer).lamports.toNat
  payerKept : c'.acctOrEmpty payer = { c.acctOrEmpty payer with lamports := (c'.acctOrEmpty payer).lamports }
  different : payer ≠ record
  payerEmpty : (c.acctOrEmpty record).lamports.toNat < rentExemptMinBalance c.rent size.toNat →
    (c.acctOrEmpty payer).data.size = 0
  payerSystem : (c.acctOrEmpty record).lamports.toNat < rentExemptMinBalance c.rent size.toNat →
    (c.acctOrEmpty payer).owner = systemProgId

/-- The bytes of a new token account of the classic SPL Token program: the mint, the authority and the state
"initialized" (byte 108). Every other byte is 0, so it holds no tokens, has no delegate and no close authority, and is
not frozen. -/
def tokenAccountData (mint authority : Pubkey) : ByteArray :=
  ⟨(pubkeyToBytes mint ++ pubkeyToBytes authority ++ List.replicate 44 0 ++ [1] ++ List.replicate 56 0).toArray⟩

/-- `payer` created the token account `account` of `mint`, whose authority is `authority`. -/
abbrev CreatedToken (c c' : Chain) (payer account mint authority : Pubkey) : Prop :=
  CreatedAs c c' splTokenProgId payer account 165 (tokenAccountData mint authority)

namespace CreateCall

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Two states that commit the same balances and contents commit the same account. -/
private theorem same_account {s t : SvmState} {k : Pubkey}
    (same : (commitIx c ms sg t).acctOrEmpty k = (commitIx c ms sg s).acctOrEmpty k) :
    (commitIx c ms sg t).accts k = (commitIx c ms sg s).accts k := by
  by_cases hw : metaIsWritable ms k = true
  · have there : ∀ u, ∃ a, (commitIx c ms sg u).accts k = some a := fun u => by
      obtain ⟨_, _, -, -, got⟩ := commitIx_writable_slot c ms sg u hw
      exact ⟨_, got⟩
    obtain ⟨a, one⟩ := there s
    obtain ⟨b, two⟩ := there t
    unfold Chain.acctOrEmpty at same
    rw [one, two] at same
    rw [one, two]
    exact congrArg some same
  · rw [commitIx_readOnly_eq c ms sg t (Bool.eq_false_iff.mpr hw), commitIx_readOnly_eq c ms sg s
      (Bool.eq_false_iff.mpr hw)]

private theorem effect_target {owner payer record : Pubkey} {lamports : UInt64} {data : ByteArray} :
    let a := createAccountEffect c owner payer record lamports data record
    a = { c.acctOrEmpty record with owner := owner, lamports := a.lamports, data := data } := by
  unfold createAccountEffect
  simp

private theorem effect_payer {owner payer record : Pubkey} {lamports : UInt64} {data : ByteArray}
    (apart : payer ≠ record) :
    let a := createAccountEffect c owner payer record lamports data payer
    a = { c.acctOrEmpty payer with lamports := a.lamports } := by
  unfold createAccountEffect
  simp [apart]

private theorem effect_other {owner payer record k : Pubkey} {lamports : UInt64} {data : ByteArray}
    (notPayer : k ≠ payer) (notRecord : k ≠ record) :
    createAccountEffect c owner payer record lamports data k = c.acctOrEmpty k := by
  unfold createAccountEffect
  simp [notPayer, notRecord]

/-- The facts of `Created`, from the accounts that a creation step leaves. `c'` is the chain with the writes of the
handler, which wrote neither the payer nor the new account. -/
private theorem createdAs_of_effect {c' after : Chain} {owner payer record : Pubkey} {lamports size : UInt64}
    {data : ByteArray} (all : after.acctOrEmpty = createAccountEffect c' owner payer record lamports data)
    (there : after.accts record = some (createAccountEffect c' owner payer record lamports data record))
    (offPayer : c'.acctOrEmpty payer = c.acctOrEmpty payer)
    (offRecord : c'.acctOrEmpty record = c.acctOrEmpty record)
    (funded : topUp (c.acctOrEmpty record).lamports lamports ≤ (c.acctOrEmpty payer).lamports)
    (noWrap : (c.acctOrEmpty record).lamports.toNat + (topUp (c.acctOrEmpty record).lamports lamports).toNat < 2 ^ 64)
    (unused : (c.acctOrEmpty record).owner = systemProgId ∧ (c.acctOrEmpty record).data.size = 0)
    (apart : payer ≠ record) (least : rentExemptMinBalance c.rent size.toNat = lamports.toNat)
    (positive : 0 < lamports.toNat)
    (empty : topUp (c.acctOrEmpty record).lamports lamports ≠ 0 → (c.acctOrEmpty payer).data.size = 0)
    (wallet : topUp (c.acctOrEmpty record).lamports lamports ≠ 0 → (c.acctOrEmpty payer).owner = systemProgId) :
    CreatedAs c after owner payer record size data := by
  have target := effect_target (c := c') (owner := owner) (payer := payer) (record := record)
    (lamports := lamports) (data := data)
  dsimp only at target
  rw [← all, offRecord] at target
  have held : (after.acctOrEmpty record).lamports =
      (c.acctOrEmpty record).lamports + topUp (c.acctOrEmpty record).lamports lamports := by
    rw [all]
    unfold createAccountEffect
    simp [offRecord]
  have paidBy : (after.acctOrEmpty payer).lamports =
      (c.acctOrEmpty payer).lamports - topUp (c.acctOrEmpty record).lamports lamports := by
    rw [all]
    unfold createAccountEffect
    simp [apart, offPayer, offRecord]
  have most := topUp_toNat (c.acctOrEmpty record).lamports lamports
  have holds : (after.acctOrEmpty record).lamports.toNat =
      max (c.acctOrEmpty record).lamports.toNat (rentExemptMinBalance c.rent size.toNat) := by
    rw [held, UInt64.toNat_add, Nat.mod_eq_of_lt noWrap, least, most]
  have sum : (after.acctOrEmpty record).lamports.toNat + (after.acctOrEmpty payer).lamports.toNat =
      (c.acctOrEmpty record).lamports.toNat + (c.acctOrEmpty payer).lamports.toNat := by
    have enough := UInt64.le_iff_toNat_le.mp funded
    rw [held, paidBy, UInt64.toNat_add, Nat.mod_eq_of_lt noWrap, UInt64.toNat_sub_of_le _ _ funded]
    omega
  have short (h : (c.acctOrEmpty record).lamports.toNat < rentExemptMinBalance c.rent size.toNat) :
      topUp (c.acctOrEmpty record).lamports lamports ≠ 0 := fun none => by
    have zero : (0 : UInt64).toNat = 0 := rfl
    have p := congrArg UInt64.toNat none
    rw [zero] at p
    rw [p] at most
    omega
  refine ⟨unused, ?_, holds, fun zero => ?_, sum, ?_, apart, fun h => empty (short h), fun h => wallet (short h)⟩
  · rw [there, ← target, all]
  · rw [zero] at holds
    have zero' : (0 : UInt64).toNat = 0 := rfl
    omega
  · have at_ := effect_payer (c := c') (owner := owner) (payer := payer) (record := record)
      (lamports := lamports) (data := data) apart
    dsimp only at at_
    rwa [← all, offPayer] at at_

theorem rent_calls {space v : UInt64} {small : space ≤ 10240} {s t : SvmState}
    (run : rentMinimum space small s = .ok v t) : t.cpiCalls = s.cpiCalls := by
  have rent (p : Ptr) : CallRecord.KeepsCalls (getRent p) := fun _ _ _ h => by
    unfold getRent sysGetRent at h
    repeat' split at h
    all_goals
      cases h
      try rfl
  have require (b : Bool) (e : UInt64) : CallRecord.KeepsCalls (SolanaM.require b e) := fun _ _ _ h => by
    rw [((require_ok_iff ..).mp h).2]
  have load (p off : UInt64) : CallRecord.KeepsCalls (loadU64 p off) := fun _ _ _ h => by
    cases h
    rfl
  refine CallRecord.KeepsCalls.bind (CallRecord.keeps_stackAlloc _) (fun buf => .bind (rent buf) fun _ =>
    .bind (require _ _) fun _ => .bind (load _ _) fun _ => .bind (load _ _) fun _ =>
    .bind (require _ _) fun _ => ?_) _ _ _ run
  dsimp only
  split
  · exact .pure _
  · exact .bind (require _ _) fun _ => .pure _

theorem rent_lens {space v : UInt64} {small : space ≤ 10240} {s t : SvmState}
    (run : rentMinimum space small s = .ok v t) : t.callerSlots = s.callerSlots := by
  have rent (p : Ptr) : CallLinked.KeepsTables (getRent p) := fun _ _ _ h => by
    unfold getRent sysGetRent at h
    repeat' split at h
    all_goals
      cases h
      try exact ⟨rfl, rfl⟩
  have require (b : Bool) (e : UInt64) : CallLinked.KeepsTables (SolanaM.require b e) := fun _ _ _ h => by
    rw [((require_ok_iff ..).mp h).2]
    exact ⟨rfl, rfl⟩
  have load (p off : UInt64) : CallLinked.KeepsTables (loadU64 p off) := fun _ _ _ h => by
    cases h
    exact ⟨rfl, rfl⟩
  have all : CallLinked.KeepsTables (rentMinimum space small) := by
    refine CallLinked.KeepsTables.bind (CallLinked.KeepsTables.stack _) fun buf => .bind (rent buf) fun _ =>
      .bind (require _ _) fun _ => .bind (load _ _) fun _ => .bind (load _ _) fun _ =>
      .bind (require _ _) fun _ => ?_
    dsimp only
    split
    · exact .pure _
    · exact .bind (require _ _) fun _ => .pure _
  exact (all _ _ _ run).2

/-- **What the step did.** `s` is the state after the writes of the handler, `mid` the chain with those writes. They
    wrote neither the payer nor the new account (`offPayer`, `offRecord`). -/
theorem ran {ι α β : Type} (create : CreateCall ι α β) (signer : PdaSigner ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    {dirty : List (Fin ms.length)} {s done : SvmState} (memory : MemStackOr b.sPre s (dirtyData b dirty))
    (lens : s.callerSlots = b.sPre.callerSlots) (policy : CpiPolicyNested pid s.cpiHandler) (rent : s.rent = c.rent)
    (room : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) {v : α} {slot : UInt64} {new : β}
    (offPayer : (commitIx c ms sg s).acctOrEmpty (b.key (idx create.payer)) = c.acctOrEmpty (b.key (idx create.payer)))
    (offRecord : (commitIx c ms sg s).acctOrEmpty (b.key (idx create.address.account)) =
      c.acctOrEmpty (b.key (idx create.address.account)))
    (run : create.run signer v slot new (Query.slotCursor b idx) s = .ok () done) :
    let payer := b.key (idx create.payer)
    let record := b.key (idx create.address.account)
    payer ∈ sg ∧ b.key (idx create.system) = systemProgId ∧
      Created c (commitIx c ms sg done) pid payer record create.size (create.contents v slot new signer.bump).words ∧
      (∀ k, k ≠ payer → k ≠ record → (commitIx c ms sg done).accts k = (commitIx c ms sg s).accts k) ∧
      OnlySystemCalls s done := by
  unfold CreateCall.run at run
  obtain ⟨signs, _, flag, run⟩ := (bind_ok_iff ..).mp run
  cases flag
  obtain ⟨_, _, need, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨signed, same⟩ := (require_ok_iff ..).mp need
  rw [same] at run
  obtain ⟨group, w, write, run⟩ := (bind_ok_iff ..).mp run
  have signer_ : b.key (idx create.payer) ∈ sg := by
    have kept := b.hdr_unchanged_of_inDirtyDataSlots memory (full create.payer)
    have info := b.slot_info (full create.payer)
    have at1 : (b.slotPtr (idx create.payer) + ABI.accIsSignerOffset).toNat =
        (b.slotPtr (idx create.payer)).toNat + 1 := u64_add_toNat_noWrap (by
      change _ + 1 < _
      omega)
    refine info.2.2.2.2.2.2.2.1.mp fun zero => ?_
    have same : _ = s.mem (b.slotPtr (idx create.payer) + ABI.accIsSignerOffset) := kept _ (by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      unfold inSpan
      omega)
    rw [zero] at same
    exact bne_iff_ne.mp signed same.symm
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have mem : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have low : STACK_MEM_LO.toNat = 8589934592 := rfl
  have h160 : (160 : UInt64).toNat = 160 := rfl
  obtain ⟨w', write', shape, above⟩ := signer.write_frame (Query.slotCursor b idx) s ⟨by omega, room.2⟩
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (write'.symm.trans write)
  have sp : w'.stackSp.toNat = s.stackSp.toNat - 160 := by
    rw [shape]
    exact (u64_sub_toNat_noWrap (by omega)).trans (by rw [h160])
  obtain ⟨_, x, allocate, store⟩ := (bind_ok_iff ..).mp run
  obtain ⟨lamports, r, read, allocate⟩ := (bind_ok_iff ..).mp allocate
  obtain ⟨amount, positive, sp', handler, frame⟩ := rentMinimum_ok create.small ⟨by omega, by omega⟩ (by omega) read
  have handler' : r.cpiHandler = s.cpiHandler := handler.trans (by rw [shape])
  have calls' : r.cpiCalls = s.cpiCalls := (rent_calls read).trans (by rw [shape])
  have memory' : MemStackOr b.sPre r (dirtyData b dirty) := fun y hy => by
    have hy' : STACK_MEM_HI.toNat ≤ y.toNat := Nat.le_of_not_lt fun h => hy (.inl h)
    exact (frame y fun h => h.elim (fun h => absurd h (Nat.not_lt.mpr hy')) id).trans
      ((above y (by omega)).trans (memory y hy))
  have mid : (commitIx c ms sg r).acctOrEmpty = (commitIx c ms sg s).acctOrEmpty :=
    funext (commit_above b memory fun y hy => (frame y fun h => h.elim (fun h => by omega) id).trans
      (above y (by omega)))
  obtain ⟨all, there, funded, noWrap, unused, ⟨system, -, -, apart⟩, made, empty, wallet⟩ := createRecord_commit_after policy b
    (full create.system) (full create.payer) (full create.address.account) memory' handler' ⟨by omega, by omega⟩
    (lens := (rent_lens read).trans (by rw [shape]; exact lens))
    (fields := create.contents v slot new signer.bump) (fits := create.inside v slot new signer.bump)
    ((bind_ok_iff ..).mpr ⟨_, _, allocate, store⟩)
  let payer := b.key (idx create.payer)
  let record := b.key (idx create.address.account)
  let words := (create.contents v slot new signer.bump).words
  have effect : (commitIx c ms sg done).acctOrEmpty = createAccountEffect (commitIx c ms sg s) pid payer record lamports
      (applyWordsBytes (zeroData create.size) words) := by
    rw [all, ← createRecordEffect_eq]
    unfold createRecordEffect
    rw [mid]
  have least : rentExemptMinBalance c.rent create.size.toNat = lamports.toNat := by
    rw [amount, shape, ← rent]
  have lamT : ((commitIx c ms sg r).acctOrEmpty record).lamports = (c.acctOrEmpty record).lamports :=
    (congrArg ChainAcct.lamports (congrFun mid record)).trans (congrArg ChainAcct.lamports offRecord)
  have m := createdAs_of_effect (c := c) (c' := commitIx c ms sg s) (after := commitIx c ms sg done)
    (size := create.size) effect (by
      rw [there, createRecordEffect_eq]
      unfold createAccountEffect
      rw [mid])
    offPayer offRecord funded noWrap unused apart least positive empty wallet
  refine ⟨signer_, system, ⟨m.unused, m.there, m.rent, m.stays, m.paid, m.payerKept, m.different, m.payerEmpty,
    m.payerSystem⟩, fun k notPayer notRecord => ?_, fun call sent => calls' ▸ made call sent⟩
  · exact same_account ((congrFun effect k).trans (effect_other notPayer notRecord))

end CreateCall
namespace CreateTokenCall

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem requireNotWrappedSol_ok {mint : AccountView} {s t : SvmState}
    (run : requireNotWrappedSol mint s = .ok () t) :
    t = s ∧ accKey s mint ≠ nativeMintPubkey := by
  unfold requireNotWrappedSol at run
  obtain ⟨w0, _, h0, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h0
  obtain ⟨w1, _, h1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h1
  obtain ⟨w2, _, h2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h2
  obtain ⟨w3, _, h3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h3
  obtain ⟨other, same⟩ := (require_ok_iff ..).mp run
  refine ⟨same, fun native => ?_⟩
  unfold accKey readPubkey nativeMintPubkey at native
  simp only [Pubkey.mk.injEq] at native
  rw [u64_add_0] at other
  rw [native.1, native.2.1, native.2.2.1, native.2.2.2] at other
  simp at other

private theorem memReadBytes_at (m : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64) (k : Nat), k < n →
    (memReadBytes m p n)[k]? = some (m (p + UInt64.ofNat k))
  | n + 1, p, 0, _ => by simp [memReadBytes]
  | n + 1, p, k + 1, h => by
    change (memReadBytes m (p + 1) n)[k]? = _
    rw [memReadBytes_at m n (p + 1) k (Nat.lt_of_succ_lt_succ h)]
    congr 2
    rw [UInt64.add_assoc, Nat.add_comm k 1, UInt64.ofNat_add]
    rfl

/-- The bytes of a token account that holds the two keys, the amount 0, the state 1 and nothing else. -/
private theorem read_tokenAccountData {s : SvmState} {p : Ptr} {mint authority : Pubkey}
    (mintIs : readPubkey s p = mint) (authorityIs : readPubkey s (p + 32) = authority)
    (amount : s.readU64 (p + 64) = 0)
    (rest : ∀ j, 72 ≤ j → j < 165 → j ≠ 108 → s.mem (p + UInt64.ofNat j) = 0) (state : s.mem (p + 108) = 1) :
    readByteArray s p 165 = tokenAccountData mint authority := by
  have length (k : Pubkey) : (pubkeyToBytes k).length = 32 := rfl
  have size : (tokenAccountData mint authority).size = 165 := rfl
  refine readByteArray_eq_of_bytes size fun j small => ?_
  have inside : j < (tokenAccountData mint authority).size := size ▸ small
  rw [byteArrayRead, dite_eq_left inside]
  change _ = (tokenAccountData mint authority).data[j]'inside
  apply Option.some.inj
  rw [← Array.getElem?_eq_getElem]
  change _ = (pubkeyToBytes mint ++ pubkeyToBytes authority ++ List.replicate 44 0 ++ [1] ++
    List.replicate 56 0).toArray[j]?
  rw [List.getElem?_toArray]
  have key (q : Ptr) (k : Pubkey) (is : readPubkey s q = k) (i : Nat) (h : i < 32) :
      (pubkeyToBytes k)[i]? = some (s.mem (q + UInt64.ofNat i)) := by
    rw [← is, ← memReadBytes_32_eq_pubkeyToBytes]
    exact memReadBytes_at _ _ _ _ h
  by_cases h1 : j < 32
  · rw [List.getElem?_append_left (by
        simp [length]
        omega), List.getElem?_append_left (by
        simp [length]
        omega),
      List.getElem?_append_left (by
            simp [length]
            omega), List.getElem?_append_left (by
            simp [length]
            omega),
      key p mint mintIs j h1]
  by_cases h2 : j < 64
  · rw [List.getElem?_append_left (by
        simp [length]
        omega), List.getElem?_append_left (by
        simp [length]
        omega),
      List.getElem?_append_left (by
            simp [length]
            omega), List.getElem?_append_right (by
            simp [length]
            omega),
      length, key (p + 32) authority authorityIs (j - 32) (by omega)]
    congr 2
    rw [UInt64.add_assoc, show (32 : UInt64) = UInt64.ofNat 32 from rfl, ← UInt64.ofNat_add]
    congr 3
    omega
  by_cases h3 : j < 108
  · rw [List.getElem?_append_left (by
        simp [length]
        omega), List.getElem?_append_left (by
        simp [length]
        omega),
      List.getElem?_append_right (by
            simp [length]
            omega), List.getElem?_replicate,
      ite_eq_left (by
            simp [length]
            omega)]
    refine congrArg some ?_
    by_cases h4 : j < 72
    · have byte := u64ToLeBytes_readU64_get s (p + 64) (j - 64) (by omega)
      rw [amount] at byte
      have zero : (u64ToLeBytes 0)[j - 64]? = some 0 := by
        have : j - 64 < 8 := by omega
        match j - 64, this with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      rw [zero] at byte
      have at_ : p + 64 + UInt64.ofNat (j - 64) = p + UInt64.ofNat j := by
        rw [UInt64.add_assoc, show (64 : UInt64) = UInt64.ofNat 64 from rfl, ← UInt64.ofNat_add]
        congr 2
        omega
      rw [at_] at byte
      exact (Option.some.inj byte).symm
    · exact rest j (by omega) small (by omega)
  by_cases h5 : j = 108
  · subst h5
    exact congrArg some state
  · rw [List.getElem?_append_right (by
        simp [length]
        omega), List.getElem?_replicate,
      ite_eq_left (by
            simp [length]
            omega)]
    exact congrArg some (rest j (by omega) small h5)

/-- The key field of a slot is not among the bytes that the allocation changes. -/
private theorem key_kept (b : TxSlotBundle c ms sg ix pid ms.length) {P T K : Fin ms.length}
    (hP : b.nonDup P = true) (hT : b.nonDup T = true) (hK : b.nonDup K = true) :
    ∀ x, inSpan (AccountView.keyPtr (b.slotPtr K)) 32 x →
      ¬ createFootprint (b.slotPtr P) (b.slotPtr T) 165 x := by
  intro x inKey
  have hBK := slot_bounds b hK
  have hBT := slot_bounds b hT
  have at8 := keyPtr_toNat_of_lt (a := b.slotPtr K) (by omega)
  have safe := (keySafe_slot b hP hT hK at8).apart x inKey
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have owner := ownerPtr_toNat_of_lt (a := b.slotPtr T) (by omega)
  rintro (h | h | h | h | h)
  · exact safe.1 h
  · exact safe.2.1 h
  · exact safe.2.2.1 h
  · unfold inSpan at inKey
    unfold inSpanNat at h
    by_cases same : K = T
    · subst same
      omega
    · have := slots_apart b same hK hT
      omega
  · refine safe.2.2.2 ⟨h.1, Nat.lt_of_lt_of_le h.2 ?_⟩
    omega

/-- **What the step did.** As `CreateCall.ran`. `apart`: the handler does not write the mint or the authority either,
if they are different accounts from the new one. -/
theorem ran {ι : Type} (create : CreateTokenCall ι) (signer : PdaSigner ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    {dirty : List (Fin ms.length)} {s done : SvmState} (memory : MemStackOr b.sPre s (dirtyData b dirty))
    (lens : s.callerSlots = b.sPre.callerSlots) (policy : CpiPolicyNested pid s.cpiHandler) (rent : s.rent = c.rent)
    (room : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0)
    (offPayer : (commitIx c ms sg s).acctOrEmpty (b.key (idx create.payer)) = c.acctOrEmpty (b.key (idx create.payer)))
    (offRecord : (commitIx c ms sg s).acctOrEmpty (b.key (idx create.address.account)) =
      c.acctOrEmpty (b.key (idx create.address.account)))
    (run : create.run signer (Query.slotCursor b idx) s = .ok () done) :
    let payer := b.key (idx create.payer)
    let account := b.key (idx create.address.account)
    payer ∈ sg ∧ b.key (idx create.system) = systemProgId ∧ b.key (idx create.tokenProgram) = splTokenProgId ∧
      b.key (idx create.mint) ≠ nativeMintPubkey ∧
      CreatedToken c (commitIx c ms sg done) payer account (b.key (idx create.mint)) (b.key (idx create.authority)) ∧
      (∀ k, k ≠ payer → k ≠ account → (commitIx c ms sg done).accts k = (commitIx c ms sg s).accts k) ∧
      (∀ call ∈ done.cpiCalls, call ∈ s.cpiCalls ∨ call.program = pubkeyToBytes systemProgId ∨
        call.program = pubkeyToBytes splTokenProgId) := by
  unfold CreateTokenCall.run at run
  obtain ⟨signs, _, flag, run⟩ := (bind_ok_iff ..).mp run
  cases flag
  obtain ⟨_, _, need, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨signed, same⟩ := (require_ok_iff ..).mp need
  rw [same] at run
  obtain ⟨_, _, classic, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨same, t0, t1, t2, t3⟩ := CPI.checkTokenProg_sound _ _ _ classic
  change s.readU64 (AccountView.keyPtr (b.slotPtr (idx create.tokenProgram)) + 0) = _ at t0
  change s.readU64 (AccountView.keyPtr (b.slotPtr (idx create.tokenProgram)) + 8) = _ at t1
  change s.readU64 (AccountView.keyPtr (b.slotPtr (idx create.tokenProgram)) + 16) = _ at t2
  change s.readU64 (AccountView.keyPtr (b.slotPtr (idx create.tokenProgram)) + 24) = _ at t3
  rw [same] at run
  obtain ⟨_, _, wrapped, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨same, notNative⟩ := requireNotWrappedSol_ok wrapped
  change accKey s (b.slotPtr (idx create.mint)) ≠ nativeMintPubkey at notNative
  rw [same] at run
  obtain ⟨group, w, write, run⟩ := (bind_ok_iff ..).mp run
  have signer_ : b.key (idx create.payer) ∈ sg := by
    have kept := b.hdr_unchanged_of_inDirtyDataSlots memory (full create.payer)
    have info := b.slot_info (full create.payer)
    have at1 : (b.slotPtr (idx create.payer) + ABI.accIsSignerOffset).toNat =
        (b.slotPtr (idx create.payer)).toNat + 1 := u64_add_toNat_noWrap (by
      change _ + 1 < _
      omega)
    refine info.2.2.2.2.2.2.2.1.mp fun zero => ?_
    have same : _ = s.mem (b.slotPtr (idx create.payer) + ABI.accIsSignerOffset) := kept _ (by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      unfold inSpan
      omega)
    rw [zero] at same
    exact bne_iff_ne.mp signed same.symm
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have mem : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have low : STACK_MEM_LO.toNat = 8589934592 := rfl
  have h160 : (160 : UInt64).toNat = 160 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨w', write', shape, above⟩ := signer.write_frame (Query.slotCursor b idx) s ⟨by omega, room.2⟩
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (write'.symm.trans write)
  have sp : w'.stackSp.toNat = s.stackSp.toNat - 160 := by
    rw [shape]
    exact (u64_sub_toNat_noWrap (by omega)).trans (by rw [h160])
  obtain ⟨_, t, allocate, init⟩ := (bind_ok_iff ..).mp run
  obtain ⟨lamports, r, read, allocate⟩ := (bind_ok_iff ..).mp allocate
  obtain ⟨amount, positive, sp', handler, frame⟩ := rentMinimum_ok (by decide) ⟨by omega, by omega⟩ (by omega) read
  have handler' : r.cpiHandler = s.cpiHandler := handler.trans (by rw [shape])
  have calls' : r.cpiCalls = s.cpiCalls := (CreateCall.rent_calls read).trans (by rw [shape])
  have memory' : MemStackOr b.sPre r (dirtyData b dirty) := fun y hy => by
    have hy' : STACK_MEM_HI.toNat ≤ y.toNat := Nat.le_of_not_lt fun h => hy (.inl h)
    exact (frame y fun h => h.elim (fun h => absurd h (Nat.not_lt.mpr hy')) id).trans
      ((above y (by omega)).trans (memory y hy))
  have mid : (commitIx c ms sg r).acctOrEmpty = (commitIx c ms sg s).acctOrEmpty :=
    funext (commit_above b memory fun y hy => (frame y fun h => h.elim (fun h => by omega) id).trans
      (above y (by omega)))
  have P := full create.payer
  have T := full create.address.account
  have K := full create.tokenProgram
  -- A key field above the stack reads as it did when the slots were laid out.
  have keyAt : ∀ {j : Fin ms.length}, b.nonDup j = true → accKey r (b.slotPtr j) = b.key j := fun {j} hj => by
    have hB := slot_bounds b hj
    have hK := keyPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
    refine (readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => ?_).trans (b.slot_info hj).2.2.2.1
    unfold inSpan at hy
    exact memory' y fun h => h.elim (fun h' => by omega) (header_kept b j.isLt (b.hNonDup j hj)
      (by omega) (by omega))
  -- The token program's key has not changed.
  have program : accKey r (b.slotPtr (idx create.tokenProgram)) = splTokenProgId := by
    have hB := slot_bounds b K
    have hK := keyPtr_toNat_of_lt (a := b.slotPtr (idx create.tokenProgram)) (by omega)
    have same : accKey r (b.slotPtr (idx create.tokenProgram)) =
        accKey s (b.slotPtr (idx create.tokenProgram)) := by
      refine readPubkey_eq_of_memEqRange (by omega) fun y hy => ?_
      unfold inSpan at hy
      exact (frame y fun h => h.elim (fun h' => by omega) id).trans (above y (by omega))
    rw [same]
    unfold accKey readPubkey splTokenProgId
    rw [u64_add_0] at t0
    rw [t0, t1, t2, t3]
  have programKey : b.key (idx create.tokenProgram) = splTokenProgId := (keyAt K).symm.trans program
  have checked := requireCreatable_ok (bind_ok_iff .. |>.mp allocate).choose_spec.choose_spec.1
  have hNe : idx create.payer ≠ idx create.address.account := fun e => by
    have apart : accKey r (b.slotPtr (idx create.payer)) ≠ accKey r (b.slotPtr (idx create.address.account)) :=
      checked.2.2.2.2
    exact apart (by rw [e])
  have hBK := slot_bounds b K
  have safe : KeySafe (b.slotPtr (idx create.payer)) (b.slotPtr (idx create.address.account))
      (AccountView.keyPtr (b.slotPtr (idx create.tokenProgram))) :=
    keySafe_slot b P T K (keyPtr_toNat_of_lt (by omega))
  have R := allocateRecord_ok (by
        rw [handler']
        exact policy) rfl ⟨by omega, by omega⟩
    { layout_of_slots b (full create.system) P T hNe with ownerSafe := safe }
    (records_of_frame b memory' ((CreateCall.rent_lens read).trans (by rw [shape]; exact lens)) P)
    (records_of_frame b memory' ((CreateCall.rent_lens read).trans (by rw [shape]; exact lens)) T) allocate
  have spT : 224 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := R.stack
    omega
  -- Keys after the allocation.
  have keyAfter : ∀ {j : Fin ms.length}, b.nonDup j = true →
      readPubkey t (AccountView.keyPtr (b.slotPtr j)) = b.key j := fun {j} hj => by
    have hB := slot_bounds b hj
    have hK := keyPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
    refine (readPubkey_eq_of_memEqRange (by omega) fun y hy => ?_).trans (keyAt hj)
    refine R.frame y ?_ (key_kept b P T hj y hy)
    unfold inSpan at hy
    omega
  have hBm := slot_bounds b (full create.mint)
  have hBa := slot_bounds b (full create.authority)
  have hBt := slot_bounds b T
  have atM := keyPtr_toNat_of_lt (a := b.slotPtr (idx create.mint)) (by omega)
  have atA := keyPtr_toNat_of_lt (a := b.slotPtr (idx create.authority)) (by omega)
  have mintSame : accKey r (b.slotPtr (idx create.mint)) = accKey s (b.slotPtr (idx create.mint)) := by
    have hB := slot_bounds b (full create.mint)
    have hK := keyPtr_toNat_of_lt (a := b.slotPtr (idx create.mint)) (by omega)
    refine readPubkey_eq_of_memEqRange (by omega) fun y hy => ?_
    unfold inSpan at hy
    exact (frame y fun h => h.elim (fun h' => by omega) id).trans (above y (by omega))
  have live : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr (idx create.authority))).toNat ∧
      (AccountView.keyPtr (b.slotPtr (idx create.authority))).toNat + 32 < 2 ^ 64 :=
    ⟨by omega, by omega⟩
  have native : isNativeMintKey t.mem (AccountView.keyPtr (b.slotPtr (idx create.mint))) = false := by
    refine Bool.eq_false_iff.mpr fun yes => notNative ?_
    exact mintSame.symm.trans ((keyAt (full create.mint)).trans ((keyAfter (full create.mint)).symm.trans
      ((isNativeMintKey_iff_readPubkey t _).mp yes)))
  obtain ⟨spInit, -, -, -, length, -, isMint, isOwner, isBalance, isState, -, -, outside, zeros⟩ :=
    SplTokenSpecs.tokenInitializeAccount3_ok (hCpi := t.cpiHandler)
      (fun m inv spl op => by
        rw [R.handler, handler']
        exact policy.1 m inv (Or.inr ⟨spl, by
              rw [op]
              decide⟩))
      rfl spT.1 spT.2 hBK.1 (by omega) ((keyAfter K).trans programKey) hBt.1 (by omega) hBm.1 (by omega)
      live.1 live.2 R.record init
  have dataAt := dataPtr_toNat_of_lt (a := b.slotPtr (idx create.address.account)) (by omega)
  have filled : readByteArray done (AccountView.dataPtr (b.slotPtr (idx create.address.account))) (165 : UInt64).toNat =
      tokenAccountData (b.key (idx create.mint)) (b.key (idx create.authority)) := by
    refine read_tokenAccountData ?_ ?_ ?_ (fun j lo hi ne => ?_) ?_
    · unfold splMint SPL_TOKEN_MINT_OFF at isMint
      rw [u64_add_0] at isMint
      exact isMint.trans (keyAfter (full create.mint))
    · exact isOwner.trans (keyAfter (full create.authority))
    · rw [show isNativeMintKey t.mem (AccountView.keyPtr (b.slotPtr (idx create.mint))) = false from native]
        at isBalance
      exact isBalance
    · have at_ (k : Nat) (h : k < 165) :
          (AccountView.dataPtr (b.slotPtr (idx create.address.account)) + UInt64.ofNat k).toNat =
            (AccountView.dataPtr (b.slotPtr (idx create.address.account))).toNat + k :=
        u64_add_ofNat_toNat_noWrap (by omega)
      have h72 : (AccountView.dataPtr (b.slotPtr (idx create.address.account)) + 72).toNat =
          (AccountView.dataPtr (b.slotPtr (idx create.address.account))).toNat + 72 := at_ 72 (by omega)
      have h93 : (93 : UInt64).toNat = 93 := rfl
      refine zeros native _ ⟨by
            rw [at_ j hi]
            omega, by
            rw [at_ j hi]
            omega⟩ fun same => ne ?_
      have h108 : (AccountView.dataPtr (b.slotPtr (idx create.address.account)) + 108).toNat =
          (AccountView.dataPtr (b.slotPtr (idx create.address.account))).toNat + 108 := at_ 108 (by omega)
      have := congrArg UInt64.toNat same
      rw [at_ j hi, h108] at this
      omega
    · exact isState
  have done_ := createAccount_commit_after (space := 165) (by
        rw [handler']
        exact policy) b (full create.system) P T
    memory' rfl ⟨by omega, by omega⟩ safe (show readPubkey r _ = splTokenProgId from program)
    ((CreateCall.rent_lens read).trans (by rw [shape]; exact lens)) allocate
    (fun y high away => outside y high away) filled
  obtain ⟨all, there, funded, noWrap, unused, ⟨system, -, -, apart⟩, made, empty, wallet⟩ := done_
  have effect : (commitIx c ms sg done).acctOrEmpty = createAccountEffect (commitIx c ms sg s) splTokenProgId
      (b.key (idx create.payer)) (b.key (idx create.address.account)) lamports
      (tokenAccountData (b.key (idx create.mint)) (b.key (idx create.authority))) := by
    rw [all]
    unfold createAccountEffect
    rw [mid]
  have least : rentExemptMinBalance c.rent (165 : UInt64).toNat = lamports.toNat := by
    rw [amount, shape, ← rent]
  have m := CreateCall.createdAs_of_effect (c := c) (c' := commitIx c ms sg s) (after := commitIx c ms sg done)
    (size := 165) effect (by
      rw [there]
      unfold createAccountEffect
      rw [mid])
    offPayer offRecord funded noWrap unused apart least positive empty wallet
  refine ⟨signer_, system, programKey, fun native_ =>
    notNative (mintSame.symm.trans ((keyAt (full create.mint)).trans native_)), m,
    fun k notPayer notRecord => ?_, fun call sent => ?_⟩
  · exact CreateCall.same_account ((congrFun effect k).trans (CreateCall.effect_other notPayer notRecord))
  · have header : HeaderOk (b.slotPtr (idx create.tokenProgram)) := ⟨hBK.1, by omega⟩
    have accT : accKey t (b.slotPtr (idx create.tokenProgram)) = splTokenProgId := (keyAfter K).trans programKey
    rcases tokenInitializeAccount3_calls spT header ⟨live.1, Nat.le_of_lt live.2⟩ init call sent with old | token
    · rcases made call old with before | sys
      · exact .inl (calls' ▸ before)
      · exact .inr (.inl sys)
    · exact .inr (.inr (token.trans (congrArg pubkeyToBytes accT)))

end CreateTokenCall
end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreateCall."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreateTokenCall."
