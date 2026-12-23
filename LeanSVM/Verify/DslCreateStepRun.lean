import LeanSVM.Verify.DslCreateStep
import LeanSVM.Verify.DslCreateRecordRent
import LeanSVM.Verify.DslCreateRecordFacts

/-!
# LeanSVM.Verify.DslCreateStepRun

What a successful `CreateCall.run` did, from the state in which it starts. Before it, the handler may have written the
data of its own accounts. For a whole instruction see `TransactionHandlerCreate`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify HandlerContract TxForward TxCommitFrame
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

private theorem effect_target {payer record : Pubkey} {lamports size : UInt64} {fields : Contract.Words} :
    let a := createRecordEffect c pid payer record lamports size fields record
    a = { c.acctOrEmpty record with
      owner := pid, lamports := a.lamports, data := applyWordsBytes (zeroData size) fields } := by
  unfold createRecordEffect
  simp

private theorem effect_payer {payer record : Pubkey} {lamports size : UInt64} {fields : Contract.Words}
    (apart : payer ≠ record) :
    let a := createRecordEffect c pid payer record lamports size fields payer
    a = { c.acctOrEmpty payer with lamports := a.lamports } := by
  unfold createRecordEffect
  simp [apart]

private theorem effect_other {payer record k : Pubkey} {lamports size : UInt64} {fields : Contract.Words}
    (notPayer : k ≠ payer) (notRecord : k ≠ record) :
    createRecordEffect c pid payer record lamports size fields k = c.acctOrEmpty k := by
  unfold createRecordEffect
  simp [notPayer, notRecord]

private theorem rent_calls {space v : UInt64} {small : space ≤ 10240} {s t : SvmState}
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

/-- **What the step did.** `s` is the state after the writes of the handler, `mid` the chain with those writes. They
    wrote neither the payer nor the new account (`offPayer`, `offRecord`). -/
theorem ran {ι α β : Type} (create : CreateCall ι α β) (signer : PdaSigner ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    {dirty : List (Fin ms.length)} {s done : SvmState} (memory : MemStackOr b.sPre s (dirtyData b dirty))
    (policy : CpiPolicyNested pid s.cpiHandler) (rent : s.rent = c.rent)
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
    (fields := create.contents v slot new signer.bump) (fits := create.inside v slot new signer.bump)
    ((bind_ok_iff ..).mpr ⟨_, _, allocate, store⟩)
  let payer := b.key (idx create.payer)
  let record := b.key (idx create.address.account)
  let words := (create.contents v slot new signer.bump).words
  have effect : (commitIx c ms sg done).acctOrEmpty = createRecordEffect (commitIx c ms sg s) pid payer record lamports
      create.size words := by
    rw [all]
    unfold createRecordEffect
    rw [mid]
  have target := createRecordEffect_target (commitIx c ms sg s) pid payer record lamports create.size words
  have sum := createRecordEffect_lamports (c := commitIx c ms sg s) (pid := pid) (space := create.size)
    (fields := words) apart (by rw [offPayer, offRecord]; exact funded) (by rw [offRecord]; exact noWrap)
  dsimp only at target sum
  rw [← effect, offRecord] at target
  rw [← effect, offPayer, offRecord] at sum
  have least : rentExemptMinBalance c.rent create.size.toNat = lamports.toNat := by
    rw [amount, shape, ← rent]
  have holds : ((commitIx c ms sg done).acctOrEmpty record).lamports.toNat =
      max (c.acctOrEmpty record).lamports.toNat (rentExemptMinBalance c.rent create.size.toNat) :=
    target.2.2.2.trans (by rw [least])
  refine ⟨signer_, system, ⟨unused, ?_, holds, fun zero => ?_, by omega, ?_, apart, fun short => ?_, fun short => ?_⟩,
    fun k notPayer notRecord => ?_, fun call sent => calls' ▸ made call sent⟩
  · have value : (commitIx c ms sg done).acctOrEmpty record = { c.acctOrEmpty record with
        owner := pid, lamports := ((commitIx c ms sg done).acctOrEmpty record).lamports
        data := applyWordsBytes (zeroData create.size) words } := by
      have at_ := effect_target (c := commitIx c ms sg s) (pid := pid) (payer := payer) (record := record)
        (lamports := lamports) (size := create.size) (fields := words)
      dsimp only at at_
      rwa [← effect, offRecord] at at_
    rw [there, ← value, all]
  · rw [zero] at holds
    have zero' : (0 : UInt64).toNat = 0 := rfl
    omega
  · have at_ := effect_payer (c := commitIx c ms sg s) (pid := pid) (payer := payer) (record := record)
      (lamports := lamports) (size := create.size) (fields := words) apart
    dsimp only at at_
    rwa [← effect, offPayer] at at_
  · refine empty fun none => ?_
    have less : ¬ (b.acct (idx create.address.account)).lamports < lamports := fun h => by
      have positive' : (0 : UInt64).toNat = 0 := rfl
      have p := congrArg UInt64.toNat none
      unfold topUp at p
      rw [ite_eq_left h, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h), positive'] at p
      have := UInt64.lt_iff_toNat_lt.mp h
      omega
    exact less (UInt64.lt_iff_toNat_lt.mpr (least ▸ short))
  · refine wallet fun none => ?_
    have less : ¬ (b.acct (idx create.address.account)).lamports < lamports := fun h => by
      have positive' : (0 : UInt64).toNat = 0 := rfl
      have p := congrArg UInt64.toNat none
      unfold topUp at p
      rw [ite_eq_left h, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h), positive'] at p
      have := UInt64.lt_iff_toNat_lt.mp h
      omega
    exact less (UInt64.lt_iff_toNat_lt.mpr (least ▸ short))
  · exact same_account ((congrFun effect k).trans (effect_other notPayer notRecord))

end CreateCall
end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreateCall."
