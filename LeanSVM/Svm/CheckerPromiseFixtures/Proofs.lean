import LeanSVM.Svm.CheckerPromiseFixtures.Audit
import LeanSVM.Verify.HandlerCpiValidate
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.TransactionHandlerTransfer

/-!
# LeanSVM.Svm.CheckerPromiseFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPromiseFixtures.Proofs

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CallRecord
open LeanSVM.Svm.CheckerPromiseFixtures.Impl LeanSVM.Svm.CheckerPromiseFixtures.Audit
open LeanSVM.Svm.CheckerPromiseFixtures.Program

theorem stampEntry_eq :
    stampEntry = CheckedDispatch.exactly 2 (Handler.entry stamp getClockSlot Err.invalidAccountData)
      Err.invalidArgument := rfl

theorem payEntry_eq : payEntry = Handler.entry pay getClockSlot Err.invalidAccountData := rfl

theorem entry_eq : entry = CheckedDispatch.dispatchRows rows Err.invalidInstructionData := rfl

/-- A successful call of opcode 0 had two accounts and ran `stamp`. -/
theorem stampRan {n : Nat} (d : Attempt entry 0 n) (h : d.ok) : d.metas.length = 2 ∧
    RanCalling (Handler.entry stamp getClockSlot Err.invalidAccountData) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls := by
  have ran := d.row entry_eq (List.Mem.head _ : ((0 : UInt8), stampEntry) ∈ rows) h
  rw [stampEntry_eq] at ran
  exact RanCalling.exactly d.fits ran

theorem payRan {n : Nat} (d : Attempt entry 1 n) (h : d.ok) :
    RanCalling (Handler.entry pay getClockSlot Err.invalidAccountData) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls := by
  have ran := d.row entry_eq (List.Mem.tail _ (List.Mem.head _) : ((1 : UInt8), payEntry) ∈ rows) h
  rwa [payEntry_eq] at ran

private theorem stamp_safe (now : UInt64) : (stamp now).toUpdateN.Safe := by
  refine (stamp now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 8 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.tail _ (List.Mem.head _))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [stamp, Writes.put, Writes.nil, Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  change 0 + 8 ≤ 8
  decide

private theorem stamp_bounded (now : UInt64) : (stamp now).toUpdateN.Bounded := by
  refine (stamp now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ _ _ => ?_)
  · simp only [stamp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, trivial⟩
  exact trivial

theorem pay_safe (now : UInt64) : (pay now).toUpdateN.Safe := by
  refine (pay now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 8 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.tail _ (List.Mem.head _))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [pay, Writes.put, Writes.nil, Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  change 0 + 8 ≤ 8
  decide

theorem pay_bounded (now : UInt64) : (pay now).toUpdateN.Bounded := by
  refine (pay now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ _ _ => ?_)
  · simp only [pay, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, trivial⟩
  exact trivial

/-- All that the promises about `stamp` need. -/
theorem stamped (d : Stamp) (h : d.ok) : d.owner.signed ∧
    d.record.after = { d.record.before with slot := d.c.slot } ∧
    d.OnlyChanges [d.record.key] ∧ d.record.OnlyDataChanges := by
  obtain ⟨_, ran⟩ := stampRan d h
  obtain ⟨_, _, _, saw, sat, _, _, _, _, wrote⟩ :=
    Handler.ran_quiet stamp (stamp_safe _) (stamp_bounded _) (fun _ _ _ _ => rfl) d.fits ran
      (show Impl.Stamp.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have record := sat _ (List.Mem.tail _ (List.Mem.head _))
  have there : (d.c.acctOrEmpty (d.key Impl.Stamp.record)).lamports ≠ 0 := by
    obtain ⟨a, get, _, _, lamports⟩ := saw.account record rfl
    rw [key]
    simpa only [Chain.acctOrEmpty, get] using lamports
  have listed : (d.key Impl.Stamp.record, ((stamp d.c.slot).fields 0 () d.c.slot ()).words) ∈
      List.ofFn (n := 1) fun _ => (d.key Impl.Stamp.record, ((stamp d.c.slot).fields 0 () d.c.slot ()).words) := by
    exact List.mem_ofFn.mpr ⟨0, rfl⟩
  have writes : WroteBut d.c d.committed d.pid
      (List.ofFn (n := 1) fun _ => (d.key Impl.Stamp.record, ((stamp d.c.slot).fields 0 () d.c.slot ()).words))
      [] := by
    rw [key]
    exact wrote
  have new := d.newData h writes listed List.not_mem_nil there Mark.readBytes
  refine ⟨?_, ?_, ?_, d.onlyData h writes listed List.not_mem_nil there Mark.readBytes⟩
  · change d.key Impl.Stamp.owner ∈ d.sg
    rw [key]
    exact saw.signed (sat _ (List.Mem.head _)) rfl
  · change Mark.readBytes (d.account Impl.Stamp.record Mark.readBytes).new.data = ⟨d.c.slot⟩
    have size : 0 + 8 ≤ (d.account Impl.Stamp.record Mark.readBytes).old.data.size := by
      obtain ⟨a, get, held, _, _⟩ := saw.account record rfl
      have big := (saw.held record).1
      rw [← key] at big
      exact big
    have written : afterWrites (d.account Impl.Stamp.record Mark.readBytes).old
          ((stamp d.c.slot).fields 0 () d.c.slot ()).words =
        patch (d.account Impl.Stamp.record Mark.readBytes).old.data 0 (u64ToLeBytes d.c.slot) := by
      simp only [stamp, Writes.put, Writes.nil, afterWrites, Contract.words, Contract.apply, ↓reduceIte,
        UInt64.toNat_zero]
    rw [new, Mark.readBytes, written]
    exact congrArg Mark.mk (Contract.byteArrayReadU64_patch_u64 size)
  · refine d.onlyChanges writes (fun p listed => ?_) (fun _ none => (List.not_mem_nil none).elim)
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp listed
    exact List.Mem.head _

/-- All that the promises about `pay` need. -/
theorem paid (d : Pay) (h : d.ok) : d.owner.signed ∧
    (byteArrayReadU64 d.ix 1 ≠ 0 → FundedTransfer d.vault.old d.receiver.old (byteArrayReadU64 d.ix 1) →
      Transferred d.c d.after d.mint.key d.vault.key d.receiver.key d.authority.key (byteArrayReadU64 d.ix 1)) ∧
    (byteArrayReadU64 d.ix 1 ≠ 0 → ∃ made, d.calls = [made] ∧
      made.Is d.tokProg.key [(d.vault.key, true, false), (d.mint.key, false, false), (d.receiver.key, true, false),
        (d.authority.key, false, true)] (12 :: u64ToLeBytes (byteArrayReadU64 d.ix 1) ++ [6])) ∧
    d.OnlyChanges [d.record.key, d.vault.key, d.receiver.key] := by
  have ran := payRan d h
  obtain ⟨_, v, _, saw, sat, read, _, _, done⟩ := Handler.ran_transfer pay (pay_safe _) (pay_bounded _)
    (spl := payOut) (when_ := fun a _ _ => a != 0) (fun _ _ _ _ => rfl) d.fits ran (by decide)
    (fun _ => ⟨by
      change (6 : Fin 7) ≠ 1
      decide, by
      change (6 : Fin 7) ≠ 0
      decide⟩) (show Impl.Pay.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have amount : v = byteArrayReadU64 d.ix 1 :=
    (Except.ok.inj read).symm.trans (congrArg (fun ix => byteArrayReadU64 ix 1) saw.data)
  have signed : d.owner.signed := by
    change d.key Impl.Pay.owner ∈ d.sg
    rw [key]
    exact saw.signed (sat _ (List.Mem.head _)) rfl
  dsimp only at done
  have keys : ∀ writes passed, WroteBut d.c d.committed d.pid writes passed →
      (∀ p ∈ writes, p.1 = d.key Impl.Pay.record) →
      (∀ k ∈ passed, k = d.key Impl.Pay.vault ∨ k = d.key Impl.Pay.receiver) →
      d.OnlyChanges [d.record.key, d.vault.key, d.receiver.key] := by
    intro writes passed wrote written called
    refine d.onlyChanges wrote (fun p listed => ?_) (fun k listed => ?_)
    · rw [written p listed]
      exact List.Mem.head _
    · rcases called k listed with rfl | rfl
      · exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  split at done
  · next yes =>
    obtain ⟨allows, call, token⟩ := done
    obtain ⟨_, moved, wrote⟩ := token (eq_of_beq allows)
    refine ⟨signed, fun _ funded => ?_, fun _ => ?_, keys _ _ wrote (fun p listed => ?_) (fun k listed => ?_)⟩
    · refine d.transferredFunded h ?_ funded
      change Transferred d.c d.committed (d.key Impl.Pay.mint) (d.key Impl.Pay.vault) (d.key Impl.Pay.receiver)
        (d.key Impl.Pay.authority) _
      rw [key, key, key, key, ← amount]
      exact moved
    · obtain ⟨made, calls, is⟩ := call
      refine ⟨made, calls, ?_⟩
      change made.Is (d.key Impl.Pay.tokProg) [(d.key Impl.Pay.vault, true, false), (d.key Impl.Pay.mint, false, false),
        (d.key Impl.Pay.receiver, true, false), (d.key Impl.Pay.authority, false, true)] _
      rw [key, key, key, key, key, ← amount]
      exact is
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp listed
      exact (key _).symm
    · rw [key, key]
      simpa only [payOut, List.mem_cons, List.not_mem_nil, or_false] using listed
  · next no =>
    obtain ⟨_, wrote⟩ := done
    refine ⟨signed, fun nonzero _ => ?_, fun nonzero => ?_, keys _ _ wrote (fun p listed => ?_)
      (fun _ none => (List.not_mem_nil none).elim)⟩
    · rw [amount] at no
      exact absurd (bne_iff_ne.mpr nonzero) no
    · rw [amount] at no
      exact absurd (bne_iff_ne.mpr nonzero) no
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp listed
      exact (key _).symm

/-! ### One call of each instruction that succeeds -/

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def holder : Pubkey := ⟨21, 0, 0, 0⟩
private def signer : Pubkey := ⟨3, 0, 0, 0⟩
private def mintKey : Pubkey := ⟨4, 0, 0, 0⟩

/-- The address the program signs for: seeds "vult" and the mint under `programId`, with bump 254. -/
private def authority : Pubkey :=
  ⟨16242679921708619763, 6457702222603756747, 17684989156512526887, 12027092332299844430⟩

private def receiver : Pubkey := ⟨10, 0, 0, 0⟩
private def vault : Pubkey := ⟨11, 0, 0, 0⟩
private def record : Pubkey := ⟨13, 0, 0, 0⟩

private def account (key owner : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- An initialized SPL Token account of `mintKey`. -/
private def tokens (owner : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes mintKey ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0

/-- An initialized mint with 6 decimals. -/
private def mintData : List UInt8 := List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0

private def holdings : List ChainAcct :=
  [account receiver splTokenProgId (tokens holder 0), account vault splTokenProgId (tokens authority 100),
   account mintKey splTokenProgId mintData, account splTokenProgId ⟨0, 0, 0, 0⟩ [] true,
   account signer ⟨0, 0, 0, 0⟩ [], account record programId (List.replicate 8 0)]

private def chain : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

/-- An attempt on `chain` with the built-in model of the called programs. -/
private def attempt {op : UInt8} {n : Nat} (metas : List TxAccMeta) (ix : ByteArray) (enough : n ≤ metas.length)
    (fits : AgaveTxBounds chain metas [signer] ix) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) :
    Attempt entry op n :=
  { c := chain, pid := programId, sg := [signer], ix, metas, cpi := defaultCpiHandler, linked := [],
    returns := fun _ _ => none, enough, fits, opcode,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested programId, unlinked := unlinked_nil }

private def succeeds {op : UInt8} {n : Nat} (d : Attempt entry op n) : Bool :=
  match entry ACC_MEM_LO d.start with
  | .ok _ _ => true
  | .err _ _ => false

private theorem ok_of {op : UInt8} {n : Nat} (d : Attempt entry op n) (h : succeeds d = true) : d.ok := by
  unfold succeeds at h
  split at h
  · next post run => exact ⟨post, run⟩
  · cases h

private def stampMetas : List TxAccMeta := [⟨record, true⟩, ⟨signer, false⟩]

private def payMetas : List TxAccMeta :=
  [⟨receiver, true⟩, ⟨vault, true⟩, ⟨authority, false⟩, ⟨mintKey, false⟩, ⟨splTokenProgId, false⟩, ⟨signer, false⟩,
    ⟨record, true⟩]

private def stampIx : ByteArray := ⟨#[0]⟩
private def payIx : ByteArray := ByteArray.mk (1 :: u64ToLeBytes 40).toArray

private theorem fits (metas : List TxAccMeta) (ix : ByteArray) (few : metas.length ≤ 255)
    (small : ∀ m ∈ metas, (chain.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (all : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs chain metas [signer]) + 8 + ix.size + 32 < 2 ^ 64) :
    AgaveTxBounds chain metas [signer] ix := ⟨few, small, all⟩

private def stampCall : Stamp :=
  attempt stampMetas stampIx (by decide) (fits _ _ (by decide) (by decide +kernel) (by decide +kernel))
    (by decide)

private def payCall : Pay :=
  attempt payMetas payIx (by decide) (fits _ _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private theorem stamps : stampCall.ok := ok_of _ (by decide +kernel)
private theorem pays : payCall.ok := ok_of _ (by decide +kernel)

theorem audit_complete : AllPromises := by
  refine ⟨?_, ⟨stampCall, stamps⟩, fun d h => (stamped d h).1, ⟨stampCall, stamps, (stamped _ stamps).1⟩,
    fun d h => (stamped d h).2.1, ⟨stampCall, stamps, ?_⟩, fun d h => (stamped d h).2.2,
    ⟨stampCall, stamps, ?_⟩, ?_, ⟨payCall, pays⟩, fun d h => (paid d h).1, ⟨payCall, pays, (paid _ pays).1⟩,
    fun d h => (paid d h).2.1, ⟨payCall, pays, ?_, ?_⟩, fun d h => (paid d h).2.2.1, ⟨payCall, pays, ?_⟩,
    fun d h => (paid d h).2.2.2, ⟨payCall, pays, ?_⟩⟩
  · exact Attempt.exactlyOf (tooMany := Err.invalidArgument) (fun d h => by
      have ran := d.row entry_eq (List.Mem.head _ : ((0 : UInt8), stampEntry) ∈ rows) h
      rwa [stampEntry_eq] at ran) (show Impl.Stamp.count < 2 ^ 64 by decide)
  · change byteArrayReadU64 (stampCall.c.acctOrEmpty record).data 0 ≠ 100
    decide +kernel
  · change record ≠ signer
    decide
  · exact Handler.atLeast pay pay_safe pay_bounded (fun d h => payRan d h)
      (show Impl.Pay.count < 2 ^ 64 by decide)
  · change byteArrayReadU64 payIx 1 ≠ 0
    decide +kernel
  · change FundedTransfer (chain.acctOrEmpty vault) (chain.acctOrEmpty receiver) (byteArrayReadU64 payIx 1)
    unfold FundedTransfer
    decide +kernel
  · change byteArrayReadU64 payIx 1 ≠ 0
    decide +kernel
  · change record ≠ vault
    decide

end LeanSVM.Svm.CheckerPromiseFixtures.Proofs
