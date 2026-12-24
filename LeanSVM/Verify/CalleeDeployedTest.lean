import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.CalleeLinkDepth

/-!
# `Deployed`, `CpiPolicyNested` and an account of another program changed below the callee, all at once

`program` moves lamports by calling the System program: the account that pays belongs to neither it nor its caller.
One handler (`cpi`) satisfies both `Deployed` and `CpiPolicyNested`, answers one concrete call with success, and the
caller gets the lower balance back. So the premises of `AcceptedAll.ran` do not contradict each other.

The call changes only lamports (SOL): no account data. `cpi` answers only this one call of `program`: the point is
consistency, not a description of `program`. The premises shown here are those of `AcceptedAll.ran`; no declared
handler is run, so `RanLinked` itself is not exhibited.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CalleeDeployedTest
open LeanSVM LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CalleeLinkDepth

def program : Pubkey := ⟨7, 7, 7, 7⟩
def caller : Pubkey := ⟨8, 8, 8, 8⟩
def source : Pubkey := ⟨1, 1, 1, 1⟩
def destination : Pubkey := ⟨2, 2, 2, 2⟩

/-- An account that the System program owns, with no data. -/
def wallet (key : Pubkey) (lamports : UInt64) : ChainAcct :=
  { key, owner := Pubkey.zero, lamports, data := ByteArray.empty, executable := false }

def systemProgram : ChainAcct :=
  { key := systemProgId, owner := Pubkey.zero, lamports := 1, data := ByteArray.empty, executable := true }

def held (key : Pubkey) : Option ChainAcct :=
  if key = source then some (wallet source 100)
  else if key = destination then some (wallet destination 50)
  else if key = systemProgId then some systemProgram
  else none

def chain : Chain :=
  { accts := held
    keysConsistent := fun k a h => by
      unfold held at h
      split at h
      · next same =>
        obtain rfl := Option.some.inj h
        exact same.symm
      split at h
      · next same =>
        obtain rfl := Option.some.inj h
        exact same.symm
      split at h
      · next same =>
        obtain rfl := Option.some.inj h
        exact same.symm
      cases h }

def accounts : List (Pubkey × Bool × Bool) :=
  [(source, true, true), (destination, true, false), (systemProgId, false, false)]

def metas : List TxAccMeta := metasOf accounts
def specs : List SerializedAccSpec := txAccSpecs chain metas [source]

/-- System `Transfer` of 5. -/
def data : List UInt8 := [2, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0]

/-- Passes its instruction data on to the System program, over its accounts. -/
def entry (input : Ptr) : SolanaM Unit := fun s =>
  invokeUnsigned 400 (accPtr input specs 2) ⟨afterAccsPtr input specs + 8, 12⟩
    [(accPtr input specs 0, 1, 1), (accPtr input specs 1, 1, 0)]
    [accPtr input specs 0, accPtr input specs 1, accPtr input specs 2] .metasFirst s

/-! ### The call, as the caller makes it -/

/-- The caller's input region, which holds the accounts, and the call on its stack. -/
def input : SvmState := serializeTx chain metas [source] ByteArray.empty caller
def stack : UInt64 := 0x200000000
def slot (i : Nat) : Ptr := accPtr ACC_MEM_LO specs i

def info (i : Nat) (signs writes : Bool) : CpiAccountInfo :=
  { infoPtr := stack + 256 + UInt64.ofNat (56 * i), keyPtr := slot i + 8, lamportsPtr := slot i + 72, dataLen := 0,
    dataPtr := slot i + 88, ownerPtr := slot i + 40, isSigner := signs, isWritable := writes }

def infos : List CpiAccountInfo :=
  [info 0 true true, info 1 false true, info 2 false false]

def mem : UInt64 → UInt8 :=
  let m := memWritePubkey input.mem stack program
  let m := memWriteU64 m (stack + 32) 0x0000000500000002
  let m := memWriteU64 m (stack + 40) 0
  let m := memWriteU64 m (stack + 64) (slot 0 + 8)
  let m := memWriteU64 m (stack + 72) 0x0101
  let m := memWriteU64 m (stack + 80) (slot 1 + 8)
  let m := memWriteU64 m (stack + 88) 0x0001
  let m := memWriteU64 m (stack + 96) (slot 2 + 8)
  let m := memWriteU64 m (stack + 104) 0
  let m := memWriteU64 m (stack + 256 + 16) 0
  let m := memWriteU64 m (stack + 312 + 16) 0
  memWriteU64 m (stack + 368 + 16) 0

def inv : CpiInvocation :=
  { progKeyPtr := stack, metasPtr := stack + 64, metasLen := 3, dataPtr := stack + 32, dataLen := 12,
    infos, seedsPtr := 0, seedsLen := 0, callerProgramId := pubkeyToBytes caller,
    callerSlotPrivileges := input.callerSlotPrivileges, rent := chain.rent, slot := chain.slot,
    unixTimestamp := chain.unixTimestamp, epoch := chain.epoch,
    epochStartTimestamp := chain.epochStartTimestamp, leaderScheduleEpoch := chain.leaderScheduleEpoch }

/-- `program` runs `entry`; its own call to SPL Token is the default handler's. -/
def nested : VerifyCpiHandler := depthCpiHandler (fun k => if k = program then some entry else none) 2

open Classical in
/-- `nested`, refusing every call of `program` but this one. -/
noncomputable def cpi : VerifyCpiHandler := fun m i =>
  if memReadPubkey m i.progKeyPtr = program then
    if m = mem ∧ i = inv then nested m i else (1, m)
  else defaultCpiHandler m i

/-- The memory that the call returns. -/
def answer : UInt64 → UInt8 := (nested mem inv).2

theorem called : memReadPubkey mem inv.progKeyPtr = program := by decide +kernel

theorem answered : cpi mem inv = (0, answer) := by
  have ok : (nested mem inv).1 = 0 := by decide +kernel
  unfold cpi
  rw [ite_eq_left called, ite_eq_left ⟨rfl, rfl⟩]
  unfold answer
  rw [← ok]

/-- The call moved 5 lamports, and the caller's memory has the new balances. -/
theorem moved : memReadU64 mem (slot 0 + 72) = 100 ∧ memReadU64 answer (slot 0 + 72) = 95 ∧
    memReadU64 answer (slot 1 + 72) = 55 := by
  decide +kernel

theorem presents : Presents mem inv program data accounts chain := by
  constructor
  case program => decide +kernel
  case data => decide +kernel
  case metas => decide +kernel
  case infos =>
    have same : ∀ x y : CpiAccountSnapshot, x.key = y.key → x.lamports = y.lamports → x.owner = y.owner →
        x.data = y.data → x = y := fun x y k l o d => by
      cases x
      cases y
      simp only [CpiAccountSnapshot.mk.injEq]
      exact ⟨k, l, o, d⟩
    have each : ∀ (i : Nat) (signs writes : Bool) (key : Pubkey),
        (cpiSnapshot mem (info i signs writes)).key = (CpiAccountSnapshot.of (chain.acctOrEmpty key)).key →
        (cpiSnapshot mem (info i signs writes)).lamports =
          (CpiAccountSnapshot.of (chain.acctOrEmpty key)).lamports →
        (cpiSnapshot mem (info i signs writes)).owner = (CpiAccountSnapshot.of (chain.acctOrEmpty key)).owner →
        (cpiSnapshot mem (info i signs writes)).data = (CpiAccountSnapshot.of (chain.acctOrEmpty key)).data →
        cpiSnapshot mem (info i signs writes) = CpiAccountSnapshot.of (chain.acctOrEmpty key) :=
      fun _ _ _ _ => same _ _
    show [_, _, _] = [_, _, _]
    rw [each 0 true true source (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      each 1 false true destination (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      each 2 false false systemProgId (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)]
  case pinned => decide +kernel
  case lengths => decide +kernel
  case stored => decide +kernel
  case privileges =>
    intro i a x h h'
    match i, h, h' with
    | 0, h, h' | 1, h, h' | 2, h, h' =>
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      decide +kernel
  case slots =>
    intro x member
    simp only [inv, infos, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  case executable =>
    intro i a x h h' plain
    match i, h, h' with
    | 0, _, h' | 1, _, h' =>
      obtain rfl := Option.some.inj h'
      decide +kernel
    | 2, h, _ =>
      obtain rfl := Option.some.inj h
      have system : (chain.acctOrEmpty systemProgId).executable = true := by decide +kernel
      exact absurd (system.symm.trans plain) Bool.noConfusion
  case apart => decide +kernel

/-- What a successful call of `program` returns is the accounts of its run, written back. -/
theorem commits {m m' : UInt64 → UInt8} {i : CpiInvocation} (here : memReadPubkey m i.progKeyPtr = program)
    (run : nested m i = (0, m')) : ∃ cs, m' = commitCpiCalleeWritable m i cs := by
  simp only [nested, depthCpiHandler, depthCpiFullHandler, here, ↓reduceIte] at run
  split at run
  · simp at run
  split at run
  · simp at run
  split at run
  · simp at run
  next cs _ =>
    split at run
    next cs' _ =>
      split at run
      · exact ⟨cs', (congrArg Prod.snd run).symm⟩
      · simp at run
    next => simp at run

/-- Every account info that the call could write through is one that was passed. -/
theorem listed : ∀ y ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv y = true → y ∈ inv.infos := by
  have others : ∀ y ∈ cpiExecSlotInfos inv, cpiMetaAllowsWrite mem inv y = false := by decide +kernel
  intro y member allows
  rcases List.mem_append.mp member with here | there
  · exact here
  · rw [others y there] at allows
    cases allows

/-- The caller owns none of the accounts. -/
theorem foreign : ∀ y ∈ inv.infos, ¬ OwnedByProg caller mem y := by
  have first : ∀ y ∈ inv.infos, memReadU64 mem y.ownerPtr ≠ caller.w0 := by decide +kernel
  exact fun y member owned => first y member owned.1

/-- And it owns none of them after the call: no owner changed. -/
theorem foreignAfter : ∀ y ∈ inv.infos, ¬ OwnedByProg caller answer y := by
  have first : ∀ y ∈ inv.infos, memReadU64 answer y.ownerPtr ≠ caller.w0 := by decide +kernel
  exact fun y member owned => first y member owned.1

theorem high : ∀ y ∈ inv.infos, ACC_MEM_LO.toNat ≤ y.ownerPtr.toNat ∧ ACC_MEM_LO.toNat ≤ (y.lamportsPtr + 8).toNat ∧
    ACC_MEM_LO.toNat ≤ y.dataPtr.toNat ∧ ACC_MEM_LO.toNat ≤ y.lamportsPtr.toNat := by decide +kernel

/-- A committed writeback into accounts that `progId` does not own stays within what `CpiPolicyNested` allows. -/
theorem keeps {progId : Pubkey} {m : UInt64 → UInt8} {i : CpiInvocation} (cs : SvmState)
    (listed : ∀ y ∈ cpiInfoPool i, cpiMetaAllowsWrite m i y = true → y ∈ i.infos)
    (foreign : ∀ y ∈ i.infos, ¬ OwnedByProg progId m y)
    (high : ∀ y ∈ i.infos, ACC_MEM_LO.toNat ≤ y.ownerPtr.toNat ∧ ACC_MEM_LO.toNat ≤ (y.lamportsPtr + 8).toNat ∧
      ACC_MEM_LO.toNat ≤ y.dataPtr.toNat ∧ ACC_MEM_LO.toNat ≤ y.lamportsPtr.toNat) :
    (∀ x : UInt64, (∀ y ∈ i.infos, cpiMetaAllowsWrite m i y = true →
        ¬ inSpan y.lamportsPtr 8 x ∧ (¬ OwnedByProg progId m y → ¬ CpiOwnerBytes y x)) →
      commitCpiCalleeWritable m i cs x = m x) ∧
    ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
      (∀ y ∈ i.infos, cpiMetaAllowsWrite m i y = true → ¬ OwnedByProg progId m y →
        ¬ inSpan (y.infoPtr + 16) 8 x) →
      commitCpiCalleeWritable m i cs x = m x := by
  refine ⟨fun x keep => ?_, fun x low keep => ?_⟩
  · have each := fun y (member : y ∈ cpiInfoPool i) (allows : cpiMetaAllowsWrite m i y = true) =>
      keep y (listed y member allows) allows
    have bytes := fun y member allows => (each y member allows).2 (foreign y (listed y member allows))
    exact commitCpiCalleeWritable_preserves_outside m i cs x
      (fun y member allows within => bytes y member allows (Or.inr (Or.inr (Or.inr within))))
      (fun y member allows within => bytes y member allows (Or.inr (Or.inl within)))
      (fun y member allows within => bytes y member allows (Or.inr (Or.inr (Or.inl within))))
      (fun y member allows within => bytes y member allows (Or.inl ⟨within.1, by
        have := within.2
        omega⟩))
      (fun y member allows => (each y member allows).1)
  · have below : ∀ (base : UInt64) (len : Nat), ACC_MEM_LO.toNat ≤ base.toNat → ¬ inSpanNat base len x :=
      fun base len far within => by
        have := within.1
        omega
    exact commitCpiCalleeWritable_preserves_outside m i cs x
      (fun y member allows => below _ _ (high y (listed y member allows)).1)
      (fun y member allows => keep y (listed y member allows) allows (foreign y (listed y member allows)))
      (fun y member allows => below _ _ (high y (listed y member allows)).2.1)
      (fun y member allows => below _ _ (high y (listed y member allows)).2.2.1)
      (fun y member allows within => by
        have := (high y (listed y member allows)).2.2.2
        have := within.1
        omega)

/-! ### `CpiPolicyNested`: the call changes only what a callee may -/

theorem policy : CpiPolicyNested caller cpi := by
  refine ⟨fun m i known => ?_, fun m m' i other self run => ?_⟩
  · unfold cpi
    by_cases here : memReadPubkey m i.progKeyPtr = program
    · have w0 : memReadU64 m i.progKeyPtr = 7 := congrArg Pubkey.w0 here
      have w1 : memReadU64 m (i.progKeyPtr + 8) = 7 := congrArg Pubkey.w1 here
      have w2 : memReadU64 m (i.progKeyPtr + 16) = 7 := congrArg Pubkey.w2 here
      have w3 : memReadU64 m (i.progKeyPtr + 24) = 7 := congrArg Pubkey.w3 here
      rcases known with ⟨system, -⟩ | ⟨token, -⟩
      · unfold isSystemProgInv memIsZero32 at system
        rw [w0, w1, w2, w3] at system
        exact absurd system (by decide)
      · exact absurd (w0.symm.trans token.1) (by decide)
    · rw [ite_eq_right here]
  unfold cpi at run
  by_cases here : memReadPubkey m i.progKeyPtr = program
  rotate_left
  · rw [ite_eq_right here] at run
    exact (defaultCpiHandler_satisfies_cpiPolicyNested caller).2 m m' i other self run
  rw [ite_eq_left here] at run
  by_cases this_ : m = mem ∧ i = inv
  rotate_left
  · rw [ite_eq_right this_] at run
    exact absurd (congrArg Prod.fst run) (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_left this_] at run
  obtain ⟨rfl, rfl⟩ := this_
  obtain rfl : answer = m' := congrArg Prod.snd run
  obtain ⟨cs, committed⟩ := commits called (show nested mem inv = (0, answer) by
    have ok : (nested mem inv).1 = 0 := by decide +kernel
    unfold answer
    rw [← ok])
  rw [committed]
  have kept := keeps (progId := caller) cs listed foreign high
  refine ⟨kept.1, fun y member _ owned => absurd owned (foreign y member), fun _ => kept.2,
    fun y member _ _ owned => absurd ?_ (foreignAfter y member)⟩
  rw [committed]
  exact owned

/-! ### `Deployed` -/

/-- `program`'s instruction, on the chain that the call shows. -/
def start : SvmState :=
  { serializeTxWithCpi chain metas [source] (ByteArray.mk data.toArray) program defaultCpiHandler with
    linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }

def final : SvmState :=
  match entry ACC_MEM_LO start with
  | .ok _ post => post
  | .err _ _ => start

/-- The chain after that instruction. -/
def left : Chain := commitIx chain metas [source] final

theorem ran : entry ACC_MEM_LO start = .ok () final := by
  have ok : (match entry ACC_MEM_LO start with | .ok _ _ => true | .err _ _ => false) = true := by
    decide +kernel
  unfold final
  split
  next post run => exact run
  next failed =>
    rw [failed] at ok
    cases ok

private theorem snapshots (x y : CpiAccountSnapshot) (k : x.key = y.key) (l : x.lamports = y.lamports)
    (o : x.owner = y.owner) (d : x.data = y.data) : x = y := by
  cases x
  cases y
  simp only [CpiAccountSnapshot.mk.injEq]
  exact ⟨k, l, o, d⟩

private theorem source_key : (CpiAccountSnapshot.of (left.acctOrEmpty source)).key = pubkeyToBytes source := by
  decide +kernel
private theorem source_lamports : (cpiSnapshot answer (info 0 true true)).lamports =
    (CpiAccountSnapshot.of (left.acctOrEmpty source)).lamports := by decide +kernel
private theorem source_owner : (cpiSnapshot answer (info 0 true true)).owner =
    (CpiAccountSnapshot.of (left.acctOrEmpty source)).owner := by decide +kernel
private theorem source_data : (cpiSnapshot answer (info 0 true true)).data =
    (CpiAccountSnapshot.of (left.acctOrEmpty source)).data := by decide +kernel
private theorem source_lengths : (memReadU64 answer ((info 0 true true).lamportsPtr + 8)).toNat =
      (left.acctOrEmpty source).data.size ∧
    ∀ other ∈ inv.infos, other.lamportsPtr = (info 0 true true).lamportsPtr →
      memReadU64 answer (other.infoPtr + 16) = memReadU64 answer ((info 0 true true).lamportsPtr + 8) := by
  decide +kernel
private theorem destination_key :
    (CpiAccountSnapshot.of (left.acctOrEmpty destination)).key = pubkeyToBytes destination := by
  decide +kernel
private theorem destination_lamports : (cpiSnapshot answer (info 1 false true)).lamports =
    (CpiAccountSnapshot.of (left.acctOrEmpty destination)).lamports := by decide +kernel
private theorem destination_owner : (cpiSnapshot answer (info 1 false true)).owner =
    (CpiAccountSnapshot.of (left.acctOrEmpty destination)).owner := by decide +kernel
private theorem destination_data : (cpiSnapshot answer (info 1 false true)).data =
    (CpiAccountSnapshot.of (left.acctOrEmpty destination)).data := by decide +kernel
private theorem destination_lengths : (memReadU64 answer ((info 1 false true).lamportsPtr + 8)).toNat =
      (left.acctOrEmpty destination).data.size ∧
    ∀ other ∈ inv.infos, other.lamportsPtr = (info 1 false true).lamportsPtr →
      memReadU64 answer (other.infoPtr + 16) = memReadU64 answer ((info 1 false true).lamportsPtr + 8) := by
  decide +kernel

/-- The memory that the call returns holds what `left` holds, in accounts of another program too. -/
theorem holds : WrittenBack answer inv accounts left := by
  intro i a x h h' wants _
  match i, h, h' with
  | 0, h, h' =>
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj h'
    exact snapshots (CpiAccountSnapshot.of (left.acctOrEmpty source))
      { cpiSnapshot answer (info 0 true true) with key := pubkeyToBytes source } source_key source_lamports.symm
      source_owner.symm source_data.symm
  | 1, h, h' =>
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj h'
    exact snapshots (CpiAccountSnapshot.of (left.acctOrEmpty destination))
      { cpiSnapshot answer (info 1 false true) with key := pubkeyToBytes destination } destination_key
      destination_lamports.symm
      destination_owner.symm destination_data.symm
  | 2, h, _ =>
    obtain rfl := Option.some.inj h
    cases wants

theorem deployed : Deployed program entry cpi [pubkeyToBytes program] := by
  refine ⟨List.mem_singleton.mpr rfl, fun m i m' data' accounts' c₁ shown run => ?_⟩
  have here : memReadPubkey m i.progKeyPtr = program :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans shown.program)
  unfold cpi at run
  rw [ite_eq_left here] at run
  by_cases this_ : m = mem ∧ i = inv
  rotate_left
  · rw [ite_eq_right this_] at run
    exact absurd (congrArg Prod.fst run) (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_left this_] at run
  obtain ⟨rfl, rfl⟩ := this_
  obtain rfl : answer = m' := congrArg Prod.snd run
  obtain rfl : data = data' := presents.data.symm.trans shown.data
  obtain rfl : accounts = accounts' := by
    refine (List.map_inj_right fun x y same => ?_).mp (presents.metas.symm.trans shown.metas)
    obtain ⟨key, flags⟩ := Prod.mk.inj same
    exact Prod.ext (pubkeyToBytes_injective key) flags
  have same : SameContents accounts chain c₁ := by
    intro a member
    have both := presents.infos.symm.trans shown.infos
    obtain ⟨j, at_⟩ := List.getElem?_of_mem member
    have each := congrArg (fun l => l[j]?) both
    simp only [List.getElem?_map, at_, Option.map_some] at each
    exact Option.some.inj each
  refine ⟨chain, left, same, ⟨defaultCpiHandler, [], fun _ _ => none, [source],
    ByteArray.mk data.toArray, final, defaultCpiHandler_satisfies_cpiPolicyNested program, unlinked_nil, rfl,
    ?_, ?_, ran, rfl⟩, holds, fun j a x h h' wants => ?_⟩
  · intro k
    constructor
    · intro member
      rw [List.mem_singleton.mp member]
      exact ⟨true, by simp [accounts]⟩
    · rintro ⟨w, member⟩
      simp [accounts] at member
      simp [member]
  · refine ⟨by decide, fun y member => ?_, by decide +kernel⟩
    have small : ∀ z ∈ metasOf accounts,
        (chain.acctOrEmpty z.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by decide +kernel
    exact small y member
  · match j, h, h' with
    | 0, h, h' =>
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      exact source_lengths
    | 1, h, h' =>
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      exact destination_lengths
    | 2, h, _ =>
      obtain rfl := Option.some.inj h
      cases wants

/-- All premises at once, for a call that lowers an account which neither `program` nor the caller owns. -/
theorem together : CpiPolicyNested caller cpi ∧ Deployed program entry cpi [pubkeyToBytes program] ∧
    PinnedUnlinked [pubkeyToBytes program] ∧
    AcceptedAll cpi program data accounts caller [] chain left ∧
    (left.acctOrEmpty source).lamports = 95 ∧ (left.acctOrEmpty destination).lamports = 55 := by
  refine ⟨policy, deployed, by unfold PinnedUnlinked; decide +kernel,
    ⟨chain, mem, inv, answer, ?_, presents, answered, holds⟩, by decide +kernel, by decide +kernel⟩
  exact ⟨fun _ no => (nomatch no), fun _ no => (nomatch no), fun _ _ get _ => get, fun _ _ => rfl, rfl⟩

/-- Post-call chain zeroing the System-owned (`≠ program`) `source` wallet. -/
def altLeft : Chain :=
  { left with
    accts := fun k => if k = source then some (wallet source 0) else left.accts k
    keysConsistent := fun k a h => by
      split at h
      · next same => exact Option.some.inj h ▸ same.symm
      · exact left.keysConsistent k a h }

/-- Under the same `Deployed` callee, `AfterCall` holds for both `left` (`source` = 95) and `altLeft` (`source` = 0)
because `source` is System-owned (`≠ program`), while `AfterCall.ran` yields `SameContents`, `CalleeRan`, and snapshot
equality for any owned writable unresized account. -/
theorem afterCall_scope :
    (∃ c₀ after, SameContents accounts c₀ chain ∧ CalleeRan program entry data accounts c₀ after) ∧
    AfterCall cpi program data accounts chain left ∧ AfterCall cpi program data accounts chain altLeft ∧
    (left.acctOrEmpty source).lamports = 95 ∧ (altLeft.acctOrEmpty source).lamports = 0 := by
  have noOwn : ∀ (i : Nat) a, accounts[i]? = some a → a.2.1 = true →
      (chain.acctOrEmpty a.1).owner = program → False := by
    intro i a at_ wr own
    match i, at_ with
    | 0, h | 1, h => exact absurd (Option.some.inj h ▸ own) (by decide)
    | 2, h => exact Bool.noConfusion (Option.some.inj h ▸ wr)
  have oth : ∀ k, (∀ s, (k, true, s) ∉ accounts) → left.acctOrEmpty k = chain.acctOrEmpty k := fun k free => by
    have hS : k ≠ source := fun h => free true (h ▸ List.Mem.head _)
    have hD : k ≠ destination := fun h => free false (h ▸ List.Mem.tail _ (List.Mem.head _))
    have hNo : metaIsWritable metas k = false := by
      simp only [metas, metasOf, accounts, List.map, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, Bool.and_false, beq_eq_false_iff_ne.mpr hS.symm, beq_eq_false_iff_ne.mpr hD.symm]
    unfold left Chain.acctOrEmpty
    rw [commitIx_readOnly_eq chain metas [source] final hNo]
  have hL : AfterCall cpi program data accounts chain left :=
    ⟨mem, inv, answer, presents, answered, oth, fun i a _ at_ _ wr own _ => False.elim (noOwn i a at_ wr own)⟩
  have hA : AfterCall cpi program data accounts chain altLeft := by
    refine ⟨mem, inv, answer, presents, answered, fun k free => ?_, fun i a _ at_ _ wr own _ =>
      False.elim (noOwn i a at_ wr own)⟩
    have hS : k ≠ source := fun h => free true (h ▸ List.Mem.head _)
    change (match if k = source then some (wallet source 0) else left.accts k with | some a => a | none => _) = _
    rw [ite_eq_right hS]
    exact oth k free
  obtain ⟨c₀, after, same, ran, -⟩ := AfterCall.ran deployed hL
  exact ⟨⟨c₀, after, same, ran⟩, hL, hA, by decide +kernel, by decide⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CalleeDeployedTest."

end LeanSVM.Verify.CalleeDeployedTest
