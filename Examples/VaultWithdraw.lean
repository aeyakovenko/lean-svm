import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.TypedRecord
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.HandlerMeetsSignedCloses
import LeanSVM.Verify.ProgramSigns

/-!
# Withdraw from a vault: a signed call with passed accounts, then close

The vault keeps a `Position` for each withdrawal that is due. `Withdraw` asks the core program to pay it out, in the
name of the vault's authority, an address of this program. Core needs the markets to check the payment, and how many
there are differs from call to call: the instruction names up to 8 after its own, and the program hands them on to Core
read-only without looking at them. Then the position is closed, and its rent goes to its owner.

`withdrawsOnlyIfAllowed` and `allowedWithdrawsSucceed` prove the two promises. `onlyTheProgramSignsForTheVault` says
who else can ask Core to pay in the vault's name.
-/
set_option autoImplicit false

namespace Examples.VaultWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord LeanSVM.Verify.Handler

accounts Withdraw := position, owner, authority, payee, core

svm_struct Position marker "POSN" where
  | owed : u64
  | owner : pubkey

svm_record_theorems Position

/-- The program that holds the money. -/
def coreProgram : Pubkey := ⟨99, 0, 0, 0⟩

/-- The vault's authority: the one address of this program with the seed "auth". -/
def authority : PdaCheck (Fin Withdraw.count) where
  tag     := 0x68747561
  account := Withdraw.authority

/-- Core's instruction 1: pay `owed` to `payee`, signed by the authority. The markets go with it.
760 bytes of reserve would hold the call. -/
def payOut : BoundCpiSpecExt (Fin Withdraw.count) UInt64 Unit :=
  { BoundCpiSpecExt.unsigned (.const coreProgram) Withdraw.core 1376 16
      (fun owed _ _ => IxBytes.u8 1 (IxBytes.u64 owed IxBytes.nil))
      (fun _ _ _ => BoundEntries.cons Withdraw.authority false true
        (BoundEntries.cons Withdraw.payee true false BoundEntries.nil))
    with passed := some 8 }

/-- The owner signs for a position of theirs. What is owed is read before it is set to zero. -/
@[inline] def withdraw (_now : UInt64) : VerifiedHandlerN 1 (Fin Withdraw.count) 0 UInt64 Unit where
  targets := fun _ => Withdraw.position
  specs := [(Withdraw.position, Position.account { writable := true }),
    (Withdraw.owner, { signer := true, writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check (← same (Position.q.owner Withdraw.position) (.account Withdraw.owner)) Err.illegalOwner
    Position.q.owed Withdraw.position
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Position.set [.owed 0]
  event := fun owed _ _ => ⟨1, owed, 0, 0, 0⟩

/-- Opcode 1, with the five accounts and at most 8 markets: write, call Core, close the position into the owner. -/
def rows : CheckedDispatch.OpcodeRows := [(1, CheckedDispatch.upTo Withdraw.count payOut.more
    (fun i => Handler.signedClosesEntry authority.gate withdraw 0 Withdraw.owner payOut (input := i)))]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] vault withdraw: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

/-! ## The promises -/

svm_call Call accounts Withdraw entry entry opcode 1 records position : Position

/-- The accounts after the five. -/
abbrev Call.markets (d : Call) := d.passed id

/-- What the instruction asks. -/
def Allowed (d : Call) : Prop :=
  d.Distinct ∧ d.metas.length ≤ Withdraw.count + 8 ∧
  d.owner.signed ∧ d.owner.writable ∧ d.position.writable ∧
  IsRecord d.position.old d.pid Position.size Position.marker ∧ d.position.before.owner = d.owner.key ∧
  AtCanonical (u32ToLeBytes authority.tag) d.pid d.authority.key

/-- The accounts Core is given: the authority signs, the payee is writable, the markets are read-only. -/
def payAccounts (d : Call) : List (Pubkey × Bool × Bool) :=
  [(d.authority.key, false, true), (d.payee.key, true, false)] ++ d.markets.map fun m => (m.key, false, false)

/-- **A withdrawal that succeeds was allowed, asked Core once for what was owed, and closed the position.** Its rent
went to the owner, and of all addresses only the position, the owner and the payee can hold something else.

Nothing is promised about what Core does with the money, only what it was asked. `owed` is set to zero before the
call. -/
def WithdrawsOnlyIfAllowed : Prop := ∀ d : Call, d.ok →
  Allowed d ∧
  (∃ made, d.calls = [made] ∧
    made.Is coreProgram (payAccounts d) (1 :: u64ToLeBytes d.position.before.owed)) ∧
  d.position.Closed ∧
  d.owner.committed.lamports.toNat = d.owner.old.lamports.toNat + d.position.old.lamports.toNat ∧
  d.OnlyChanges [d.position.key, d.owner.key, d.payee.key]

/-- **An allowed withdrawal succeeds**, if Core accepts the payment once the position says nothing is owed. Four more
things are asked, which are not checks of this program:
* the account in the `core` slot is the Core program, which is not this program (a program may call itself, and then
  the callee may give the position away);
* the payee can be written, since Core is given it writable;
* the payee is not a program;
* `LamportsFit`: the instruction's accounts hold less lamports than will ever exist. -/
def AllowedWithdrawsSucceed : Prop := ∀ d : Call, Allowed d →
  d.core.key = coreProgram → d.pid ≠ coreProgram → d.payee.writable → d.payee.old.executable = false →
  d.LamportsFit →
  (∀ c₁, Wrote d.c c₁ d.pid [(d.position.key, (Position.set [.owed 0]).words)] →
    Accepts d.cpi coreProgram (1 :: u64ToLeBytes d.position.before.owed) (payAccounts d) c₁) →
  d.ok

/-- **Nobody but this program signs for the authority of a withdrawal that succeeds**, so only it can ask Core to pay
in the vault's name. ASSUMED: `DerivedIsTheProgramsOwn` of the seed "auth". -/
def OnlyTheProgramSignsForTheVault : Prop := ∀ (dep : Deployment) (d : Call), dep.progId = d.pid →
  (∀ bump, DerivedIsTheProgramsOwn dep (u32ToLeBytes authority.tag) bump) → d.ok → OnlyItSigns dep d.authority.key

/-! ## The proofs -/

theorem withdraw_safe (now : UInt64) : (withdraw now).toUpdateN.Safe := by
  refine (withdraw now).safe (tSpecs := fun _ => Position.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Position.set_fits _ _ (by decide)

theorem withdraw_bounded (now : UInt64) : (withdraw now).toUpdateN.Bounded := by
  refine (withdraw now).bounded (fun p hp => ?_) (fun x _ sats _ => ?_)
  · simp only [withdraw, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain rfl | rfl := hp
    · exact Position.account_wellFormed _
    · exact ⟨trivial, trivial⟩
  have long := (Position.account_sat (sats _ (List.Mem.head _))).2.1
  exact ⟨⟨Position.fits_q.owner long, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => Position.fits_q.owed long⟩⟩

theorem payOut_sized : Handler.WellSized payOut := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_,
    fun max passing a slot b => ?_⟩
  · change 9 ≤ 16
    decide
  · change 40 + 72 * 2 ≤ 1376
    decide
  · simp only [payOut, BoundCpiSpecExt.unsigned]
    decide
  · cases passing
    change 40 + 72 * (2 + 8) ≤ 1376
    decide

/-- The bump a search found is the only one there is. -/
theorem found_some (found : Option (List UInt8 × UInt8)) (address : List UInt8) :
    found = some (address, (found.map Prod.snd).getD 0) ↔ ∃ bump, found = some (address, bump) := by
  constructor
  · exact fun same => ⟨_, same⟩
  · intro ⟨bump, same⟩
    subst same
    rfl

theorem pda_iff (x : Query.Inputs (Fin Withdraw.count)) : authority.gate.matchesPda x = true ↔
    AtCanonical (u32ToLeBytes authority.tag) x.pid (x.key Withdraw.authority) := by
  have bytes : authority.flatBytes x = u32ToLeBytes authority.tag := by
    change u32ToLeBytes authority.tag ++ [] ++ [] ++ [] = _
    simp only [List.append_nil]
  have same : authority.gate.matchesPda x = authority.matchesPda x := rfl
  rw [same, PdaCheck.matchesPda_iff]
  unfold PdaCheck.bump PdaSeeds.canonical AtCanonical CanonicalBump
  rw [bytes]
  change tryFindPda _ (pubkeyToBytes x.pid) = some (pubkeyToBytes (x.key Withdraw.authority), _) ↔ _
  exact found_some (tryFindPda (u32ToLeBytes authority.tag) (pubkeyToBytes x.pid)) _

theorem routed : Attempt.Routes entry 1 (CheckedDispatch.upTo Withdraw.count payOut.more
    (fun i => Handler.signedClosesEntry authority.gate withdraw 0 Withdraw.owner payOut (input := i))) :=
  Attempt.Routes.of_rows (rows := rows) (bad := Err.invalidInstructionData) rfl (List.Mem.head _) (by decide)

theorem withdrawsOnlyIfAllowed : WithdrawsOnlyIfAllowed := by
  intro d ok
  have met := d.met_signed_closes_routed withdraw (call := payOut) (when_ := fun _ _ _ => true) 0 Withdraw.owner routed
    (withdraw_safe d.c.slot) (withdraw_bounded d.c.slot) payOut_sized
    ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (show Withdraw.position ≠ Withdraw.owner by decide) ok (authority := authority.gate) (owned := rfl)
    (unsigned := fun _ _ _ => rfl)
  obtain ⟨⟨few, distinct, sats, v, new, read, computed⟩, pda, c₁, closed, rest⟩ := met
  obtain ⟨called, wrote, constKey, -, -⟩ := rest v new read computed
  have few' : d.metas.length ≤ Withdraw.count + 8 := few
  have posSat := sats _ (List.Mem.head _)
  have ownSat := sats _ (List.Mem.tail _ (List.Mem.head _))
  rw [d.sat_record Withdraw.position (Position.account { writable := true }) (size := Position.size)
    (marker := Position.marker) rfl rfl rfl rfl (by decide)] at posSat
  rw [d.sat_plain Withdraw.owner { writable := true, signer := true } rfl rfl rfl rfl rfl] at ownSat
  have fitting : PassedFits d.inputs payOut := (rest v new read computed).2.2.2.1 rfl
  have all : d.Distinct := d.distinct_of_passed distinct rfl fitting
  have reads : d.position.before.owner = d.owner.key ∧ v = d.position.before.owed := by
    simp [withdraw, Bind.bind, Query.bind, same, check, Except.bind] at read
    split at read
    · cases read
    · next passes =>
      split at passes
      · next owner => exact ⟨owner, (Except.ok.inj read).symm⟩
      · cases passes
  have isRecord : IsRecord d.position.old d.pid Position.size Position.marker := posSat.2.2
  have written : d.writes { withdraw d.c.slot with } v new =
      [(d.position.key, (Position.set [.owed 0]).words)] := rfl
  have to : passedTo d.inputs (if true = true then some payOut else none) v d.c.slot new = [d.payee.key] := rfl
  rw [written, to] at wrote
  have apart (i j : Fin Withdraw.count) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_first distinct ne
  have positionPayee : d.position.key ≠ d.payee.key := apart Withdraw.position Withdraw.payee (by decide)
  have ownerPosition : d.owner.key ≠ d.position.key := apart Withdraw.owner Withdraw.position (by decide)
  have ownerPayee : d.owner.key ≠ d.payee.key := apart Withdraw.owner Withdraw.payee (by decide)
  have get : d.c.accts d.position.key = some d.position.old := by
    have live : d.position.old.lamports ≠ 0 := isRecord.1
    change d.c.accts d.position.key = some (d.c.acctOrEmpty d.position.key)
    change (d.c.acctOrEmpty d.position.key).lamports ≠ 0 at live
    unfold Chain.acctOrEmpty at live ⊢
    cases had : d.c.accts d.position.key with
    | none => exact absurd (by rw [had]) live
    | some a => rfl
  have between : c₁.accts d.position.key =
      some { d.position.old with data := afterWrites d.position.old (Position.set [.owed 0]).words } :=
    wrote.written _ (List.Mem.head _) (by simpa using positionPayee) _ get
  have ownerBetween : c₁.acctOrEmpty d.owner.key = d.owner.old :=
    wrote.others _ (by simpa using ownerPosition) (by simpa using ownerPayee)
  have gone : d.committed.accts d.position.key = _ := closed.gone
  have shut : d.position.committed =
      { c₁.acctOrEmpty d.position.key with owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
    change d.committed.acctOrEmpty d.position.key = _
    unfold Chain.acctOrEmpty
    rw [gone]
    rfl
  refine ⟨⟨all, few', ownSat.2 rfl, ownSat.1 rfl, posSat.1 rfl, isRecord, reads.1, (pda_iff d.inputs).mp pda⟩,
    ?_, ?_, ?_, ?_⟩
  · have program : d.inputs.key payOut.progSlot = coreProgram := constKey rfl coreProgram rfl
    obtain ⟨made, one, is⟩ := called
    refine ⟨made, one, ?_⟩
    rw [program] at is
    have accounts : calledWith d.inputs payOut v d.c.slot new = payAccounts d := by
      change _ ++ d.inputs.rest.map (fun e => (e.key, false, false)) = _
      rw [d.rest_named]
      unfold payAccounts Call.markets Attempt.passed
      rw [List.map_map]
      rfl
    rw [accounts, reads.2] at is
    exact is
  · unfold AttemptAccount.Closed
    rw [shut]
    exact ⟨rfl, rfl, rfl⟩
  · have sum := closed.lamports
    change d.owner.committed.lamports.toNat = (c₁.acctOrEmpty d.owner.key).lamports.toNat +
      (c₁.acctOrEmpty d.position.key).lamports.toNat at sum
    rw [sum, ownerBetween]
    unfold Chain.acctOrEmpty
    rw [between]
  · intro k out
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    have same : c₁.acctOrEmpty k = d.c.acctOrEmpty k :=
      wrote.others k (by simpa using out.1) (by simpa using out.2.2)
    have kept : d.committed.accts k = c₁.accts k :=
      closed.others k out.1 out.2.1 (by
        unfold InLimit
        rw [same]
        exact Nat.le_add_right _ _)
    rw [← same]
    unfold Chain.acctOrEmpty
    rw [kept]

theorem allowedWithdrawsSucceed : AllowedWithdrawsSucceed := by
  intro d ⟨all, few, signed, writable, positionWritable, isRecord, owned, pda⟩ core foreign payeeWritable
    payeeData funds
    accepts
  have first : ((d.metas.take Withdraw.count).map (·.key)).Nodup :=
    all.sublist ((List.take_sublist _ _).map _)
  have positionSat : VerifiedHandler.AccountSpec.Sat d.inputs Withdraw.position
      (Position.account { writable := true }) :=
    (d.sat_record Withdraw.position (Position.account { writable := true }) (size := Position.size)
      (marker := Position.marker) rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => positionWritable, nofun, isRecord⟩
  have ownerSat : VerifiedHandler.AccountSpec.Sat d.inputs Withdraw.owner { writable := true, signer := true } :=
    (d.sat_plain Withdraw.owner { writable := true, signer := true } rfl rfl rfl rfl rfl).mpr
      ⟨fun _ => writable, fun _ => signed⟩
  have reads : (withdraw d.c.slot).read.eval d.inputs = .ok d.position.before.owed := by
    have passes : (same (l := 0) (Position.q.owner Withdraw.position) (Key.account Withdraw.owner)).eval d.inputs =
        .ok true :=
      congrArg Except.ok (decide_eq_true owned)
    simp only [withdraw, Bind.bind, Query.bind, passes, Except.bind]
    rfl
  have met : d.MeetsPassed { withdraw d.c.slot with } payOut.more := by
    refine ⟨few, first, fun p listed => ?_, _, (), reads, rfl⟩
    simp only [withdraw, List.mem_cons, List.not_mem_nil, or_false] at listed
    obtain rfl | rfl := listed
    · exact positionSat
    · exact ownerSat
  refine d.meets_signed_closes withdraw (call := payOut) (when_ := fun _ _ _ => true) 0 Withdraw.owner
    (rows := rows) (bad := Err.invalidInstructionData) rfl (List.Mem.head _) (withdraw_safe d.c.slot)
    (withdraw_bounded d.c.slot) payOut_sized ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (show Withdraw.position ≠ Withdraw.owner by decide)
    (fun _ listed => nomatch listed) (Nat.zero_le _) met ⟨trivial, trivial, trivial, trivial⟩
    ((pda_iff d.inputs).mpr pda) (fun v new read _ _ => ?_) (fun self => foreign (self.symm.trans core)) funds
  have owed : v = d.position.before.owed := (Except.ok.inj (reads.symm.trans read)).symm
  have apart (i j : Fin Withdraw.count) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_first first ne
  have program : d.inputs.key payOut.progSlot = coreProgram := core
  refine ⟨⟨program, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change [d.authority.key, d.payee.key].Nodup
    have other : d.authority.key ≠ d.payee.key := apart Withdraw.authority Withdraw.payee (by decide)
    exact List.nodup_cons.mpr ⟨fun same => other (List.mem_singleton.mp same),
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  · intro e listed wants
    change e ∈ [(Withdraw.authority, false, true), (Withdraw.payee, true, false)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    obtain rfl | rfl := listed
    · cases wants
    · exact ⟨payeeWritable, payeeData⟩
  · intro e listed wants
    change e ∈ [(Withdraw.authority, false, true), (Withdraw.payee, true, false)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    obtain rfl | rfl := listed
    · exact List.Mem.head _
    · cases wants
  · exact Handler.passedFits_of_distinct all (fun max passing => by
      cases passing
      change d.metas.length - 5 ≤ 8
      exact Nat.sub_le_of_le_add (Nat.add_comm 5 8 ▸ few))
  · intro c₁ wrote
    have accounts : Handler.calledWith d.inputs payOut v d.c.slot new = payAccounts d := by
      change _ ++ d.inputs.rest.map (fun e => (e.key, false, false)) = _
      rw [d.rest_named]
      unfold payAccounts Call.markets Attempt.passed
      rw [List.map_map]
      rfl
    rw [accounts, owed]
    exact accepts c₁ wrote

theorem onlyTheProgramSignsForTheVault : OnlyTheProgramSignsForTheVault := by
  intro dep d same assumed ok
  have allowed : Allowed d := (withdrawsOnlyIfAllowed d ok).1
  obtain ⟨-, -, -, -, -, -, -, canonical⟩ := allowed
  exact onlyItSigns_of_canonical (fun bump _ => assumed bump) (same ▸ canonical)

end Examples.VaultWithdraw
