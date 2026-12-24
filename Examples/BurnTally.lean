import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TypedRecord
import LeanSVM.Verify.BurnAccepted
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
# Burn tokens and count them

A `Tally` counts how many tokens of one mint were burned through this program. `Burn` adds the amount to the tally and
then asks SPL Token to burn it. The owner of the tokens signs, and SPL Token checks that signature, the balance and the
two token accounts. If it refuses, the whole instruction fails, and nothing is counted.

`burnsWhatItCounts` and `allowedBurnsSucceed` prove the two promises.
-/
set_option autoImplicit false

namespace Examples.BurnTally
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler

accounts Burn := tally, source, mint, owner, token

svm_struct Tally marker "TALY" where
  | burned : u64
  | mint : pubkey

svm_record_theorems Tally

/-- SPL Token's `Burn` of `amount` from the source. The owner signed the transaction, so the program signs nothing. -/
def burn : BoundCpiSpecExt (Fin Burn.count) (UInt64 × UInt64) UInt64 :=
  .unsigned (.const splTokenProgId) Burn.token 256 16
    (fun (amount, _) _ _ => IxBytes.u8 8 (IxBytes.u64 amount IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons Burn.source true false (BoundEntries.cons Burn.mint true false
      (BoundEntries.cons Burn.owner false true BoundEntries.nil)))

/-- The instruction's data is the opcode and the amount. -/
@[inline] def burnAndCount (_now : UInt64) : Handler 1 (Fin Burn.count) 9 (UInt64 × UInt64) UInt64 where
  targets := fun _ => Burn.tally
  specs := [(Burn.tally, Tally.account { writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check (← same (Tally.q.mint Burn.tally) (.account Burn.mint)) Err.invalidAccountData
    let amount ← arg 1
    let burned ← Tally.q.burned Burn.tally
    Query.pure (amount, burned)
  compute := fun (amount, burned) _ => checkedAdd burned amount
  fields := fun _ _ _ burned => Tally.set [.burned burned]
  event := fun (amount, _) _ burned => ⟨1, amount, burned, 0, 0⟩
  after := fun a slot b p => burn.toAfter a slot b p

/-- Opcode 1, with exactly the five accounts. -/
def rows : CheckedDispatch.OpcodeRows := [(1, CheckedDispatch.exactly Burn.count
    (fun i => Handler.entry burnAndCount getClockSlot Err.invalidAccountData i))]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] burn tally: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

/-! ## The promises -/

svm_call Call accounts Burn entry entry opcode 1 records tally : Tally

/-- How many tokens the instruction burns. -/
def Call.amount (d : Call) : UInt64 := byteArrayReadU64 d.ix 1

/-- What the instruction asks. The rest is asked by SPL Token (`SplBurn.BurnReady`). -/
def Allowed (d : Call) : Prop :=
  d.metas.length = Burn.count ∧ d.Distinct ∧ 9 ≤ d.ix.size ∧ d.tally.writable ∧
  IsRecord d.tally.old d.pid Tally.size Tally.marker ∧ d.tally.before.mint = d.mint.key ∧
  d.tally.before.burned.toNat + d.amount.toNat < 2 ^ 64

/-- **A call that succeeds was allowed, burned the amount, and counted it.** The tokens are gone from the source and
from the supply of the mint, and `Burned` says that the owner could spend them. Nothing else changes.

`d.committed` is the chain right after the instruction, `after` the one after Solana removed empty accounts. -/
def BurnsWhatItCounts : Prop := ∀ d : Call, d.ok →
  Allowed d ∧
  Burned d.c d.committed d.mint.key d.source.key d.owner.key d.amount ∧
  d.tally.OnlyDataChanges ∧
  d.tally.after = { d.tally.before with burned := d.tally.before.burned + d.amount } ∧
  d.OnlyChanges [d.tally.key, d.source.key, d.mint.key]

/-- **An allowed call succeeds** if the last account is SPL Token, the owner signed, the source and the mint are passed
writable and are no programs, and the token accounts are ready for the burn. -/
def AllowedBurnsSucceed : Prop := ∀ d : Call, Allowed d →
  d.token.key = splTokenProgId → d.owner.signed →
  d.source.writable → d.source.old.executable = false → d.mint.writable → d.mint.old.executable = false →
  SplBurn.BurnReady d.c d.source.key d.mint.key d.owner.key d.amount → d.ok

/-! ## The proofs -/

theorem burn_sized : Handler.WellSized burn := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, nofun⟩
  · change 9 ≤ 16
    decide
  · change 40 + 72 * 3 ≤ 256
    decide
  · simp only [burn, BoundCpiSpecExt.unsigned]
    decide

theorem burn_safe (now : UInt64) : (burnAndCount now).toUpdateN.Safe := by
  refine (burnAndCount now).toVerifiedHandlerN.safe (tSpecs := fun _ => Tally.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Tally.set_fits _ _ (by decide)

theorem burn_bounded (now : UInt64) : (burnAndCount now).toUpdateN.Bounded := by
  refine (burnAndCount now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sats _ => ?_)
  · obtain rfl := List.mem_singleton.mp hp
    exact Tally.account_wellFormed _
  have long := (Tally.account_sat (sats _ (List.Mem.head _))).2.1
  exact ⟨⟨Tally.fits_q.mint long, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨Tally.fits_q.burned long, fun _ _ => trivial⟩⟩⟩⟩

/-- What the instruction reads. -/
theorem read_iff (d : Call) (now : UInt64) (v : UInt64 × UInt64) : (burnAndCount now).read.eval d.inputs = .ok v ↔
    d.tally.before.mint = d.mint.key ∧ (d.amount, d.tally.before.burned) = v := by
  have run : (burnAndCount now).read.eval d.inputs = if d.tally.before.mint = d.mint.key then
      .ok (d.amount, d.tally.before.burned) else .error Err.invalidAccountData := by
    by_cases right : d.tally.before.mint = d.mint.key
    · have passes : (same (l := 9) (Tally.q.mint Burn.tally) (Key.account Burn.mint)).eval d.inputs = .ok true :=
        congrArg Except.ok (decide_eq_true right)
      rw [ite_eq_left right]
      simp only [burnAndCount, Bind.bind, Query.bind, passes, Except.bind]
      rfl
    · have fails : (same (l := 9) (Tally.q.mint Burn.tally) (Key.account Burn.mint)).eval d.inputs = .ok false :=
        congrArg Except.ok (decide_eq_false right)
      rw [ite_eq_right right]
      simp only [burnAndCount, Bind.bind, Query.bind, fails, Except.bind]
      rfl
  rw [run]
  split
  · next right => exact ⟨fun e => ⟨right, Except.ok.inj e⟩, fun e => congrArg _ e.2⟩
  · next other => exact ⟨nofun, fun e => absurd e.1 other⟩

theorem tally_iff (d : Call) : (Tally.account { writable := true }).Sat d.inputs Burn.tally ↔
    (true = true → d.tally.writable) ∧ (false = true → d.tally.signed) ∧
      IsRecord d.tally.old d.pid Tally.size Tally.marker :=
  d.sat_record Burn.tally (Tally.account { writable := true }) (size := Tally.size) (marker := Tally.marker)
    rfl rfl rfl rfl (by decide)

theorem allowedBurnsSucceed : AllowedBurnsSucceed := by
  intro d ⟨count, distinct, long, writable, isRecord, right, room⟩ token signed sourceWritable sourceData mintWritable
    mintData ready
  have apart (i j : Fin Burn.count) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  have reads := (read_iff d d.c.slot _).mpr ⟨right, rfl⟩
  have computes : ((burnAndCount d.c.slot).compute (d.amount, d.tally.before.burned) d.c.slot).eval =
      .ok (d.tally.before.burned + d.amount) :=
    (checkedAdd_eval_ok_iff ..).mpr ⟨room, rfl, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt room]⟩
  have three : [d.source.key, d.mint.key, d.owner.key].Nodup := by
    have one : d.source.key ≠ d.mint.key := apart Burn.source Burn.mint (by decide)
    have two : d.source.key ≠ d.owner.key := apart Burn.source Burn.owner (by decide)
    have three : d.mint.key ≠ d.owner.key := apart Burn.mint Burn.owner (by decide)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨one, two⟩, three⟩
  refine d.meets_calls burnAndCount (spec := burn) (when_ := fun _ _ _ => true) (rows := rows)
    (bad := Err.invalidInstructionData) rfl (List.Mem.head _) (burn_safe _) (burn_bounded _) burn_sized
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ listed => nomatch listed) long
    ⟨count, distinct, fun p listed => ?_, _, _, reads, computes⟩ (fun v new read _ _ => ?_)
  · obtain rfl := List.mem_singleton.mp listed
    exact (tally_iff d).mpr ⟨fun _ => writable, nofun, isRecord⟩
  obtain rfl := ((read_iff d d.c.slot v).mp read).2
  refine ⟨⟨token, three, ?_, ?_⟩, fun c₁ wrote => ?_⟩
  · intro e listed wants
    change e ∈ [(Burn.source, true, false), (Burn.mint, true, false), (Burn.owner, false, true)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    obtain rfl | rfl | rfl := listed
    · exact ⟨sourceWritable, sourceData⟩
    · exact ⟨mintWritable, mintData⟩
    · cases wants
  · intro e listed wants
    change e ∈ [(Burn.source, true, false), (Burn.mint, true, false), (Burn.owner, false, true)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    obtain rfl | rfl | rfl := listed
    · cases wants
    · cases wants
    · exact signed
  · have kept (i : Fin Burn.count) (ne : i ≠ Burn.tally) : c₁.acctOrEmpty (d.key i) = d.c.acctOrEmpty (d.key i) :=
      wrote.others _ fun listed => apart i Burn.tally ne (List.mem_singleton.mp listed)
    have source : c₁.acctOrEmpty d.source.key = d.c.acctOrEmpty d.source.key := kept Burn.source (by decide)
    have mint : c₁.acctOrEmpty d.mint.key = d.c.acctOrEmpty d.mint.key := kept Burn.mint (by decide)
    change Accepts d.cpi splTokenProgId (SplBurn.data d.amount)
      (SplBurn.accounts d.source.key d.mint.key d.owner.key) c₁
    refine SplBurn.accepts_of_ready d.policy three ?_
    obtain ⟨account, mintAccount, initialized, native, allowed, balance, supply⟩ := ready
    unfold IsTokenAccount at account
    rw [← source] at account native allowed balance
    rw [← mint] at mintAccount supply
    rw [← source, ← mint] at initialized
    exact ⟨account, mintAccount, initialized, native, allowed, balance, supply⟩

theorem burnsWhatItCounts : BurnsWhatItCounts := by
  intro d ok
  obtain ⟨⟨count, distinct, sats, v, new, read, computed⟩, made⟩ := d.met_calls burnAndCount (spec := burn)
    (when_ := fun _ _ _ => true) (rows := rows) (bad := Err.invalidInstructionData) rfl (List.Mem.head _)
    (burn_safe _) (burn_bounded _) burn_sized (fun _ _ _ _ => rfl) ok
  obtain ⟨-, wrote, program⟩ := made v new read computed
  obtain ⟨right, rfl⟩ := (read_iff d _ v).mp read
  obtain ⟨room, rfl, -⟩ := (checkedAdd_eval_ok_iff ..).mp computed
  have record := (tally_iff d).mp (sats _ (List.Mem.head _))
  have apart (i j : Fin Burn.count) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  have tallySource : d.tally.key ≠ d.source.key := apart Burn.tally Burn.source (by decide)
  have tallyMint : d.tally.key ≠ d.mint.key := apart Burn.tally Burn.mint (by decide)
  -- the call, as the token program answered it
  obtain ⟨-, ranWith⟩ := d.ran_with (rows := rows) (bad := Err.invalidInstructionData) rfl (List.Mem.head _) ok
  obtain ⟨_, v', new', -, -, read', computed', -, -, -, -, took⟩ :=
    Handler.accepted_call (n := Burn.count) burnAndCount (burn_safe _) (burn_bounded _) (spec := burn)
      (when_ := fun _ _ _ => true) burn_sized (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) d.fits ranWith
  obtain rfl := Except.ok.inj (read'.symm.trans read)
  obtain ⟨c₁, mem, inv, mem', before, presents, accepted, answered⟩ := took rfl
  have token : d.inputs.key burn.progSlot = splTokenProgId := program rfl _ rfl
  change Presents mem inv (d.inputs.key burn.progSlot) _ _ c₁ at presents
  change Answered mem' inv (d.inputs.key burn.progSlot) _ c₁ d.committed at answered
  rw [token] at presents answered
  change Presents mem inv splTokenProgId (SplBurn.data d.amount)
    (SplBurn.accounts d.source.key d.mint.key d.owner.key) c₁ at presents
  have op : mem inv.dataPtr ∈ modelledTokenOps := by
    obtain ⟨_, _, _, shown⟩ := SplBurn.shown presents
    rw [shown.op]
    decide
  rw [d.policy.token_call presents.program op] at accepted
  have burned := SplBurn.burned presents (apart Burn.source Burn.mint (by decide))
    (apart Burn.mint Burn.owner (by decide)) accepted answered
  have source : c₁.acctOrEmpty d.source.key = d.c.acctOrEmpty d.source.key :=
    before.others _ fun listed => tallySource (List.mem_singleton.mp listed).symm
  have mint : c₁.acctOrEmpty d.mint.key = d.c.acctOrEmpty d.mint.key :=
    before.others _ fun listed => tallyMint (List.mem_singleton.mp listed).symm
  obtain ⟨account, mintAccount, allowed, left, supply, sourceBytes, sourceKept, byOwner, mintBytes, lamports⟩ := burned
  unfold IsTokenAccount at account
  rw [source] at account allowed left sourceBytes sourceKept byOwner lamports
  rw [mint] at mintAccount supply mintBytes lamports
  -- the tally, which the call was not given
  let puts : List Tally.Put := [.burned (d.tally.before.burned + d.amount)]
  change WroteBut d.c d.committed d.pid [(d.tally.key, (Tally.set puts).words)] [d.source.key, d.mint.key] at wrote
  have free : d.tally.key ∉ [d.source.key, d.mint.key] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨tallySource, tallyMint⟩
  have only : d.tally.OnlyDataChanges :=
    d.onlyData ok wrote (i := Burn.tally) (List.Mem.head _) free record.2.2.1 Tally.readBytes
  have tallyNew : d.tally.new = { d.tally.old with data := afterWrites d.tally.old (Tally.set puts).words } :=
    d.newData ok wrote (i := Burn.tally) (List.Mem.head _) free record.2.2.1 Tally.readBytes
  have data : d.tally.new.data = DslLifecycle.applyWordsBytes d.tally.old.data (Tally.set puts).words := by
    rw [tallyNew]
    exact DslLifecycle.contract_words_apply_data ..
  refine ⟨⟨count, distinct, ?_, record.1 rfl, record.2.2, right, room⟩,
    ⟨account, mintAccount, allowed, left, supply, sourceBytes, sourceKept, byOwner, mintBytes, lamports⟩, only, ?_,
    d.onlyChanges wrote (fun p listed => ?_) (fun k listed => List.mem_cons_of_mem _ listed)⟩
  · exact d.entry_long burnAndCount (rows := rows) (bad := Err.invalidInstructionData) rfl (List.Mem.head _)
      (burn_safe _) (burn_bounded _) ok
  · change Tally.readBytes d.tally.new.data = _
    rw [data, Tally.readBytes_set _ _ (by
      rw [show d.tally.old.data.size = _ from record.2.2.2.2.1]
      decide)]
    rfl
  · obtain rfl := List.mem_singleton.mp listed
    exact List.Mem.head _

/-! ## A call that succeeds

The owner burns 40 of their 100 tokens. 5 were burned through this program before. -/

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def tallyKey : Pubkey := ⟨11, 0, 0, 0⟩
private def sourceKey : Pubkey := ⟨12, 0, 0, 0⟩
private def mintKey : Pubkey := ⟨13, 0, 0, 0⟩
private def ownerKey : Pubkey := ⟨14, 0, 0, 0⟩

private def account (key owner : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner, lamports := 1, data := ByteArray.mk data.toArray, executable }

private def holdings : List ChainAcct :=
  [account tallyKey programId (u32ToLeBytes Tally.marker ++ u32ToLeBytes 0 ++ u64ToLeBytes 5 ++ pubkeyToBytes mintKey),
   -- 100 tokens, no delegate, initialized
   account sourceKey splTokenProgId (pubkeyToBytes mintKey ++ pubkeyToBytes ownerKey ++ u64ToLeBytes 100 ++
     List.replicate 36 0 ++ [1] ++ List.replicate 56 0),
   -- a supply of 1000, initialized
   account mintKey splTokenProgId (List.replicate 36 0 ++ u64ToLeBytes 1000 ++ [6, 1] ++ List.replicate 36 0),
   account ownerKey Pubkey.zero [], account splTokenProgId ⟨2, 0, 0, 0⟩ [] true]

def forty : Call where
  c :=
    { slot := 77
      accts := fun k => holdings.find? (·.key == k)
      keysConsistent := fun k a found => by
        have := List.find?_some found
        exact beq_iff_eq.mp this }
  pid := programId
  sg := [ownerKey]
  ix := ByteArray.mk (1 :: u64ToLeBytes 40).toArray
  metas := holdings.map fun a => { key := a.key, isWritable := [tallyKey, sourceKey, mintKey].contains a.key }
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested programId
  unlinked := unlinked_nil

/-- The premises of `allowedBurnsSucceed` can hold. -/
theorem forty_succeeds : forty.ok := by
  have writable : forty.tally.writable ∧ forty.source.writable ∧ forty.mint.writable := by
    change metaIsWritable forty.metas tallyKey = true ∧ metaIsWritable forty.metas sourceKey = true ∧
      metaIsWritable forty.metas mintKey = true
    decide +kernel
  have signed : forty.owner.signed := List.mem_singleton.mpr rfl
  refine allowedBurnsSucceed forty ⟨rfl, ?_, by decide, writable.1, ?_, by decide +kernel, by decide +kernel⟩
    rfl signed writable.2.1 rfl writable.2.2 rfl ?_
  · unfold Attempt.Distinct
    decide
  · unfold IsRecord
    decide +kernel
  · refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
    unfold IsTokenAccount
    decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.BurnTally."

end Examples.BurnTally
