import LeanSVM.Verify.CalleeWrites
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry

/-!
`Handler.accepted_all` for a call signed with bare seeds: the handler names the seeds in the call and checks no address
against them. The program is timed, as `untimed_linked` is for. It holds a record with an amount and the bump of its
address. It writes the unix time into the record and calls another program with the amount, signed for that address.

All premises hold on a concrete chain: the instruction is a step of the transaction model, and `accepted_all` then says
that the called program accepted. The called program here accepts every call and changes nothing: the point is the
premises, not a description of a program. `Deployed` is not shown (see `CalleeDeployedTest`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerAcceptedSeedsTest

open LeanSVM LeanSVM.CPI LeanSVM.Verify ConstructiveChainAuto TxForward HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslBoundCpiExt.TargetKey
open LeanSVM.Verify.VerifiedHandler (prefixIndex guardedRead)
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def callee : Pubkey := ⟨7, 7, 7, 7⟩
private def record : Pubkey := ⟨11, 0, 0, 0⟩
private def target : Pubkey := ⟨13, 0, 0, 0⟩

/-- The address of `programId` for the tag, `record`'s key and the bump 253. -/
private def pda : Pubkey := ⟨10842675827418053489, 4465723539464679594, 17398843778285296709, 10173767828180545546⟩

structure Due where
  amount : UInt64
  bump : UInt8

/-- `[target writable, address signs]`, to the callee, signed by the tag, the record's key and the record's bump. -/
def poke : BoundCpiSpecExt (Fin 4) Due Unit :=
  .signed (.const callee) 3 256 16
    (fun due _ _ => IxBytes.u8 9 (IxBytes.u64 due.amount IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 2 false true BoundEntries.nil))
    (fun due _ _ => { tag := 0x746c7576, seed1 := some (.account 0), bump := due.bump })

/-- Accounts: record, target, address, callee. -/
@[inline] def dueRead : Query (Fin 4) 0 Due := do
  let amount ← word 0 0
  let bump ← byte 0 8
  return ⟨amount, bump⟩

@[inline] def handler (now : Handler.ClockNow) : Handler 1 (Fin 4) 0 Due Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 24 })]
  errAlias := Err.invalidAccountData
  read := dueRead
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 16 now.unixTime Writes.nil
  event := fun due slot _ => ⟨9, due.amount, slot, 0, 0⟩
  after := fun due slot b p => poke.toAfter due slot b p

def pokeEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt]
    (Handler.entryTimed handler Handler.getClockNow Err.invalidAccountData input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``pokeEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "pokeEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] pokeEntry: insns={res.insnCount}"
  | .error err => throwError "pokeEntry does not certify: {err}"

private theorem safe (now : Handler.ClockNow) : (handler now).toUpdateN.Safe := by
  refine (handler now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 24 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [handler, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  change 16 + 8 ≤ 24
  decide

private theorem bounded (now : Handler.ClockNow) : (handler now).toUpdateN.Bounded := by
  refine (handler now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [handler, List.mem_singleton] at hp
    subst hp
    exact ⟨trivial, trivial⟩
  have held := sat _ (List.Mem.head _)
  exact ⟨held.fits (off := 0) (w := 8) (by decide) (by decide), fun _ _ =>
    ⟨held.fits (off := 8) (w := 1) (by decide) (by decide), fun _ _ => trivial⟩⟩

private theorem sized : Handler.WellSized poke := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ h => nomatch h⟩
  · change 9 ≤ 16
    decide
  · change 40 + 72 * 2 ≤ 256
    decide
  · change STACK_MEM_LO.toNat + (16 : UInt64).toNat + (72 : UInt64).toNat + (256 : UInt64).toNat ≤
      (STACK_MEM_HI - 40).toNat
    decide

private def account (key holder : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner := holder, lamports := 1, data := ByteArray.mk data.toArray, executable }

private def holdings : List ChainAcct :=
  [account record programId (u64ToLeBytes 5 ++ [253] ++ List.replicate 15 0),
   account target callee (List.replicate 8 0), account pda ⟨0, 0, 0, 0⟩ [], account callee ⟨2, 0, 0, 0⟩ [] true]

private def chain : Chain :=
  { slot := 100
    unixTimestamp := 1000
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [{ key := record, isWritable := true }, { key := target, isWritable := true }, { key := pda, isWritable := false },
   { key := callee, isWritable := false }]

private def packet : ByteArray := ByteArray.empty

private def entrypoint : Ptr → SolanaM Unit :=
  Handler.entryTimed handler Handler.getClockNow Err.invalidAccountData

/-- What certified is what runs below. -/
theorem pokeEntry_eq : pokeEntry = entrypoint := rfl

private def deployment : Deployment :=
  { progId := programId, entrypoint, isOffCurve := fun _ => False, isProgPda := fun _ => False,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

/-- The callee accepts every call and changes nothing; every other program is as `defaultCpiHandler` has it. -/
private def cpi : VerifyCpiHandler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr = callee then (0, mem) else defaultCpiHandler mem inv

private theorem policy : CpiPolicyNested programId cpi := by
  refine ⟨fun m i known => ?_, fun m m' i other self run => ?_⟩
  · unfold cpi
    by_cases here : memReadPubkey m i.progKeyPtr = callee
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
  by_cases here : memReadPubkey m i.progKeyPtr = callee
  rotate_left
  · rw [ite_eq_right here] at run
    exact (defaultCpiHandler_satisfies_cpiPolicyNested programId).2 m m' i other self run
  rw [ite_eq_left here] at run
  obtain rfl : m = m' := congrArg Prod.snd run
  exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl,
    fun _ _ _ foreign owned => absurd owned foreign⟩

/-- The callee accepts this call on any chain where the two accounts passed are as here. -/
private theorem callee_accepts (c : Chain) (data : List UInt8)
    (targetSame : c.acctOrEmpty target = chain.acctOrEmpty target)
    (pdaSame : c.acctOrEmpty pda = chain.acctOrEmpty pda) :
    Accepts cpi callee data [(target, true, false), (pda, false, true)] c := by
  intro mem inv shown
  have here : memReadPubkey mem inv.progKeyPtr = callee :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans shown.program)
  have small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info listed _
    have held : cpiSnapshot mem info ∈
        [(target, true, false), (pda, false, true)].map fun a => CpiAccountSnapshot.of (c.acctOrEmpty a.1) := by
      rw [← shown.infos]
      exact List.mem_map_of_mem listed
    have length : (cpiSnapshot mem info).data.length = info.dataLen.toNat := by
      exact Overwrite.length_bytes _ _ _
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    refine UInt64.le_iff_toNat_le.mpr ?_
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with same | same
    all_goals
      rw [same] at length
      simp only [targetSame, pdaSame] at length
    · have size : (CpiAccountSnapshot.of (chain.acctOrEmpty target)).data.length = 8 := by decide +kernel
      omega
    · have size : (CpiAccountSnapshot.of (chain.acctOrEmpty pda)).data.length = 0 := by decide +kernel
      omega
  refine ⟨mem, ?_, shown.within_limits small fun _ _ => rfl⟩
  unfold cpi
  rw [ite_eq_left here]

private theorem bounds : AgaveTxBounds chain metas [] packet := by
  unfold AgaveTxBounds
  decide +kernel

private def seen : Query.Inputs (Fin 4) :=
  trailingInputs chain metas [] packet programId (prefixIndex 4 (by decide)) 4

private theorem holds : ∀ p ∈ (handler ⟨chain.slot, chain.unixTimestamp⟩).specs, p.2.Sat seen p.1 := by
  intro p member
  simp only [handler, List.mem_singleton] at member
  subst member
  have size : (seen.acct 0).data.size = 24 := by decide +kernel
  refine ⟨fun _ => by decide +kernel, fun no => (nomatch no), by decide +kernel, fun _ => ?_,
    fun _ _ no => (nomatch no), fun _ _ no => (nomatch no), fun _ => by decide +kernel, fun _ no => (nomatch no)⟩
  change 24 ≤ UInt64.ofNat (seen.acct 0).data.size
  rw [size]
  decide

private theorem read_due : dueRead.eval seen = .ok ⟨5, 253⟩ := by rfl

/-- The instruction is a step of the transaction model, under `cpi` with the callee linked. -/
private theorem poke_ran : ∃ c' calls, EntryStep deployment chain (.ours metas [] packet calls) c' ∧
    RanLinked [pubkeyToBytes callee] cpi entrypoint chain metas [] packet programId c' calls := by
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
    fun _ no => nomatch no
  have unlinked : PinnedUnlinked [pubkeyToBytes callee] := by unfold PinnedUnlinked; decide +kernel
  have timed := Handler.entryTimed_start (c := chain) (ms := metas) (sg := []) (ix := packet) (pid := programId)
    handler Err.invalidAccountData cpi [pubkeyToBytes callee] (fun _ _ => none) bounds (by decide) (by decide)
  have done := Handler.works_call_seeds (c := chain) (ms := metas) (sg := []) (ix := packet)
    (fun slot => handler ⟨slot, chain.unixTimestamp⟩) (safe _) (bounded _) (spec := poke)
    (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) (signs := [pda]) (dupErr := Err.invalidAccountData)
    deployment (cpi := cpi) (linked := [pubkeyToBytes callee]) (returns := fun _ _ => none) policy unlinked timed
    signed bounds (by decide) (by decide) (by decide) (v := ⟨5, 253⟩) (new := ()) holds (fun _ no => nomatch no)
    read_due rfl
    (fun _ => ⟨0, pda, rfl, rfl, rfl, by
      change pdaMatchesBytes (keySeeds 0x746c7576 (seen.key 0) 253) programId pda = true
      decide +kernel⟩)
    (fun _ => by
      change Handler.CanCall seen [pda] callee poke ⟨5, 253⟩ 100 ()
      refine ⟨by decide +kernel, by decide +kernel, fun e member wants => ?_, fun e member wants => ?_⟩
      all_goals
        change e ∈ [(1, true, false), (2, false, true)] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
      all_goals
        first
          | exact absurd wants (by decide)
          | decide +kernel)
    (fun _ c₁ wrote => by
      have accounts : Handler.calledWith seen poke ⟨5, 253⟩ chain.slot () =
          [(target, true, false), (pda, false, true)] := by decide +kernel
      change Accepts cpi callee _ (Handler.calledWith seen poke ⟨5, 253⟩ chain.slot ()) c₁
      rw [accounts]
      have kept : ∀ k, k ≠ record → c₁.acctOrEmpty k = chain.acctOrEmpty k := fun k other =>
        wrote.others k fun listed => other (by
          have same : (List.ofFn fun i => (seen.key ((handler ⟨chain.slot, chain.unixTimestamp⟩).targets i),
              ((handler ⟨chain.slot, chain.unixTimestamp⟩).fields i ⟨5, 253⟩ chain.slot ()).words)).map Prod.fst =
              [record] := by decide +kernel
          change k ∈ (List.ofFn fun i => (seen.key ((handler ⟨chain.slot, chain.unixTimestamp⟩).targets i),
            ((handler ⟨chain.slot, chain.unixTimestamp⟩).fields i ⟨5, 253⟩ chain.slot ()).words)).map Prod.fst
            at listed
          rw [same] at listed
          exact List.mem_singleton.mp listed)
      exact callee_accepts c₁ _ (kept _ (by decide)) (kept _ (by decide)))
  obtain ⟨calls, c', step, -, -, post, run, recorded, held, -⟩ := done
  exact ⟨c', calls, step, Handler.start chain metas [] packet programId cpi [pubkeyToBytes callee] (fun _ _ => none),
    post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked,
    timed.trans run, held,
    recorded⟩

/-- The instruction is a step of the transaction model, and the callee accepted the amount and the two accounts, with
the address as signer, on a chain where the record already had the unix time. Every premise of `accepted_all` is
proved. -/
theorem callee_accepted : ∃ c' calls, EntryStep deployment chain (.ours metas [] packet calls) c' ∧
    AcceptedAll cpi callee (9 :: u64ToLeBytes 5) [(target, true, false), (pda, false, true)] programId
      [(record, [(16, 1000)])] chain c' := by
  obtain ⟨c', calls, step, ran⟩ := poke_ran
  refine ⟨c', calls, step, ?_⟩
  have plain := Handler.untimed_linked (c := chain) (ms := metas) (sg := []) (ix := packet) handler bounds ran
  have accepted := Handler.accepted_all (c := chain) (ms := metas) (sg := []) (ix := packet)
    (fun slot => handler ⟨slot, chain.unixTimestamp⟩) (safe _) (bounded _) (spec := poke) sized
    (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) rfl bounds plain (by decide) (v := ⟨5, 253⟩) (new := ())
    read_due rfl rfl (by
      have program : seen.key poke.progSlot = callee := by decide +kernel
      change pubkeyToBytes (seen.key poke.progSlot) ∈ [pubkeyToBytes callee]
      rw [program]
      exact List.mem_singleton.mpr rfl)
  have program : seen.key poke.progSlot = callee := by decide +kernel
  have bytes : (poke.data ⟨5, 253⟩ chain.slot ()).toBytes = 9 :: u64ToLeBytes 5 := by decide +kernel
  have accounts : Handler.calledWith seen poke ⟨5, 253⟩ chain.slot () =
      [(target, true, false), (pda, false, true)] := by decide +kernel
  have writes : (List.ofFn fun i => (seen.key ((handler ⟨chain.slot, chain.unixTimestamp⟩).targets i),
      ((handler ⟨chain.slot, chain.unixTimestamp⟩).fields i ⟨5, 253⟩ chain.slot ()).words)) =
      [(record, [(16, 1000)])] := by decide +kernel
  change AcceptedAll cpi (seen.key poke.progSlot) (poke.data ⟨5, 253⟩ chain.slot ()).toBytes
    (Handler.calledWith seen poke ⟨5, 253⟩ chain.slot ()) programId
    (List.ofFn fun i => (seen.key ((handler ⟨chain.slot, chain.unixTimestamp⟩).targets i),
      ((handler ⟨chain.slot, chain.unixTimestamp⟩).fields i ⟨5, 253⟩ chain.slot ()).words)) chain c' at accepted
  rwa [program, bytes, accounts, writes] at accepted

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerAcceptedSeedsTest."

end LeanSVM.Verify.TransactionHandlerAcceptedSeedsTest
