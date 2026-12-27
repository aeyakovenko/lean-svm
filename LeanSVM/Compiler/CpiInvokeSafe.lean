import LeanSVM.Compiler.CpiSafe
import LeanSVM.Compiler.CpiPriv

/-! What the host-safety check asks about a call (`InvokeSafe`) follows from the calls being clear. -/

namespace LeanSVM.Compiler.CpiSafe

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerRefusal LeanSVM.Compiler.LowerStackCell
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Compiler.RuntimeFrameSafety
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.SpillReachability
open LeanSVM.Compiler.HostSafeCert LeanSVM.Compiler.RuntimeHostSafety LeanSVM.Verify LeanSVM.SBPF
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.StrictElfDischargeCursor

private theorem keep_bytes (l : List UInt8) :
    ∀ (s : SvmState) (a : UInt64), (s.writeBytes a l).cpiBaselineMem = s.cpiBaselineMem := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons b bs ih => exact fun s a => (ih _ _).trans rfl

private theorem keep_copyLoop (d s l : UInt64) (n : Nat) :
    ∀ st : SvmState, (sysMemcpy.loop d s l n st).cpiBaselineMem = st.cpiBaselineMem := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun st => (ih _).trans rfl

private def Keeps {α : Type} (fn : SvmState → SvmStep α) : Prop :=
  ∀ s v t, fn s = .ok v t → t.cpiBaselineMem = s.cpiBaselineMem

local macro "keeps_base " f:ident : tactic =>
  `(tactic| (intro s v t run
             unfold $f at run
             try dsimp only at run
             repeat' split at run
             all_goals first
               | (cases run; done)
               | (injection run with _ h; subst h; (try simp only [keep_bytes, keep_copyLoop]) <;> try rfl)))

private theorem keep_log (a : String) : Keeps (sysLog a) := by
  keeps_base sysLog

private theorem keep_log64 (a b c d e : UInt64) : Keeps (sysLog64 a b c d e) := by
  keeps_base sysLog64

private theorem keep_logUnits : Keeps (sysLogComputeUnits) := by
  keeps_base sysLogComputeUnits

private theorem keep_memcpy (a b c : UInt64) : Keeps (sysMemcpy a b c) := by
  keeps_base sysMemcpy

private theorem keep_memset (a b c : UInt64) : Keeps (sysMemset a b c) := by
  keeps_base sysMemset

private theorem keep_memcmp (a b c d : UInt64) : Keeps (sysMemcmp a b c d) := by
  keeps_base sysMemcmp

private theorem keep_sha (a b c : UInt64) : Keeps (sysSha256 a b c) := by
  keeps_base sysSha256

private theorem keep_keccak (a b c : UInt64) : Keeps (sysKeccak256 a b c) := by
  keeps_base sysKeccak256

private theorem keep_blake (a b c : UInt64) : Keeps (sysBlake3 a b c) := by
  keeps_base sysBlake3

private theorem keep_secp (a b c d : UInt64) : Keeps (sysSecp256k1Recover a b c d) := by
  keeps_base sysSecp256k1Recover

private theorem keep_clock (a : UInt64) : Keeps (sysGetClock a) := by
  keeps_base sysGetClock

private theorem keep_rent (a : UInt64) : Keeps (sysGetRent a) := by
  keeps_base sysGetRent

private theorem keep_setData (a b : UInt64) : Keeps (sysSetReturnData a b) := by
  keeps_base sysSetReturnData

private theorem keep_getData (a b c : UInt64) : Keeps (sysGetReturnData a b c) := by
  keeps_base sysGetReturnData

private theorem keep_create (a b c d : UInt64) : Keeps (sysCreateProgramAddress a b c d) := by
  intro s v t run
  unfold sysCreateProgramAddress at run
  split at run
  · cases run
  split at run
  · cases run
  cases found : decodeSignerSeedGroup s.mem a b.toNat with
  | none => rw [found] at run; cases run
  | some bytes =>
    rw [found] at run
    dsimp only at run
    generalize Sha256.hash (bytes ++ s.readBytes c 32 ++ pdaMarkerBytes) = digest at run
    split at run
    · split at run
      · cases run
      · injection run with _ h
        subst h
        exact keep_bytes _ _ _
    · injection run with _ h
      subst h
      rfl

private theorem keep_find (a b c d e : UInt64) : Keeps (sysTryFindProgramAddress a b c d e) := by
  intro s v t run
  unfold sysTryFindProgramAddress at run
  split at run
  · cases run
  · split at run
    · cases run
    · split at run
      · cases run
        rfl
      · rename_i bytes _ _
        unfold tryFindPdaDecoded at run
        dsimp only at run
        cases found : tryFindPda bytes (s.readBytes c 32) with
        | none =>
          rw [found] at run
          cases run
          rfl
        | some r =>
          obtain ⟨digest, bump⟩ := r
          rw [found] at run
          dsimp only [applyPdaResult] at run
          repeat' split at run
          all_goals first
            | (cases run; done)
            | (cases run; (try simp only [keep_bytes]) <;> rfl)

private theorem keep_invoke (a b c d e : UInt64) (s : SvmState) (v : UInt64) (t : SvmState) (run : sysInvokeSignedC a b c d e s = .ok v t)
    (none_ : s.cpiBaselineMem = none) : t.cpiBaselineMem = none := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat' split at run
  all_goals first
    | (cases run; done)
    | (injection run with _ h
       subst h
       simp only [none_])
  all_goals simp_all

/-- No host call gives the run a record of a callee. -/
theorem call_baseline {sym : String} {a : CpiClear.Args} {mem mem' : UInt64 → UInt8} {host host' : SvmMeta}
    {r : UInt64} (run : solanaSyscallSem.call sym a mem host = some (r, mem', host'))
    (none_ : host.cpiBaselineMem = none) : host'.cpiBaselineMem = none := by
  have base : (SvmState.ofMemMeta mem host).cpiBaselineMem = none := none_
  revert run
  simp only [solanaSyscallSem]
  generalize SvmState.ofMemMeta mem host = st at base ⊢
  have step : ∀ (fn : SvmState → SvmStep UInt64), Keeps fn → (match fn st with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _ => none) = some (r, mem', host') → host'.cpiBaselineMem = none := by
    intro fn keeps run
    cases h : fn st with
    | err => rw [h] at run; cases run
    | ok v t =>
      rw [h] at run
      cases run
      exact (keeps _ _ _ h).trans base
  have unit : ∀ (fn : SvmState → SvmStep Unit), Keeps fn → (match fn st with
      | .ok () s' => some ((0 : UInt64), s'.mem, s'.toMeta)
      | .err _ _ => none) = some (r, mem', host') → host'.cpiBaselineMem = none := by
    intro fn keeps run
    cases h : fn st with
    | err => rw [h] at run; cases run
    | ok v t =>
      rw [h] at run
      cases run
      exact (keeps _ _ _ h).trans base
  split
  · exact unit _ (keep_log _)
  · exact unit _ (keep_log64 _ _ _ _ _)
  · exact unit _ keep_logUnits
  · exact unit _ (keep_memcpy _ _ _)
  · exact unit _ (keep_memset _ _ _)
  · exact unit _ (keep_memcmp _ _ _ _)
  · exact step _ (keep_sha _ _ _)
  · exact step _ (keep_keccak _ _ _)
  · exact step _ (keep_blake _ _ _)
  · exact step _ (keep_secp _ _ _ _)
  · exact step _ (keep_clock _)
  · exact step _ (keep_rent _)
  · exact unit _ (keep_setData _ _)
  · exact step _ (keep_getData _ _ _)
  · exact step _ (keep_create _ _ _ _)
  · exact step _ (keep_find _ _ _ _ _)
  · intro run
    cases h : sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 st with
    | err => rw [h] at run; cases run
    | ok v t =>
      rw [h] at run
      cases run
      exact keep_invoke _ _ _ _ _ _ _ _ h base
  · intro run
    cases run

mutual

private theorem baseline_step {p : Program} {a b : IRCursor} :
    IRStep p a b → a.env.cpiBaselineMem = none → b.env.cpiBaselineMem = none
  | .plain _ _ _, g => g
  | .syscall _ run, g => call_baseline run g
  | .call _ _ _ _ segs ret, g => by
    have kept := baseline_segs segs g
    obtain ⟨_, _, _, _, _, env⟩ := ret
    exact env ▸ kept
  | .callTagWord _ _ _ _ segs ret, g => by
    have kept := baseline_segs segs g
    obtain ⟨_, _, _, _, _, env⟩ := ret
    exact env ▸ kept
  | .jump _ _ _ _ _, g => g

private theorem baseline_segs {p : Program} {a b : IRCursor} :
    IRSegs p a b → a.env.cpiBaselineMem = none → b.env.cpiBaselineMem = none
  | .refl _, g => g
  | .step s r, g => baseline_segs r (baseline_step s g)

end

private theorem baseline_reach {p : Program} {first d : IRCursor} (reach : CursorReach p first d)
    (start : first.env.cpiBaselineMem = none) : d.env.cpiBaselineMem = none := by
  induction reach with
  | first => exact start
  | step _ s ih => exact baseline_step s ih
  | enter _ _ _ _ ih => exact ih
  | enterTagWord _ _ _ _ ih => exact ih

private theorem entry_block {p : Program} {x : Input} {f : Func} {loc : Location} {ir : IRState} {env : SvmMeta}
    (h : IRReach p x f loc ir env) :
    (f = p.entry ∧ loc = .block 0) ∨ ∃ blk, findBlock? p.entry.blocks.toList 0 = some blk := by
  induction h with
  | entry => exact .inl ⟨rfl, rfl⟩
  | body _ found ih =>
    rcases ih with ⟨rfl, at_⟩ | ih
    · cases at_
      exact .inr ⟨_, found⟩
    · exact .inr ih
  | jump _ found _ _ _ _ ih =>
    rcases ih with ⟨rfl, at_⟩ | ih
    · cases at_
      exact .inr ⟨_, found⟩
    · exact .inr ih
  | plain _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | syscall _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | callee _ _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | resume _ _ _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | calleeTagWord _ _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | resumeTagWord _ _ _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)

/-- A program whose calls are clear of `cpiPriv` has what host safety asks of its calls. -/
theorem invokeSafe_of_callsClear {p : Program} {fcert : RuntimeFrameSafety.FrameLayoutCert} {scert : SpillProgCert} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : RuntimeFrameSafety.checkFrameLayout fcert p = true)
    (hCert : RuntimeFrameSafety.checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → Proofs.loadBytes x.initMem stackCell .b8 = 0)
    (alloc : p.allocates = true) (sub : ∀ a, x.privateRegion a → cpiPriv a)
    (base : x.hostState.cpiBaselineMem = none) (clear : CallsClear (Seen cpiPriv) p x) :
    InvokeSafe p ec hs x := by
  intro f fc d saved dst args ss D ir env reach machMem agree handler
  have head := reach_invoke_header walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero reach alloc
  have irReach := reach_to_irReach reach.toReach
  obtain ⟨blk, entry⟩ : ∃ blk, findBlock? p.entry.blocks.toList 0 = some blk := by
    rcases entry_block irReach with ⟨_, h⟩ | h
    · cases h
    · exact h
  obtain ⟨bid, at_⟩ := irReach_cursor entry irReach
  have baseline : env.cpiBaselineMem = none := baseline_reach at_ base
  have array := head.2.2.2.2.2
  by_cases lens : cpiInfoLensValid env.callerSlots
      (decodeCpiInfos ir.mem (evalCallArgs ir args).2.1 (evalCallArgs ir args).2.2.1.toNat) = true
  case neg =>
    have refused (mem : UInt64 → UInt8)
        (same : decodeCpiInfos mem (evalCallArgs ir args).2.1 (evalCallArgs ir args).2.2.1.toNat =
          decodeCpiInfos ir.mem (evalCallArgs ir args).2.1 (evalCallArgs ir args).2.2.1.toNat) :
        solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs ir args) mem env = none := by
      have rejected : Rejected (evalCallArgs ir args) (SvmState.ofMemMeta mem env).mem
          (SvmState.ofMemMeta mem env).callerSlots := by
        change (_ || _ || _ || !cpiInfoLensValid env.callerSlots (decodeCpiInfos mem _ _)) = true
        rw [same, Bool.not_eq_true _ |>.mp lens]
        simp
      change (match sysInvokeSignedC _ _ _ _ _ (SvmState.ofMemMeta mem env) with
        | .ok rc s => some (rc, s.mem, s.toMeta)
        | .err _ _ => none) = none
      rw [rejected_err rejected]
    exact .inr (.inr ⟨refused _ rfl, refused _ (CpiContract.decodeInfos_agree agree _ _ head.2.2.2.2.1).symm⟩)
  refine .inr (.inl ?_)
  have notRejected : ¬ Rejected (evalCallArgs ir args) ir.mem env.callerSlots := by
    have header := reach_invoke_header_ne_zero walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero reach alloc
    have zero : (0 : UInt64).toNat = 0 := rfl
    have most : (255 : UInt64).toNat = 255 := rfl
    have some : (evalCallArgs ir args).2.2.1 ≠ 0 →
        (evalCallArgs ir args).2.2.1.toNat ≤ 255 ∧ (evalCallArgs ir args).2.1 ≠ 0 := fun used => by
      have nonzero : (evalCallArgs ir args).2.2.1.toNat ≠ 0 := fun h => used (UInt64.toNat_inj.mp h)
      obtain ⟨few, at_, _⟩ := array.resolve_left nonzero
      exact ⟨few, fun h => by rw [h] at at_; exact Nat.lt_irrefl _ at_⟩
    simp only [Rejected, lens, Bool.not_true, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      not_or, not_and]
    refine ⟨⟨header, fun used => (some used).2⟩, fun over => ?_⟩
    have over := UInt64.lt_iff_toNat_lt.mp over
    have := (some fun h => by rw [h] at over; exact Nat.not_lt_zero _ over).1
    omega
  have seen := clear blk _ entry at_ dst _ args ss rfl rfl notRejected
  have low : ∀ a, x.privateRegion a → a.toNat < ACC_MEM_LO.toNat := fun a h => cpiPriv_below_acc a (sub a h)
  have part := seen.mono sub
  exact contract_of_seen low agree handler baseline
    { header := head.2.2.2.1
      infoArray := head.2.2.2.2.1
      unsigned := head.2.1
      program := part.program
      data := part.data
      metas := part.metas
      metaKeys := part.metaKeys
      infos := part.infos
      recorded := part.recorded
      slots := part.slots } (array.imp_right fun x => x.2.2) lens

/-- What the certificate of a program that calls others asks besides the certificate itself. -/
structure Calls (c : FullCursorReplayCertificate) (entry : Entrypoint) : Prop where
  /-- The call depth is at most the 32 frames that `cpiPriv` covers; a deeper program is refused. -/
  depth : c.frame.maxDepth ≤ callDepthCpi
  /-- The program has a stack buffer of its own: the certificate of a call without one is not written. -/
  allocates : c.optReplay.optProg.allocates = true
  /-- Every call inside the lowered program passes as many arguments as its function takes. -/
  arity : CellCheck.checkArity c.lowerReplay.target = true
  /-- The same for the optimized program. -/
  arityOpt : CellCheck.checkArity c.optReplay.optProg = true
  /-- The lowered code is read back as the entry; a program that is not read back is refused. -/
  correspondence : CorrespondenceWithCode entry c.lowerReplay.monoProg c.lowerReplay.rodata
  /-- Every call shows the other program only what it may; otherwise `calls_clear` fails. -/
  runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) entry

private theorem seenBy_cell (c : FullCursorReplayCertificate) (_allocates : c.optReplay.optProg.allocates = true) :
    seenBy cpiPriv c.lowerReplay.target = Seen cpiPriv := by
  unfold seenBy
  congr 1
  funext a
  exact propext ⟨fun h => h.elim id fun cell => .inr ⟨rfl, cell.2.1, cell.2.2⟩, .inl⟩

/-- The calls of both programs of a certificate are clear of `cpiPriv`, at a top-level input. -/
private theorem callsClear_of_certificate (c : FullCursorReplayCertificate) (entry : Entrypoint)
    (tcb : NamedFrontendTcb c entry) (externs : checkExternNodes c.lowerReplay.ctx = true) (calls : Calls c entry)
    (x : Input) (s : SvmState) (contract : RuntimeInputContract x s) (stack : x.initStackSp = sbpfInitStackSp)
    (rodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (roBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (respects : RuntimeHostSafety.HostRespectsPrivate (CellByte true) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    CallsClear (Seen cpiPriv) c.lowerReplay.target x ∧ CallsClear (Seen cpiPriv) c.optReplay.optProg x := by
  have region := seenBy_cell c calls.allocates
  have source : SourceCallsClear (Seen cpiPriv) c.lowerReplay.monoProg c.lowerReplay.rodata x :=
    sourceCallsClear_of_runsSame calls.correspondence calls.runsSame x s contract stack
  have clear := callsClear_of_source c entry tcb externs calls.arity calls.arityOpt x s contract stack rodata
    roBound cpiPriv respects (region ▸ source)
  rwa [region] at clear

/-- What the stack cell asks of the calls, at a top-level input. -/
theorem cellCalls_of_certificate (c : FullCursorReplayCertificate) (entry : Entrypoint)
    (tcb : NamedFrontendTcb c entry) (externs : checkExternNodes c.lowerReplay.ctx = true)
    (calls : NoInvoke c ∨ Calls c entry)
    (x : Input) (s : SvmState) (contract : RuntimeInputContract x s) (stack : x.initStackSp = sbpfInitStackSp)
    (rodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (roBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (respects : RuntimeHostSafety.HostRespectsPrivate (CellByte true) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    CellInvoke.CellCalls c.lowerReplay.target x := by
  rcases calls with none_ | calls
  · exact CellInvoke.of_free (.inr none_.2)
  exact cellCalls_of_callsClear (priv := cpiPriv) (fun _ cell => .inr cell)
    (callsClear_of_certificate c entry tcb externs calls x s contract stack rodata roBound respects).1
    respects contract.cpiBaselineNone

/-- `InvokeSafe` of the program of a certificate, at a top-level input. -/
theorem invokeSafe_of_certificate (c : FullCursorReplayCertificate) (entry : Entrypoint)
    (tcb : NamedFrontendTcb c entry) (externs : checkExternNodes c.lowerReplay.ctx = true)
    (calls : NoInvoke c ∨ Calls c entry)
    (x : Input) (s : SvmState) (contract : RuntimeInputContract x s) (stack : x.initStackSp = sbpfInitStackSp)
    (rodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (roBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (respects : RuntimeHostSafety.HostRespectsPrivate (CellByte true) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (priv : x.privateRegion = cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay x.initStackSp) :
    InvokeSafe c.optReplay.optProg c.machineReplay.entryReplay.fc (c.machineReplay.helperReplays.map (·.fc)) x := by
  rcases calls with none_ | calls
  · exact invokeSafe_of_noInvoke none_.1
  have layout := c.hFrameLayout
  simp only [RuntimeFrameSafety.checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at layout
  have bounds := sbpfInitStackSp_frame_bounds layout.1.1.2 layout.1.1.1
  have maxBytes := (checkFrameLayout_max c.hFrameLayout).2
  have clear := (callsClear_of_certificate c entry tcb externs calls x s contract stack rodata roBound respects).2
  obtain ⟨walk?, hWalk, hInit⟩ := StrictElfDischarge.exists_initSpill (p := c.optReplay.optProg) (scert := c.spillCert)
    (x := x) c.hSpillEntryParams c.hSpillEntryEnv contract.serializedValid contract.ptrEq contract.inputRep.1
  refine invokeSafe_of_callsClear walk? hWalk c.hFrameLayout c.hCertFrames (stack ▸ bounds.1) (stack ▸ bounds.2)
    (stack ▸ c.hSpillProgFrame) priv hInit (fun _ => contract.stackZero) calls.allocates (fun a h => ?_)
    contract.cpiBaselineNone clear
  rw [priv, stack] at h
  exact cpiPriv_of_frameSpill maxBytes c.hCertFrames calls.depth h

end LeanSVM.Compiler.CpiSafe
