/-
  LeanSVM.Verify.ConstructiveExitAuto
  Constructive forward existence for exits and multi-transaction exit chains (zero program-specific logic), on
  top of `ConstructiveChainAuto` (`LocalTxSetup`, `LocalStepPost`, `ConstructiveLocalTrace`), for any `AgavePolicy`:
    1. `ExitStep`: a `LocalStepPost` with its successful run (a `LocalStepPost` alone cannot tell a commit from the
       rollback of a failed run). `exists_agave_step_of_run` is the one-shot bundle (`S.toLocal` for a `ChainTxSetup`).
    2. `ExitTrace`: the inductive closure of `ExitStep`s, other policy-authorized (`P.Signed sg`) successful runs
       (`commit`, e.g. the lamport-writing steps of `ConstructiveTokenOpsAuto`) and slot advances. Every base
       transaction constructor enforces `P.Signed sg` and a successful `run` (no rolled-back run extends it).
       `toLocal` is its `ConstructiveLocalTrace`, `untouched` the unchanged view of every non-dirty key.
    3. Tactics `svm_transport_local` (also through any `T.exit` bridge to an `ExitTrace`) and
       `svm_exit_chain [p₁, …, pₙ]` (stepping reuses `svm_fwd`/`svm_chain_fwd`).
    4. `delayed_exit`/`DelayedExit`: `request → advanceSlot → withdraw` as one `ProgramAgaveTrace`.
    5. `crank_chain`: an invariant-carrying fold over a `List CrankTx` threading every `LocalTxSetup`.
    6. Self-test on a mock clock-gated exit program, with the soundness and tactic regressions.
-/
import LeanSVM.Verify.ConstructiveChainAutoCore

namespace LeanSVM.Verify.ConstructiveExitAuto

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame FrameAuto ConstructiveChainAuto

variable {P : AgavePolicy} {pid pid' : Pubkey} {prog : SvmProgram} {c c₀ c' : Chain} {ms : List TxAccMeta}
  {sg sg' : List Pubkey} {ix ix' : ByteArray} {t : SvmState} {dirty : List (Fin ms.length)}

/-! ### 1. Committed steps with a run witness -/

/-- The keys of the listed slots, independent of the chain the transaction is serialized from. -/
def metaKeys (ms : List TxAccMeta) (dirty : List (Fin ms.length)) : List Pubkey := dirty.map fun i => ms[i].key

/-- A committed transaction with the successful run that produced its post-state `t`. -/
structure ExitStep (P : AgavePolicy) (pid : Pubkey) (prog : SvmProgram) (S : LocalTxSetup c ms sg ix pid)
    (dirty : List (Fin ms.length)) (t : SvmState) : Prop extends LocalStepPost P pid prog S dirty t where
  run : prog ACC_MEM_LO S.slots.sPre = .ok () t

/-- A slot advance keeps every local setup. -/
theorem setup_tick (S : LocalTxSetup c ms sg ix pid) (slot : UInt64) :
    LocalTxSetup (advanceSlot c slot) ms sg ix pid := ⟨S.sizes, S.count, S.packet, S.keys⟩

/-- The same accounts under another instruction, signer set or program. -/
theorem setup_ix (S : LocalTxSetup c ms sg ix pid) (packet : ix'.size ≤ PACKET_DATA_SIZE) :
    LocalTxSetup c ms sg' ix' pid' := ⟨S.sizes, S.count, packet, S.keys⟩

/-- The serialized stack pointer is 8-byte aligned, as `getClockSlot` requires. -/
theorem stack_aligned (S : LocalTxSetup c ms sg ix pid) : S.slots.sPre.stackSp.toNat % 8 = 0 :=
  (by decide : STACK_MEM_HI.toNat % 8 = 0)

/-- A committed word of a writable slot, named by index and plain key (writability is `rfl` for literal metas). -/
theorem ExitStep.readU64 {S : LocalTxSetup c ms sg ix pid} (p : ExitStep P pid prog S dirty t)
    (i : Fin ms.length) (key : Pubkey) (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct i).data.size)
    (hk : S.slots.key i = key := by rfl) (hw : (ms[i.val]'i.isLt).isWritable = true := by rfl) :
    byteArrayReadU64 ((commitTx c ms sg t).acctOrEmpty key).data off.toNat =
      t.readU64 (AccountView.dataPtr (S.slots.slotPtr i) + off) :=
  hk ▸ TxForward.commitSlot_readU64 (p.readback (S.metaWritable i hw)) fit

/-- **One-shot forward existence**: a successful run writing only the stack and the dirty slots commits to a chain
    `c'` with the Agave step, the dirty slots' bytes, every other key unchanged and every `LocalTxSetup` transported. -/
theorem exists_agave_step_of_run (S : LocalTxSetup c ms sg ix pid) (signed : P.Signed sg)
    (run : prog ACC_MEM_LO S.slots.sPre = .ok () t) (frame : MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    (writable : ∀ i ∈ dirty, metaIsWritable ms (S.slots.key i) = true)
    (live : ∀ i : Fin ms.length, metaIsWritable ms (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    ∃ c', executeChainTxn c pid prog ms sg ix = c' ∧ P.Step pid prog c c' sg ∧ c'.slot = c.slot ∧
      (∀ i ∈ dirty, c'.accts (S.slots.key i) = some (c'.acctOrEmpty (S.slots.key i)) ∧
        (c'.acctOrEmpty (S.slots.key i)).data =
          readByteArray t (AccountView.dataPtr (S.slots.slotPtr i)) (S.slots.acct i).data.size) ∧
      (∀ key ∉ metaKeys ms dirty, c'.acctOrEmpty key = c.acctOrEmpty key) ∧
      (∀ key ∉ ms.map TxAccMeta.key, c'.accts key = c.accts key) ∧
      (∀ key, AcctShape (c.acctOrEmpty key) (c'.acctOrEmpty key)) ∧
      ∀ {ms' sg' ix' pid'}, LocalTxSetup c ms' sg' ix' pid' → LocalTxSetup c' ms' sg' ix' pid' :=
  have p := constructive_local_step (P := P) S signed run frame writable live
  ⟨_, p.exec, p.step, rfl, fun i hi => ⟨(p.readback (writable i hi)).lookup, (p.readback (writable i hi)).data_eq⟩,
    p.view, fun _ => p.lookup, p.shape, p.chain.setup⟩

/-- Commit a rich `svm_fwd` certificate (CPIs, clock reads, stack movement) whose footprint lies in the dirty slots. -/
theorem exists_exit_step_of_txExecution (S : LocalTxSetup c ms sg ix pid) (signed : P.Signed sg)
    {W : Ptr → Prop} {Q : SvmState → Prop}
    (exec : TxForward.TxExecution W (prog ACC_MEM_LO) S.slots.sPre fun _ t => Q t)
    (footprint : ∀ x, W x → dirtyData S.slots dirty x)
    (writable : ∀ i ∈ dirty, metaIsWritable ms (S.slots.key i) = true)
    (live : ∀ i : Fin ms.length, metaIsWritable ms (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    ∃ t, ExitStep P pid prog S dirty t ∧ Q t :=
  let ⟨⟨⟩, t, cert, post⟩ := exec
  ⟨t, ⟨constructive_local_step S signed cert.run (cert.mem.weaken footprint) writable live, cert.run⟩, post⟩

/-! ### 2. Exit traces -/

/-- Committed transactions (`dirty` and `touched` keys) and slot advances. Only `step` (a data-only `ExitStep`) and
    `commit` commit. `commit` is the same policy-checked step as `constructive_local_step` (`signed` and the
    successful `run` of this very transaction) with a caller-proved footprint: `shape` and the clean `view`.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
inductive ExitTrace (P : AgavePolicy) (pid : Pubkey) (prog : SvmProgram) :
    (dirty touched : List Pubkey) → (c c' : Chain) → Prop where
  | refl {c : Chain} : ExitTrace P pid prog [] [] c c
  | step {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {S : LocalTxSetup c ms sg ix pid}
      {dirty : List (Fin ms.length)} {t : SvmState} (p : ExitStep P pid prog S dirty t) :
      ExitTrace P pid prog (metaKeys ms dirty) (ms.map TxAccMeta.key) c (commitTx c ms sg t)
  | commit {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {S : LocalTxSetup c ms sg ix pid}
      {ds : List Pubkey} {t : SvmState} (signed : P.Signed sg) (run : prog ACC_MEM_LO S.slots.sPre = .ok () t)
      (shape : ∀ k, AcctShape (c.acctOrEmpty k) ((commitTx c ms sg t).acctOrEmpty k))
      (view : ∀ k ∉ ds, (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k) :
      ExitTrace P pid prog ds (ms.map TxAccMeta.key) c (commitTx c ms sg t)
  | wait {ds ks : List Pubkey} {c₀ c : Chain} {slot : UInt64} (h : ExitTrace P pid prog ds ks c₀ c)
      (hs : c.slot.toNat ≤ slot.toNat) : ExitTrace P pid prog ds ks c₀ (advanceSlot c slot)
  | trans {ds ds' ks ks' : List Pubkey} {c₀ c c₂ : Chain} (h : ExitTrace P pid prog ds ks c₀ c)
      (g : ExitTrace P pid prog ds' ks' c c₂) : ExitTrace P pid prog (ds ++ ds') (ks ++ ks') c₀ c₂
  | widen {ds ds' ks ks' : List Pubkey} {c₀ c : Chain} (h : ExitTrace P pid prog ds ks c₀ c)
      (dsub : ∀ k ∈ ds, k ∈ ds') (ksub : ∀ k ∈ ks, k ∈ ks') : ExitTrace P pid prog ds' ks' c₀ c

/-- The trace with its slot monotonicity, untouched database entries and account shapes. -/
theorem ExitTrace.toLocal {ds ks : List Pubkey} {c c' : Chain} :
    ExitTrace P pid prog ds ks c c' → ConstructiveLocalTrace P pid prog ks c c'
  | .refl => .refl
  | .step p => p.chain
  | .commit (S := S) signed run shape _ =>
    ⟨.single (AgaveConstructiveStep.target_of_ok S.slots signed run), Nat.le_refl _, fun _ => lookup_of_not_meta, shape⟩
  | .wait h hs => have l := h.toLocal
    ⟨l.trace.trans (.single (.tick hs rfl)), Nat.le_trans l.slotLe hs, l.lookup, l.shape⟩
  | .trans h g => h.toLocal.trans g.toLocal
  | .widen h _ ksub => have l := h.toLocal
    ⟨l.trace, l.slotLe, fun k hk => l.lookup k (hk ∘ ksub k), l.shape⟩

/-- Every key outside the dirty keys keeps its defaulted view. -/
theorem ExitTrace.untouched {ds ks : List Pubkey} {c c' : Chain} :
    ExitTrace P pid prog ds ks c c' → ∀ k ∉ ds, c'.acctOrEmpty k = c.acctOrEmpty k
  | .refl, _, _ => rfl
  | .step p, k, n => p.view k n
  | .commit _ _ _ view, k, n => view k n
  | .wait h _, k, n => h.untouched k n
  | .trans h g, k, n => (g.untouched k (n ∘ List.mem_append_right _)).trans (h.untouched k (n ∘ List.mem_append_left _))
  | .widen h dsub _, k, n => h.untouched k (n ∘ dsub k)

/-! ### 3. Tactics -/

/-- Close `∀ k ∈ ks, k ∈ ks'` between key lists: `svm_touched_sub`, or an element-wise search up to definitional
    unfolding. Leftover goals throw (`done` would only log), so `first` backtracks on incompatible key sets. -/
macro "svm_keys_sub" : tactic =>
  `(tactic| first
    | svm_touched_sub
    | (repeat' first
        | exact fun _ h => (List.not_mem_nil h).elim
        | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
        | exact List.Mem.head _
        | refine List.Mem.tail _ ?_
       all_goals fail)
    | fail "svm_keys_sub: incompatible key sets")

/-- Compose exit traces (`.step p`, `D.exit`, `tr.wait hs`) into one `ExitTrace`, its `ConstructiveLocalTrace` or its
    `ProgramAgaveTrace`, widening the key sets when the goal names larger ones. -/
macro "svm_exit_chain" " [" ps:term,+ "]" : tactic => do
  let p :: rest := ps.getElems.toList | Lean.Macro.throwUnsupported
  let acc ← rest.foldlM (fun acc q => `(ExitTrace.trans $acc $q)) (← `(($p : ExitTrace _ _ _ _ _ _ _)))
  `(tactic| first
    | exact $acc
    | exact ($acc).toLocal
    | exact ($acc).toLocal.trace
    | exact ($acc).widen (by svm_keys_sub) (by svm_keys_sub)
    | exact (($acc).widen (fun _ h => h) (by svm_keys_sub)).toLocal)

open Lean Meta in
/-- A proof of the `LocalTxSetup` proposition `goal`: a hypothesis, or a setup found behind a slot advance, step or
    trace ending at the goal's chain. A hypothesis of type `T ..` also counts through a bridge `T.exit` to an
    `ExitTrace` (`DelayedExit.exit`, and downstream ones such as `ExitStepLamports.exit`, found by name at run time).
    Chains are compared up to reducible unfolding, and `seen` holds the path. -/
private partial def transportSetup (goal : Expr) (seen : List Expr) : MetaM Expr := do
  let goal := (← instantiateMVars goal).cleanupAnnotations
  let #[chain, ms, sg, ix, pid] := (if goal.isAppOf ``LocalTxSetup then goal.getAppArgs else #[])
    | throwError "svm_transport_local: the goal is not a `LocalTxSetup`{indentExpr goal}"
  let same (a b : Expr) : MetaM Bool := withNewMCtxDepth (withReducible (isDefEq a b))
  let hyps := (← getLCtx).foldl (fun hs d => if d.isImplementationDetail then hs else hs.push d.toExpr) #[]
  for h in hyps do
    if ← same (← inferType h) goal then return h
  let at_ (c : Expr) := transportSetup (mkAppN goal.getAppFn #[c, ms, sg, ix, pid]) (chain :: seen)
  if let some (c, slot) := chain.cleanupAnnotations.app2? ``advanceSlot then
    if let some S ← observing? (at_ c) then return ← mkAppM ``setup_tick #[S, slot]
  for h in hyps do
    if let some fn := (← whnfR (← inferType h)).getAppFn.constName? then
      if let some res ← observing? (do
          let f ← mkAppM (fn ++ `setup) #[h]
          let (mvs, _, ret) ← forallMetaTelescope (← inferType f)
          if !(← withReducible (isDefEq ret goal)) || mvs.isEmpty then failure
          let setupTy ← whnfR (← inferType mvs.back!)
          unless setupTy.isAppOfArity ``LocalTxSetup 5 do failure
          let c₀ := setupTy.getArg! 0
          if ← (chain :: seen).anyM (same c₀) then failure
          let S0 ← at_ c₀
          unless ← isDefEq mvs.back! S0 do failure
          instantiateMVars (mkAppN f mvs)) then
        return res
    let bridge := ((← whnfR (← inferType h)).getAppFn.constName?.map (· ++ `exit)).toList
    for path in [[], [``LocalStepPost.chain], [``ExitTrace.toLocal], [``ExitTrace.step, ``ExitTrace.toLocal]] ++
        bridge.map ([·, ``ExitTrace.toLocal]) do
      let some tr ← observing? (path.foldlM (fun e f => mkAppM f #[e]) h) | continue
      let ty ← whnfR (← inferType tr)
      let #[_, _, _, _, c₀, c₁] := (if ty.isAppOf ``ConstructiveLocalTrace then ty.getAppArgs else #[]) | continue
      if !(← same c₁ chain) || (← (chain :: seen).anyM (same c₀)) then continue
      if let some S ← observing? (at_ c₀) then return ← mkAppM ``ConstructiveLocalTrace.setup #[tr, S]
  throwError "svm_transport_local: no setup, slot advance, step or trace in the context reaches{indentExpr goal}"

/-- Close `LocalTxSetup c' ms sg ix pid` from a setup at an earlier chain, through slot advances, steps, traces
    and `T.exit` bridges. -/
elab "svm_transport_local" : tactic => Lean.Elab.Tactic.withMainContext do
  Lean.Elab.Tactic.closeMainGoal `svm_transport_local (← transportSetup (← Lean.Elab.Tactic.getMainTarget) [])

/-! ### 4. Delayed exits: `request → advanceSlot → withdraw` -/

/-- A no-wrap delay is a legal slot advance. -/
theorem wait_of_delay {d : UInt64} (h : c.slot.toNat + d.toNat < 2 ^ 64) : c.slot.toNat ≤ (c.slot + d).toNat :=
  (u64_add_toNat_noWrap h) ▸ Nat.le_add_right _ _

variable {ms₁ ms₂ : List TxAccMeta} {sg₁ sg₂ : List Pubkey} {ix₁ ix₂ : ByteArray} {d₁ : List (Fin ms₁.length)}
  {d₂ : List (Fin ms₂.length)} {slot : UInt64} {t₁ t₂ : SvmState}

/-- Two committed transactions separated by a slot advance to `slot`, with the second one's transported `setup`. -/
structure DelayedExit (P : AgavePolicy) (pid : Pubkey) (prog : SvmProgram) (S₁ : LocalTxSetup c ms₁ sg₁ ix₁ pid)
    (d₁ : List (Fin ms₁.length)) (ms₂ : List TxAccMeta) (sg₂ : List Pubkey) (ix₂ : ByteArray)
    (d₂ : List (Fin ms₂.length)) (slot : UInt64) (t₁ t₂ : SvmState) : Prop where
  request : ExitStep P pid prog S₁ d₁ t₁
  wait : c.slot.toNat ≤ slot.toNat
  setup : LocalTxSetup (advanceSlot (commitTx c ms₁ sg₁ t₁) slot) ms₂ sg₂ ix₂ pid
  withdraw : ExitStep P pid prog setup d₂ t₂

/-- The whole delayed exit as one trace from the initial chain (`D.exit.toLocal.trace` as a `ProgramAgaveTrace`). -/
theorem DelayedExit.exit {S₁ : LocalTxSetup c ms₁ sg₁ ix₁ pid}
    (D : DelayedExit P pid prog S₁ d₁ ms₂ sg₂ ix₂ d₂ slot t₁ t₂) :
    ExitTrace P pid prog (metaKeys ms₁ d₁ ++ metaKeys ms₂ d₂) (ms₁.map TxAccMeta.key ++ ms₂.map TxAccMeta.key) c
      (commitTx (advanceSlot (commitTx c ms₁ sg₁ t₁) slot) ms₂ sg₂ t₂) :=
  ((ExitTrace.step D.request).wait D.wait).trans (.step D.withdraw)

/-- **Delayed exit**: a request, a slot advance, and a withdrawal proved from the request's `ExitStep` and `Q₁`. -/
theorem delayed_exit (S₁ : LocalTxSetup c ms₁ sg₁ ix₁ pid) (S₂ : LocalTxSetup c ms₂ sg₂ ix₂ pid)
    (wait : c.slot.toNat ≤ slot.toNat) {Q₁ : SvmState → Prop} (request : ∃ t₁, ExitStep P pid prog S₁ d₁ t₁ ∧ Q₁ t₁)
    {Q₂ : ∀ t₁, LocalTxSetup (advanceSlot (commitTx c ms₁ sg₁ t₁) slot) ms₂ sg₂ ix₂ pid → SvmState → Prop}
    (withdraw : ∀ t₁, ExitStep P pid prog S₁ d₁ t₁ → Q₁ t₁ →
      ∀ S : LocalTxSetup (advanceSlot (commitTx c ms₁ sg₁ t₁) slot) ms₂ sg₂ ix₂ pid,
        ∃ t₂, ExitStep P pid prog S d₂ t₂ ∧ Q₂ t₁ S t₂) :
    ∃ t₁ t₂, ∃ D : DelayedExit P pid prog S₁ d₁ ms₂ sg₂ ix₂ d₂ slot t₁ t₂, Q₁ t₁ ∧ Q₂ t₁ D.setup t₂ := by
  obtain ⟨t₁, p₁, q₁⟩ := request
  obtain ⟨t₂, p₂, q₂⟩ := withdraw t₁ p₁ q₁ (by svm_transport_local)
  exact ⟨t₁, t₂, ⟨p₁, wait, _, p₂⟩, q₁, q₂⟩

/-! ### 5. N-step crank chains -/

/-- One transaction of a crank chain: its accounts, signers, instruction and dirty slots. -/
structure CrankTx where
  metas : List TxAccMeta
  signers : List Pubkey
  ix : ByteArray
  dirty : List (Fin metas.length)

/-- **Crank chain**: fold a transaction list into one trace. Step `i` must run successfully from any chain `c` reached
    so far, given its transported `LocalTxSetup`, the exit trace from the initial chain and `Inv i c`. -/
theorem crank_chain (Inv : Nat → Chain → Prop) (txs : List CrankTx)
    (setups : ∀ x ∈ txs, LocalTxSetup c₀ x.metas x.signers x.ix pid)
    (step : ∀ (i : Nat) (h : i < txs.length) (c : Chain),
      ExitTrace P pid prog ((txs.take i).flatMap fun x => metaKeys x.metas x.dirty)
        ((txs.take i).flatMap fun x => x.metas.map TxAccMeta.key) c₀ c → Inv i c →
      ∀ S : LocalTxSetup c txs[i].metas txs[i].signers txs[i].ix pid,
        ∃ t, ExitStep P pid prog S txs[i].dirty t ∧ Inv (i + 1) (commitTx c txs[i].metas txs[i].signers t))
    (init : Inv 0 c₀) :
    ∃ c', ExitTrace P pid prog (txs.flatMap fun x => metaKeys x.metas x.dirty)
      (txs.flatMap fun x => x.metas.map TxAccMeta.key) c₀ c' ∧ Inv txs.length c' := by
  induction txs generalizing c₀ Inv with
  | nil => exact ⟨c₀, .refl, init⟩
  | cons x xs ih =>
    obtain ⟨t, p, inv⟩ := step 0 (Nat.succ_pos _) c₀ .refl init (setups x List.mem_cons_self)
    obtain ⟨c', tr, fin⟩ := ih (fun n => Inv (n + 1)) (fun y hy => p.chain.setup (setups y (List.mem_cons_of_mem _ hy)))
      (fun i h c tr => step (i + 1) (Nat.succ_lt_succ h) c ((ExitTrace.step p).trans tr)) inv
    exact ⟨c', (ExitTrace.step p).trans tr, fin⟩

/-! ### 6. Self-test: a delayed exit and a crank chain on a mock clock-gated program -/

namespace SelfTest

private abbrev DELAY : UInt64 := 100

/-- Tag `0` records the unlock slot in the ticket. Any other tag pays out of the vault once that slot is reached. -/
private def exitProg (input : Ptr) : SolanaM Unit := do
  let (ticket, vault, _, ix, _) ← Input.parse3 input
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    let now ← getClockSlot
    let unlock ← checkedAdd64 now DELAY
    storeU64 (AccountView.dataPtr ticket) 0 unlock
  else
    let unlock ← loadU64 (AccountView.dataPtr ticket) 0
    let paid ← loadU64 (AccountView.dataPtr vault) 0
    let now ← getClockSlot
    SolanaM.require (unlock != 0 && unlock ≤ now) Err.invalidAccountData
    storeU64 (AccountView.dataPtr vault) 0 (paid + 1)

private def exitMetas (ticket vault user : Pubkey) : List TxAccMeta := [⟨ticket, true⟩, ⟨vault, true⟩, ⟨user, false⟩]

variable {ticket vault user : Pubkey}

local notation "M" => exitMetas ticket vault user
local macro "slot!" : term => `(by simp [exitMetas])
local notation "tp" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
local notation "vp" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)
local notation "word" c:max k:max => byteArrayReadU64 (ChainAcct.data (Chain.acctOrEmpty c k)) 0

private theorem exitLive (S : LocalTxSetup c M [user] ix pid)
    (tLam : (c.acctOrEmpty ticket).lamports ≠ 0) (vLam : (c.acctOrEmpty vault).lamports ≠ 0) :
    ∀ i : Fin 3, metaIsWritable M (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0 := by
  intro i hw
  match i with
  | ⟨0, _⟩ => exact (S.acct_eq ⟨0, slot!⟩ ticket) ▸ tLam
  | ⟨1, _⟩ => exact (S.acct_eq ⟨1, slot!⟩ vault) ▸ vLam
  | ⟨2, _⟩ =>
    have hK := S.keys
    simp_all [TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable, exitMetas]

/-- A request commits the unlock slot `c.slot + DELAY` to the ticket. -/
private theorem request_commit (S : LocalTxSetup c M [user] ix pid) (signed : P.Signed [user])
    (tag : byteArrayRead ix 0 = 0) (packet : 0 < ix.size) (size : 8 ≤ (c.acctOrEmpty ticket).data.size)
    (tLam : (c.acctOrEmpty ticket).lamports ≠ 0) (vLam : (c.acctOrEmpty vault).lamports ≠ 0)
    (fits : c.slot.toNat + DELAY.toNat < 2 ^ 64) :
    ∃ t, ExitStep P pid exitProg S [⟨0, slot!⟩] t ∧ word (commitTx c M [user] t) ticket = c.slot + DELAY := by
  obtain ⟨t, p, q⟩ : ∃ t, ExitStep P pid exitProg S [⟨0, slot!⟩] t ∧ t.readU64 ((tp S) + 0) = c.slot + DELAY := by
    refine exists_exit_step_of_txExecution S signed (W := dirtyData S.slots [⟨0, slot!⟩]) ?_ (fun _ h => h)
      (by svm_slots_writable) (exitLive S tLam vLam)
    have g := (S.facts 0 slot!).field (off := 0) (w := 8) size
    have op := S.ixTag 0 packet tag
    have hp := TxForward.fwd_parse3 S.slots slot!
    have room : StackRoom S.slots.sPre 41 := S.room (by decide)
    have align := stack_aligned S
    have fits' : S.slots.sPre.slot.toNat + DELAY.toNat < 2 ^ 64 := fits
    have now : S.slots.sPre.slot = c.slot := rfl
    unfold exitProg
    svm_chain_fwd S using [hp]
  exact ⟨t, p, (p.readU64 ⟨0, slot!⟩ ticket 0 size).trans q⟩

/-- A due payout commits the vault word plus one. Tag `1` implies a non-empty instruction (`byteArrayRead`). -/
private theorem payout_commit (S : LocalTxSetup c M [user] ix pid) (signed : P.Signed [user])
    (tag : byteArrayRead ix 0 = 1) (tsize : 8 ≤ (c.acctOrEmpty ticket).data.size)
    (vsize : 8 ≤ (c.acctOrEmpty vault).data.size)
    (tLam : (c.acctOrEmpty ticket).lamports ≠ 0) (vLam : (c.acctOrEmpty vault).lamports ≠ 0)
    (live : word c ticket ≠ 0) (due : word c ticket ≤ c.slot) :
    ∃ t, ExitStep P pid exitProg S [⟨1, slot!⟩] t ∧ word (commitTx c M [user] t) vault = word c vault + 1 := by
  have packet : 0 < ix.size := Decidable.byContradiction fun h => absurd ((dite_eq_right h).symm.trans tag) (by decide)
  have tw : S.slots.sPre.readU64 ((tp S) + 0) = word c ticket := (S.facts 0 slot!).readU64 0 tsize
  obtain ⟨t, p, q⟩ : ∃ t, ExitStep P pid exitProg S [⟨1, slot!⟩] t ∧
      t.readU64 ((vp S) + 0) = S.slots.sPre.readU64 ((vp S) + 0) + 1 := by
    refine exists_exit_step_of_txExecution S signed (W := dirtyData S.slots [⟨1, slot!⟩]) ?_ (fun _ h => h)
      (by svm_slots_writable) (exitLive S tLam vLam)
    have g := (S.facts 1 slot!).field (off := 0) (w := 8) vsize
    have op := S.ixTag_ne 0 packet tag (w := 0) (by decide)
    have hp := TxForward.fwd_parse3 S.slots slot!
    have room : StackRoom S.slots.sPre 41 := S.room (by decide)
    have align := stack_aligned S
    have guard : (S.slots.sPre.readU64 ((tp S) + 0) != 0 &&
        decide (S.slots.sPre.readU64 ((tp S) + 0) ≤ S.slots.sPre.slot)) = true := by
      simpa using ⟨fun h => live (tw.symm.trans h), tw ▸ due⟩
    unfold exitProg
    svm_chain_fwd S using [hp]
  exact ⟨t, p, ((p.readU64 ⟨1, slot!⟩ vault 0 vsize).trans q).trans
    (congrArg (· + 1) ((S.facts 1 slot!).readU64 0 vsize))⟩

/-- **Self-test**: `request → advanceSlot → withdraw` as one Agave trace. The withdrawal reads the request's write. -/
private theorem delayed_exit_demo {foreign : Pubkey} {ix₁ : ByteArray} (S : LocalTxSetup c M [user] ix pid)
    (signed : P.Signed [user]) (tsize : 8 ≤ (c.acctOrEmpty ticket).data.size) (tag₀ : byteArrayRead ix 0 = 0)
    (vsize : 8 ≤ (c.acctOrEmpty vault).data.size)
    (tLam : (c.acctOrEmpty ticket).lamports ≠ 0) (vLam : (c.acctOrEmpty vault).lamports ≠ 0)
    (fits : c.slot.toNat + DELAY.toNat < 2 ^ 64) (len₀ : 0 < ix.size)
    (tag₁ : byteArrayRead ix₁ 0 = 1) (len₁ : ix₁.size ≤ PACKET_DATA_SIZE) (out : foreign ∉ (M).map TxAccMeta.key) :
    ∃ c', P.Trace pid exitProg c c' ∧ c'.slot = c.slot + DELAY ∧ c'.accts foreign = c.accts foreign ∧
      word c' ticket = c.slot + DELAY ∧ word c' vault = word c vault + 1 := by
  have ne : ticket ≠ vault := S.key_ne (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
  have live : c.slot + DELAY ≠ 0 := fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < DELAY.toNat)
    (Nat.le_add_left _ _)) ((u64_add_toNat_noWrap fits).symm.trans (congrArg UInt64.toNat h))
  have vClean : vault ∉ metaKeys M [⟨0, slot!⟩] := by simp [metaKeys, exitMetas, Ne.symm ne]
  obtain ⟨t₁, t₂, D, q₁, q₂⟩ := delayed_exit (P := P) (d₂ := [⟨1, slot!⟩]) (slot := c.slot + DELAY) S
    (setup_ix (sg' := [user]) (ix' := ix₁) S len₁) (wait_of_delay fits)
    (request_commit S signed tag₀ len₀ tsize tLam vLam fits)
    (fun t₁ p₁ q₁ S' => payout_commit S' signed tag₁ ((p₁.shape ticket).size ▸ tsize)
      ((p₁.shape vault).size ▸ vsize)
      ((p₁.lamports_eq (i := ⟨0, slot!⟩) (S.metaWritable ⟨0, slot!⟩ rfl)).symm ▸
        (S.acct_eq ⟨0, slot!⟩ ticket) ▸ tLam)
      ((p₁.lamports_eq (i := ⟨1, slot!⟩) (S.metaWritable ⟨1, slot!⟩ rfl)).symm ▸
        (S.acct_eq ⟨1, slot!⟩ vault) ▸ vLam)
      (fun h => live (q₁.symm.trans h)) (UInt64.le_of_eq q₁))
  refine ⟨_, by svm_exit_chain [D.exit], rfl, D.exit.toLocal.lookup foreign (by simpa using out), ?_, ?_⟩
  · exact (congrArg (fun a : ChainAcct => byteArrayReadU64 a.data 0)
      (D.withdraw.view ticket (show ticket ∉ metaKeys M [⟨1, slot!⟩] by simp [metaKeys, exitMetas, ne]))).trans q₁
  · exact q₂.trans (congrArg (fun a : ChainAcct => byteArrayReadU64 a.data 0 + 1) (D.request.view vault vClean))

/-- **Self-test**: two payouts as a crank chain. Each step reads the never-dirtied ticket from the initial chain. -/
private theorem crank_demo (S : LocalTxSetup c M [user] ix pid) (signed : P.Signed [user])
    (tsize : 8 ≤ (c.acctOrEmpty ticket).data.size) (vsize : 8 ≤ (c.acctOrEmpty vault).data.size)
    (tLam : (c.acctOrEmpty ticket).lamports ≠ 0) (vLam : (c.acctOrEmpty vault).lamports ≠ 0)
    (live : word c ticket ≠ 0) (due : word c ticket ≤ c.slot) (tag : byteArrayRead ix 0 = 1) :
    ∃ c', P.Trace pid exitProg c c' ∧ word c' vault = word c vault + 1 + 1 := by
  have ne : ticket ≠ vault := S.key_ne (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
  obtain ⟨c', tr, paid⟩ := crank_chain (P := P) (pid := pid) (prog := exitProg)
    (fun i c' => word c' vault = Nat.repeat (· + 1) i (word c vault) ∧ (c'.acctOrEmpty vault).lamports ≠ 0)
    [⟨M, [user], ix, [⟨1, slot!⟩]⟩, ⟨M, [user], ix, [⟨1, slot!⟩]⟩] (by simpa using S)
    (fun i h c' tr inv S' => by
      obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ h)
      all_goals
        have tv := tr.untouched ticket (by simp [metaKeys, exitMetas, ne])
        obtain ⟨t, p, q⟩ := payout_commit S' signed tag (tv ▸ tsize) ((tr.toLocal.shape vault).size ▸ vsize)
          (tv ▸ tLam) inv.2 (tv ▸ live) (UInt64.le_trans (tv ▸ due) (UInt64.le_iff_toNat_le.mpr tr.toLocal.slotLe))
        exact ⟨t, p, q.trans (congrArg (· + 1) inv.1),
          (p.lamports_eq (S'.metaWritable ⟨1, slot!⟩ rfl)).symm ▸ (S'.acct_eq ⟨1, slot!⟩ vault) ▸ inv.2⟩)
    ⟨rfl, vLam⟩
  exact ⟨c', tr.toLocal.trace, paid.1⟩

/-- **Self-test**: the one-shot bundle on a payout. The executed chain's vault holds the old word plus one. -/
private theorem one_shot_demo (S : LocalTxSetup c M [user] ix pid) (signed : P.Signed [user])
    (tsize : 8 ≤ (c.acctOrEmpty ticket).data.size) (vsize : 8 ≤ (c.acctOrEmpty vault).data.size)
    (tLam : (c.acctOrEmpty ticket).lamports ≠ 0) (vLam : (c.acctOrEmpty vault).lamports ≠ 0)
    (live : word c ticket ≠ 0) (due : word c ticket ≤ c.slot) (tag : byteArrayRead ix 0 = 1) :
    ∃ c' a, executeChainTxn c pid exitProg M [user] ix = c' ∧ P.Step pid exitProg c c' [user] ∧
      c'.accts vault = some a ∧ byteArrayReadU64 a.data 0 = word c vault + 1 ∧ word c vault + 1 ≠ word c vault := by
  obtain ⟨t, p, q⟩ := payout_commit S signed tag tsize vsize tLam vLam live due
  obtain ⟨c', exec, step, _, present, _⟩ := exists_agave_step_of_run (P := P) S signed p.run p.frame p.writable
    (exitLive S tLam vLam)
  cases exec.symm.trans p.exec
  exact ⟨_, _, exec, step, (present ⟨1, slot!⟩ (by simp)).1, q, by simp⟩

/-! Regressions. A failing program has no `ExitStep`, and its `ExitTrace`s only advance the slot (no rollback). -/
example {S : LocalTxSetup c ms sg ix pid} : ¬ ExitStep P pid (fun _ => SolanaM.fail 1) S dirty t :=
  fun p => nomatch p.run

example {ds ks : List Pubkey} (h : ExitTrace P pid (fun _ => SolanaM.fail 1) ds ks c c') : c'.accts = c.accts := by
  induction h with
  | refl => rfl
  | step p => exact nomatch p.run
  | commit _ run => exact nomatch run
  | wait _ _ ih => exact ih
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | widen _ _ _ ih => exact ih

/-- `svm_transport_local` skips the incompatible `_bad`, crosses the slot advance and `tr`, and leaves the sibling. -/
example (x : LocalTxSetup c ms sg ix pid) (_bad : ExitTrace P pid prog [] [] c₀ c') (s : UInt64)
    (tr : ConstructiveLocalTrace P pid prog [] c c') : LocalTxSetup (advanceSlot c' s) ms sg ix pid ∧ True := by
  refine ⟨?_, ?_⟩
  have h := x
  svm_transport_local
  trivial

/-- `svm_transport_local` crosses a whole `DelayedExit` through its `DelayedExit.exit` bridge. -/
example {S₁ : LocalTxSetup c ms₁ sg₁ ix₁ pid} (_D : DelayedExit P pid prog S₁ d₁ ms₂ sg₂ ix₂ d₂ slot t₁ t₂)
    (_x : LocalTxSetup c ms sg ix pid) :
    LocalTxSetup (commitTx (advanceSlot (commitTx c ms₁ sg₁ t₁) slot) ms₂ sg₂ t₂) ms sg ix pid := by
  svm_transport_local

/-- `svm_exit_chain` widens one real step from `[ticket]` to `[ticket, vault]`, also as a `ConstructiveLocalTrace`. -/
example {foreign : Pubkey} {S : LocalTxSetup c M [user] ix pid} (p : ExitStep P pid exitProg S [⟨0, slot!⟩] t) :
    ExitTrace P pid exitProg [ticket, vault] [foreign, ticket, vault, user] c (commitTx c M [user] t) ∧
      ConstructiveLocalTrace P pid exitProg [user, foreign, vault, ticket] c (commitTx c M [user] t) :=
  ⟨by svm_exit_chain [.step p], by svm_exit_chain [.step p]⟩

/-- Incompatible key sets fail `svm_keys_sub` and `svm_exit_chain` outright, so `first` falls through. -/
example {S : LocalTxSetup c M [user] ix pid} (p : ExitStep P pid exitProg S [⟨0, slot!⟩] t) :
    ((∀ k ∈ [ticket], k ∈ [vault]) ∨ True) ∧ (ExitTrace P pid exitProg [vault] [user] c (commitTx c M [user] t) ∨
      ExitTrace P pid exitProg [ticket] [ticket, vault, user] c (commitTx c M [user] t)) :=
  ⟨by first | exact .inl (by svm_keys_sub) | exact .inr trivial,
    by first | exact .inl (by svm_exit_chain [.step p]) | exact .inr (by svm_exit_chain [.step p])⟩

end SelfTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.ConstructiveExitAuto.")

end LeanSVM.Verify.ConstructiveExitAuto
