import LeanSVM.Verify.OfferCallProof

/-!
# `RanDirect` and `WorksDirect` for a compiled `OfferCall` with no quoter

The loops are those of the form with a quoter, and so are the parts of the proof about them. Between the two passes
nothing is called: the count of used answers is set to zero, and the accounts hold what they held.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep
open LeanSVM.Verify.PassedWalk (Window Table)
open LeanSVM.Verify.OfferCall.Ask (Touch touch_word value_kept window_kept at_run)

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What an instance with no quoter shows. -/
structure Direct (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (room : Nat)
    (askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit) : Prop
    extends Loops h ask step top room askWork work where
  /-- No answer record is read from the account. -/
  noAnswers : h.asks.answerFirst + maxOffers * la = 0

/-- A state that differs from the serialized one only on the stack stands for the chain as it was. -/
theorem commit_quiet (bounds : AgaveTxBounds c ms sg ix) (t : SvmState)
    (kept : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x)
    (k : Pubkey) : (commitIx c ms sg t).acctOrEmpty k = c.acctOrEmpty k ∧
      ∀ a, c.accts k = some a → (commitIx c ms sg t).accts k = some a := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  by_cases writable : metaIsWritable ms k = true
  · obtain ⟨j, hj, same, once, at_⟩ := DslCreateRecord.commitIx_writable_slot c ms sg t writable
    subst same
    have info := serializeTx_slot_info c ms sg ix pid b.hB hj once
    have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have low : ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := info.1
    have fit : (b.slotPtr j).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size + 10240 < 2 ^ 64 := info.2.1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have lamportsAt := SplTokenSpecs.ptr_add (b := b.slotPtr j) ABI.accLamportsOffset 72 (by omega)
    have lamports : t.readU64 (b.slotPtr j + ABI.accLamportsOffset) = (c.acctOrEmpty ms[j].key).lamports :=
      (readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx => kept x (by
        unfold inSpan at hx
        omega)).trans info.2.2.2.2.2.1
    have read := DslCreateRecord.read_unchanged b hj once (post := t) fun x _ lo _ => kept x (by omega)
    rw [lamports] at read
    have now : (commitIx c ms sg t).accts ms[j].key = some (c.acctOrEmpty ms[j].key) := by
      rw [at_]
      exact congrArg some read
    refine ⟨?_, fun a was => ?_⟩
    · unfold Chain.acctOrEmpty at now ⊢
      rw [now]
    · rw [now]
      unfold Chain.acctOrEmpty
      rw [was]
  · have same := commitIx_readOnly_eq c ms sg t (Bool.eq_false_iff.mpr writable)
    refine ⟨?_, fun a was => same.trans was⟩
    unfold Chain.acctOrEmpty
    rw [same]

theorem replied_quiet {c₂ c' : Chain} {out : List (Pubkey × ByteArray)} (did : Replied c c₂ c' pid out)
    (quiet : ∀ k, c₂.acctOrEmpty k = c.acctOrEmpty k ∧ ∀ a, c.accts k = some a → c₂.accts k = some a) :
    Replied c c c' pid out where
  owned p member := (quiet p.1).1 ▸ did.owned p member
  written p member a was := did.written p member a ((quiet p.1).2 a was)
  others key notListed fits := (did.others key notListed ((quiet key).1.symm ▸ fits)).trans (quiet key).1
  slot := did.slot

/-- From the empty reply to the end. `base` is the state where the ask loop began. -/
theorem from_reply {ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit} {room : Nat}
    {askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}
    (k : Direct h ask step top room askWork work)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true)
    {a : α} {slot : UInt64} {asked : Ask α σ} {base s : SvmState}
    (pre : preEval h (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok a)
    (all : askAll h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) a slot = .ok asked)
    (rep : AskRep h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) room base s asked)
    (cl : Ask.Clean h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) s) :
    let C : Ctx n c ms sg ix pid := ctx bounds pid count (frameAt h room)
    let t := s.writeU64 (C.run + 32) 0
    Matches (afterCall h step top asked.asked.read (C.b.slotPtr n) (C.b.dataPtr (C.decl h.reads.taker.acc))
        (C.b.dataPtr (C.decl h.reads.maker.acc)) (C.table h.reads.taker) (C.table h.reads.maker) C.run t)
      (h.after C.x C.x asked.asked (InMemory.read t (C.run + 288)))
      fun out _ last => Replied c c (commitIx c ms sg last) pid out ∧ last.cpiCalls = base.cpiCalls ∧
        (Synced c ms sg s → SlotsHeld C.b s → Synced c ms sg last) := by
  intro C t
  obtain ⟨most, read⟩ := preEval_ok h pre
  obtain ⟨specs, -, -⟩ := (guardedRead_eval_ok_iff ..).mp read
  obtain ⟨done, -, -⟩ := (askAll_ok h _).mp all
  obtain ⟨admits, -, -, fold, -, -, -⟩ := fold_ok h _ _ _ _ _ done
  have once := fun e at_ => (admit_ok h (admits e at_)).1
  have fixed := rep.fixed
  have room_ : C.run.toNat + stackSize h + room ≤ STACK_MEM_HI.toNat := fixed.onStack
  have onStack : C.run.toNat + (32 + 8) ≤ STACK_MEM_HI.toNat := by
    have := (stackSize_ge h).1
    omega
  have touch : Touch C.run (fun j => 32 ≤ j ∧ j < 32 + 8) s t := touch_word s 0 onStack
  have within : ∀ j, 32 ≤ j ∧ j < 32 + 8 → j < 40 := fun j hj => hj.2
  have up : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x :=
    touch.above within onStack
  have keeps : Keeps h C s t := by
    refine ⟨fun y settled => touch.mem y fun j hj eq => ?_, fun y high _ => up y high⟩
    have := fixed.onStack
    have : 384 ≤ zeroAt h := by
      unfold zeroAt
      omega
    unfold Settled at settled
    omega
  have dataHigh : ∀ j : Fin ms.length, C.b.nonDup j = true → STACK_MEM_HI.toNat ≤ (C.b.dataPtr j).toNat := by
    intro j nd
    have low := (PassedWalk.data_bounds (b := C.b) nd).1
    have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  have holds : ∀ (j : Fin ms.length) (d : ByteArray), Holds C s j d → Holds C t j d := fun j d held =>
    ⟨held.1, window_kept touch within onStack held.2 (dataHigh j held.1)⟩
  have fixed' : Fixed h C room t := fixed.keep k.fits.backRefs keeps fun q lt dup => by
    rw [once _ (List.getElem_mem lt)] at dup
    exact nomatch dup
  have word : ∀ (at_ size : Nat), 40 ≤ at_ → at_ + size ≤ 384 → C.run.toNat + (at_ + size) ≤ STACK_MEM_HI.toNat ∧
      ∀ j, 32 ≤ j ∧ j < 32 + 8 → j < at_ ∨ at_ + size ≤ j := fun at_ size lo hi => by
    have := (stackSize_ge h).1
    exact ⟨by omega, fun j hj => .inl (by omega)⟩
  have readAt := word 96 (InMemory.bytes α) (by omega) (by
    have := k.fits.read
    omega)
  have stateAt := word 192 (InMemory.bytes σ) (by omega) (by
    have := k.fits.state
    omega)
  have answers := (PassedWalk.Mem.start cl.clean).window (fixed.static.declFull h.asks.answers)
  have refl : ∀ u : SvmState, Only h C u u := fun _ => ⟨rfl, fun _ _ _ => rfl⟩
  have start : Rep h C room C.x t t asked.asked.read (InMemory.read t (C.run + 288))
      ⟨(C.x.acct h.reads.taker.acc).data, (C.x.acct h.reads.maker.acc).data, [], 0, asked.asked.state⟩ :=
    { fixed := fixed'
      full := fun p lt => once _ (List.getElem_mem lt)
      nodup := keys_nodup h bounds count (frameAt h room) fixed once
      sized := fun e at_ => (admit_ok h (admits e at_)).2.minSize_le
      answerGrown := by
        rw [fixed.static.declAcct]
        exact Nat.le_add_right _ _
      used := SvmState.readU64_writeU64_same ..
      few := Nat.zero_le _
      read := (value_kept (β := α) touch (o := 96) readAt.1 readAt.2).trans rep.read
      state := (value_kept (β := σ) touch (o := 192) stateAt.1 stateAt.2).trans rep.state
      answer := rfl
      taker := holds _ _ rep.taker
      maker := holds _ _ rep.maker
      sizes := ⟨rfl, rfl⟩
      markets := fun p lt nd => holds _ _ (rep.markets p lt nd)
      kept := fun _ _ => ⟨rfl, rfl⟩
      records := fun _ => by
        rw [fixed.static.declAcct]
        exact window_kept touch within onStack answers (dataHigh _ (fixed.static.declFull _))
      only := refl t }
  have size : h.asks.answerFirst + maxOffers * la ≤ (C.x.acct h.asks.answers).data.size := by
    rw [k.noAnswers]
    exact Nat.zero_le _
  have calls : t.cpiCalls = base.cpiCalls := by
    have before := congrArg SvmState.cpiCalls rep.only.same
    exact before
  clear_value t
  have pass := answer_pass h C k.fits k.works k.stepIs k.topIs most (b := asked.asked) size (traded_few h C all) start
  have tables : ∀ t : Table n, TableFits h t → (C.x.acct t.acc).owner = pid ∧ C.x.writable t.acc = true :=
    fun t fit => by
      obtain ⟨spec, mem, writable, owner, -⟩ := fit.account
      have ok := specs _ mem
      have own := ok.owner
      rw [owner] at own
      exact ⟨own, ok.writable writable⟩
  have quiet := commit_quiet (c := c) bounds t fun x high =>
    (up x high).trans (cl.clean x fun which => which.elim (Nat.not_lt.mpr high) id)
  cases model : h.after C.x C.x asked.asked (InMemory.read t (C.run + 288)) with
  | error e =>
    rw [model] at pass
    exact pass
  | ok out =>
    rw [model] at pass
    obtain ⟨v, last, ran, ended⟩ := pass
    refine ⟨v, last, ran, replied_quiet (ended_replied h bounds count (frameAt h room) k.fits full admits tables
      (fun key _ => (quiet key).1) start (fun _ _ => rfl) ended) quiet, ?_⟩
    obtain ⟨_, _, _, -, -, -, -, -, only⟩ := ended
    have same := (congrArg SvmState.cpiCalls only.same).trans calls
    exact ⟨same, fun synced held => synced_after_loops h C (fun i low => full ⟨i.val, low⟩) fixed once synced held
      (same.trans (congrArg SvmState.cpiCalls rep.only.same).symm)
      fun y above outside => (only.mem y above outside).trans (up y above)⟩

/-- `main` is the empty reply, then `afterCall` on the state with no answer used. -/
theorem direct_route {run : Ptr} {s : SvmState} (onStack : run.toNat + 40 ≤ STACK_MEM_HI.toNat) (f : SolanaM Unit) :
    (Pure.pure () >>= fun _ => storeU64 run 32 0 >>= fun _ => f) s = f (s.writeU64 (run + 32) 0) := by
  have at_ : (run + 32).toNat = run.toNat + 32 := at_run (o := 32) (by omega)
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  exact (CheckedDispatch.bind_ok (show (Pure.pure () : SolanaM Unit) s = .ok () s from rfl)).trans
    (CheckedDispatch.bind_ok (TxForward.fwd_storeU64 _ _ _ s (by omega)).run)

variable {ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit} {room : Nat}
  {askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}

/-- A run of `mainDirect` that succeeded did what `RanDirect` says. -/
theorem ranDirect (k : Direct h ask step top room askWork work) (g : γ) (only : ∀ g' : γ, g' = g) :
    h.RanDirect (mainDirect h ask step top room getClockSlot) g := by
  intro c c' ms sg ix pid calls cpi bounds nFit did
  obtain ⟨st, post, rfl, same, stack, now, -, none, -, -, -, -, -, -, run, rfl, rfl⟩ := did
  have unfolded := run
  unfold mainDirect mainWith at unfolded
  obtain ⟨count, S⟩ := StrictInput.Prefix.of_ok h.reads.err bounds same nFit unfolded
  have full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true :=
    fun j => S.full _ j.isLt
  have long := main_long h ask step top (fun _ _ _ _ => Pure.pure ()) room bounds count full same stack run
  refine ⟨count, ?_⟩
  cases pre : preEval h (trailingInputs c ms sg ix pid (prefixIndex n count) n) with
  | error e =>
    have setup := main_ask h (ask := ask) (step := step) (top := top) (reply := fun _ _ _ _ => Pure.pure ()) room
      bounds count full long k.fits k.readBounded same stack
    dsimp only at setup
    rw [pre] at setup
    obtain ⟨code, s', no⟩ := setup
    cases run.symm.trans no
  | ok a =>
    have start := to_reply h k.toLoops (fun _ _ _ _ => Pure.pure ()) bounds count full long same stack pre
    dsimp only at start
    cases all : askAll h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) a st.slot with
    | error e =>
      rw [all] at start
      obtain ⟨code, s', no⟩ := start
      cases run.symm.trans no
    | ok asked =>
      rw [all] at start
      obtain ⟨base, s₁, route, shape, -, rep, cl, -⟩ := start
      have onStack := rep.fixed.onStack
      have big := (stackSize_ge h).1
      have at40 : (frameAt h room).toNat + 40 ≤ STACK_MEM_HI.toNat := by
        change (frameAt h room).toNat + _ + _ ≤ _ at onStack
        omega
      have tail := (route.trans (direct_route at40 _)).symm.trans run
      have pass := from_reply h k bounds count full pre all rep cl
      dsimp only at pass
      cases model : h.after (trailingInputs c ms sg ix pid (prefixIndex n count) n)
          (trailingInputs c ms sg ix pid (prefixIndex n count) n) asked.asked
          (InMemory.read (s₁.writeU64 (frameAt h room + 32) 0) (frameAt h room + 288)) with
      | error e =>
        rw [model] at pass
        obtain ⟨code, s', no⟩ := pass
        cases tail.symm.trans no
      | ok out =>
        rw [model] at pass
        obtain ⟨⟨⟩, last, ends, replied_, quiet, -⟩ := pass
        have both := tail.symm.trans ends
        cases both
        refine ⟨asked.asked, out, ?_, ?_, only (InMemory.read _ _) ▸ model, replied_⟩
        · rw [← now]
          exact (before_ok_iff h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) _ _).mpr
            ⟨a, asked, pre, all, rfl⟩
        · rw [quiet, congrArg SvmState.cpiCalls shape]
          exact none

/-- If the checks and the calculation succeed, the instruction succeeds. -/
theorem worksDirect (k : Direct h ask step top room askWork work) (g : γ) (only : ∀ g' : γ, g' = g) :
    h.WorksDirect (mainDirect h ask step top room getClockSlot) g := by
  intro c ms sg ix d cpi linked returns policy unlinked entryIs signed bounds count unique long x b before good
  let S : StrictInput.Prefix n c ms sg ix d.progId := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds d.progId).nonDup (prefixIndex n count j) = true :=
    fun j => S.full _ j.isLt
  let st : SvmState := Handler.start c ms sg ix d.progId cpi linked returns
  obtain ⟨a, asked, pre, all, rfl⟩ :=
    (before_ok_iff h (ctx (ix := ix) (sg := sg) bounds d.progId count (frameAt h room)) _ _).mp before
  have start := to_reply h k.toLoops (fun _ _ _ _ => Pure.pure ()) bounds count full long (st := st) rfl rfl pre
  dsimp only at start
  rw [show askAll h (ctx (ix := ix) (sg := sg) bounds d.progId count (frameAt h room)) a st.slot = _ from all]
    at start
  obtain ⟨base, s₁, route, shape, -, rep, cl, -⟩ := start
  have onStack := rep.fixed.onStack
  have big := (stackSize_ge h).1
  have at40 : (frameAt h room).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    change (frameAt h room).toNat + _ + _ ≤ _ at onStack
    omega
  have pass := from_reply h k bounds count full pre all rep cl
  dsimp only at pass
  obtain ⟨out, model⟩ := good
  rw [← only (InMemory.read (s₁.writeU64 (frameAt h room + 32) 0) (frameAt h room + 288))] at model
  rw [model] at pass
  obtain ⟨⟨⟩, last, ends, -, -, kept⟩ := pass
  let C : Ctx n c ms sg ix d.progId := ctx bounds d.progId count (frameAt h room)
  have memory : MemStackOr C.b.sPre s₁ (TxCommitFrame.dirtyData C.b []) := cl.clean.weaken fun _ none => False.elim none
  have silent : s₁.cpiCalls = [] := (congrArg SvmState.cpiCalls rep.only.same).trans
    ((congrArg SvmState.cpiCalls shape).trans rfl)
  have accepted := (kept (Synced.of_data_writes memory silent) (SlotsHeld.of_data_writes memory)).endAccepted
    (program := d.progId)
  have run : mainDirect h ask step top room getClockSlot ACC_MEM_LO st = .ok () last :=
    route.trans ((direct_route at40 _).trans ends)
  exact ⟨commitIx c ms sg last, last.cpiCalls, .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed
    bounds unlinked (entryIs.trans run) rfl accepted, st, last, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    policy,
    unlinked, run, rfl, rfl⟩

end LeanSVM.Verify.OfferCall.Join

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.Join."
