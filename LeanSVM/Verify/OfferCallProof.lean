import LeanSVM.Verify.OfferCallAnswers
import LeanSVM.Verify.OfferCallReplied

/-!
# `main` does what an `OfferCall` says (`lean-svm#188`)

`Compiled`: what an instance has to show, once. `ran` and `works`: then `Ran` and `Works` hold for its `main`.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslLifecycle LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.PassedWalk (Window Table)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- What an instance shows about its constants and its loops. -/
structure Loops (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (room : Nat)
    (askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit) : Prop where
  fits : Fits h room
  readBounded : ∀ x : Query.Inputs (Fin n), len.toNat ≤ x.ix.size →
    (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).bounded x
  askIs : Loop (askBody h askWork) ask
  stepIs : Loop (stepBody h work) step
  topIs : ∀ u, h.atEnd.topUp = some u → Loop (topBody u h) top
  askWorks : Ask.AskWorks h room askWork
  works : Rep.Works h room work

/-- What an instance with a quoter shows. `reserve` is the stack that the call takes. -/
structure Compiled (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
    (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (room : Nat) (reserve : UInt64)
    (askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit) : Prop
    extends Loops h ask step top room askWork work where
  -- all answer records are inside the account that the quoter wrote
  answers : ∃ s, (h.asks.answers, s) ∈ h.asks.answerSpecs ∧
    h.asks.answerFirst + maxOffers * la ≤ s.minSize.toNat
  /-- `read` checks that the quoter owns the answer account. -/
  quoterOwns : ∀ x a, (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x = .ok a →
    (x.acct h.asks.answers).owner = x.key h.asks.program
  callIs : Send.CallIs h reserve call
  reserveAligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve
  reserveHolds : 40 + 72 * h.asks.accounts.length ≤ reserve.toNat
  reserveSmall : reserve.toNat ≤ 4096

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem preEval_ok {x : Query.Inputs (Fin n)} {a : α} (pre : preEval h x = .ok a) :
    x.rest.length ≤ h.reads.max ∧
      (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x = .ok a := by
  unfold preEval at pre
  split at pre
  · cases pre
  · next most =>
    split at pre
    · cases pre
    · exact ⟨Nat.le_of_not_lt most, pre⟩

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Two full slots with the same key are the same slot. -/
theorem slot_of_key (bounds : AgaveTxBounds c ms sg ix) {i j : Fin ms.length}
    (fi : (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true)
    (fj : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true)
    (same : (canonical (ix := ix) (sg := sg) bounds pid).key i = (canonical (ix := ix) (sg := sg) bounds pid).key j) :
    i = j :=
  Classical.byContradiction fun ne => txAccSpecs_nonDup_key_ne c ms sg i.isLt j.isLt (fun eq => ne (Fin.ext eq))
    (by simpa [canonical] using fi) (by simpa [canonical] using fj) same

/-- The end of the run, on the chain. `t` is the state after the call, `s` when the answers are read, `last` the end. -/
theorem ended_replied (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) (run : Ptr) {room : Nat}
    (fits : Fits h room) {y : Query.Inputs (Fin n)} {t s last : SvmState} {b : Asked α σ} {g : γ}
    {out : List (Pubkey × ByteArray)}
    (full : ∀ i : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count i) = true)
    (admits : ∀ e ∈ (ctx (ix := ix) bounds pid count run).x.rest,
      h.admit (ctx (ix := ix) bounds pid count run).x e = .ok ())
    (tables : ∀ t : Table n, TableFits h t →
      ((ctx (ix := ix) (sg := sg) bounds pid count run).x.acct t.acc).owner =
      pid ∧ (ctx (ix := ix) (sg := sg) bounds pid count run).x.writable t.acc = true)
    (stay : ∀ key,
      (∀ signer, (key, true, signer) ∉ h.callAccounts (ctx (ix := ix) (sg := sg) bounds pid count run).x) →
      (commitIx c ms sg t).acctOrEmpty key = c.acctOrEmpty key)
    (rep : Rep h (ctx bounds pid count run) room y t s b.read g
      ⟨((ctx (ix := ix) (sg := sg) bounds pid count run).x.acct h.reads.taker.acc).data,
        ((ctx (ix := ix) (sg := sg) bounds pid count run).x.acct h.reads.maker.acc).data, [], 0, b.state⟩)
    (high : ∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → s.mem p = t.mem p)
    (ended : Ended h (ctx bounds pid count run) t out last) :
    Replied c (commitIx c ms sg t) (commitIx c ms sg last) pid out := by
  let C : Ctx n c ms sg ix pid := ctx bounds pid count run
  let bb : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  obtain ⟨d, tk, mk, rfl, takerEnd, makerEnd, markets, listed, only⟩ := ended
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  /- Everything about one entry of the list at once. -/
  have entry : ∀ p ∈ d.markets ++ [(C.x.key h.reads.taker.acc, tk), (C.x.key h.reads.maker.acc, mk)],
      ∃ j : Fin ms.length, bb.nonDup j = true ∧ bb.key j = p.1 ∧ p.2.size = (bb.acct j).data.size ∧
        Window last (bb.dataPtr j) p.2 ∧ metaIsWritable ms p.1 = true ∧ (c.acctOrEmpty p.1).owner = pid ∧
        ∀ a ∈ h.asks.accounts, a.2 = true → prefixIndex n count a.1 ≠ j := by
    intro p at_
    rcases List.mem_append.mp at_ with at_ | at_
    · obtain ⟨q, lt, rfl⟩ := listed p at_
      obtain ⟨keyIs, more⟩ := rep.fixed.passed q lt
      obtain ⟨nd, acctIs⟩ := more (rep.full q lt)
      have sat := (admit_ok h (admits _ (List.getElem_mem lt))).2
      obtain ⟨marketWritable, marketOwner, -, -⟩ := fits.market
      have owner := sat.owner
      rw [marketOwner] at owner
      have acctAt : C.x.rest[q].acct = c.acctOrEmpty C.x.rest[q].key := by
        rw [acctIs, keyIs]
        rfl
      refine ⟨C.passed q lt, nd, keyIs.symm, (markets q lt).2.trans (by rw [acctIs]), (markets q lt).1.2, ?_,
        acctAt ▸ owner, fun a _ _ eq => ?_⟩
      · have w : C.x.rest[q].writable = true := sat.writable marketWritable
        have is : C.x.rest[q].writable = metaIsWritable ms C.x.rest[q].key := by
          have mem : C.x.rest[q] ∈ trailingEntries c ms sg n := by
            have all := rep.fixed.static.rest
            exact (congrArg (fun l => C.x.rest[q] ∈ l) all).mp (List.getElem_mem lt)
          obtain ⟨j, -, eq⟩ := mem_trailingEntries mem
          rw [eq]
          rfl
        exact is ▸ w
      · have := congrArg Fin.val eq
        have small := a.1.isLt
        change a.1.val = n + q at this
        omega
    · rcases List.mem_cons.mp at_ with rfl | at_
      · obtain ⟨own, w⟩ := tables _ fits.taker
        exact ⟨prefixIndex n count h.reads.taker.acc, full _, rfl, takerEnd.2, takerEnd.1.2, w, own,
          fun a mem yes eq => (fits.notPassed a mem yes).1 (DslPdaExt.prefixIndex_injective (hLen := count) eq)⟩
      · obtain rfl := List.mem_singleton.mp at_
        obtain ⟨own, w⟩ := tables _ fits.maker
        exact ⟨prefixIndex n count h.reads.maker.acc, full _, rfl, makerEnd.2, makerEnd.1.2, w, own,
          fun a mem yes eq => (fits.notPassed a mem yes).2 (DslPdaExt.prefixIndex_injective (hLen := count) eq)⟩
  /- The quoter could not write it. -/
  have untouched : ∀ p ∈ d.markets ++ [(C.x.key h.reads.taker.acc, tk), (C.x.key h.reads.maker.acc, mk)],
      (commitIx c ms sg t).acctOrEmpty p.1 = c.acctOrEmpty p.1 := fun p at_ => by
    obtain ⟨j, nd, keyIs, -, -, -, -, other⟩ := entry p at_
    refine stay p.1 fun signer mem => ?_
    obtain ⟨a, listed_, eq⟩ := List.mem_map.mp mem
    have keyEq : bb.key (prefixIndex n count a.1) = p.1 := congrArg Prod.fst eq
    have yes : a.2 = true := congrArg (fun q => q.2.1) eq
    exact other a listed_ yes (slot_of_key bounds (full a.1) nd (keyEq.trans keyIs.symm))
  refine replied bounds t last _ (fun p at_ => ?_) (fun p at_ => ?_) (fun p at_ => ?_) (fun p at_ => ?_)
    fun x lo out => ?_
  · obtain ⟨j, nd, keyIs, size, held, -⟩ := entry p at_
    exact ⟨j, nd, keyIs, size, held⟩
  · obtain ⟨_, -, -, -, -, w, -⟩ := entry p at_
    exact w
  · obtain ⟨_, -, -, -, -, -, own, -⟩ := entry p at_
    rw [untouched p at_]
    exact own
  · obtain ⟨j, -, keyIs, size, -⟩ := entry p at_
    rw [untouched p at_, size, ← keyIs]
    rfl
  · /- Outside the listed accounts. Only a market that was not traded is left to look at. -/
    have dataAt : ∀ j, bb.nonDup j = true → (bb.dataPtr j).toNat = (bb.slotPtr j.val).toNat + 88 := fun j nd => by
      have info := (bb.slot_info nd).2.1
      exact dataPtr_toNat_of_lt (by omega)
    have listedOut : ∀ p ∈ d.markets ++ [(C.x.key h.reads.taker.acc, tk), (C.x.key h.reads.maker.acc, mk)],
        ∀ j, bb.nonDup j = true → bb.key j = p.1 →
        x.toNat < (bb.dataPtr j).toNat ∨ (bb.dataPtr j).toNat + (bb.acct j).data.size ≤ x.toNat :=
        fun p at_ j nd eq => by
      have far := out j nd (eq ▸ List.mem_map_of_mem at_)
      have := dataAt j nd
      change x.toNat < (bb.slotPtr j.val).toNat + 88 ∨
        (bb.slotPtr j.val).toNat + 88 + (bb.acct j).data.size + 10240 ≤ x.toNat at far
      omega
    by_cases idle : ∃ (q : Nat) (lt : q < C.x.rest.length), (bb.dataPtr (C.passed q lt)).toNat ≤ x.toNat ∧
        x.toNat < (bb.dataPtr (C.passed q lt)).toNat + (bb.acct (C.passed q lt)).data.size
    · obtain ⟨q, lt, from_, to_⟩ := idle
      obtain ⟨keyIs, more⟩ := rep.fixed.passed q lt
      obtain ⟨nd, acctIs⟩ := more (rep.full q lt)
      have notListed : d.markets.lookup C.x.rest[q].key = none := by
        refine List.lookup_eq_none_iff.mpr fun p at_ => ?_
        refine bne_iff_ne.mpr fun eq => ?_
        have := listedOut p (List.mem_append_left _ at_) (C.passed q lt) nd (keyIs.symm.trans eq)
        omega
      have now : Window last (bb.dataPtr (C.passed q lt)) C.x.rest[q].acct.data := by
        have held := (markets q lt).1.2
        unfold marketNow at held
        rw [notListed] at held
        exact held
      have was : Window s (bb.dataPtr (C.passed q lt)) C.x.rest[q].acct.data :=
        (rep.markets q lt (rep.full q lt)).2
      have fit := now.fit
      have size : C.x.rest[q].acct.data.size = (bb.acct (C.passed q lt)).data.size := by rw [acctIs]
      have index : bb.dataPtr (C.passed q lt) + UInt64.ofNat (x.toNat - (bb.dataPtr (C.passed q lt)).toNat) = x :=
        UInt64.toNat_inj.mp (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega)
      have one := now.byte (x.toNat - (bb.dataPtr (C.passed q lt)).toNat) (by omega)
      have two := was.byte (x.toNat - (bb.dataPtr (C.passed q lt)).toNat) (by omega)
      rw [index] at one two
      exact one.trans (two.symm.trans (high x (by omega)))
    · refine only.mem x (by omega) fun j which => ?_
      rcases which with rfl | rfl | late
      · exact listedOut _ (List.mem_append_right _ List.mem_cons_self) _ takerEnd.1.1 rfl
      · exact listedOut _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ makerEnd.1.1 rfl
      · refine Classical.byContradiction fun inside => idle ?_
        have enough : n + C.x.rest.length = ms.length := C.enough
        have small := j.isLt
        have lt : j.val - n < C.x.rest.length := by omega
        have same : C.passed (j.val - n) lt = j := Fin.ext (by
          change n + (j.val - n) = j.val
          omega)
        refine ⟨j.val - n, lt, ?_⟩
        rw [same]
        change ¬ (x.toNat < (bb.dataPtr j).toNat ∨ (bb.dataPtr j).toNat + (bb.acct j).data.size ≤ x.toNat) at inside
        omega

/-! ## One run -/

variable {ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit}
  {call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit} {room : Nat} {reserve : UInt64}
  {askWork : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}
  {work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}

/-- Where `main` puts its frame. -/
def frameAt (room : Nat) : Ptr :=
  STACK_MEM_HI - 40 - ((UInt64.ofNat (stackSize h + room) + 7) &&& 0xFFFFFFFFFFFFFFF8)

/-- `main` up to `reply`, when the first checks pass. -/
theorem to_reply (k : Loops h ask step top room askWork work)
    (reply : α → Query.Cursor (Fin n) → UInt64 → Ptr → SolanaM Unit)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true)
    (long : len.toNat ≤ ix.size) {st : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) {a : α}
    (pre : preEval h (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok a) :
    let C : Ctx n c ms sg ix pid := ctx bounds pid count (frameAt h room)
    match askAll h C a st.slot with
    | .ok asked => ∃ base s₁, mainWith h ask step top reply room getClockSlot ACC_MEM_LO st =
          (reply asked.asked.read (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n)
              st.slot (frameAt h room) >>=
            fun _ => storeU64 (frameAt h room) 32 0 >>= fun _ =>
              afterCall h step top asked.asked.read (C.b.slotPtr n) (C.b.dataPtr (C.decl h.reads.taker.acc))
                (C.b.dataPtr (C.decl h.reads.maker.acc)) (C.table h.reads.taker) (C.table h.reads.maker) C.run) s₁ ∧
        base = { st with stackSp := frameAt h room, mem := base.mem } ∧ MemStackOr C.b.sPre base (fun _ => False) ∧
        AskRep h C room base s₁ asked ∧ Ask.Clean h C s₁ ∧ asked.asked.read = a
    | .error _ => ∃ code s', mainWith h ask step top reply room getClockSlot ACC_MEM_LO st = .err code s' := by
  intro C
  obtain ⟨most, -⟩ := preEval_ok h pre
  have setup := main_ask h (ask := ask) (step := step) (top := top) (reply := reply) room bounds count full long k.fits
    k.readBounded same stack
  dsimp only at setup
  rw [pre] at setup
  obtain ⟨base, route, shape, frame, rep⟩ := setup
  have pass := ask_pass h (C := C) (step := step) (top := top) (reply := reply) k.fits k.askWorks k.askIs
    (needs h C k.fits rep.fixed) most rep (clean h C rep.fixed frame)
    (cur := trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) rfl
    (C.b.dataPtr (C.decl h.reads.taker.acc)) (C.b.dataPtr (C.decl h.reads.maker.acc))
  cases all : askAll h C a st.slot with
  | error e =>
    rw [all] at pass
    obtain ⟨code, s', ran⟩ := pass
    exact ⟨code, s', route.trans ran⟩
  | ok asked =>
    rw [all] at pass
    obtain ⟨s₁, ran, rep₁, clean₁⟩ := pass
    have readIs : asked.asked.read = a := by
      obtain ⟨-, -, -, fold, -, -, -⟩ := fold_ok h _ _ _ _ _ ((askAll_ok h _).mp all).1
      exact askFold_read h _ _ _ _ fold
    refine ⟨base, s₁, ?_, shape, frame, rep₁, clean₁, readIs⟩
    rw [readIs]
    exact route.trans ran

/-- `main` up to the call, when the first checks pass. -/
theorem to_call (k : Compiled h ask step top call room reserve askWork work) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length)
    (full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true)
    (long : len.toNat ≤ ix.size) {st : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (clock : st.sysvars = c.sysvars)
    (rights : st.callerSlotPrivileges = (serializeTx c ms sg ix pid).callerSlotPrivileges)
    (lens : st.callerSlotOrigDataLens = (serializeTx c ms sg ix pid).callerSlotOrigDataLens) {a : α}
    (pre : preEval h (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok a) :
    let C : Ctx n c ms sg ix pid := ctx bounds pid count (frameAt h room)
    match askAll h C a st.slot with
    | .ok asked => ∃ base s₁, main h ask step top call room getClockSlot ACC_MEM_LO st =
          (Send.sendThenReset h call st.slot asked.asked.read
              (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) (frameAt h room) >>=
            fun _ => afterCall h step top asked.asked.read (C.b.slotPtr n) (C.b.dataPtr (C.decl h.reads.taker.acc))
              (C.b.dataPtr (C.decl h.reads.maker.acc)) (C.table h.reads.taker) (C.table h.reads.maker) C.run) s₁ ∧
        base = { st with stackSp := frameAt h room, mem := base.mem } ∧
        Send.Start bounds pid reserve (frameAt h room) base ∧ AskRep h C room base s₁ asked ∧
        Send.Asking h C s₁ asked
    | .error _ => ∃ code s', main h ask step top call room getClockSlot ACC_MEM_LO st = .err code s' := by
  intro C
  obtain ⟨-, read⟩ := preEval_ok h pre
  have route := to_reply h k.toLoops (fun a cur slot run => send h call slot a cur run) bounds count full long
    same stack pre
  dsimp only at route
  cases all : askAll h C a st.slot with
  | error e =>
    rw [all] at route
    exact route
  | ok asked =>
    rw [all] at route
    obtain ⟨base, s₁, ran, shape, frame, rep₁, -, -⟩ := route
    have at_ := run_toNat k.fits.stack
    have stackRoom : STACK_MEM_LO.toNat + 12288 ≤ STACK_MEM_HI.toNat := by decide
    have small := k.fits.stack
    have low := k.reserveSmall
    refine ⟨base, s₁, ?_, shape, ⟨fun y high => frame y (fun which => which.elim (Nat.not_lt.mpr high) id),
      ?_, ?_, ?_, ?_, by rw [shape]; exact clock⟩, rep₁, asking h bounds count _ (k.quoterOwns _ _ read) rep₁ all⟩
    · refine ran.trans (congrFun ?_ s₁)
      exact (bind_assoc (send h call st.slot asked.asked.read
        (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) (frameAt h room))
        (fun _ => storeU64 (frameAt h room) 32 0) _).symm
    · rw [shape]
      exact rights
    · rw [shape]
      exact lens
    · rw [shape]
      change _ ≤ (frameAt h room).toNat
      unfold frameAt
      omega
    · rw [shape]
      exact Nat.le_refl _

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- After the loops only account data and the frame differ, so every owner and length stays. No account is passed
twice. -/
theorem synced_after_loops (C : Ctx n c ms sg ix pid) (declared : ∀ i : Fin ms.length, i.val < n → C.b.nonDup i = true)
    {room : Nat} {at_ s t : SvmState} (fixed : Fixed h C room at_) (fresh : ∀ e ∈ C.x.rest, e.dup = false)
    (synced : Synced c ms sg s) (held : SlotsHeld C.b s) (calls : t.cpiCalls = s.cpiCalls)
    (kept : ∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat →
      (∀ j : Fin ms.length, (j = C.decl h.reads.taker.acc ∨ j = C.decl h.reads.maker.acc ∨ n ≤ j.val) →
        y.toNat < (C.b.dataPtr j).toNat ∨ (C.b.dataPtr j).toNat + (C.b.acct j).data.size ≤ y.toNat) →
      t.mem y = s.mem y) :
    Synced c ms sg t := by
  have once (i : Fin ms.length) : C.b.nonDup i = true := by
    by_cases low : i.val < n
    · exact declared i low
    have := C.enough
    have lt : i.val - n < C.x.rest.length := by
      have := i.isLt
      omega
    have full := ((fixed.passed _ lt).2 (fresh _ (List.getElem_mem lt))).1
    rwa [show C.passed _ lt = i from Fin.ext (show n + (i.val - n) = i.val by omega)] at full
  refine (synced.frame held calls fun J nd y lo hi _ => ?_).1
  have above := ((PassedCall.every C.b).slot_info nd).1
  change ACC_MEM_LO.toNat ≤ (C.b.slotPtr J.val).toNat at above
  change (C.b.slotPtr J.val).toNat ≤ y.toNat at lo
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine kept y (Nat.le_trans stack (Nat.le_trans above lo)) fun j _ => ?_
  have apart := DslCreateRecord.header_kept C.b J.isLt (C.b.hNonDup J (once J)) (dirty := [j]) lo hi
  refine Decidable.byContradiction fun inside => apart ⟨j, List.mem_singleton.mpr rfl, once j, ?_⟩
  obtain ⟨low, high⟩ := not_or.mp inside
  change (C.b.dataPtr j.val).toNat ≤ y.toNat ∧
    y.toNat < (C.b.dataPtr j.val).toNat + ((C.b.acct j).data.size + 10240)
  exact ⟨Nat.not_lt.mp low, Nat.lt_of_lt_of_le (Nat.not_le.mp high)
    (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

/-- From the call to the end: it succeeds exactly if `after` does, and then the chain is as `Replied` says. -/
theorem from_call (k : Compiled h ask step top call room reserve askWork work) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length)
    (full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true)
    {a : α} {slot : UInt64} {asked : Ask α σ} {t s : SvmState} {g : γ} {cpi : VerifyCpiHandler}
    (pre : preEval h (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok a)
    (all : askAll h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) a slot = .ok asked)
    (called : AfterCall cpi ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key h.asks.program)
      (h.callData asked.asked slot).data.toList
      (h.callAccounts (trailingInputs c ms sg ix pid (prefixIndex n count) n)) c (commitIx c ms sg t))
    (sat : ∀ p ∈ h.asks.answerSpecs,
      p.2.Sat (trailingInputs (commitIx c ms sg t) ms sg ix pid (prefixIndex n count) n) p.1)
    (rep : Rep h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) room
      (trailingInputs (commitIx c ms sg t) ms sg ix pid (prefixIndex n count) n) t s asked.asked.read g
      ⟨((trailingInputs c ms sg ix pid (prefixIndex n count) n).acct h.reads.taker.acc).data,
        ((trailingInputs c ms sg ix pid (prefixIndex n count) n).acct h.reads.maker.acc).data, [], 0,
        asked.asked.state⟩)
    (high : ∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → s.mem p = t.mem p) :
    let C : Ctx n c ms sg ix pid := ctx bounds pid count (frameAt h room)
    Matches (afterCall h step top asked.asked.read (C.b.slotPtr n) (C.b.dataPtr (C.decl h.reads.taker.acc))
        (C.b.dataPtr (C.decl h.reads.maker.acc)) (C.table h.reads.taker) (C.table h.reads.maker) C.run s)
      (h.after C.x (trailingInputs (commitIx c ms sg t) ms sg ix pid (prefixIndex n count) n) asked.asked g)
      fun out _ last => Replied c (commitIx c ms sg t) (commitIx c ms sg last) pid out ∧
        last.cpiCalls = s.cpiCalls ∧ (Synced c ms sg s → SlotsHeld C.b s → Synced c ms sg last) := by
  intro C
  obtain ⟨most, read⟩ := preEval_ok h pre
  obtain ⟨specs, -, -⟩ := (guardedRead_eval_ok_iff ..).mp read
  obtain ⟨admits, -⟩ := fold_ok h _ _ _ _ _ ((askAll_ok h _).mp all).1
  obtain ⟨_, _, _, -, -, stay, -⟩ := called
  have size : h.asks.answerFirst + maxOffers * la ≤
      ((trailingInputs (commitIx c ms sg t) ms sg ix pid (prefixIndex n count) n).acct h.asks.answers).data.size := by
    obtain ⟨spec, mem, le⟩ := k.answers
    exact Nat.le_trans le (sat _ mem).minSize_le
  have tables : ∀ t : Table n, TableFits h t → (C.x.acct t.acc).owner = pid ∧ C.x.writable t.acc = true :=
    fun t fit => by
      obtain ⟨spec, mem, writable, owner, -⟩ := fit.account
      have ok := specs _ mem
      have own := ok.owner
      rw [owner] at own
      exact ⟨own, ok.writable writable⟩
  have pass := answer_pass h C k.fits k.works k.stepIs k.topIs most (b := asked.asked) size (traded_few h C all) rep
  cases model : h.after C.x (trailingInputs (commitIx c ms sg t) ms sg ix pid (prefixIndex n count) n) asked.asked
      g with
  | error e =>
    rw [model] at pass
    exact pass
  | ok out =>
    rw [model] at pass
    obtain ⟨v, last, ran, ended⟩ := pass
    refine ⟨v, last, ran,
      ended_replied h bounds count (frameAt h room) k.fits full admits tables stay rep high ended, ?_⟩
    obtain ⟨_, _, _, -, -, -, -, -, only⟩ := ended
    have calls := (congrArg SvmState.cpiCalls only.same).trans (congrArg SvmState.cpiCalls rep.only.same).symm
    refine ⟨calls, fun synced held => synced_after_loops h C (fun i low => full ⟨i.val, low⟩) rep.fixed
      (fun e at_ => (admit_ok h (admits e at_)).1) synced held calls
      fun y above outside => (only.mem y above outside).trans (rep.only.mem y above outside).symm⟩

/-- A run of `main` that succeeded did what `Ran` says. -/
theorem ran (k : Compiled h ask step top call room reserve askWork work) :
    h.Ran (main h ask step top call room getClockSlot) := by
  intro c c' ms sg ix pid calls cpi bounds nFit did
  obtain ⟨st, post, rfl, same, stack, now, unix, none, -, rights, lens, rent, -, -, run, rfl, rfl⟩ := did
  have unfolded := run
  unfold main mainWith at unfolded
  obtain ⟨count, S⟩ := StrictInput.Prefix.of_ok h.reads.err bounds same nFit unfolded
  have full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true :=
    fun j => S.full _ j.isLt
  have long := main_long h ask step top (fun a cur slot run => send h call slot a cur run) room bounds count full
    same stack run
  refine ⟨count, ?_⟩
  cases pre : preEval h (trailingInputs c ms sg ix pid (prefixIndex n count) n) with
  | error e =>
    have setup := main_ask h (ask := ask) (step := step) (top := top)
      (reply := fun a cur slot run => send h call slot a cur run) room bounds count full long k.fits
      k.readBounded same stack
    dsimp only at setup
    rw [pre] at setup
    obtain ⟨code, s', no⟩ := setup
    cases run.symm.trans no
  | ok a =>
    have start := to_call h k bounds count full long same stack
      (by simp only [SvmState.sysvars, Chain.sysvars, now, unix, rent]) rights lens pre
    dsimp only at start
    cases all : askAll h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) a st.slot with
    | error e =>
      rw [all] at start
      obtain ⟨code, s', no⟩ := start
      cases run.symm.trans no
    | ok asked =>
      rw [all] at start
      obtain ⟨base, s₁, route, shape, begins, rep, asks⟩ := start
      obtain ⟨⟨⟩, mid, sent, tail⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp (route.symm.trans run)
      obtain ⟨t, g, notSelf, called, exact_, ⟨made, recorded, isCall⟩, sizes, sat, answer, rep₂,
          high, -⟩ :=
        Send.send_ran h S.2 long k.reserveAligned k.reserveHolds k.callIs k.fits begins rep asks st.slot sent
      have pass := from_call h k bounds count full pre all called sat rep₂ high
      dsimp only at pass
      cases model : h.after (trailingInputs c ms sg ix pid (prefixIndex n count) n)
          (trailingInputs (commitIx c ms sg t) ms sg ix pid (prefixIndex n count) n) asked.asked g with
      | error e =>
        rw [show h.after (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)).x _ _ _ = _ from model]
          at pass
        obtain ⟨code, s', no⟩ := pass
        cases tail.symm.trans no
      | ok out =>
        rw [show h.after (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)).x _ _ _ = _ from model]
          at pass
        obtain ⟨⟨⟩, last, ends, replied_, quiet, -⟩ := pass
        have both := tail.symm.trans ends
        cases both
        refine ⟨asked.asked, commitIx c ms sg t, g, out, ?_, notSelf, ⟨made, ?_, now ▸ isCall⟩, ?_,
          fun key acct out_ had => exact_ key acct had fun signer mem => out_ ?_, sizes, sat, answer, model,
          replied_⟩
        · rw [← now]
          exact (before_ok_iff h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) _ _).mpr
            ⟨a, asked, pre, all, rfl⟩
        · rw [quiet, recorded, congrArg SvmState.cpiCalls shape]
          exact congrArg (· ++ [made]) none
        · rw [congrArg SvmState.cpiHandler shape] at called
          rw [← now]
          exact called
        · obtain ⟨p, listed, eq⟩ := List.mem_map.mp mem
          exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨listed, congrArg (fun q => q.2.1) eq⟩, congrArg Prod.fst eq⟩

/-- If the checks pass and the quoter answers well, the instruction succeeds. -/
theorem works (k : Compiled h ask step top call room reserve askWork work) :
    h.Works (main h ask step top call room getClockSlot) := by
  intro c ms sg ix d cpi linked returns policy unlinked entryIs signed bounds count unique long x b before program data
    notSelf allowed accepts good
  let S : StrictInput.Prefix n c ms sg ix d.progId := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds d.progId).nonDup (prefixIndex n count j) = true :=
    fun j => S.full _ j.isLt
  let st : SvmState := Handler.start c ms sg ix d.progId cpi linked returns
  obtain ⟨a, asked, pre, all, rfl⟩ :=
    (before_ok_iff h (ctx (ix := ix) (sg := sg) bounds d.progId count (frameAt h room)) _ _).mp before
  have start := to_call h k bounds count full long (st := st) rfl rfl rfl rfl rfl pre
  dsimp only at start
  rw [show askAll h (ctx (ix := ix) (sg := sg) bounds d.progId count (frameAt h room)) a st.slot = _ from all]
    at start
  obtain ⟨base, s₁, route, shape, begins, rep, asks⟩ := start
  have handler : base.cpiHandler = cpi := congrArg SvmState.cpiHandler shape
  obtain ⟨mid, sent⟩ := Send.send_runs h unique long k.reserveAligned k.reserveHolds k.callIs k.fits begins
    (congrArg SvmState.txDataAllocated shape) (congrArg SvmState.cpiBaselineMem shape) rep asks c.slot notSelf allowed
    (handler.symm ▸ accepts)
    (fun c₂ called => by
      rw [handler] at called
      obtain ⟨sat, g, _, answer, -⟩ := good c₂ called
      exact ⟨sat, g, answer⟩)
  obtain ⟨t, g, -, called, -, -, -, sat, answer, rep₂, high, synced⟩ :=
    Send.send_ran h unique long k.reserveAligned k.reserveHolds k.callIs k.fits begins rep asks c.slot sent
  rw [handler] at called
  obtain ⟨-, g', out, answer', model⟩ := good _ called
  obtain rfl : g = g' := by
    have both := answer.symm.trans answer'
    cases both
    rfl
  have pass := from_call h k bounds count full pre all called sat rep₂ high
  dsimp only at pass
  rw [show h.after (ctx (ix := ix) (sg := sg) bounds d.progId count (frameAt h room)).x _ _ _ = _ from model]
    at pass
  obtain ⟨⟨⟩, last, ends, -, -, kept⟩ := pass
  obtain ⟨synced, held⟩ := synced (by rw [shape]; rfl)
  have accepted := (kept synced held).endAccepted (program := d.progId)
  have run : main h ask step top call room getClockSlot ACC_MEM_LO st = .ok () last :=
    route.trans ((CheckedDispatch.bind_ok sent).trans ends)
  exact ⟨commitIx c ms sg last, last.cpiCalls, .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed
    bounds unlinked (entryIs.trans run) rfl accepted, st, last, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    policy,
    unlinked, run, rfl, rfl⟩

end
end LeanSVM.Verify.OfferCall.Join

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.Join."
