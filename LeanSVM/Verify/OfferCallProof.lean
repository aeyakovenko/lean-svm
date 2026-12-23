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

/-- What an instance shows about its constants, its loops and its call. `reserve` is the stack that the call takes. -/
structure Compiled (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
    (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (room : Nat) (reserve : UInt64)
    (work : Ptr → σ → γ → L → A → μ → κ → κ → SolanaM ρ) : Prop where
  fits : Fits h room
  readBounded : ∀ x : Query.Inputs (Fin n), len.toNat ≤ x.ix.size →
    (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).bounded x
  /-- `read` checks that the quoter owns the answer account. -/
  quoterOwns : ∀ x a, (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x = .ok a →
    (x.acct h.asks.answers).owner = x.key h.asks.program
  askIs : Loop (askBody h) ask
  stepIs : Loop (stepBody h work) step
  topIs : ∀ u, h.atEnd.topUp = some u → Loop (topBody u h) top
  works : Rep.Works h room work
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
    (admits : ∀ e ∈ (Send.ctx (ix := ix) bounds pid count run).x.rest,
      h.admit (Send.ctx (ix := ix) bounds pid count run).x e = .ok ())
    (tables : ∀ t : Table n, TableFits h t → ((Send.ctx (ix := ix) (sg := sg) bounds pid count run).x.acct t.acc).owner =
      pid ∧ (Send.ctx (ix := ix) (sg := sg) bounds pid count run).x.writable t.acc = true)
    (stay : ∀ key, (∀ signer, (key, true, signer) ∉ h.callAccounts (Send.ctx (ix := ix) (sg := sg) bounds pid count run).x) →
      (commitIx c ms sg t).acctOrEmpty key = c.acctOrEmpty key)
    (rep : Rep h (Send.ctx bounds pid count run) room y t s b.read g
      ⟨((Send.ctx (ix := ix) (sg := sg) bounds pid count run).x.acct h.reads.taker.acc).data,
        ((Send.ctx (ix := ix) (sg := sg) bounds pid count run).x.acct h.reads.maker.acc).data, [], 0, b.state⟩)
    (high : ∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → s.mem p = t.mem p)
    (ended : Ended h (Send.ctx bounds pid count run) t out last) :
    Replied c (commitIx c ms sg t) (commitIx c ms sg last) pid out := by
  let C : Ctx n c ms sg ix pid := Send.ctx bounds pid count run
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
        x.toNat < (bb.dataPtr j).toNat ∨ (bb.dataPtr j).toNat + (bb.acct j).data.size ≤ x.toNat := fun p at_ j nd eq => by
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

end
end LeanSVM.Verify.OfferCall.Join
