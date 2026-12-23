import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.PassedWalkMem

/-!
# `OfferCall.Ran`, split (DRAFT: statements only, nothing is proved)

`OfferCall.Ran entry` (in `OfferCall.lean`) is what a successful instruction did. `entry` is `OfferCallRun.main` with
loops and a call. These are the parts, one per piece of `main`, each in the direction "the compiled piece ran, so the
model piece gives the same": P1 ask loop, P2 call and answer, P3 step loop, P4 top-up loop, P5 sums, check, headers.
None needs another: they meet in `Frame` (the words on the stack) and `Holds` (the accounts in memory).

The whole (my part): set-up of `main`, `covered` (the two `countUsed`), `settle`, the chain facts of the call, and
putting P1 to P5 together.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Parts
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.PassedWalk (Window Table)
open LeanSVM.Verify.OfferCall.OfferCall

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- The words `main` keeps at `run`. The three pointers do not change after the set-up. -/
structure Frame (s : SvmState) (run pid answers ix count lastId used foundT foundM : UInt64) (a : α) (st : σ) :
    Prop where
  pid : s.readU64 (run + 0) = pid
  answers : s.readU64 (run + 8) = answers
  count : s.readU64 (run + 16) = count
  lastId : s.readU64 (run + 24) = lastId
  used : s.readU64 (run + 32) = used
  ix : s.readU64 (run + 40) = ix
  foundT : s.readU64 (run + 48) = foundT
  foundM : s.readU64 (run + 56) = foundM
  read : InMemory.read s (run + 96) = a
  state : InMemory.read s (run + 192) = st
  zero : readByteArray s (run + UInt64.ofNat (zeroAt h)) lr = zeros lr

/-- What the instance's types must satisfy for the frame to be laid out as `main` assumes. -/
structure Sizes (room : Nat) : Prop where
  read : InMemory.bytes α ≤ 96
  state : InMemory.bytes σ ≤ 96
  answer : InMemory.bytes γ ≤ 96
  backRefs : h.reads.backRefs.length ≤ 4
  records : lr = h.reads.taker.size.toNat ∧ lr = h.reads.maker.size.toNat
  stack : stackSize h + room ≤ 4096

/-- `run` and all of the frame are stack addresses. -/
def OnStack (run : Ptr) (room : Nat) : Prop := run.toNat + stackSize h + room ≤ STACK_MEM_HI.toNat

/-- The offers written so far, at their places behind the head. -/
def Offers (s : SvmState) (run : Ptr) (offers : List LeanSVM.Writes) : Prop :=
  ∀ j w, offers[j]? = some w →
    readByteArray s (run + UInt64.ofNat (384 + h.asks.headSize + j * h.asks.offerSize)) h.asks.offerSize =
      put (zeros h.asks.offerSize) 0 w

/-- The places of the offers that are not written yet are still zero. -/
def Blank (s : SvmState) (run : Ptr) (written : Nat) : Prop :=
  ∀ j, written ≤ j → j < maxOffers →
    readByteArray s (run + UInt64.ofNat (384 + h.asks.headSize + j * h.asks.offerSize)) h.asks.offerSize =
      zeros h.asks.offerSize

/-- `t` differs from `s` only on the stack and in the windows listed. The calls are the same. -/
structure Only (s t : SvmState) (windows : List (Ptr × Nat)) : Prop where
  mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
    (∀ w ∈ windows, x.toNat < w.1.toNat ∨ w.1.toNat + w.2 ≤ x.toNat) → t.mem x = s.mem x
  calls : t.cpiCalls = s.cpiCalls

/-- A loop of `main`: `body` once per passed account, from number `i`, as long as `i < count` (at `run + 16`). -/
def Loop (body loop : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) : Prop :=
  ∀ acc firstT firstM run i, loop acc firstT firstM run i =
    if i ≥ 16 then Pure.pure () else do
      if i ≥ (← loadU64 run 16) then return ()
      body acc firstT firstM run i
      loop (← AccountView.nextCursor acc) firstT firstM run (i + 1)

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (b : TxSlotBundle c ms sg ix pid ms.length)

/-- The passed accounts: where the `p`-th one is in the transaction, and that it is what `x.rest` says. -/
structure Passed (x : Query.Inputs (Fin n)) (index : Nat → Fin ms.length) : Prop where
  next : ∀ p, p + 1 < x.rest.length → (index (p + 1)).val = (index p).val + 1
  distinct : ∀ p q, p < x.rest.length → q < x.rest.length → index p = index q → p = q
  key : ∀ p (lt : p < x.rest.length), x.rest[p].key = b.key (index p)
  dup : ∀ p (lt : p < x.rest.length), x.rest[p].dup = false → b.nonDup (index p) = true
  same : ∀ p (lt : p < x.rest.length), b.nonDup (index p) = true → x.rest[p].acct = b.acct (index p) ∧
    x.rest[p].writable = ms[index p].isWritable

/-- The account at `j` holds `d`. -/
def Holds (s : SvmState) (j : Fin ms.length) (d : ByteArray) : Prop :=
  b.nonDup j = true ∧ Window s (b.dataPtr j) d

/-- The two tables, at `firstT` and `firstM`: declared accounts `hT` and `hM`, long enough for all records. -/
structure Tables (hT hM : Fin ms.length) (firstT firstM : Ptr) (dT dM : ByteArray) : Prop where
  apart : hT ≠ hM
  takerAt : firstT = b.dataPtr hT + h.reads.taker.first
  makerAt : firstM = b.dataPtr hM + h.reads.maker.first
  takerRoom : h.reads.taker.first.toNat + h.reads.taker.count.toNat * h.reads.taker.size.toNat ≤ dT.size
  makerRoom : h.reads.maker.first.toNat + h.reads.maker.count.toNat * h.reads.maker.size.toNat ≤ dM.size

/-- Records of this table that hold this market. -/
def found (t : Table n) (d : ByteArray) (e : TrailEntry) : Nat :=
  match h.find t d (h.idOf e) e.key with
  | .ok (some _) => 1
  | _ => 0

/-! ## P1. The ask loop (compiled body: `askBody h`) -/

def P1 : Prop :=
  ∀ (room : Nat) (ask : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (x : Query.Inputs (Fin n))
    (index : Nat → Fin ms.length) (hT hM : Fin ms.length) (run pidPtr ansPtr ixPtr firstT firstM lastId : UInt64)
    (k : Nat) (i nT nM : UInt64) (st0 : Asked α σ) (s post : SvmState),
    Loop (askBody h) ask → Sizes h room → OnStack h run room → Passed b x index →
    x.rest.length ≤ h.reads.max → h.reads.max ≤ 16 → i.toNat = k → k ≤ x.rest.length →
    Frame h s run pidPtr ansPtr ixPtr (UInt64.ofNat x.rest.length) lastId (UInt64.ofNat st0.offers.length) nT nM
      st0.read st0.state →
    Offers h s run st0.offers → Blank h s run st0.offers.length → st0.offers.length ≤ maxOffers →
    (∀ j (lt : j < h.reads.backRefs.length),
      readPubkey s (s.readU64 (run + UInt64.ofNat (64 + 8 * j))) = x.key h.reads.backRefs[j].2) →
    Window s ixPtr x.ix → h.reads.legFirst + x.rest.length * ll ≤ x.ix.size →
    Window s pidPtr ⟨(pubkeyToBytes x.pid).toArray⟩ →
    (∀ p (lt : p < x.rest.length), x.rest[p].dup = false → Holds b s (index p) x.rest[p].acct.data) →
    Holds b s hT (x.acct h.reads.taker.acc).data → Holds b s hM (x.acct h.reads.maker.acc).data →
    Tables h b hT hM firstT firstM (x.acct h.reads.taker.acc).data (x.acct h.reads.maker.acc).data →
    ask (b.slotPtr (index k).val) firstT firstM run i s = .ok () post →
    ∃ (st' : Asked α σ) (lastId' : UInt64),
      ((x.rest.drop k).zipIdx k).foldlM (h.askOne x) st0 = .ok st' ∧ st'.read = st0.read ∧
      (∀ e ∈ x.rest.drop k, h.admit x e = .ok ()) ∧
      ((x.rest.drop k).map h.idOf).Pairwise (fun a b : UInt64 => a.toNat < b.toNat) ∧
      (∀ e ∈ x.rest.drop k, lastId.toNat < (h.idOf e).toNat) ∧
      st'.offers.length ≤ maxOffers ∧ Offers h post run st'.offers ∧ Blank h post run st'.offers.length ∧
      Frame h post run pidPtr ansPtr ixPtr (UInt64.ofNat x.rest.length) lastId'
        (UInt64.ofNat st'.offers.length)
        (nT + UInt64.ofNat ((x.rest.drop k).map (found h h.reads.taker (x.acct h.reads.taker.acc).data)).sum)
        (nM + UInt64.ofNat ((x.rest.drop k).map (found h h.reads.maker (x.acct h.reads.maker.acc).data)).sum)
        st'.read st'.state ∧
      Only s post []

/-! ## P2. The call and the answer's header (`send`) -/

def P2 : Prop :=
  ∀ (room : Nat) (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (cur : Cursor (Fin n))
    (run pidPtr ansPtr ixPtr count lastId nT nM slot : UInt64) (st : Asked α σ) (s post : SvmState),
    Sizes h room → OnStack h run room →
    Frame h s run pidPtr ansPtr ixPtr count lastId (UInt64.ofNat st.offers.length) nT nM st.read st.state →
    Offers h s run st.offers → st.offers.length ≤ maxOffers →
    readByteArray s (run + 384) h.asks.headSize = zeros h.asks.headSize →
    (∀ w ∈ st.offers, w.words.all fun p => p.1.toNat + 8 ≤ h.asks.offerSize) →
    ((h.asks.head st.read slot (UInt64.ofNat st.offers.length)).words.all
      fun p => p.1.toNat + 8 ≤ h.asks.headSize) →
    send h call slot st.read cur run s = .ok () post →
    -- the state the call is made from, the state it leaves, and the answer's header
    ∃ (made after : SvmState) (g : γ) (checked : SvmState),
      readByteArray made (run + 384) (h.callData st slot).size = h.callData st slot ∧
      Only s made [] ∧ (∀ x : Ptr, x.toNat < run.toNat + 384 → made.mem x = s.mem x) ∧
      readPubkey made (AccountView.keyPtr (cur.slot h.asks.program)) ≠ readPubkey made cur.pid ∧
      call cur.slot (run + 384) (UInt64.ofNat (h.callData st slot).size) made = .ok () after ∧
      (guardedRead h.asks.answerSpecs Err.invalidAccountData [] (h.asks.answer st.read)).run cur after =
        .ok g checked ∧
      InMemory.store (run + 288) g checked = .ok () post

/-! ## P3. The step loop (compiled body: `stepBody h work`) -/

/-- `work` says what `perAnswer.step` says, and writes only in its `room` bytes. -/
def Works (room : Nat) (work : Ptr → σ → γ → L → A → μ → κ → κ → SolanaM ρ) : Prop :=
  ∀ (buf : Ptr) (st : σ) (g : γ) (leg : L) (answer : A) (row : μ) (p q : κ) (s post : SvmState) (v : ρ),
    buf.toNat + room ≤ STACK_MEM_HI.toNat → work buf st g leg answer row p q s = .ok v post →
    (h.perAnswer.step st g leg answer row p q).eval = .ok v ∧ post.cpiCalls = s.cpiCalls ∧
    ∀ x : Ptr, x.toNat < buf.toNat ∨ buf.toNat + room ≤ x.toNat → post.mem x = s.mem x

def P3 : Prop :=
  ∀ (room : Nat) (work : Ptr → σ → γ → L → A → μ → κ → κ → SolanaM ρ)
    (step : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (x y : Query.Inputs (Fin n))
    (index : Nat → Fin ms.length) (hT hM : Fin ms.length) (run pidPtr ansPtr ixPtr firstT firstM lastId : UInt64)
    (k : Nat) (i nT nM : UInt64) (a : α) (g : γ) (d : Done σ) (s post : SvmState),
    Loop (stepBody h work) step → Works h room work → Sizes h room → OnStack h run room → Passed b x index →
    x.rest.length ≤ h.reads.max → h.reads.max ≤ 16 → i.toNat = k → k ≤ x.rest.length →
    Frame h s run pidPtr ansPtr ixPtr (UInt64.ofNat x.rest.length) lastId (UInt64.ofNat d.used) nT nM a d.state →
    InMemory.read s (run + 288) = g →
    Window s ixPtr x.ix → h.reads.legFirst + x.rest.length * ll ≤ x.ix.size →
    Window s ansPtr (y.acct h.asks.answers).data →
    h.asks.answerFirst + maxOffers * la ≤ (y.acct h.asks.answers).data.size →
    (∀ p (lt : p < x.rest.length), k ≤ p → x.rest[p].dup = false → Holds b s (index p) x.rest[p].acct.data) →
    (∀ p (lt : p < x.rest.length), ansPtr.toNat + (y.acct h.asks.answers).data.size ≤ (b.dataPtr (index p)).toNat
      ∨ (b.dataPtr (index p)).toNat + x.rest[p].acct.data.size ≤ ansPtr.toNat) →
    Holds b s hT d.taker → Holds b s hM d.maker → Tables h b hT hM firstT firstM d.taker d.maker →
    (∀ p, p < x.rest.length → index p ≠ hT ∧ index p ≠ hM) →
    step (b.slotPtr (index k).val) firstT firstM run i s = .ok () post →
    ∃ (d' : Done σ) (written : List (Nat × ByteArray)),
      ((x.rest.drop k).zipIdx k).foldlM (h.stepOne x y g) d = .ok d' ∧
      d'.used ≤ maxOffers ∧ d'.taker.size = d.taker.size ∧ d'.maker.size = d.maker.size ∧
      -- `written`: number of the passed account and its new data, in order
      d'.markets = d.markets ++ written.map (fun w => (b.key (index w.1), w.2)) ∧
      (∀ w ∈ written, k ≤ w.1 ∧ w.1 < x.rest.length ∧ Holds b post (index w.1) w.2) ∧
      Holds b post hT d'.taker ∧ Holds b post hM d'.maker ∧
      Frame h post run pidPtr ansPtr ixPtr (UInt64.ofNat x.rest.length) lastId (UInt64.ofNat d'.used) nT nM a
        d'.state ∧
      Only s post ([(b.dataPtr hT, d.taker.size), (b.dataPtr hM, d.maker.size)] ++
        written.map fun w => (b.dataPtr (index w.1), w.2.size))

/-! ## P4. The top-up loop (compiled body: `topBody u h`) -/

def P4 : Prop :=
  ∀ (room : Nat) (u : TopUp lr σ π τ) (top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
    (x : Query.Inputs (Fin n)) (index : Nat → Fin ms.length) (hT hM : Fin ms.length)
    (run pidPtr ansPtr ixPtr firstT firstM lastId : UInt64)
    (k : Nat) (i used nT nM : UInt64) (a : α) (d : Done σ) (s post : SvmState),
    Loop (topBody u h) top → Sizes h room → OnStack h run room → Passed b x index →
    x.rest.length ≤ h.reads.max → h.reads.max ≤ 16 → i.toNat = k → k ≤ x.rest.length →
    Frame h s run pidPtr ansPtr ixPtr (UInt64.ofNat x.rest.length) lastId used nT nM a d.state →
    Window s ixPtr x.ix → h.reads.legFirst + x.rest.length * ll ≤ x.ix.size →
    -- only the id of a market is read, and no market holds it at another value than before the call
    (∀ p (lt : p < x.rest.length), k ≤ p → x.rest[p].dup = false ∧
      s.readU64 (b.dataPtr (index p) + h.reads.taker.accId) = h.idOf x.rest[p] ∧
      readPubkey s (AccountView.keyPtr (b.slotPtr (index p).val)) = x.rest[p].key) →
    Holds b s hT d.taker → Holds b s hM d.maker → Tables h b hT hM firstT firstM d.taker d.maker →
    top (b.slotPtr (index k).val) firstT firstM run i s = .ok () post →
    ∃ d' : Done σ, ((x.rest.drop k).zipIdx k).foldlM (h.topBoth u x) d = .ok d' ∧
      d'.markets = d.markets ∧ d'.used = d.used ∧ d'.taker.size = d.taker.size ∧ d'.maker.size = d.maker.size ∧
      Holds b post hT d'.taker ∧ Holds b post hM d'.maker ∧
      Frame h post run pidPtr ansPtr ixPtr (UInt64.ofNat x.rest.length) lastId used nT nM a d'.state ∧
      Only s post [(b.dataPtr hT, d.taker.size), (b.dataPtr hM, d.maker.size)]

/-! ## P5. Sums, check, headers (`finish`) -/

def P5 : Prop :=
  ∀ (room : Nat) (hT hM : Fin ms.length) (run taker maker firstT firstM : UInt64) (a : α) (g : γ) (st : σ)
    (dT dM : ByteArray) (s post : SvmState),
    Sizes h room → OnStack h run room → InMemory.read s (run + 192) = st →
    Holds b s hT dT → Holds b s hM dM → Tables h b hT hM firstT firstM dT dM →
    taker = b.dataPtr hT → maker = b.dataPtr hM →
    (∀ off ∈ h.atEnd.takerSums, off + 8 ≤ h.reads.taker.size.toNat) →
    (∀ off ∈ h.atEnd.makerSums, off + 8 ≤ h.reads.maker.size.toNat) →
    finish h a g taker maker firstT firstM run s = .ok () post →
    ∃ (takerSums makerSums : List UInt64) (v : φ),
      h.atEnd.takerSums.mapM (sumOf h.reads.taker dT) = .ok takerSums ∧
      h.atEnd.makerSums.mapM (sumOf h.reads.maker dM) = .ok makerSums ∧
      (h.atEnd.check st a g takerSums makerSums).eval = .ok v ∧
      ((∀ p ∈ (h.atEnd.takerHead v).words, p.1.toNat + 8 ≤ dT.size) →
       (∀ p ∈ (h.atEnd.makerHead v).words, p.1.toNat + 8 ≤ dM.size) →
        Holds b post hT (put dT 0 (h.atEnd.takerHead v)) ∧ Holds b post hM (put dM 0 (h.atEnd.makerHead v))) ∧
      Only s post [(b.dataPtr hT, dT.size), (b.dataPtr hM, dM.size)]

end
end LeanSVM.Verify.OfferCall.Parts
