import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TypedRecord
import LeanSVM.Verify.AskHandlerMeets
import LeanSVM.Verify.DslArith
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry

/-!
# Trade against a matcher: ask another program for a price, check its answer, then book the trade

Each `Book` names the matcher program it trades against. `Trade` asks that program for a quote, for at most `maxAmount`.
The matcher answers by writing price and amount into an account of its own. The book then checks the answer and adds
the trade: a bad answer is refused, so a matcher that misbehaves can stop trades but not book a wrong one.
The matcher sees the request before it answers. So the two limits are the only protection of the owner: expect the
worst price that they allow.

`tradesOnlyAsAnswered` and `allowedTradesSucceed` prove the two promises. `Examples.MatcherTradeAnswer` shows a matcher
that keeps its part, and a trade that succeeds with it.
-/
set_option autoImplicit false

namespace Examples.MatcherTrade
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslArith

accounts Trade := book, owner, quote, matcher

svm_struct Book marker "BOOK" where
  | matcher : pubkey
  | owner : pubkey
  | position : u64
  | spent : u64
  | requests : u64

svm_record_theorems Book

/-- What the matcher writes. `book` and `request` repeat who asked and the number of the request. So an old answer is
not taken for a new one, and neither is the answer to another book. -/
svm_struct Quote marker "QUOT" where
  | book : pubkey
  | request : u64
  | price : u64
  | amount : u64

svm_record_theorems Quote

/-- The matcher's instruction 2: quote request number `requests`, for at most `maxAmount`. It is given its own quote
account, writable, and the book, read-only, to know who asks. -/
def ask : BoundCpiSpecExt (Fin Trade.count) (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) Unit :=
  BoundCpiSpecExt.unsigned (.field Trade.book Book.matcherOff) Trade.matcher 184 24
    (fun (maxAmount, _, _, _, requests) _ _ => IxBytes.u8 2 (IxBytes.u64 requests (IxBytes.u64 maxAmount IxBytes.nil)))
    (fun _ _ _ => BoundEntries.cons Trade.quote true false (BoundEntries.cons Trade.book false false BoundEntries.nil))

/-- The instruction's data after the opcode: the two limits that the owner sets. -/
arguments TradeArgs where
  maxAmount : u64
  maxPrice : u64

/-- The trade: ask the matcher, and take a good enough answer. -/
@[inline] def trade (_now : UInt64) : AskHandler 0 1 (Fin Trade.count) TradeArgs.len
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) Unit (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  targets := nofun
  specs := [(Trade.book, Book.account { writable := true }), (Trade.owner, { signer := true })]
  read := do
    check (← same (Book.q.owner Trade.book) (.account Trade.owner)) Err.illegalOwner
    let maxAmount ← TradeArgs.arg.maxAmount
    let maxPrice ← TradeArgs.arg.maxPrice
    let position ← Book.q.position Trade.book
    let spent ← Book.q.spent Trade.book
    let requests ← Book.q.requests Trade.book
    Query.pure (maxAmount, maxPrice, position, spent, requests)
  compute := fun _ _ => Pure.pure ()
  fields := nofun
  call := ask
  answerSpecs := [(Trade.quote, Quote.account { owner := .account Trade.matcher })]
  answer := fun _ _ => do
    check (← same (Quote.q.book Trade.quote) (.account Trade.book)) Err.invalidAccountData
    let request ← Quote.q.request Trade.quote
    let price ← Quote.q.price Trade.quote
    let amount ← Quote.q.amount Trade.quote
    Query.pure (request, price, amount)
  settle := fun (maxAmount, maxPrice, position, spent, requests) _ _ (request, price, amount) => do
    Scalar.require (request == requests && 0 < amount && amount ≤ maxAmount && price ≤ maxPrice) Err.invalidAccountData
    let cost ← checkedMul price amount
    let position' ← checkedAdd position amount
    let spent' ← checkedAdd spent cost
    Pure.pure (position', spent')
  replyTargets := fun _ => Trade.book
  replies := fun _ (_, _, _, _, requests) _ _ _ (position, spent) =>
    Book.set [.position position, .spent spent, .requests (requests + 1)]
  event := fun _ _ _ (_, price, amount) _ => ⟨1, price, amount, 0, 0⟩

/-- Opcode 1, with exactly the four accounts. -/
def rows : CheckedDispatch.OpcodeRows := [(1, CheckedDispatch.upTo Trade.count ask.more
    (fun i => AskHandler.entry trade getClockSlot Err.invalidAccountData i))]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] trade against a matcher: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

/-! ## The promises -/

svm_call Call accounts Trade arguments TradeArgs entry entry opcode 1 records book : Book, quote : Quote

/-- What the instruction asks before it calls the matcher. -/
def Allowed (d : Call) : Prop :=
  d.metas.length = Trade.count ∧ d.Distinct ∧ d.DataComplete ∧
  d.owner.signed ∧ d.book.writable ∧ d.quote.writable ∧ d.quote.old.executable = false ∧
  IsRecord d.book.old d.pid Book.size Book.marker ∧
  d.book.before.owner = d.owner.key ∧ d.book.before.matcher = d.matcher.key ∧ d.matcher.key ≠ d.pid

/-- What the matcher is asked, and the accounts it is given: its own to write, the book to read. -/
def request (d : Call) : List UInt8 := 2 :: (u64ToLeBytes d.book.before.requests ++ u64ToLeBytes d.maxAmount)
def given (d : Call) : List (Pubkey × Bool × Bool) := [(d.quote.key, true, false), (d.book.key, false, false)]

/-- `a` holds a good answer to this trade: a quote of the matcher, for this book and request, within the owner's
limits, and the sums fit into the book. -/
def GoodQuote (d : Call) (a : ChainAcct) : Prop :=
  let quote := Quote.readBytes a.data
  IsRecord a d.matcher.key Quote.size Quote.marker ∧
  quote.book = d.book.key ∧ quote.request = d.book.before.requests ∧
  0 < quote.amount.toNat ∧ quote.amount ≤ d.maxAmount ∧ quote.price ≤ d.maxPrice ∧
  d.book.before.position.toNat + quote.amount.toNat < 2 ^ 64 ∧
  d.book.before.spent.toNat + quote.price.toNat * quote.amount.toNat < 2 ^ 64

/-- **A trade that succeeds was allowed, asked the matcher once, and booked the matcher's answer, which was good.**
Nothing is assumed about the matcher: `quote.new` is what it left in its own account. Only the book and that account
can hold something else afterwards. -/
def TradesOnlyAsAnswered : Prop := ∀ d : Call, d.ok →
  Allowed d ∧
  (∃ made, d.calls = [made] ∧ made.Is d.matcher.key (given d) (request d)) ∧
  GoodQuote d d.quote.new ∧
  d.book.OnlyDataChanges ∧
  d.book.after = { d.book.before with
    position := d.book.before.position + d.quote.after.amount
    spent := d.book.before.spent + d.quote.after.price * d.quote.after.amount
    requests := d.book.before.requests + 1 } ∧
  d.OnlyChanges [d.book.key, d.quote.key]

/-- What a trade needs of its matcher: it accepts the request, within Solana's limits on calls (`Accepts`), and
whatever chain `c₂` it leaves, its account then holds a good quote. -/
def MatcherAnswers (d : Call) : Prop :=
  Accepts d.cpi d.matcher.key (request d) (given d) d.c ∧
  ∀ c₂, AfterCall d.cpi d.matcher.key (request d) (given d) d.c c₂ → GoodQuote d (c₂.acctOrEmpty d.quote.key)

/-- **An allowed trade succeeds if the matcher answers it.** -/
def AllowedTradesSucceed : Prop := ∀ d : Call, Allowed d → MatcherAnswers d → d.ok

/-! ## The proofs -/

theorem ask_sized : Handler.WellSized ask := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, nofun⟩
  · change 17 ≤ 24
    decide
  · change 40 + 72 * 2 ≤ 184
    decide
  · simp only [ask, BoundCpiSpecExt.unsigned]
    decide

theorem trade_checked (now slot : UInt64) : (trade now).Checked slot := by
  refine ⟨fun x slot fs run => ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_, ask_sized, fun x sats => ?_,
    fun _ _ _ => rfl, ?_, ?_⟩
  · refine (trade now).toHandler.toVerifiedHandlerN.bounded (fun p listed => ?_) (fun x _ sats _ => ?_)
    · simp only [trade, AskHandler.toHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl := listed
      · exact Book.account_wellFormed _
      · exact ⟨trivial, trivial⟩
    have long := (Book.account_sat (sats _ (List.Mem.head _))).2.1
    exact ⟨⟨Book.fits_q.owner long, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => ⟨Book.fits_q.position long, fun _ _ => ⟨Book.fits_q.spent long, fun _ _ =>
        ⟨Book.fits_q.requests long, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩
  · exact Book.fits_q.matcher (Book.account_sat (sats _ (List.Mem.head _))).2.1
  · intro v new y long
    refine VerifiedHandler.guardedRead_bounded _ _ _ _ (fun p listed => ?_) (fun x _ sats _ => ?_) y long
    · simp only [trade, List.mem_cons, List.not_mem_nil, or_false] at listed
      subst listed
      exact Quote.account_wellFormed _
    have long := (Quote.account_sat (sats _ (List.Mem.head _))).2.1
    exact ⟨⟨Quote.fits_q.book long, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨Quote.fits_q.request long, fun _ _ =>
      ⟨Quote.fits_q.price long, fun _ _ => ⟨Quote.fits_q.amount long, fun _ _ => trivial⟩⟩⟩⟩⟩
  · intro x y v new g d _ _ _ apart sats _ _ _ _ _ _
    have book := sats _ (List.Mem.head _)
    have known := Book.account_sat book
    refine ⟨fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne, fun _ =>
      ⟨book.writable rfl, known.2.2.2 rfl, Book.set_fits _ _ known.1, fun signer listed => ?_⟩⟩
    rcases List.mem_cons.mp listed with quote | book
    · exact apart Trade.book Trade.quote (by decide) (congrArg Prod.fst quote)
    · exact Bool.noConfusion (show true = false from congrArg (·.2.1) (List.mem_singleton.mp book))

/-- What the instruction reads before the call. -/
theorem read_iff (d : Call) (now : UInt64) (v : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :
    (trade now).read.eval d.inputs = .ok v ↔ d.book.before.owner = d.owner.key ∧
      (d.maxAmount, d.maxPrice, d.book.before.position, d.book.before.spent, d.book.before.requests) = v := by
  have run : (trade now).read.eval d.inputs = if d.book.before.owner = d.owner.key then
      .ok (d.maxAmount, d.maxPrice, d.book.before.position, d.book.before.spent, d.book.before.requests)
      else .error Err.illegalOwner := by
    by_cases mine : d.book.before.owner = d.owner.key
    · have passes : (same (l := 17) (Book.q.owner Trade.book) (Key.account Trade.owner)).eval d.inputs = .ok true :=
        congrArg Except.ok (decide_eq_true mine)
      rw [ite_eq_left mine]
      simp only [trade, Bind.bind, Query.bind, passes, Except.bind]
      rfl
    · have fails : (same (l := 17) (Book.q.owner Trade.book) (Key.account Trade.owner)).eval d.inputs = .ok false :=
        congrArg Except.ok (decide_eq_false mine)
      rw [ite_eq_right mine]
      simp only [trade, Bind.bind, Query.bind, fails, Except.bind]
      rfl
  rw [run]
  split
  · next mine => exact ⟨fun e => ⟨mine, Except.ok.inj e⟩, fun e => congrArg _ e.2⟩
  · next other => exact ⟨nofun, fun e => absurd e.1 other⟩

/-- When the instruction takes an answer, and what it computes from it. -/
theorem settle_iff (now slot maxAmount maxPrice position spent requests asked price amount : UInt64)
    (e : UInt64 × UInt64) :
    ((trade now).settle (maxAmount, maxPrice, position, spent, requests) slot () (asked, price, amount)).eval = .ok e ↔
      asked = requests ∧ 0 < amount.toNat ∧ amount ≤ maxAmount ∧ price ≤ maxPrice ∧
      position.toNat + amount.toNat < 2 ^ 64 ∧ spent.toNat + price.toNat * amount.toNat < 2 ^ 64 ∧
      e = (position + amount, spent + price * amount) := by
  simp only [trade, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, checkedMul_eval_ok_iff,
    checkedAdd_eval_ok_iff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro ⟨_, ⟨⟨⟨same, some_⟩, most⟩, cheap⟩, cost, ⟨-, rfl, is⟩, _, ⟨fits, rfl, -⟩, _, ⟨room, rfl, -⟩, rfl⟩
    exact ⟨same, some_, most, cheap, fits, is ▸ room, rfl⟩
  · rintro ⟨same, some_, most, cheap, fits, room, rfl⟩
    have small : price.toNat * amount.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) room
    have is : (price * amount).toNat = price.toNat * amount.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt small]
    exact ⟨(), ⟨⟨⟨same, some_⟩, most⟩, cheap⟩, _, ⟨small, rfl, is⟩, _, ⟨fits, rfl, by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]⟩, _, ⟨is ▸ room, rfl, by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (is ▸ room)]⟩, rfl⟩

/-- What the instruction reads after the call. -/
theorem answer_iff (d : Call) (now : UInt64) (c₂ : Chain) (v : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (g : UInt64 × UInt64 × UInt64) :
    let quote := Quote.readBytes (c₂.acctOrEmpty d.quote.key).data
    ((trade now).answer v ()).eval (d.inputsOn c₂) = .ok g ↔
      quote.book = d.book.key ∧ (quote.request, quote.price, quote.amount) = g := by
  intro quote
  by_cases ours : quote.book = d.book.key
  · have passes : (same (l := 17) (Quote.q.book Trade.quote) (Key.account Trade.book)).eval (d.inputsOn c₂) =
        .ok true := congrArg Except.ok (decide_eq_true ours)
    have run : ((trade now).answer v ()).eval (d.inputsOn c₂) = .ok (quote.request, quote.price, quote.amount) := by
      simp only [trade, Bind.bind, Query.bind, passes, Except.bind]
      rfl
    rw [run]
    exact ⟨fun e => ⟨ours, Except.ok.inj e⟩, fun e => congrArg _ e.2⟩
  · have fails : (same (l := 17) (Quote.q.book Trade.quote) (Key.account Trade.book)).eval (d.inputsOn c₂) =
        .ok false := congrArg Except.ok (decide_eq_false ours)
    have run : ((trade now).answer v ()).eval (d.inputsOn c₂) = .error Err.invalidAccountData := by
      simp only [trade, Bind.bind, Query.bind, fails, Except.bind]
      rfl
    rw [run]
    exact ⟨nofun, fun e => absurd e.1 ours⟩

/-- The instruction takes exactly the good quotes. -/
theorem takes_iff (d : Call) (now slot : UInt64) (c₂ : Chain)
    (small : (c₂.acctOrEmpty d.quote.key).data.size < 2 ^ 64) :
    (trade now).Takes (d.inputsOn c₂)
      (d.maxAmount, d.maxPrice, d.book.before.position, d.book.before.spent, d.book.before.requests) slot () ↔
    GoodQuote d (c₂.acctOrEmpty d.quote.key) := by
  have record := d.sat_answer c₂ Trade.quote Trade.matcher (Quote.account { owner := .account Trade.matcher })
    (size := Quote.size) (marker := Quote.marker) small rfl rfl rfl rfl rfl rfl (by decide)
  constructor
  · rintro ⟨sats, g, e, read, settled⟩
    obtain ⟨ours, rfl⟩ := (answer_iff ..).mp read
    obtain ⟨asked, some_, most, cheap, fits, room, -⟩ := (settle_iff ..).mp settled
    exact ⟨record.mp (sats _ (List.Mem.head _)), ours, asked, some_, most, cheap, fits, room⟩
  · rintro ⟨isRecord, ours, asked, some_, most, cheap, fits, room⟩
    refine ⟨fun p listed => ?_, _, _, (answer_iff ..).mpr ⟨ours, rfl⟩, (settle_iff ..).mpr
      ⟨asked, some_, most, cheap, fits, room, rfl⟩⟩
    obtain rfl := List.mem_singleton.mp listed
    exact record.mpr isRecord

theorem allowedTradesSucceed : AllowedTradesSucceed := by
  intro d ⟨count, distinct, long, signed, writable, quoteWritable, data, isRecord, mine, named, other⟩
    ⟨accepts, good⟩
  have bookSat : (Book.account { writable := true }).Sat d.inputs Trade.book :=
    (d.sat_record Trade.book (Book.account { writable := true }) (size := Book.size) (marker := Book.marker)
      rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => writable, nofun, isRecord⟩
  have ownerSat : VerifiedHandler.AccountSpec.Sat d.inputs Trade.owner { signer := true } :=
    (d.sat_plain Trade.owner { signer := true } rfl rfl rfl rfl rfl).mpr ⟨nofun, fun _ => signed⟩
  have reads := (read_iff d d.c.slot _).mpr ⟨mine, rfl⟩
  have apart : d.quote.key ≠ d.book.key := d.apart_of_first (distinct.sublist ((List.take_sublist _ _).map _))
    (show Trade.quote ≠ Trade.book by decide)
  have target : ask.target.eval d.inputs = d.matcher.key := named
  refine d.meets_ask trade (rows := rows) (bad := Err.invalidInstructionData) rfl (List.Mem.head _)
    (trade_checked _ _) (fun _ listed => nomatch listed) long
    ⟨Nat.le_of_eq count, distinct.sublist ((List.take_sublist _ _).map _), fun p listed => ?_, _, (), reads, rfl⟩
    (fun v new read _ => ?_) (fits := show 4 + 0 < 2 ^ 64 by decide)
  · simp only [trade, AskHandler.toHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    obtain rfl | rfl := listed
    · exact bookSat
    · exact ownerSat
  · obtain rfl := ((read_iff d d.c.slot v).mp read).2
    refine ⟨fun same => other (target.symm.trans same), ⟨target.symm, List.nodup_cons.mpr
      ⟨fun listed => apart (List.mem_singleton.mp listed), List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩,
      ?_, ?_⟩, nofun, ?_⟩
    · intro e listed wants
      rcases List.mem_cons.mp listed with rfl | later
      · exact ⟨quoteWritable, data⟩
      · obtain rfl := List.mem_singleton.mp later
        cases wants
    · intro e listed wants
      rcases List.mem_cons.mp listed with rfl | later
      · cases wants
      · obtain rfl := List.mem_singleton.mp later
        cases wants
    · refine d.answersWell_of_start rfl ?_ fun c₂ left => ?_
      · change Accepts d.cpi (ask.target.eval d.inputs) (request d) (given d) d.c
        rw [target]
        exact accepts
      · change AfterCall d.cpi (ask.target.eval d.inputs) (request d) (given d) d.c c₂ at left
        rw [target] at left
        have answer := good c₂ left
        refine (takes_iff d _ _ c₂ ?_).mpr answer
        rw [answer.1.2.2.1]
        decide

theorem tradesOnlyAsAnswered : TradesOnlyAsAnswered := by
  intro d ok
  obtain ⟨⟨few, first, sats, _⟩, v, new, c₁, c₂, g, e, long, -, read, -,
    wrote, called, named, other, passable, left, answerSat,
    small, answered, settled, replied⟩ := d.met_ask trade (rows := rows) (bad := Err.invalidInstructionData) rfl
      (List.Mem.head _) (trade_checked _ _) ok (fits := show 4 + 0 < 2 ^ 64 by decide)
  have count : d.metas.length = Trade.count := Nat.le_antisymm few d.enough
  have distinct : d.Distinct := by
    rwa [List.take_of_length_le (show d.metas.length ≤ Trade.count from few)] at first
  have bookSat := (d.sat_record Trade.book (Book.account { writable := true }) (size := Book.size)
    (marker := Book.marker) rfl rfl rfl rfl (by decide)).mp (sats _ (List.Mem.head _))
  have ownerSat := (d.sat_plain Trade.owner { signer := true } rfl rfl rfl rfl rfl).mp
    (sats _ (List.Mem.tail _ (List.Mem.head _)))
  -- the runtime lets only such an account be passed writable
  have quotePlain := passable Trade.quote false (List.Mem.head _)
  have isRecord : IsRecord d.book.old d.pid Book.size Book.marker := bookSat.2.2
  obtain ⟨mine, rfl⟩ := (read_iff d _ v).mp read
  -- nothing is written before the call
  have same : ∀ key, c₁.acctOrEmpty key = d.c.acctOrEmpty key := fun key => wrote.others key List.not_mem_nil
  have named : d.matcher.key = d.book.before.matcher := by
    refine named.trans ?_
    change (Book.readBytes (c₁.acctOrEmpty d.book.key).data).matcher = _
    rw [same]
    rfl
  -- what the call left
  have good := (takes_iff d _ _ c₂ (small Trade.quote)).mp ⟨answerSat, g, e, answered, settled⟩
  obtain ⟨_, _, _, -, -, untouched, -⟩ := left.of_same same wrote.sysvars.symm
  have kept : ∀ key, key ≠ d.quote.key → c₂.acctOrEmpty key = d.c.acctOrEmpty key := fun key ne =>
    untouched key fun signer listed => by
      rcases List.mem_cons.mp listed with quote | book
      · exact ne (congrArg Prod.fst quote)
      · exact Bool.noConfusion (show true = false from congrArg (·.2.1) (List.mem_singleton.mp book))
  have apart : d.book.key ≠ d.quote.key := d.apart_of_first first (show Trade.book ≠ Trade.quote by decide)
  obtain ⟨-, rfl⟩ := (answer_iff ..).mp answered
  obtain ⟨-, -, -, -, -, -, rfl⟩ := (settle_iff ..).mp settled
  -- the quote account is as the matcher left it
  have quoteNew : d.quote.new = c₂.acctOrEmpty d.quote.key := by
    have still : d.committed.acctOrEmpty d.quote.key = c₂.acctOrEmpty d.quote.key :=
      replied.others _ (fun listed => apart (List.mem_singleton.mp listed).symm) (by
        rw [good.1.2.2.1]
        exact Nat.le_trans (show Quote.size.toNat ≤ 10240 by decide) (Nat.le_add_left _ _))
    exact (d.after_acct ok (.inl (still.symm ▸ good.1.1 :
      (d.committed.acctOrEmpty d.quote.key).lamports ≠ 0))).trans still
  have amounts : d.quote.after = Quote.readBytes (c₂.acctOrEmpty d.quote.key).data :=
    congrArg (fun a : ChainAcct => Quote.readBytes a.data) quoteNew
  -- the book is written
  let puts : List Book.Put :=
    [.position (d.book.before.position + d.quote.after.amount),
      .spent (d.book.before.spent + d.quote.after.price * d.quote.after.amount),
      .requests (d.book.before.requests + 1)]
  have bookNew : d.book.new = { d.book.old with data := afterWrites d.book.old (Book.set puts).words } := by
    have there : c₂.accts d.book.key = some d.book.old := by
      have now : c₂.acctOrEmpty d.book.key = d.book.old := kept _ apart
      have live : (c₂.acctOrEmpty d.book.key).lamports ≠ 0 := now ▸ isRecord.1
      unfold Chain.acctOrEmpty at now live
      cases get : c₂.accts d.book.key with
      | none =>
        rw [get] at live
        exact absurd rfl live
      | some a =>
        rw [get] at now
        exact congrArg some now
    have put := replied.written _ (List.Mem.head _) _ there
    have is : d.committed.acctOrEmpty d.book.key =
        { d.book.old with data := afterWrites d.book.old (Book.set puts).words } := by
      unfold Chain.acctOrEmpty
      simp only [puts, amounts]
      exact congrArg (fun a : Option ChainAcct => match a with
        | some a => a
        | none => { key := d.book.key, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty }) put
    exact (d.after_acct ok (.inl (is.symm ▸ isRecord.1 :
      (d.committed.acctOrEmpty d.book.key).lamports ≠ 0))).trans is
  have data : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data (Book.set puts).words := by
    rw [bookNew]
    exact DslLifecycle.contract_words_apply_data ..
  refine ⟨⟨count, distinct, long, ownerSat.2 rfl, bookSat.1 rfl,
    quotePlain.1, quotePlain.2, isRecord, mine, named.symm, other⟩, ?_,
    quoteNew ▸ good,
    ⟨isRecord.1, ?_, ?_⟩, ?_, ?_⟩
  · exact called
  · rw [bookNew]
  · rw [data, DslLifecycle.applyWordsBytes_size]
  · change Book.readBytes d.book.new.data = _
    rw [data, Book.readBytes_set _ _ (by
      rw [show d.book.old.data.size = _ from isRecord.2.2.1]
      decide)]
    rfl
  · intro key out
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    have before := kept key out.2
    refine (replied.others key (fun listed => out.1 (List.mem_singleton.mp listed)) ?_).trans before
    rw [before]
    exact Nat.le_add_right _ _

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.MatcherTrade."

end Examples.MatcherTrade
