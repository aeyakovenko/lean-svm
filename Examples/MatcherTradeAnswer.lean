import Examples.MatcherTrade
import LeanSVM.Verify.CalleeModel

/-!
# A matcher that answers `Examples.MatcherTrade`

`allowedTradesSucceed` asks that the matcher answers (`MatcherAnswers`). Here is a matcher that does: `matcher` sells
the whole amount at price 3, by writing a quote into its account. `matcher_answers` proves that it keeps its part, for
every trade within the limits that it states. `it_trades` is one such trade, on a concrete chain.

To check your own premise about a called program, write what the program does as a `CalleeAnswer` and do the same.
-/
set_option autoImplicit false

namespace Examples.MatcherTrade
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- The matcher program. -/
def matcherProgram : Pubkey := ⟨99, 0, 0, 0⟩

/-- The bytes of a quote: the marker "QUOT", then the book, the number of the request, price and amount. -/
def quoteBytes (book request price amount : List UInt8) : List UInt8 :=
  [81, 85, 79, 84, 0, 0, 0, 0] ++ book ++ request ++ price ++ amount

/-- `mem` with `bytes` written at `at_`. -/
def written (mem : UInt64 → UInt8) (at_ : UInt64) (bytes : List UInt8) : UInt64 → UInt8 := fun x =>
  if at_.toNat ≤ x.toNat ∧ x.toNat < at_.toNat + bytes.length then bytes.getD (x.toNat - at_.toNat) 0 else mem x

/-- What the matcher asks of a call: instruction 2 with its 17 bytes, and a writable account of its own, with room for a
quote. -/
abbrev Asked (mem : UInt64 → UInt8) (inv : CpiInvocation) (quote : CpiAccountInfo) : Prop :=
  inv.dataLen = 17 ∧ mem inv.dataPtr = 2 ∧ cpiMetaAllowsWrite mem inv quote = true ∧
  memReadBytes mem quote.ownerPtr 32 = pubkeyToBytes matcherProgram ∧ quote.dataLen = 64

/-- What the matcher does: it repeats the book, the number of the request and the amount, and asks 3 for each. -/
def sell : CalleeAnswer := fun mem inv =>
  match inv.infos with
  | [quote, book] =>
    let data := memReadBytes mem inv.dataPtr 17
    let request := (data.drop 1).take 8
    let amount := data.drop 9
    if Asked mem inv quote then
      some (written mem quote.dataPtr (quoteBytes (memReadBytes mem book.keyPtr 32) request (u64ToLeBytes 3) amount))
    else none
  | _ => none

def matcher : VerifyCpiHandler := calleeModel matcherProgram sell

/-! ## The matcher keeps its part -/

theorem length_bytes (mem : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n
  | 0, _ => rfl
  | n + 1, p => congrArg (· + 1) (length_bytes mem n (p + 1))

theorem quote_length (mem : UInt64 → UInt8) (p q : UInt64) : (quoteBytes (memReadBytes mem q 32)
    (((memReadBytes mem p 17).drop 1).take 8) (u64ToLeBytes 3) ((memReadBytes mem p 17).drop 9)).length = 64 := by
  simp only [quoteBytes, List.length_append, List.length_take, List.length_drop, length_bytes]
  rfl

theorem sell_own : OnlyOwnData matcherProgram sell := by
  intro mem inv mem' answered x free
  unfold sell at answered
  split at answered
  · next quote book one =>
    simp only at answered
    split at answered
    · next asked =>
      cases answered
      refine ite_eq_right fun inside => ?_
      rw [quote_length] at inside
      refine free quote (one ▸ List.Mem.head _) asked.2.2.1 asked.2.2.2.1 ⟨inside.1, ?_⟩
      rw [asked.2.2.2.2]
      exact inside.2
    · cases answered
  · cases answered

theorem matcher_policy (pid : Pubkey) : CpiPolicyNested pid matcher :=
  calleeModel_policy sell_own (by decide) (by decide) pid

/-- Reading back what was written. -/
theorem read_written (mem : UInt64 → UInt8) (at_ : UInt64) (bytes : List UInt8)
    (room : at_.toNat + bytes.length < 2 ^ 64) :
    memReadBytes (written mem at_ bytes) at_ bytes.length = bytes := by
  have get : ∀ (n : Nat) (p : UInt64) (f : UInt64 → UInt8) (i : Nat), i < n →
      (memReadBytes f p n)[i]? = some (f (p + UInt64.ofNat i)) := by
    intro n
    induction n with
    | zero => exact fun _ _ i lt => absurd lt (Nat.not_lt_zero i)
    | succ n ih =>
      intro p f i lt
      cases i with
      | zero => simp [memReadBytes]
      | succ i =>
        have step : p + 1 + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
          rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]
          rfl
        exact (ih (p + 1) f i (Nat.lt_of_succ_lt_succ lt)).trans (congrArg (fun q => some (f q)) step)
  refine List.ext_getElem? fun i => ?_
  by_cases lt : i < bytes.length
  · rw [get _ _ _ _ lt]
    have small : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have at_i : (at_ + UInt64.ofNat i).toNat = at_.toNat + i := by
      rw [u64_add_toNat_noWrap (by omega), small]
    unfold written
    rw [at_i, ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem lt]
    rfl
  · rw [List.getElem?_eq_none (by
      rw [length_bytes]
      omega), List.getElem?_eq_none (by omega)]

/-- A 64-bit number read where its bytes are. -/
theorem read_u64 (data : ByteArray) (off : Nat) (v : UInt64)
    (bytes : (List.range 8).map (fun i => byteArrayRead data (off + i)) = u64ToLeBytes v) :
    byteArrayReadU64 data off = v := by
  let mem : UInt64 → UInt8 := fun x => byteArrayRead data (off + x.toNat)
  have same : memReadBytes mem 0 8 = u64ToLeBytes v := bytes
  rw [memReadBytes_8_eq_u64ToLeBytes] at same
  exact u64ToLeBytes_injective same

/-- `Asked` holds when a trade makes the call, and the called program sees the two accounts as they are. -/
theorem shown_asked (d : Call) (owned : d.quote.old.owner = matcherProgram)
    (room : d.quote.old.data.size = 64) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (shown : Presents mem inv matcherProgram (request d) (given d) d.c) :
    ∃ quote book, inv.infos = [quote, book] ∧ Asked mem inv quote ∧
      cpiSnapshot mem quote = CpiAccountSnapshot.of d.quote.old ∧
      memReadBytes mem book.keyPtr 32 = pubkeyToBytes d.book.key := by
  have infos : inv.infos.map (cpiSnapshot mem) =
      [CpiAccountSnapshot.of d.quote.old, CpiAccountSnapshot.of d.book.old] := shown.infos
  obtain ⟨quote, book, two, is, isBook⟩ : ∃ quote book, inv.infos = [quote, book] ∧
      cpiSnapshot mem quote = CpiAccountSnapshot.of d.quote.old ∧
      cpiSnapshot mem book = CpiAccountSnapshot.of d.book.old := by
    match all : inv.infos with
    | [] =>
      rw [all] at infos
      exact absurd (congrArg List.length infos) (by simp)
    | [_] =>
      rw [all] at infos
      exact absurd (congrArg List.length infos) (by simp)
    | [quote, book] =>
      rw [all] at infos
      injection infos with one rest
      injection rest with two _
      exact ⟨quote, book, rfl, one, two⟩
    | _ :: _ :: _ :: _ =>
      rw [all] at infos
      exact absurd (congrArg List.length infos) (by simp)
  have length := congrArg List.length shown.data
  rw [length_bytes] at length
  have len : inv.dataLen = 17 := UInt64.toNat_inj.mp length
  have first := shown.data
  rw [length] at first
  have op : mem inv.dataPtr = 2 := (List.cons.inj first).1
  have mine : memReadBytes mem quote.ownerPtr 32 = pubkeyToBytes matcherProgram :=
    (congrArg CpiAccountSnapshot.owner is).trans (congrArg pubkeyToBytes owned)
  have size : quote.dataLen = 64 := by
    have held := congrArg (fun s : CpiAccountSnapshot => s.data.length) is
    change (memReadBytes mem quote.dataPtr quote.dataLen.toNat).length = d.quote.old.data.data.toList.length at held
    rw [length_bytes, Array.length_toList] at held
    exact UInt64.toNat_inj.mp (held.trans room)
  have writes : cpiMetaAllowsWrite mem inv quote = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 quote
      ((shown.privileges 0 (d.quote.key, true, false) quote rfl (by
        rw [two]
        rfl)).1 rfl)
  exact ⟨quote, book, two, ⟨len, op, writes, mine, size⟩, is, (congrArg CpiAccountSnapshot.key isBook).trans
    (congrArg pubkeyToBytes (HandlerCpiWriteback.acctOrEmpty_key _ _))⟩

/-- The answer to a trade. -/
def answer (d : Call) : List UInt8 :=
  quoteBytes (pubkeyToBytes d.book.key) (u64ToLeBytes d.book.before.requests) (u64ToLeBytes 3)
    (u64ToLeBytes d.maxAmount)

theorem sells (d : Call) (owned : d.quote.old.owner = matcherProgram) (room : d.quote.old.data.size = 64)
    {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (shown : Presents mem inv matcherProgram (request d) (given d) d.c) :
    ∃ quote book, inv.infos = [quote, book] ∧ quote.dataLen = 64 ∧
      cpiSnapshot mem quote = CpiAccountSnapshot.of d.quote.old ∧
      sell mem inv = some (written mem quote.dataPtr (answer d)) := by
  obtain ⟨quote, book, two, asked, is, key⟩ := shown_asked d owned room shown
  have data := shown.data
  rw [asked.1] at data
  refine ⟨quote, book, two, asked.2.2.2.2, is, ?_⟩
  unfold sell
  rw [two]
  simp only
  rw [ite_eq_left asked, key, show memReadBytes mem inv.dataPtr 17 = request d from data]
  rfl

/-- The trades that the matcher serves: with its own quote account, and limits that allow its price. -/
structure Served (d : Call) : Prop where
  program : d.matcher.key = matcherProgram
  owned : d.quote.old.owner = matcherProgram
  live : d.quote.old.lamports ≠ 0
  room : d.quote.old.data.size = 64
  some_ : 0 < d.maxAmount.toNat
  price : 3 ≤ d.maxPrice
  position : d.book.before.position.toNat + d.maxAmount.toNat < 2 ^ 64
  spent : d.book.before.spent.toNat + 3 * d.maxAmount.toNat < 2 ^ 64

/-- **The matcher keeps its part**: it answers every allowed trade that it serves. -/
theorem matcher_answers (d : Call) (runs : d.cpi = matcher) (allowed : Allowed d) (served : Served d) :
    MatcherAnswers d := by
  unfold MatcherAnswers
  rw [runs, served.program]
  refine ⟨calleeModel_accepts sell_own (fun a listed => ?_) (fun mem inv shown => ?_),
    fun c₂ ⟨mem, inv, mem', shown, ran, _, passed⟩ => ?_⟩
  · have quote : d.quote.old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
      rw [served.room]
      decide
    have book : d.book.old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
      rw [allowed.2.2.2.2.2.2.2.1.2.2.1]
      decide
    rcases List.mem_cons.mp listed with rfl | later
    · exact quote
    · obtain rfl := List.mem_singleton.mp later
      exact book
  · obtain ⟨_, _, _, _, _, sold⟩ := sells d served.owned served.room shown
    exact ⟨_, sold⟩
  obtain ⟨quote, book, two, size, is, sold⟩ := sells d served.owned served.room shown
  have left : mem' = written mem quote.dataPtr (answer d) := by
    unfold matcher calleeModel at ran
    rw [ite_eq_left shown.program, sold] at ran
    exact (congrArg Prod.snd ran).symm
  have slot := shown.slots quote (two ▸ List.Mem.head _)
  have high := slot.high
  have low := slot.low
  have length : (answer d).length = 64 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [size, h64] at high
  have dataAt : quote.dataPtr.toNat = quote.lamportsPtr.toNat + 16 := by
    rw [slot.data, u64_add_toNat_noWrap (by omega), h16]
  -- the bytes in front of the data are as before
  have front (x : UInt64) (before : x.toNat < quote.dataPtr.toNat) : mem' x = mem x := by
    rw [left]
    exact ite_eq_right fun inside => by omega
  have lenAt : (quote.lamportsPtr + 8).toNat = quote.lamportsPtr.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), h8]
  have ownerAt : quote.ownerPtr.toNat = quote.lamportsPtr.toNat - 32 := by
    rw [slot.owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h32]
  have word (p : UInt64) (before : p.toNat + 8 ≤ quote.dataPtr.toNat) : memReadU64 mem' p = memReadU64 mem p :=
    SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => front x (by
      have := inside.2
      omega)
  have now := passed 0 (d.quote.key, true, false) quote rfl (by
    rw [two]
    rfl) rfl served.owned (by
      rw [word _ (by omega)]
      exact (shown.lengths quote (two ▸ List.Mem.head _)).symm)
  have lamports : (c₂.acctOrEmpty d.quote.key).lamports = d.quote.old.lamports :=
    (congrArg CpiAccountSnapshot.lamports now).trans
      ((word _ (by omega)).trans (congrArg CpiAccountSnapshot.lamports is))
  have owner : (c₂.acctOrEmpty d.quote.key).owner = matcherProgram := by
    refine pubkeyToBytes_injective ((congrArg CpiAccountSnapshot.owner now).trans
      (Eq.trans ?_ ((congrArg CpiAccountSnapshot.owner is).trans (congrArg pubkeyToBytes served.owned))))
    refine DslPdaExt.memReadBytes_congr 32 fun i lt => front _ ?_
    have small : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), small]
    omega
  have bytes : (c₂.acctOrEmpty d.quote.key).data.data.toList = answer d := by
    refine (congrArg CpiAccountSnapshot.data now).trans ?_
    change memReadBytes mem' quote.dataPtr quote.dataLen.toNat = _
    rw [size, left]
    exact read_written mem quote.dataPtr (answer d) (by omega)
  have holds : (c₂.acctOrEmpty d.quote.key).data = ⟨(answer d).toArray⟩ := by
    rw [← bytes]
  -- so the account holds this quote
  have ours : (Quote.readBytes (c₂.acctOrEmpty d.quote.key).data).book = d.book.key := by
    rw [holds]
    exact congr (congr (congr (congrArg Pubkey.mk (read_u64 _ 8 _ rfl)) (read_u64 _ 16 _ rfl)) (read_u64 _ 24 _ rfl))
      (read_u64 _ 32 _ rfl)
  have request : (Quote.readBytes (c₂.acctOrEmpty d.quote.key).data).request = d.book.before.requests := by
    rw [holds]
    exact read_u64 _ 40 _ rfl
  have price : (Quote.readBytes (c₂.acctOrEmpty d.quote.key).data).price = 3 := by
    rw [holds]
    exact read_u64 _ 48 _ rfl
  have amount : (Quote.readBytes (c₂.acctOrEmpty d.quote.key).data).amount = d.maxAmount := by
    rw [holds]
    exact read_u64 _ 56 _ rfl
  unfold GoodQuote
  simp only [ours, request, price, amount]
  refine ⟨⟨lamports ▸ served.live, owner.trans served.program.symm, ?_, ?_⟩, trivial, trivial, served.some_,
    UInt64.le_refl _, served.price, served.position, served.spent⟩
  · rw [holds]
    rfl
  · rw [holds]
    change (81 : UInt8).toUInt32 ||| ((85 : UInt8).toUInt32 <<< 8) ||| ((79 : UInt8).toUInt32 <<< 16) |||
      ((84 : UInt8).toUInt32 <<< 24) = Quote.marker
    decide

/-- So those trades succeed. -/
theorem served_trades_succeed (d : Call) (runs : d.cpi = matcher) (allowed : Allowed d) (served : Served d) : d.ok :=
  allowedTradesSucceed d allowed (matcher_answers d runs allowed served)

/-! ## One trade -/

private def program : Pubkey := ⟨1, 0, 0, 0⟩
private def bookKey : Pubkey := ⟨11, 0, 0, 0⟩
private def ownerKey : Pubkey := ⟨12, 0, 0, 0⟩
private def quoteKey : Pubkey := ⟨13, 0, 0, 0⟩

/-- The book holds 20, bought for 50 in 7 trades. The quote account is still empty. -/
private def accounts_ : List ChainAcct :=
  [{ key := bookKey, owner := program, lamports := 1,
     data := ⟨([66, 79, 79, 75, 0, 0, 0, 0] ++ pubkeyToBytes matcherProgram ++ pubkeyToBytes ownerKey ++
       u64ToLeBytes 20 ++ u64ToLeBytes 50 ++ u64ToLeBytes 7).toArray⟩ },
   { key := ownerKey, owner := systemProgId, lamports := 1, data := ByteArray.empty },
   { key := quoteKey, owner := matcherProgram, lamports := 1, data := ⟨(List.replicate 64 0).toArray⟩ },
   { key := matcherProgram, owner := ⟨2, 0, 0, 0⟩, lamports := 1, data := ByteArray.empty, executable := true }]

private def chain : Chain :=
  { slot := 100
    accts := fun k => accounts_.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

/-- Buy up to 10, for at most 4 each. -/
def buy : Call :=
  { c := chain, pid := program, sg := [ownerKey], cpi := matcher, linked := [], returns := fun _ _ => none
    ix := ⟨(1 :: (u64ToLeBytes 10 ++ u64ToLeBytes 4)).toArray⟩
    metas := [⟨bookKey, true⟩, ⟨ownerKey, false⟩, ⟨quoteKey, true⟩, ⟨matcherProgram, false⟩]
    enough := by decide
    fits := by
      unfold AgaveTxBounds
      decide +kernel
    opcode := by decide +kernel
    policy := matcher_policy _
    unlinked := unlinked_nil }

/-- **It trades**: 10 more, for 3 each. -/
theorem it_trades : buy.ok ∧ buy.book.after.position = 30 ∧ buy.book.after.spent = 80 ∧
    buy.book.after.requests = 8 := by
  refine ⟨served_trades_succeed buy rfl ?_ ?_, by decide +kernel⟩
  · refine ⟨rfl, ?_, ?_, List.Mem.head _, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · unfold Attempt.Distinct
      decide +kernel
    · decide +kernel
    · change metaIsWritable buy.metas bookKey = true
      decide +kernel
    · change metaIsWritable buy.metas quoteKey = true
      decide +kernel
    all_goals decide +kernel
  · constructor
    all_goals decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.MatcherTrade."

end Examples.MatcherTrade
