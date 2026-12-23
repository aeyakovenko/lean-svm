import LeanSVM.Verify.OfferCallProofTest
import LeanSVM.Verify.CalleeWrites

/-!
# One basket order that succeeds

`Works` for the basket order is not empty: here is a chain, a quoter and an instruction for which each of its premises
holds. So the instruction succeeds, and `it_trades` says what the user has afterwards. The user buys 10 of asset 7 and
20 of asset 9, and none of asset 8. The quoter answers every offer with the price 5, whatever it is asked (`quotes`),
and `good` shows that every chain which this call can leave has a good answer.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.WorksTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Example LeanSVM.Verify.OfferCall.Test
open LeanSVM.Verify.PassedWalk (Table)
open LeanSVM.Verify.TypedRecord (store)

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def quoterId : Pubkey := ⟨99, 0, 0, 0⟩
private def portfolio : Pubkey := ⟨10, 0, 0, 0⟩
private def inventory : Pubkey := ⟨11, 0, 0, 0⟩
private def answers : Pubkey := ⟨12, 0, 0, 0⟩
private def user : Pubkey := ⟨13, 0, 0, 0⟩
private def asset (id : UInt64) : Pubkey := ⟨100 + id, 0, 0, 0⟩

/-! ## The quoter -/

/-- The answer to request `number`: the number, then 8 times the price 5. -/
def prices (number : List UInt8) : List UInt8 :=
  number ++ (List.replicate 8 (u64ToLeBytes 5)).flatten

/-- What the quoter asks of a call: a request number, and a writable account of its own of 72 bytes. -/
abbrev Asked (mem : UInt64 → UInt8) (inv : CpiInvocation) (account : CpiAccountInfo) : Prop :=
  16 ≤ inv.dataLen.toNat ∧ cpiMetaAllowsWrite mem inv account = true ∧
    memReadBytes mem account.ownerPtr 32 = pubkeyToBytes quoterId ∧ account.dataLen = 72

/-- What the quoter does: it repeats the request number, the second word of the data, and asks 5 for each unit. -/
def quote : CalleeAnswer := fun mem inv =>
  match inv.infos with
  | [account] =>
    if Asked mem inv account then
      some (overwrite mem account.dataPtr
        (prices (((memReadBytes mem inv.dataPtr inv.dataLen.toNat).drop 8).take 8)))
    else none
  | _ => none

theorem prices_length {number : List UInt8} (eight : number.length = 8) : (prices number).length = 72 := by
  rw [prices, List.length_append, eight]
  rfl

theorem number_length {data : List UInt8} (long : 16 ≤ data.length) : ((data.drop 8).take 8).length = 8 := by
  rw [List.length_take, List.length_drop]
  omega

theorem quote_own : OnlyOwnData quoterId quote := by
  intro mem inv mem' answered x free
  unfold quote at answered
  split at answered
  · next account one =>
    split at answered
    · next asked =>
      cases answered
      refine ite_eq_right fun inside => ?_
      rw [prices_length (number_length (by
        rw [Overwrite.length_bytes]
        exact asked.1))] at inside
      refine free account (one ▸ List.Mem.head _) asked.2.1 asked.2.2.1 ⟨inside.1, ?_⟩
      rw [asked.2.2.2]
      exact inside.2
    · cases answered
  · cases answered

/-- The quoter answers each call with a request number, on its own account of 72 bytes. -/
theorem quotes {c : Chain} {key : Pubkey} {data : List UInt8} (owned : (c.acctOrEmpty key).owner = quoterId)
    (room : (c.acctOrEmpty key).data.size = 72) (long : 16 ≤ data.length) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (shown : Presents mem inv quoterId data [(key, true, false)] c) :
    ∃ account, inv.infos = [account] ∧ account.dataLen = 72 ∧
      cpiSnapshot mem account = CpiAccountSnapshot.of (c.acctOrEmpty key) ∧
      quote mem inv = some (overwrite mem account.dataPtr (prices ((data.drop 8).take 8))) := by
  have infos : inv.infos.map (cpiSnapshot mem) = [CpiAccountSnapshot.of (c.acctOrEmpty key)] := shown.infos
  obtain ⟨account, one, is⟩ := List.map_eq_singleton_iff.mp infos
  have size : account.dataLen = 72 := by
    have held := congrArg (fun s : CpiAccountSnapshot => s.data.length) is
    change (memReadBytes mem account.dataPtr account.dataLen.toNat).length =
      (c.acctOrEmpty key).data.data.toList.length at held
    rw [Overwrite.length_bytes, Array.length_toList] at held
    exact UInt64.toNat_inj.mp (held.trans room)
  have writes : cpiMetaAllowsWrite mem inv account = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 account
      ((shown.privileges 0 (key, true, false) account rfl (by
        rw [one]
        rfl)).1 rfl)
  have length := congrArg List.length shown.data
  rw [Overwrite.length_bytes] at length
  have mine : memReadBytes mem account.ownerPtr 32 = pubkeyToBytes quoterId :=
    (congrArg CpiAccountSnapshot.owner is).trans (congrArg pubkeyToBytes owned)
  refine ⟨account, one, size, is, ?_⟩
  unfold quote
  rw [one]
  simp only
  rw [ite_eq_left ⟨length ▸ long, writes, mine, size⟩, shown.data]

/-- On every chain that the call can leave, the answer account holds these prices, and has the same owner. -/
theorem answered {c c₂ : Chain} {key : Pubkey} {data : List UInt8} (owned : (c.acctOrEmpty key).owner = quoterId)
    (room : (c.acctOrEmpty key).data.size = 72) (long : 16 ≤ data.length)
    (after : AfterCall (calleeModel quoterId quote) quoterId data [(key, true, false)] c c₂) :
    (c₂.acctOrEmpty key).owner = quoterId ∧ (c₂.acctOrEmpty key).data = ⟨(prices ((data.drop 8).take 8)).toArray⟩ := by
  obtain ⟨mem, inv, mem', shown, ran, -, left⟩ := after
  obtain ⟨account, one, size, is, sold⟩ := quotes owned room long shown
  have now : mem' = overwrite mem account.dataPtr (prices ((data.drop 8).take 8)) := by
    unfold calleeModel at ran
    rw [ite_eq_left shown.program, sold] at ran
    exact (congrArg Prod.snd ran).symm
  subst now
  exact (overwritten_account (i := 0) (a := (key, true, false)) shown left rfl (by
    rw [one]
    rfl) rfl owned (by
    rw [size, prices_length (number_length long)]
    rfl) is).2

/-! ## The chain and the instruction -/

/-- A record of a table: used, the asset's id, its account, the units. -/
private def held (id units : UInt64) : List UInt8 :=
  u64ToLeBytes 1 ++ u64ToLeBytes id ++ pubkeyToBytes (asset id) ++ u64ToLeBytes units

private def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

private def portfolioOf (cash : UInt64) (records : List UInt8) : List UInt8 :=
  u64ToLeBytes cash ++ pubkeyToBytes user ++ records

private def inventoryOf (cash seven nine : UInt64) : List UInt8 :=
  u64ToLeBytes cash ++ pubkeyToBytes answers ++ held 7 seven ++ held 9 nine ++ List.replicate 336 0

private def assetOf (id : UInt64) : ChainAcct :=
  { key := asset id, owner := programId, lamports := 1, data := bytes (u64ToLeBytes id ++ u64ToLeBytes 50) }

/-- The user has 1000 and no asset. The quoter has 300 of asset 7 and 300 of asset 9. The last request had number 3. -/
private def accounts : List ChainAcct :=
  [{ key := portfolio, owner := programId, lamports := 1,
     data := bytes (portfolioOf 1000 (List.replicate 448 0)) },
   { key := inventory, owner := programId, lamports := 1,
     data := bytes (inventoryOf 0 300 300) },
   { key := quoterId, owner := ⟨2, 0, 0, 0⟩, lamports := 1, data := ByteArray.empty, executable := true },
   { key := answers, owner := quoterId, lamports := 1, data := bytes (u64ToLeBytes 3 ++ List.replicate 64 0) },
   assetOf 7, assetOf 8, assetOf 9]

private def chain : Chain :=
  { slot := 100
    accts := fun k => accounts.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [⟨portfolio, true⟩, ⟨inventory, true⟩, ⟨quoterId, false⟩, ⟨answers, true⟩, ⟨user, false⟩, ⟨asset 7, true⟩,
    ⟨asset 8, true⟩, ⟨asset 9, true⟩]

/-- 10 of asset 7, 0 of asset 8, 20 of asset 9. -/
private def order : ByteArray := bytes (u64ToLeBytes 10 ++ u64ToLeBytes 0 ++ u64ToLeBytes 20)

private def deployment : Deployment :=
  { progId := programId, entrypoint := entry, isOffCurve := fun _ => False, isProgPda := fun _ => False,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

private theorem count : 5 ≤ metas.length := by decide

/-- What the handler reads on the chain `c`. -/
private abbrev reading (c : Chain) : Query.Inputs (Fin 5) :=
  trailingInputs c metas [user] order programId (prefixIndex 5 count) 5

/-- The value of a calculation that succeeds. -/
private def valueOf {β : Type} (other : β) : Except UInt64 β → β
  | .ok b => b
  | .error _ => other

private theorem ok_of {β : Type} {b : β} : ∀ {r : Except UInt64 β}, r.toOption = some b → r = .ok b
  | .ok _, is => congrArg Except.ok (Option.some.inj is)

private theorem valueOf_ok {β : Type} {other : β} : ∀ {r : Except UInt64 β}, r.toOption.isSome = true →
    r = .ok (valueOf other r)
  | .ok _, _ => rfl

/-- What the handler knows before the call. -/
private def asked : OfferCall.Asked Read UInt64 := valueOf ⟨⟨0, 0, 0⟩, [], 0⟩ (basket.before (reading chain) 100)

private theorem before : basket.before (reading chain) 100 = .ok asked := valueOf_ok (by decide +kernel)

private def data : List UInt8 := (basket.callData asked 100).data.toList

/-- The answer to request number 4. -/
private def answer : ByteArray := bytes (prices (u64ToLeBytes 4))

/-! ## What the handler writes

The steps after the call, one by one, with the tables written out. -/

/-- `store`, on a list of bytes. -/
private def storeIn (l : List UInt8) (o : Nat) (v : UInt64) : List UInt8 := l.take o ++ u64ToLeBytes v ++ l.drop (o + 8)

private theorem storeIn_length {l : List UInt8} {o : Nat} {v : UInt64} (fit : o + 8 ≤ l.length) :
    (storeIn l o v).length = l.length := by
  have eight : (u64ToLeBytes v).length = 8 := rfl
  rw [storeIn, List.length_append, List.length_append, List.length_take, List.length_drop, eight]
  omega

private theorem store_bytes {l : List UInt8} {o : Nat} {v : UInt64} (fit : o + 8 ≤ l.length) :
    store (bytes l) o v = bytes (storeIn l o v) := by
  have eight : (u64ToLeBytes v).length = 8 := rfl
  refine ByteArray.ext (Array.ext ?_ fun i lt _ => ?_)
  · change (Array.ofFn _).size = _
    rw [Array.size_ofFn]
    change l.length = (l.take o ++ u64ToLeBytes v ++ l.drop (o + 8)).length
    rw [List.length_append, List.length_append, List.length_take, List.length_drop, eight]
    omega
  · have small : i < l.length := by
      have := lt
      change i < (Array.ofFn _).size at this
      rwa [Array.size_ofFn] at this
    refine (Array.getElem_ofFn (f := fun i : Fin (bytes l).size => if o ≤ i.val then
      (u64ToLeBytes v)[i.val - o]?.getD (bytes l).data[i.val] else (bytes l).data[i.val]) _).trans ?_
    change (if o ≤ i then (u64ToLeBytes v)[i - o]?.getD l[i] else l[i]) =
      (l.take o ++ u64ToLeBytes v ++ l.drop (o + 8))[i]'(by
        rw [List.length_append, List.length_append, List.length_take, List.length_drop, eight]
        omega)
    simp only [List.append_assoc]
    by_cases first : i < o
    · rw [ite_eq_right (by omega), List.getElem_append_left (by
        rw [List.length_take]
        omega), List.getElem_take]
    · have at_ : (l.take o).length = o := by
        rw [List.length_take]
        omega
      rw [ite_eq_left (by omega), List.getElem_append_right (by omega)]
      simp only [at_]
      by_cases second : i - o < 8
      · rw [List.getElem_append_left (by omega), List.getElem?_eq_getElem (by omega)]
        rfl
      · rw [List.getElem_append_right (by omega), List.getElem?_eq_none (by omega), List.getElem_drop]
        change l[i] = _
        congr 1
        omega

private theorem set_bytes (l : List UInt8) (o : Nat) (v : UInt8) : (bytes l).set! o v = bytes (l.set o v) :=
  ByteArray.ext (Array.toList_inj.mp (by
    change (l.toArray.setIfInBounds o v).toList = l.set o v
    rw [Array.toList_setIfInBounds]))

/-- `put` of one word. -/
private theorem put_bytes {l l' : List UInt8} {a : Nat} {off v : UInt64} (fit : a + off.toNat + 8 ≤ l.length)
    (small : off.toNat + a < 2 ^ 64) (is : storeIn l (a + off.toNat) v = l') :
    put (bytes l) a (.put off v .nil) = bytes l' := by
  rw [put_one _ _ _ _ small, store_bytes fit, is]

/-- `place` of a market that has a record. -/
private theorem place_there {t : Table 5} {d : ByteArray} {id : UInt64} {key : Pubkey} {j : Nat}
    (is : basket.find t d id key = .ok (some j)) : basket.place t d id key = .ok (j, d) := by
  unfold place
  rw [is]
  rfl

/-- `place` of a market that has none: a new record in the user's table. -/
private theorem place_new {l l' : List UInt8} {id : UInt64} {key : Pubkey} {j : Nat} (long : l.length = 488)
    (lt : j < 8) (none_ : basket.find (holdings 0) (bytes l) id key = .ok none)
    (free : ((List.range 8).find? fun j => !inUse (holdings 0) (bytes l) j) = some j)
    (is : storeIn (storeIn (storeIn (storeIn (storeIn (l.set (40 + j * 56) 1) (48 + j * 56) id) (56 + j * 56) key.w0)
      (64 + j * 56) key.w1) (72 + j * 56) key.w2) (80 + j * 56) key.w3 = l') :
    basket.place (holdings 0) (bytes l) id key = .ok (j, bytes l') := by
  have at_ : recAt (holdings 0) j = 40 + j * 56 := rfl
  have size : (bytes l).size = 488 := long
  have new := new_record (d := bytes l) (ProofTest.tableFits 0 (.inl rfl)).shape (a := recAt (holdings 0) j)
    ⟨by
      rw [at_, size]
      change 40 + j * 56 + 56 ≤ 488
      omega, by
      rw [size]
      decide⟩ id key
  have made : newRecord (holdings 0) (bytes l) (recAt (holdings 0) j) id key = bytes l' := by
    unfold newRecord
    rw [at_, set_bytes]
    change store (store (store (store (store (bytes (l.set (40 + j * 56 + 0) 1)) (40 + j * 56 + 8) id)
      (40 + j * 56 + 16) key.w0) (40 + j * 56 + (16 + 8)) key.w1) (40 + j * 56 + (16 + 16)) key.w2)
      (40 + j * 56 + (16 + 24)) key.w3 = _
    rw [show 40 + j * 56 + 8 = 48 + j * 56 by omega, show 40 + j * 56 + 16 = 56 + j * 56 by omega,
      show 40 + j * 56 + (16 + 8) = 64 + j * 56 by omega, show 40 + j * 56 + (16 + 16) = 72 + j * 56 by omega,
      show 40 + j * 56 + (16 + 24) = 80 + j * 56 by omega, Nat.add_zero]
    have l0 : (l.set (40 + j * 56) 1).length = 488 := by rw [List.length_set, long]
    have grow {l : List UInt8} {o : Nat} {v : UInt64} (long : l.length = 488) (fit : o + 8 ≤ 488) :
        (storeIn l o v).length = 488 := (storeIn_length (long ▸ fit)).trans long
    have l1 := grow (o := 48 + j * 56) (v := id) l0 (by omega)
    have l2 := grow (o := 56 + j * 56) (v := key.w0) l1 (by omega)
    have l3 := grow (o := 64 + j * 56) (v := key.w1) l2 (by omega)
    have l4 := grow (o := 72 + j * 56) (v := key.w2) l3 (by omega)
    rw [store_bytes (by omega), store_bytes (by omega), store_bytes (by omega), store_bytes (by omega),
      store_bytes (by omega), is]
  unfold place
  rw [none_]
  change (match (List.range 8).find? fun j => !inUse (holdings 0) (bytes l) j with
    | none => _
    | some j => _) = _
  rw [free]
  exact congrArg (fun d => Except.ok (j, d)) (new.trans made)

/-- One bought asset, with the price 5. -/
private theorem bought {x y : Query.Inputs (Fin 5)} {d : Done UInt64} {e : TrailEntry} {i j k : Nat}
    {t m t' m' : ByteArray}
    {units mine theirs : UInt64} {v : Bought} (wants : basket.legOf x i = units) (some_ : units ≠ 0)
    (price : byteArrayReadU64 ((y.acct 3).data.extract (8 + d.used * 8) (8 + d.used * 8 + 8)) 0 = 5)
    (pt : basket.place (holdings 0) d.taker (basket.idOf e) e.key = .ok (j, t))
    (pm : basket.place (holdings 1) d.maker (basket.idOf e) e.key = .ok (k, m))
    (has : byteArrayReadU64 (record (holdings 0) t j) 48 = mine)
    (stock : byteArrayReadU64 (record (holdings 1) m k) 48 = theirs)
    (step : (perAsset.step d.state () units 5 0 mine theirs).eval = .ok v)
    (wt : put t (recAt (holdings 0) j) (.put 48 v.userUnits .nil) = t')
    (wm : put m (recAt (holdings 1) k) (.put 48 v.quoterUnits .nil) = m') :
    basket.stepOne x y () d (e, i) = .ok ⟨t', m', d.markets ++ [(e.key, e.acct.data)], d.used + 1, v.spent⟩ := by
  subst wt wm has stock wants
  have traded : basket.traded x i = true := bne_iff_ne.mpr some_
  unfold OfferCall.stepOne
  simp only [traded, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change (basket.place (holdings 0) d.taker (basket.idOf e) e.key >>= fun r =>
    basket.place (holdings 1) d.maker (basket.idOf e) e.key >>= fun q => _) = _
  rw [pt, pm]
  change ((perAsset.step d.state () (basket.legOf x i)
    (byteArrayReadU64 ((y.acct 3).data.extract (8 + d.used * 8) (8 + d.used * 8 + 8)) 0) 0
    (byteArrayReadU64 (record (holdings 0) t j) 48) (byteArrayReadU64 (record (holdings 1) m k) 48)).eval >>=
      fun v => _) = _
  rw [price, step]
  rfl

private theorem step_ok {spent units mine theirs : UInt64} {v : Bought}
    (is : ((perAsset.step spent () units 5 0 mine theirs).eval.toOption.map fun v =>
      (v.spent, v.userUnits, v.quoterUnits)) = some (v.spent, v.userUnits, v.quoterUnits)) :
    (perAsset.step spent () units 5 0 mine theirs).eval = .ok v := by
  cases ran : (perAsset.step spent () units 5 0 mine theirs).eval with
  | error e =>
    rw [ran] at is
    cases is
  | ok w =>
    rw [ran] at is
    obtain ⟨_, _, _⟩ := v
    obtain ⟨_, _, _⟩ := w
    cases is
    rfl

/-- The user has 1000 and pays 150. -/
private theorem check_ok (number : UInt64) :
    (atEnd.check 150 ⟨1000, 0, number⟩ () [] []).eval = .ok ⟨850, 150⟩ := by
  have same : atEnd.check 150 ⟨1000, 0, number⟩ () [] [] = atEnd.check 150 ⟨1000, 0, 0⟩ () [] [] := rfl
  rw [same]
  have is : ((atEnd.check 150 ⟨1000, 0, 0⟩ () [] []).eval.toOption.map fun v => (v.user, v.quoter)) =
      some (850, 150) := by decide +kernel
  cases ran : (atEnd.check 150 ⟨1000, 0, 0⟩ () [] []).eval with
  | error e =>
    rw [ran] at is
    cases is
  | ok w =>
    rw [ran] at is
    obtain ⟨_, _⟩ := w
    cases is
    rfl

/-- An asset of which 0 is bought. -/
private theorem skipped {x y : Query.Inputs (Fin 5)} {d : Done UInt64} {e : TrailEntry} {i : Nat}
    (wants : basket.legOf x i = 0) : basket.stepOne x y () d (e, i) = .ok d := by
  have idle : basket.traded x i = false := by
    unfold OfferCall.traded
    rw [wants]
    rfl
  unfold OfferCall.stepOne
  simp only [idle, Bool.not_false, ↓reduceIte]
  rfl

/-- The entry of an asset, as the handler reads it. -/
private def entryOf (id : UInt64) : TrailEntry := ⟨asset id, assetOf id, true, false, false⟩

private theorem rest_is : (reading chain).rest.zipIdx = [(entryOf 7, 0), (entryOf 8, 1), (entryOf 9, 2)] := by rfl


/-- The tables after both purchases: each unit costs 5. -/
private def portfolioAfter : List UInt8 := portfolioOf 850 (held 7 10 ++ held 9 20 ++ List.replicate 336 0)
private def inventoryAfter : List UInt8 := inventoryOf 150 290 280

/-- What the handler writes: the assets stay as they are, the tables change. -/
private def written : List (Pubkey × ByteArray) :=
  [(asset 7, (assetOf 7).data), (asset 9, (assetOf 9).data), (portfolio, bytes portfolioAfter),
    (inventory, bytes inventoryAfter)]

private theorem three_steps {β δ : Type} {f : δ → β → Except UInt64 δ} {a b c : β} {d₀ d₁ d₂ : δ}
    (first : f d₀ a = .ok d₁)
    (second : f d₁ b = .ok d₁) (third : f d₁ c = .ok d₂) : [a, b, c].foldlM f d₀ = .ok d₂ := by
  rw [List.foldlM_cons, first]
  change (f d₁ b >>= fun d => [c].foldlM f d) = _
  rw [second]
  change (f d₁ c >>= fun d => [].foldlM f d) = _
  rw [third]
  rfl

private theorem after_of {x y : Query.Inputs (Fin 5)} {b : OfferCall.Asked Read UInt64} {d : Done UInt64} {v : Cash}
    {t m : ByteArray}
    (steps : x.rest.zipIdx.foldlM (basket.stepOne x y ()) ⟨(x.acct 0).data, (x.acct 1).data, [], 0, b.state⟩ = .ok d)
    (check : (atEnd.check d.state b.read () [] []).eval = .ok v) (pays : put d.taker 0 (.put 0 v.user .nil) = t)
    (earns : put d.maker 0 (.put 0 v.quoter .nil) = m) :
    basket.after x y b () = .ok (d.markets ++ [(x.key 0, t), (x.key 1, m)]) := by
  subst pays earns
  have last : Rep.finishModel basket b.read () d =
      .ok (put d.taker 0 (.put 0 v.user .nil), put d.maker 0 (.put 0 v.quoter .nil)) := by
    change ((atEnd.check d.state b.read () [] []).eval >>= fun v => _) = _
    rw [check]
    rfl
  rw [Join.after_eq]
  change (x.rest.zipIdx.foldlM (basket.stepOne x y ()) ⟨(x.acct 0).data, (x.acct 1).data, [], 0, b.state⟩ >>=
    fun d => _) = _
  rw [steps]
  change (Rep.finishModel basket b.read () d >>= fun t => _) = _
  rw [last]
  rfl

/-! The tables after 0, 1 and 2 purchases. `p1` and `p3`: the new record is there, without units. -/

private def p0 : List UInt8 := portfolioOf 1000 (List.replicate 448 0)
private def p1 : List UInt8 := portfolioOf 1000 (held 7 0 ++ List.replicate 392 0)
private def p2 : List UInt8 := portfolioOf 1000 (held 7 10 ++ List.replicate 392 0)
private def p3 : List UInt8 := portfolioOf 1000 (held 7 10 ++ held 9 0 ++ List.replicate 336 0)
private def p4 : List UInt8 := portfolioOf 1000 (held 7 10 ++ held 9 20 ++ List.replicate 336 0)
private def i0 : List UInt8 := inventoryOf 0 300 300
private def i1 : List UInt8 := inventoryOf 0 290 300
private def i2 : List UInt8 := inventoryOf 0 290 280

private theorem p1_new : basket.place (holdings 0) (bytes p0) (basket.idOf (entryOf 7)) (asset 7) = .ok (0, bytes p1) :=
  place_new (by decide +kernel) (by decide) (ok_of (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem p3_new : basket.place (holdings 0) (bytes p2) (basket.idOf (entryOf 9)) (asset 9) = .ok (1, bytes p3) :=
  place_new (by decide +kernel) (by decide) (ok_of (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem i0_there : basket.place (holdings 1) (bytes i0) (basket.idOf (entryOf 7)) (asset 7) =
    .ok (0, bytes i0) :=
  place_there (ok_of (by decide +kernel))
private theorem i1_there : basket.place (holdings 1) (bytes i1) (basket.idOf (entryOf 9)) (asset 9) =
    .ok (1, bytes i1) :=
  place_there (ok_of (by decide +kernel))
private theorem p2_is : put (bytes p1) (recAt (holdings 0) 0) (.put 48 10 .nil) = bytes p2 :=
  put_bytes (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4_is : put (bytes p3) (recAt (holdings 0) 1) (.put 48 20 .nil) = bytes p4 :=
  put_bytes (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem i1_is : put (bytes i0) (recAt (holdings 1) 0) (.put 48 290 .nil) = bytes i1 :=
  put_bytes (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem i2_is : put (bytes i1) (recAt (holdings 1) 1) (.put 48 280 .nil) = bytes i2 :=
  put_bytes (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pays : put (bytes p4) 0 (.put 0 850 .nil) = bytes portfolioAfter :=
  put_bytes (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem earns : put (bytes i2) 0 (.put 0 150 .nil) = bytes inventoryAfter :=
  put_bytes (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem units_read : byteArrayReadU64 (record (holdings 0) (bytes p1) 0) 48 = 0 ∧
    byteArrayReadU64 (record (holdings 0) (bytes p3) 1) 48 = 0 ∧
    byteArrayReadU64 (record (holdings 1) (bytes i0) 0) 48 = 300 ∧
    byteArrayReadU64 (record (holdings 1) (bytes i1) 1) 48 = 300 := by decide +kernel
private theorem legs : basket.legOf (reading chain) 0 = 10 ∧ basket.legOf (reading chain) 1 = 0 ∧
    basket.legOf (reading chain) 2 = 20 := by decide +kernel
private theorem price_is : byteArrayReadU64 (answer.extract 8 16) 0 = 5 ∧
    byteArrayReadU64 (answer.extract 16 24) 0 = 5 := by decide +kernel
private theorem step7 : (perAsset.step 0 () 10 5 0 0 300).eval = .ok ⟨50, 10, 290⟩ := step_ok (by decide +kernel)
private theorem step9 : (perAsset.step 50 () 20 5 0 0 300).eval = .ok ⟨150, 20, 280⟩ := step_ok (by decide +kernel)

private def d0 : Done UInt64 := ⟨bytes p0, bytes i0, [], 0, 0⟩
private def d1 : Done UInt64 := ⟨bytes p2, bytes i1, [(asset 7, (assetOf 7).data)], 1, 50⟩
private def d2 : Done UInt64 := ⟨bytes p4, bytes i2, [(asset 7, (assetOf 7).data), (asset 9, (assetOf 9).data)], 2, 150⟩

private theorem buys7 {y : Query.Inputs (Fin 5)} (is : (y.acct 3).data = answer) :
    basket.stepOne (reading chain) y () d0 (entryOf 7, 0) = .ok d1 :=
  bought (d := d0) (e := entryOf 7) legs.1 (by decide) (is ▸ price_is.1) p1_new i0_there units_read.1 units_read.2.2.1
    step7 p2_is i1_is

private theorem buys9 {y : Query.Inputs (Fin 5)} (is : (y.acct 3).data = answer) :
    basket.stepOne (reading chain) y () d1 (entryOf 9, 2) = .ok d2 :=
  bought (d := d1) (e := entryOf 9) legs.2.2 (by decide) (is ▸ price_is.2) p3_new i1_there units_read.2.1
    units_read.2.2.2 step9 p4_is i2_is

private theorem user_before : ((reading chain).acct 0).data = bytes p0 := rfl
private theorem quoter_before : ((reading chain).acct 1).data = bytes i0 := rfl
private theorem written_is : d2.markets ++
    [((reading chain).key 0, bytes portfolioAfter), ((reading chain).key 1, bytes inventoryAfter)] = written := rfl

/-- With this answer in the quoter's account the rest succeeds. -/
private theorem after_ok {y : Query.Inputs (Fin 5)} (is : (y.acct 3).data = answer) (b : OfferCall.Asked Read UInt64)
    (cash : b.read.cash = 1000) (other : b.read.quoterCash = 0) (state : b.state = 0) :
    basket.after (reading chain) y b () = .ok written := by
  have done := after_of (x := reading chain) (y := y) (b := b) (d := d2) (v := ⟨850, 150⟩)
    (by
      rw [user_before, quoter_before, state, rest_is]
      exact three_steps (buys7 is) (skipped legs.2.1) (buys9 is))
    (by
      obtain ⟨⟨_, _, number⟩, _, _⟩ := b
      cases cash
      cases other
      exact check_ok number) pays earns
  exact done.trans (congrArg Except.ok written_is)

/-- The header of the answer is read if the quoter owns the account and the number is the next one. -/
private theorem read_ok {y : Query.Inputs (Fin 5)} {a : Read} (owner : (y.acct 3).owner = y.key 2)
    (number : byteArrayReadU64 (y.acct 3).data 0 = a.seq + 1) : (basket.asks.answer a).eval y = .ok () := by
  refine query_bind.mpr ⟨true, congrArg Except.ok (decide_eq_true owner), query_bind.mpr ⟨(), rfl, ?_⟩⟩
  refine query_bind.mpr ⟨a.seq + 1, congrArg Except.ok number, ?_⟩
  change (if (a.seq + 1 == a.seq + 1) = true then Except.ok () else _) = _
  exact ite_eq_left (beq_self_eq_true _)

private theorem sat_ok {y : Query.Inputs (Fin 5)} (writable : y.writable 3 = true)
    (size : (y.acct 3).data.size = 72) : ∀ p ∈ basket.asks.answerSpecs, p.2.Sat y p.1 := fun p listed => by
  obtain rfl := List.mem_singleton.mp listed
  refine ⟨fun _ => writable, fun no => (nomatch no), trivial, fun _ => ?_, fun _ _ no => (nomatch no),
    fun _ _ no => (nomatch no), fun no => (nomatch no), fun _ no => (nomatch no)⟩
  rw [size]
  decide

private theorem number_is : (data.drop 8).take 8 = u64ToLeBytes 4 := by decide +kernel
private theorem data_long : 16 ≤ data.length := by decide +kernel
private theorem quoter_owns : (chain.acctOrEmpty answers).owner = quoterId := by decide +kernel
private theorem answers_size : (chain.acctOrEmpty answers).data.size = 72 := by decide +kernel
private theorem answer_size : answer.size = 72 := by decide +kernel
private theorem answer_number : byteArrayReadU64 answer 0 = asked.read.seq + 1 := by decide +kernel
private theorem cash_is : asked.read.cash = 1000 ∧ asked.read.quoterCash = 0 ∧ asked.state = 0 := by decide +kernel
private theorem answers_writable : metaIsWritable metas answers = true := by decide +kernel

private theorem portfolio_written : (portfolio, bytes portfolioAfter) ∈ written :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

attribute [local irreducible] asked data answer written chain

/-- Each chain that the call can leave has a good answer, and the handler then writes the same. -/
private theorem good {c₂ : Chain}
    (after : AfterCall (calleeModel quoterId quote) quoterId data [(answers, true, false)] chain c₂) :
    (∀ p ∈ basket.asks.answerSpecs, p.2.Sat (reading c₂) p.1) ∧
      (basket.asks.answer asked.read).eval (reading c₂) = .ok () ∧
      basket.after (reading chain) (reading c₂) asked () = .ok written := by
  obtain ⟨owner, holds⟩ := answered quoter_owns answers_size data_long after
  rw [number_is] at holds
  have dataIs : ((reading c₂).acct 3).data = answer := holds.trans (by
    unfold answer
    rfl)
  refine ⟨sat_ok answers_writable (dataIs ▸ answer_size), read_ok owner (dataIs ▸ answer_number), ?_⟩
  exact after_ok dataIs asked cash_is.1 cash_is.2.1 cash_is.2.2

private theorem bounds : AgaveTxBounds chain metas [user] order := by
  unfold AgaveTxBounds
  decide +kernel

private theorem accepts :
    Accepts (calleeModel quoterId quote) quoterId data [(answers, true, false)] chain := by
  refine calleeModel_accepts quote_own (fun a listed => ?_) fun mem inv shown => ?_
  · obtain rfl := List.mem_singleton.mp listed
    rw [answers_size]
    decide
  · obtain ⟨_, _, _, _, sold⟩ := quotes quoter_owns answers_size data_long shown
    exact ⟨_, sold⟩

private theorem program_is : (reading chain).key basket.asks.program = quoterId := by decide +kernel
private theorem accounts_are : basket.callAccounts (reading chain) = [(answers, true, false)] := by decide +kernel
private theorem data_is : (basket.callData asked 100).data.toList = data := by
  unfold data
  rfl
private theorem slot_is : chain.slot = 100 := by
  unfold chain
  rfl
private theorem not_executable : ∀ a ∈ basket.asks.accounts, a.2 = true →
    (reading chain).writable a.1 = true ∧ ((reading chain).acct a.1).executable = false := by decide +kernel

/-- The instruction succeeds. -/
theorem succeeds : ∃ c' calls, EntryStep deployment chain (.ours metas [user] order calls) c' ∧
    RanWith (calleeModel quoterId quote) entry chain metas [user] order programId c' calls := by
  refine ProofTest.works chain metas [user] order deployment (calleeModel quoterId quote) [] (fun _ _ => none)
    (calleeModel_policy quote_own (by decide) (by decide) _) unlinked_nil rfl (fun _ _ => Or.inl ⟨trivial, not_false⟩)
    bounds count (by decide +kernel) (Nat.zero_le _) asked ?_ ?_ not_executable ?_ ?_
  · rw [slot_is]
    exact before
  · exact program_is ▸ (by decide)
  · rw [slot_is, data_is, show deployment.progId = programId from rfl, program_is, accounts_are]
    exact accepts
  · intro c₂ after
    rw [slot_is, data_is, show deployment.progId = programId from rfl, program_is, accounts_are] at after
    obtain ⟨sat, read, done⟩ := good after
    exact ⟨sat, (), written, read, done⟩

private theorem portfolio_there : (chain.accts portfolio).isSome = true := by decide +kernel
private theorem portfolio_not_passed : ∀ signer, (portfolio, true, signer) ∉ [(answers, true, false)] := by decide

/-- **It trades**: the instruction succeeds, and the user has paid 150 and holds 10 of asset 7 and 20 of asset 9. -/
theorem it_trades : ∃ c' calls a, EntryStep deployment chain (.ours metas [user] order calls) c' ∧
    c'.accts portfolio = some a ∧ a.data = bytes portfolioAfter := by
  obtain ⟨c', calls, step, ran⟩ := succeeds
  obtain ⟨_, b, c₂, g, out, first, -, -, after, kept, -, -, -, last, replied⟩ :=
    ProofTest.ran chain c' metas [user] order programId calls _ bounds (by decide) ran
  rw [slot_is] at first after
  obtain rfl : asked = b := Except.ok.inj (before.symm.trans first)
  rw [data_is, program_is, accounts_are] at after
  obtain rfl : written = out := Except.ok.inj ((good after).2.2.symm.trans last)
  obtain ⟨old, there⟩ := Option.isSome_iff_exists.mp portfolio_there
  have same := kept portfolio old (fun passed => by
    obtain ⟨a, listed, is⟩ := List.mem_map.mp passed
    obtain ⟨listed, writable⟩ := List.mem_filter.mp listed
    refine portfolio_not_passed false (accounts_are ▸ List.mem_map.mpr ⟨a, listed, ?_⟩)
    rw [← is, writable]) there
  exact ⟨c', calls, _, step, replied.written (portfolio, bytes portfolioAfter) portfolio_written old same, rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.WorksTest."

end LeanSVM.Verify.OfferCall.WorksTest
