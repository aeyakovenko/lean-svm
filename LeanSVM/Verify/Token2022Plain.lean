import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransactionHandlerTransfer

/-!
# A plain `TransferChecked` on Token-2022 (`lean-svm#208`)

`CpiPolicyNested` says nothing of what Token-2022 does, so a promise about amounts needs an assumption of its own. It is
`Token2022PlainTransfer`: what a `TransferChecked` that returned success did, when neither the mint nor the two token
accounts have an extension that changes a transfer. It is about the deployed program and is not proved here.
`token2022CpiHandler_plainTransfer` (`Token2022PlainModel`) proves it for the repository's own model of that program.

`Handler.ran_transfer_token2022` is `Handler.ran_transfer` with the tokens, for a handler whose call went to Token-2022.
To carry the assumption to the steps of a history, use `EntryStepWhere d fun cpi _ => Token2022PlainTransfer cpi`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM CallRecord

/-- A Token-2022 mint without extensions: no transfer fee, no hook, nothing that could pause it. -/
def IsPlainToken2022Mint (a : ChainAcct) : Prop := a.owner = splToken2022ProgId ∧ a.data.size = 82

/-- A Token-2022 account without extensions, or with only `ImmutableOwner` (as the associated token program makes it),
which has no content and which a transfer does not read. -/
def IsPlainToken2022 (a : ChainAcct) : Prop :=
  a.owner = splToken2022ProgId ∧
    (a.data.size = 165 ∨
      a.data.size = 170 ∧ byteArrayRead a.data 165 = Token2022.ACCT_TYPE_ACCOUNT ∧
        byteArrayReadU16 a.data 166 = Token2022.ExtensionType.ImmutableOwner ∧ byteArrayReadU16 a.data 168 = 0)

/-- `k` holds tokens of `mint` in a plain Token-2022 account. -/
def IsPlainToken2022Account (c : Chain) (mint k : Pubkey) : Prop :=
  IsPlainToken2022 (c.acctOrEmpty k) ∧ (c.acctOrEmpty k).splMint = mint

/-- The accounts that `Token2022PlainTransfer` is about: no extension that changes a transfer, and not wrapped SOL. -/
structure PlainToken2022Transfer (c : Chain) (mint src dst : Pubkey) : Prop where
  mintPlain : IsPlainToken2022Mint (c.acctOrEmpty mint)
  source : IsPlainToken2022 (c.acctOrEmpty src)
  destination : IsPlainToken2022 (c.acctOrEmpty dst)
  unwrapped : (c.acctOrEmpty src).splIsNative = 0

/-- The accounts of `TransferChecked`: source and destination writable, the mint read-only, the authority signing. -/
def transferCheckedAccounts (src mint dst auth : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(src, true, false), (mint, false, false), (dst, true, false), (auth, false, true)]

/-- An assumption about the deployed Token-2022 program: if it returned success to a `TransferChecked` between two
different plain accounts of a plain mint, then exactly `amount` tokens moved, and nothing else of the two accounts
changed but what the source says of its delegate. It does not say that a call succeeds. Of any other call it says
nothing: one with another extension, with more accounts, or from an account to itself, which moves nothing. -/
def Token2022PlainTransfer (cpi : VerifyCpiHandler) : Prop :=
  ∀ (c c' : Chain) (src mint dst auth : Pubkey) (amount : UInt64) (decimals : UInt8),
    src ≠ dst → PlainToken2022Transfer c mint src dst →
    AfterCall cpi splToken2022ProgId (transferCheckedData amount decimals) (transferCheckedAccounts src mint dst auth)
      c c' →
    Transferred c c' mint src dst auth amount IsPlainToken2022Account

private theorem transferred_congr {c c₁ c' c'' : Chain} {mint src dst auth : Pubkey} {amount : UInt64}
    (source : c.acctOrEmpty src = c₁.acctOrEmpty src) (destination : c.acctOrEmpty dst = c₁.acctOrEmpty dst)
    (same : ∀ q, c'.accts q = c''.accts q)
    (moved : Transferred c₁ c'' mint src dst auth amount IsPlainToken2022Account) :
    Transferred c c' mint src dst auth amount IsPlainToken2022Account := by
  have eq (q : Pubkey) : c'.acctOrEmpty q = c''.acctOrEmpty q := by
    unfold Chain.acctOrEmpty
    rw [same q]
  obtain ⟨one, two, allowed, left, arrived, srcBytes, byOwner, dstBytes, wrapped, unwrapped⟩ := moved
  unfold IsPlainToken2022Account at one two
  rw [← source] at one allowed left srcBytes byOwner wrapped unwrapped
  rw [← destination] at two arrived dstBytes wrapped unwrapped
  rw [← eq src] at left srcBytes byOwner wrapped
  rw [← eq dst] at arrived dstBytes wrapped unwrapped
  exact ⟨one, two, allowed, left, arrived, srcBytes, byOwner, dstBytes, wrapped, unwrapped⟩

open HandlerContract in
/-- The handler's own writes leave a mint plain: they keep owner and length. -/
private theorem plain_mint_after {c c₁ : Chain} {pid mint : Pubkey} {writes : List (Pubkey × Contract.Words)}
    (wrote : Wrote c c₁ pid writes) (plain : IsPlainToken2022Mint (c.acctOrEmpty mint)) :
    IsPlainToken2022Mint (c₁.acctOrEmpty mint) := by
  by_cases member : mint ∈ writes.map Prod.fst
  · obtain ⟨p, listed, rfl⟩ := List.mem_map.mp member
    unfold Chain.acctOrEmpty at plain ⊢
    cases get : c.accts p.1 with
    | none =>
      rw [get] at plain
      exact absurd plain.1 (show Pubkey.zero ≠ splToken2022ProgId by decide)
    | some a =>
      rw [get] at plain
      rw [wrote.written p listed a get]
      exact ⟨plain.1, ((Contract.words Pubkey.zero p.2).metadata (fun _ => a) Pubkey.zero).2.2.2.trans plain.2⟩
  · rw [wrote.others mint member]
    exact plain

namespace Handler
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The handler's transfer as the called token program saw it, whichever program that is. `before` is the state after
the handler's writes, `done` the one after the call. -/
theorem afterCall_of_transfer {n : Nat} {α β : Type} (spl : SplTransferCall (Fin n) α β)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    {before done : SvmState} {a : α} {r : β}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (low : spl.auth.minStack ≤ before.stackSp.toNat) (high : before.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (priv : before.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : before.callerSlots = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : before.sysvars = c.sysvars)
    (run : spl.run a r (Query.slotCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count)) before =
      .ok () done) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let passed := transferCheckedAccounts (x.key spl.src) (x.key spl.mint) (x.key spl.dst) (x.key spl.authAcct)
    AfterCall before.cpiHandler (x.key spl.tokProg) (transferCheckedData (spl.amount a r) (spl.decimals a)) passed
      (commitIx c ms sg before) (commitIx c ms sg done) ∧
    ∀ key, key ≠ x.key spl.src → key ≠ x.key spl.dst →
      (commitIx c ms sg done).accts key = (commitIx c ms sg before).accts key := by
  intro x passed
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  have full : ∀ i : Fin n, b.nonDup (idx i) = true := fun i =>
    (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ i.isLt
  obtain ⟨made, grown, is, -, w, u, call, slice, mem, rest, stack, wire, step⟩ :=
    spl.recorded b idx full low high run
  have signed := signedCall_of_run step
  have wHigh := stack high
  have bytes : memReadBytes u.mem slice.ptr slice.len.toNat =
      transferCheckedData (spl.amount a r) (spl.decimals a) := by
    have one := grown.symm.trans (cpiCalls_of_step step)
    obtain ⟨-, last⟩ := List.append_inj' one rfl
    have data := is.2.2
    rw [List.singleton_inj.mp last] at data
    change memReadBytes u.mem (call.inv u).dataPtr (call.inv u).dataLen.toNat = _ at data
    rwa [wire.dataPtr, wire.dataLen] at data
  have wPriv : w.callerSlotPrivileges = before.callerSlotPrivileges := by rw [rest]
  have wLens : w.callerSlots = before.callerSlots := by rw [rest]
  have wClock : w.sysvars = before.sysvars := by rw [rest]; rfl
  have wCpi : w.cpiHandler = before.cpiHandler := by rw [rest]
  obtain ⟨mem', shown, accepted, answered, -⟩ := Handler.answered_of_tables bounds idx
    (fun _ _ => DslPdaExt.prefixIndex_injective) n full
    (es := [(spl.src, true, false), (spl.mint, false, false), (spl.dst, true, false), (spl.authAcct, false, true)])
    (prog := spl.tokProg) writable rfl memory lens mem wHigh (wPriv.trans priv) (wLens.trans lens) (wClock.trans clock)
    wire signed bytes
  rw [wire.handler, wCpi] at accepted
  have tables : MemStackOr b.sPre w (dirtyData b dirty) := fun y out =>
    (mem y (Nat.le_of_not_lt fun under => out (Or.inl under))).trans (memory y out)
  have untouched : ∀ key, key ≠ x.key spl.src → key ≠ x.key spl.dst →
      (commitIx c ms sg done).accts key = (commitIx c ms sg before).accts key := by
    intro key src dst
    refine commitIx_agree bounds (fun j hj keyJ nodup y lo hi => ?_) (fun j hj keyJ nodup => ?_)
    · refine (slot_kept_of_tables (b := b) (k := key)
        (entries := [(idx spl.src, true, false), (idx spl.mint, false, false), (idx spl.dst, true, false),
          (idx spl.authAcct, false, true)]) wire signed (fun e member => ?_) tables wHigh
        wire.infosEnd (fun e member yes => ?_) hj keyJ nodup bounds y lo hi).trans (mem y ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        all_goals exact full _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact fun same => src same.symm
        · cases yes
        · exact fun same => dst same.symm
        · cases yes
      · have mine : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
          (serializeTx_slot_info c ms sg ix pid bounds hj nodup).1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
    · exact (len_after_writes b memory hj nodup).trans (by rw [keyJ])
  refine ⟨⟨u.mem, _, mem', shown, accepted, fun key free => ?_, answered⟩, untouched⟩
  unfold Chain.acctOrEmpty
  rw [untouched key (fun same => free false (same ▸ List.mem_cons_self)) fun same =>
    free false (same ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]

/-- `ran_transfer` for a run with the program model `cpi`, with the tokens also where the call went to Token-2022. There
`rule` is what makes them known, and it asks that the accounts were plain before the instruction. `ran_transfer` says
that the authority signed only for SPL Token, and nothing is added here. -/
theorem ran_transfer_token2022 {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spl : SplTransferCall (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (declared : ∀ a slot new p, (h c.slot).after a slot new p = if when_ a slot new then spl.run a new p
      else Pure.pure ())
    {dupErr : UInt64} {calls : List CpiCall} {cpi : VerifyCpiHandler} (rule : Token2022PlainTransfer cpi)
    (bounds : AgaveTxBounds c ms sg ix) (success : RanWith cpi (entry h getClockSlot dupErr) c ms sg ix pid c' calls)
    (distinct : spl.src ≠ spl.dst)
    (clean : ∀ i, (h c.slot).targets i ≠ spl.src ∧ (h c.slot).targets i ≠ spl.dst)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        let writes := List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)
        if when_ v c.slot new then
          spl.programs.allows (x.key spl.tokProg) = true ∧
          (∃ made, calls = [made] ∧ made.Is (x.key spl.tokProg)
            [(x.key spl.src, true, false), (x.key spl.mint, false, false), (x.key spl.dst, true, false),
              (x.key spl.authAcct, false, true)] (transferCheckedData (spl.amount v new) (spl.decimals v))) ∧
          (x.key spl.tokProg = splTokenProgId → spl.auth.AuthOk x sg v ∧
            Transferred c c' (x.key spl.mint) (x.key spl.src) (x.key spl.dst) (x.key spl.authAcct)
              (spl.amount v new) ∧
            WroteBut c c' pid writes [x.key spl.src, x.key spl.dst]) ∧
          (x.key spl.tokProg = splToken2022ProgId →
            PlainToken2022Transfer c (x.key spl.mint) (x.key spl.src) (x.key spl.dst) →
            Transferred c c' (x.key spl.mint) (x.key spl.src) (x.key spl.dst) (x.key spl.authAcct)
              (spl.amount v new) IsPlainToken2022Account ∧
            WroteBut c c' pid writes [x.key spl.src, x.key spl.dst])
        else calls = [] ∧ WroteBut c c' pid writes [] := by
  obtain ⟨count, v, new, saw, sat, read, computed, apart, did⟩ :=
    ran_transfer h safe bound declared bounds success.ranCalling distinct clean fits
  refine ⟨count, v, new, saw, sat, read, computed, apart, ?_⟩
  dsimp only at did ⊢
  split
  · next yes =>
    rw [ite_eq_left yes] at did
    obtain ⟨allowed, call, token⟩ := did
    refine ⟨allowed, call, token, fun program plain => ?_⟩
    obtain ⟨_, v', new', b, before, done, -, -, read', computed', -, at_, memory, low, -, -, -, -, -, privileges, -,
      wrote, stepped, agree, slotKept, -, handler, writes_, lens, is, unique, sys⟩ :=
      Handler.ran_with h safe bound bounds success fits
    obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
    obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
    subst is
    rw [declared, ite_eq_left yes] at stepped
    have minimum : spl.auth.minStack ≤ before.stackSp.toNat := by
      rw [low]
      have : 450 ≤ (STACK_MEM_HI - 40).toNat := by decide
      have : spl.auth.minStack ≤ 449 := by
        unfold SplAuthKind.minStack
        split
        all_goals decide
      omega
    have high : before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [low]
      decide
    obtain ⟨answered, others⟩ := afterCall_of_transfer spl bounds count unique (fun i member => by
      obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
      rw [(at_ _).2]
      exact writes_ j) memory minimum high privileges lens sys stepped
    rw [handler, program] at answered
    have keys : ∀ i j : Fin n, i ≠ j → (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i ≠
        (trailingInputs c ms sg ix pid (prefixIndex n count) n).key j := fun i j other same => by
      have short : ∀ i : Fin n, i.val < ((ms.take n).map TxAccMeta.key).length := fun i => by
        rw [List.length_map, List.length_take, Nat.min_eq_left count]
        exact i.isLt
      have at_ : ∀ i : Fin n, ((ms.take n).map TxAccMeta.key)[i.val]'(short i) =
          (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i := fun i => by
        rw [List.getElem_map, List.getElem_take]
        rfl
      exact other (Fin.ext ((List.Nodup.getElem_inj unique (hi := short i) (hj := short j)).mp
        ((at_ i).trans (same.trans (at_ j).symm))))
    have foreign : ∀ i, (∀ j, (h c.slot).targets j ≠ i) →
        (trailingInputs c ms sg ix pid (prefixIndex n count) n).key i ∉ (List.ofFn fun i =>
          ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key ((h c.slot).targets i),
            ((h c.slot).fields i v' c.slot new').words)).map Prod.fst := fun i free member => by
      obtain ⟨_, listed, same⟩ := List.mem_map.mp member
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp listed
      exact keys _ _ (free j) same
    have source := wrote.others _ (foreign spl.src fun j => (clean j).1)
    have destination := wrote.others _ (foreign spl.dst fun j => (clean j).2)
    have mint : IsPlainToken2022Mint ((commitIx c ms sg before).acctOrEmpty
        ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key spl.mint)) := by
      refine plain_mint_after wrote plain.mintPlain
    refine ⟨transferred_congr source.symm destination.symm agree (rule _ _ _ _ _ _ _ _ (keys _ _ distinct)
      ⟨mint, source ▸ plain.source, destination ▸ plain.destination, source ▸ plain.unwrapped⟩ answered),
      WroteBut.of_agree wrote (fun q free => ?_) slotKept⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact (agree q).trans (others q free.1 free.2)
  · next no =>
    rw [ite_eq_right no] at did
    exact did

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler.ran_transfer_token2022"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler.afterCall_of_transfer"

end Handler

end LeanSVM.Verify
