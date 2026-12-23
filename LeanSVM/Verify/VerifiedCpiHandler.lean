import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.QueryClose
import LeanSVM.Verify.HandlerCpiForwarded

/-!
Anchor-like `VerifiedHandler` Proving DSL (Layer 2):
1. Bidirectional `Contract` combinators (`guardContract`, `ofExcept`, `Exact`).
2. Arbitrary-word-list committed readback (`mem_writeWords_eq_words`, `slot_committed_of_writeWords`).
3. `VerifiedCpiHandler2` (wrapping `Query.CpiUpdate2`) with `bounded`, `safe`, existential-free
   `backward_ok`/`backward_ok_prefix`, `protects_local`/`protects_cpi`, `exact_local`/`exact_cpi`,
   `verify_local_prefix`, and generic `cpi_compose_*` extractors (`cpi_compose_prefix`,
   `cpi_compose_forwarded`, `cpi_compose_words2_spl`, `cpi_compose_handler`, `cpi_checked_result`).
4. `VerifiedCloseHandler` (wrapping `Query.Close`) with `bounded`, `safe`, existential-free
   `backward_ok`/`backward_ok_prefix`, `protects`, `nonTarget_unchanged`, `exact`,
   `outcome_reclaimed`, `verify_prefix`/`verify_prefix_noClock`, and `checked_result`.
5. Declarative SPL `TransferChecked` CPI combinator (`SplAuthKind`, `SplTransferCall`,
   `splAfter`, `childScope`, `contract`, `contract_foreign`) with generic `VerifiedCpiHandler2`
   post-CPI extractors (`spl_after_post`, `backward_spl_ok_prefix`, `spl_after_req`,
   `cpi_compose_spl`, `protects_spl`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.VerifiedCpiHandler

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame CheckedDispatch
open LeanSVM.Verify.VerifiedHandler HandlerCpiWriteback HandlerCpiForwarded
open LeanSVM.Verify.CpiInvokeAuto CpiCommitAuto CpiSlotEffect CpiCallerTransport
open LeanSVM.AccountView (dataPtr)

/-! ### 1. Bidirectional `Contract` Combinators (`guardContract`, `ofExcept`, `Exact`) -/

/-- Guard a `Contract` with a boolean precondition (`cond = false` unconditionally disables). -/
def guardContract (cond : Bool) (body : Contract) : Contract := .seq (.require cond) body

/-- Build a bidirectional `Contract` from an `Except`: `.error _` disables via `.require false`. -/
def ofExcept {ε α : Type} (res : Except ε α) (body : α → Contract) : Contract :=
  match res with | .error _ => .require false | .ok a => body a

/-- Exact bidirectional enablement specification: `a.Enabled pda s db` holds iff `P` holds. -/
def Exact (a : Contract) (P : Prop) (pda : Pubkey → Pubkey → Prop) (s : Scope) (db : AccountDb) : Prop :=
  a.Enabled pda s db ↔ P

section ContractCombinators
variable {ε α : Type} {a b : Contract} {P Q : Prop} {pda : Pubkey → Pubkey → Prop}
  {s child : Scope} {db : AccountDb} {owner pid : Pubkey}

theorem guardContract_enabled (cond : Bool) (body : Contract) :
    (guardContract cond body).Enabled pda s db ↔ cond = true ∧ body.Enabled pda s db := Iff.rfl
theorem guardContract_foreign (cond : Bool) (body : Contract) (hNe : pid ≠ owner)
    (hBody : body.Foreign owner pid) : (guardContract cond body).Foreign owner pid := ⟨hNe, hBody⟩
theorem ofExcept_enabled (res : Except ε α) (body : α → Contract) :
    (ofExcept res body).Enabled pda s db ↔ ∃ a, res = .ok a ∧ (body a).Enabled pda s db := by
  cases res with | error _ => simp [ofExcept, Contract.Enabled] | ok _ => simp [ofExcept]
theorem ofExcept_foreign (res : Except ε α) (body : α → Contract) (hNe : pid ≠ owner)
    (hBody : ∀ v, res = .ok v → (body v).Foreign owner pid) : (ofExcept res body).Foreign owner pid := by
  cases hR : res with | error _ => exact hNe | ok v => exact hBody v hR
theorem Exact.of_guard (cond : Bool) (body : Contract) (hBody : cond = true → body.Enabled pda s db) :
    Exact (guardContract cond body) (cond = true) pda s db := ⟨fun h => h.1, fun hc => ⟨hc, hBody hc⟩⟩
theorem Exact.of_except (res : Except ε α) (body : α → Contract)
    (hBody : ∀ v, res = .ok v → (body v).Enabled pda s db) :
    Exact (ofExcept res body) (res.isOk = true) pda s db := by
  cases res with
  | error _ => simp [Exact, ofExcept, Contract.Enabled, Except.isOk, Except.toBool]
  | ok v => simpa [Exact, ofExcept, Except.isOk, Except.toBool] using hBody v rfl
theorem Exact.of_seq (ha : Exact a P pda s db) (hb : P → Exact b Q pda s (a.apply db)) :
    Exact (.seq a b) (P ∧ Q) pda s db :=
  ⟨fun ⟨h1, h2⟩ => ⟨ha.mp h1, (hb (ha.mp h1)).mp h2⟩, fun ⟨hp, hq⟩ => ⟨ha.mpr hp, (hb hp).mpr hq⟩⟩
theorem Exact.of_invoke (hb : Exact b Q pda child db) :
    Exact (.invoke child b) (s.grants child pda ∧ Q) pda s db :=
  ⟨fun ⟨hg, hq⟩ => ⟨hg, hb.mp hq⟩, fun ⟨hg, hq⟩ => ⟨hg, hb.mpr hq⟩⟩
/-- Extract full bidirectional semantics from `Exact` + `Contract.Outcome`. -/
theorem Exact.outcome_iff {c : Chain} {ok : Bool} {next : Pubkey → Option ChainAcct}
    (hEx : Exact a P pda s c.acctOrEmpty) (hOut : a.Outcome pda s c ok next) :
    (ok = true ↔ P) ∧ (ok = false ↔ ¬ P) ∧ (¬ P → next = c.accts) ∧ (P → next = a.commit s c) := by
  have hOk : ok = true ↔ P := hOut.1.trans hEx
  have hErr : ok = false ↔ ¬ P := by
    cases ok
    · exact ⟨fun _ hp => Bool.noConfusion (hOk.mpr hp), fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h, fun hnp => False.elim (hnp (hOk.mp rfl))⟩
  exact ⟨hOk, hErr, fun hnp => by simpa [hErr.mpr hnp] using hOut.2,
    fun hp => by simpa [hOk.mpr hp] using hOut.2⟩
private theorem exact_of_enabled_iff {r : Except ε α}
    (h : a.Enabled pda s db ↔ ∃ v, r = .ok v) : Exact a (r.isOk = true) pda s db :=
  h.trans (by cases r with | error _ => simp [Except.isOk, Except.toBool] | ok _ => simp [Except.isOk, Except.toBool])
theorem Exact.of_verifiedHandler {ι β : Type} {len : UInt64} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (h : VerifiedHandler ι len α β) (safe : h.toUpdate.Safe)
    (index : ι → Fin ms.length) (slot : UInt64) :
    let x := Query.inputs c ms sg ix pid index
    Exact (h.model x slot) ((h.toUpdate.eval x slot).isOk = true) (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
  exact_of_enabled_iff (h.toUpdate.enabled safe index slot)
theorem Exact.of_verifiedHandler2 {ι β : Type} {len : UInt64} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (h : VerifiedHandler2 ι len α β) (safe : h.toUpdate2.Safe)
    (index : ι → Fin ms.length) (slot : UInt64) :
    let x := Query.inputs c ms sg ix pid index
    Exact (h.model x slot) ((h.toUpdate2.eval x slot).isOk = true) (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
  exact_of_enabled_iff (h.toUpdate2.enabled safe index slot)
/-- Execute a `SvmStep Unit` against chain `c`, committing writable accounts on `.ok` and rolling back on `.err`. -/
def commitStep (c : Chain) (s : Scope) (r : SvmStep Unit) : Chain :=
  match r with | .ok () t => commitTx c s.metas s.signers t | .err _ _ => c
/-- Lift ANY `Contract.Validates` (including linked-CPI initial states) directly to `Contract.Outcome`. -/
theorem outcome_of_validates {c : Chain} {r : SvmStep Unit} (v : a.Validates pda s c r) :
    a.Outcome pda s c (Contract.succeeded r) (commitStep c s r).accts := by
  cases v with
  | ok en bytes => exact ⟨iff_of_true rfl en, Contract.commit_eq bytes⟩
  | err h => exact ⟨iff_of_false Bool.false_ne_true h, rfl⟩

end ContractCombinators

/-! ### 2. Arbitrary-Word-List Committed Readback & Forwarded Route Predicates -/

private theorem mem_writeU64_patch_byte {s : SvmState} {dp o v : UInt64} {ba : ByteArray}
    (hNW : dp.toNat + ba.size ≤ 2 ^ 64) (hFit : o.toNat + 8 ≤ ba.size)
    (hPre : ∀ off, off < ba.size → s.mem (dp + UInt64.ofNat off) = byteArrayRead ba off) :
    ∀ off, off < (patch ba o.toNat (u64ToLeBytes v)).size →
      (s.writeU64 (dp + o) v).mem (dp + UInt64.ofNat off) =
        byteArrayRead (patch ba o.toNat (u64ToLeBytes v)) off := by
  have hBase : (dp + o).toNat = dp.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  have hOut : ∀ j, j < ba.size → j < o.toNat ∨ o.toNat + 8 ≤ j →
      (s.writeU64 (dp + o) v).mem (dp + UInt64.ofNat j) = byteArrayRead ba j := fun j hj hJ => by
    have hL : (dp + UInt64.ofNat j).toNat = dp.toNat + j := by
      have hJ' : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), hJ']
    exact (mem_writeU64_outside_span s (dp + o) _ v (by omega) fun hIn => by
      have : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan at hIn
      omega).trans (hPre j hj)
  have hRB := readByteArray_patch_one hNW (SvmState.readU64_writeU64_same s (dp + o) v) hOut
  intro off hoff
  rw [patch_size] at hoff
  have hlt : off < (readByteArray (s.writeU64 (dp + o) v) dp ba.size).size := by
    simpa only [readByteArray, ByteArray.size, Array.size_ofFn] using hoff
  have hL : byteArrayRead (readByteArray (s.writeU64 (dp + o) v) dp ba.size) off =
      (s.writeU64 (dp + o) v).mem (dp + UInt64.ofNat off) := by
    rw [byteArrayRead, dite_eq_left hlt]
    exact Array.getElem_ofFn _
  exact hL.symm.trans (congrArg (fun b => byteArrayRead b off) hRB)

/-- Exact byte-by-byte equivalence between `Contract.writeWords` and `Contract.words`. -/
theorem mem_writeWords_eq_words {s : SvmState} {dp : Ptr} {k : Pubkey} {db : AccountDb}
    (fs : Contract.Words) (hNW : dp.toNat + (db k).data.size ≤ 2 ^ 64)
    (hFit : Contract.Fits (db k).data.size fs)
    (hPre : ∀ off, off < (db k).data.size → s.mem (dp + UInt64.ofNat off) = byteArrayRead (db k).data off) :
    ∀ off, off < (db k).data.size →
      (Contract.writeWords dp s fs).mem (dp + UInt64.ofNat off) =
        byteArrayRead ((Contract.words k fs).apply db k).data off := by
  induction fs generalizing s db with
  | nil => exact hPre
  | cons f rest ih =>
    let db' : AccountDb := (Contract.store k f.1.toNat (u64ToLeBytes f.2)).apply db
    have hData' : (db' k).data = patch (db k).data f.1.toNat (u64ToLeBytes f.2) := by simp [db', Contract.apply]
    have hSz' : (db' k).data.size = (db k).data.size := by rw [hData', patch_size]
    exact fun off hoff => ih (s := s.writeU64 (dp + f.1) f.2) (db := db') (hSz'.symm ▸ hNW)
      (hSz'.symm ▸ fun g hg => hFit g (List.mem_cons_of_mem f hg))
      (hData'.symm ▸ mem_writeU64_patch_byte hNW (hFit f List.mem_cons_self) hPre) off (hSz'.symm ▸ hoff)

/-- Reconstruct a committed CPI slot after an arbitrary `Contract.writeWords` batch on `calSlot`. -/
theorem slot_committed_of_writeWords {cs post tCal : SvmState} {key : Pubkey}
    {slot calSlot : AccountView} {db : AccountDb} {len : UInt64} {fs : Contract.Words}
    (cSlot : CommittedSlot post tCal key slot calSlot (db key) len)
    (hCalNW : (dataPtr calSlot).toNat + (db key).data.size ≤ 2 ^ 64)
    (hFit : Contract.Fits (db key).data.size fs)
    (hCsMem : ∀ off, off < (db key).data.size →
      cs.mem (dataPtr calSlot + UInt64.ofNat off) = byteArrayRead (db key).data off)
    (hTCal : tCal.mem = (Contract.writeWords (dataPtr calSlot) cs fs).mem) :
    readChainAcctFromSlot post key slot (db key).executable = (Contract.words key fs).apply db key := by
  have hMeta := (Contract.words key fs).metadata db key
  have hLam := Contract.words_lamports key fs db key
  have hData : readByteArray post (dataPtr slot) len.toNat = ((Contract.words key fs).apply db key).data :=
    readByteArray_eq_of_bytes (hMeta.2.2.2.trans cSlot.size) fun off hoff =>
      (cSlot.data off hoff).trans (hTCal ▸ mem_writeWords_eq_words fs hCalNW hFit hCsMem off (cSlot.size.symm ▸ hoff))
  simp only [readChainAcctFromSlot, AccountView.ownerPtr, cSlot.lamports, cSlot.dataLen, cSlot.owner, hData]
  have hKey := cSlot.keyEq
  cases hA : (Contract.words key fs).apply db key with
  | mk k own lam dat exe =>
    simp only [hA] at hMeta hLam
    simp only [ChainAcct.mk.injEq]
    exact ⟨(hMeta.1.trans hKey).symm, hMeta.2.1.symm, hLam.symm, trivial, hMeta.2.2.1.symm⟩

/-- Every non-duplicate caller slot not forwarded as writable in `route` is read-only in `child`. -/
abbrev ChildRoUnforwarded {n m : Nat} (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (child : Scope) (route : Fin m → Fin n × UInt8 × UInt8) : Prop :=
  ∀ q (hq : q < ms.length), ((txAccSpecs c ms sg)[q]'(txAccSpecs_length c ms sg ▸ hq)).isDup = false →
    (∀ j : Fin m, (route j).2.1 ≠ 0 → q ≠ (route j).1.val) →
    metaIsWritable child.metas ((ms)[q]'hq).key = false

section FwdPredicates
variable {n m : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {S : StrictInput.Prefix n c ms sg ix pid} {hLen : n ≤ ms.length} {route : Fin m → Fin n × UInt8 × UInt8}
  {aLoc : Contract} {mid vSt uSt tSt post cs tCal : SvmState} {call : CpiCallArgs}
  {prog : AccountView} {cpiIx : ByteSlice} {reserve : Nat} {ixLen : UInt64}

abbrev FwdCalleeNonDup
    (F : ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen)
    (j : Fin m) : Prop :=
  ((cpiCalleeAccSpecs uSt.mem (call.inv uSt))[j.val]'(by
    obtain ⟨res', _⟩ := F.ordered
    rw [cpiCalleeAccSpecs_length res', expectedCpiInfosList_length]
    simp [routeViews])).isDup = false

/-- Bundled writable-slot writeback obligation for a callee `VerifiedHandler` over `ForwardedCpi`. -/
def CalleeHandlerSlots
    (F : ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen)
    (target : Fin m) (cFs : Contract.Words) : Prop :=
  let cSpecs := cpiCalleeAccSpecs uSt.mem (call.inv uSt)
  ∀ j : Fin m, (route j).2.1 ≠ 0 →
    ∃ lenJ : UInt64, FwdCalleeNonDup F j ∧
      (aLoc.apply c.acctOrEmpty (routeKey hLen route j)).data.size = lenJ.toNat ∧
      lenJ ≤ MAX_ACCOUNT_DATA_LEN ∧
      AccountImage cs (accPtr ACC_MEM_LO cSpecs j.val) (aLoc.apply c.acctOrEmpty (routeKey hLen route j)) ∧
      (j = target → (dataPtr (accPtr ACC_MEM_LO cSpecs j.val)).toNat + lenJ.toNat ≤ 2 ^ 64 ∧
        tCal.mem = (Contract.writeWords (dataPtr (accPtr ACC_MEM_LO cSpecs j.val)) cs cFs).mem) ∧
      (j ≠ target → ∀ off, off < lenJ.toNat →
        tCal.mem (dataPtr (accPtr ACC_MEM_LO cSpecs j.val) + UInt64.ofNat off) =
          cs.mem (dataPtr (accPtr ACC_MEM_LO cSpecs j.val) + UInt64.ofNat off))

/-- Bundled forwarded writable-slot writeback obligation for an arbitrary callee `body : Contract`. -/
def FwdWritableSlots
    (F : ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen)
    (body : Contract) : Prop :=
  ∀ j : Fin m, (route j).2.1 ≠ 0 → metaIsWritable ms (routeKey hLen route j) = true →
    (∀ lenJ : UInt64, FwdCalleeNonDup F j →
      (aLoc.apply c.acctOrEmpty (routeKey hLen route j)).data.size = lenJ.toNat →
      lenJ ≤ MAX_ACCOUNT_DATA_LEN →
      AccountImage cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs uSt.mem (call.inv uSt)) j.val)
        (aLoc.apply c.acctOrEmpty (routeKey hLen route j)) →
      CommittedSlot post tCal (routeKey hLen route j) (S.slots.slotPtr (route j).1.val)
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs uSt.mem (call.inv uSt)) j.val)
        (aLoc.apply c.acctOrEmpty (routeKey hLen route j)) lenJ) →
    readChainAcctFromSlot post (routeKey hLen route j) (S.slots.slotPtr (route j).1.val)
      (c.acctOrEmpty (routeKey hLen route j)).executable =
      body.apply (aLoc.apply c.acctOrEmpty) (routeKey hLen route j)

/-- Existential witness bundle for a forwarded committed-mode CPI step on `afterStep`. -/
def FwdStep (S : StrictInput.Prefix n c ms sg ix pid) (hLen : n ≤ ms.length)
    (route : Fin m → Fin n × UInt8 × UInt8) (aLoc : Contract) (mid : SvmState)
    (afterStep : SvmState → SvmStep Unit)
    (P : ∀ {post vSt uSt tSt cs tCal : SvmState} {call : CpiCallArgs} {prog : AccountView}
      {cpiIx : ByteSlice} {reserve : Nat} {ixLen : UInt64},
      ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen → Prop) : Prop :=
  ∃ (post vSt uSt tSt cs tCal : SvmState) (call : CpiCallArgs) (prog : AccountView)
    (cpiIx : ByteSlice) (reserve : Nat) (ixLen : UInt64)
    (F : ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen),
    afterStep mid = .ok () post ∧ P F

/-- Contract for the 2-account word-patch + SPL Token transfer callee pattern. -/
abbrev words2SplBody (c : Chain) (hLen : n ≤ ms.length) (route : Fin m → Fin n × UInt8 × UInt8)
    (aLoc : Contract) (j1 j2 jSrc jDst : Fin m) (o1a v1a o1b v1b o2 v2 amt : UInt64) : Contract :=
  .seq (.words (routeKey hLen route j1) [(o1a, v1a), (o1b, v1b)])
    (.seq (.words (routeKey hLen route j2) [(o2, v2)])
      (.splTransfer (aLoc.apply c.acctOrEmpty) (routeKey hLen route jSrc) (routeKey hLen route jDst) amt))

end FwdPredicates

/-! ### 3. Layer-2 `VerifiedCpiHandler2` (Backed by `Query.CpiUpdate2`) -/

/-- Anchor-like declarative 2-target handler with an effectful post-local-write continuation `after`. -/
structure VerifiedCpiHandler2 (ι : Type) (len : UInt64) (α β : Type) where
  first    : ι
  second   : ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Scalar β
  fields₁  : α → UInt64 → β → LeanSVM.Writes
  fields₂  : α → UInt64 → β → LeanSVM.Writes
  after    : α → UInt64 → β → Query.Cursor ι → SolanaM Unit

namespace VerifiedCpiHandler2
variable {ι α β : Type} {len : UInt64} (h : VerifiedCpiHandler2 ι len α β)
@[inline] def toCpiUpdate2 : Query.CpiUpdate2 ι len α β :=
  ⟨h.first, h.second, guardedRead h.specs h.errAlias h.distinct h.read, h.compute, h.fields₁, h.fields₂, h.after⟩
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := h.toCpiUpdate2.run clock p
def eval (x : Query.Inputs ι) (slot : UInt64) :
    Except UInt64 (α × β × Contract.Words × Contract.Words) := h.toCpiUpdate2.eval x slot
def localModel (x : Query.Inputs ι) (slot : UInt64) : Contract := h.toCpiUpdate2.localModel x slot
def cpiModel (x : Query.Inputs ι) (slot : UInt64) (child : Scope) (body : Contract) : Contract :=
  .seq (h.localModel x slot) (.invoke child body)
@[inline] def entry {n : Nat} (h : VerifiedCpiHandler2 (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.toCpiUpdate2.Bounded := guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead
theorem safe {spec₁ spec₂ : AccountSpec ι}
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hMem₁ : (h.first, spec₁) ∈ h.specs) (hWr₁ : spec₁.writable = true) (hOwn₁ : spec₁.owner = .program)
    (hMem₂ : (h.second, spec₂) ∈ h.specs) (hWr₂ : spec₂.writable = true) (hOwn₂ : spec₂.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits spec₁.minSize.toNat (h.fields₁ a slot b).words ∧
      Contract.Fits spec₂.minSize.toNat (h.fields₂ a slot b).words) : h.toCpiUpdate2.Safe := by
  intro x slot a b fs₁ fs₂ hOk
  obtain ⟨hIx, hFull, hComp, rfl, rfl⟩ := (Query.CpiUpdate2.eval_ok ..).mp hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  have hSat₁ := hSatAll (h.first, spec₁) hMem₁
  have hSat₂ := hSatAll (h.second, spec₂) hMem₂
  obtain ⟨hFit₁, hFit₂⟩ := hFields x a slot b hIx hSatAll hDistAll hReadOk hComp
  exact ⟨hDist.elim (fun hm => hDistAll _ hm) (fun hm => (hDistAll _ hm).symm),
    hSat₁.writable hWr₁, by simpa [hOwn₁, toCpiUpdate2] using hSat₁.owner, hSat₁.fitsWords hFit₁,
    hSat₂.writable hWr₂, by simpa [hOwn₂, toCpiUpdate2] using hSat₂.owner, hSat₂.fitsWords hFit₂⟩
/-- Existential-free backward post-specification pinning specs, reads, compute, and `h.after`. -/
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (cur : Query.Cursor ι) (w post : SvmState) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
    | .error _ => False
    | .ok b =>
      h.after a slot b cur (Contract.writeWords (dataPtr (cur.slot h.second))
        (Contract.writeWords (dataPtr (cur.slot h.first)) w (h.fields₁ a slot b).words)
        (h.fields₂ a slot b).words) = .ok () post
theorem backward_ok (bound : h.toCpiUpdate2.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) : h.PostSpec x slot cur w post := by
  have hPerf := h.toCpiUpdate2.performs bound packet reads time
  cases hEv : h.toCpiUpdate2.eval x slot with
  | error _ =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [show h.toCpiUpdate2.run clock cur s = .ok () post from hOk] at hErr
    cases hErr
  | ok r =>
    obtain ⟨a, b, fs₁, fs₂⟩ := r
    rw [hEv] at hPerf
    obtain ⟨hIx, hFull, hComp, hFs₁, hFs₂⟩ := (h.toCpiUpdate2.eval_ok x slot a b fs₁ fs₂).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toCpiUpdate2.run clock cur s = .ok () post from hOk] at hPerf
    refine ⟨hIx, hSat, hDist, ?_⟩
    dsimp only [toCpiUpdate2] at hComp hFs₁ hFs₂ hPerf
    simp only [hRead, hComp]
    simpa [hFs₁, hFs₂] using wordStores_ok_tail (wordStores_ok_tail hPerf.symm)

section FrameAndExact
variable {c : Chain} {s child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
  {ok : Bool} {result : Pubkey → Option ChainAcct} {owner k : Pubkey}
theorem protects_local (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.localModel x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := step.protects (h.toCpiUpdate2.localModel_foreign x slot other) live
theorem protects_cpi (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.cpiModel x slot child body).Outcome pda s c ok result)
    (otherLocal : s.program ≠ owner) (otherBody : body.Foreign owner child.program)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  step.protects ⟨h.toCpiUpdate2.localModel_foreign x slot otherLocal, otherBody⟩ live
theorem nonTarget_local_unchanged (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.localModel x slot).Outcome pda s c ok result)
    (ne₁ : k ≠ x.key h.first) (ne₂ : k ≠ x.key h.second)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  refine outcome_unchanged_of_apply_eq step ?_ live
  unfold localModel Query.CpiUpdate2.localModel
  cases h.toCpiUpdate2.eval x slot with
  | error => rfl
  | ok r =>
    simp only [Query.CpiUpdate2.localContract, Contract.apply, toCpiUpdate2]
    rw [Query.Update2.words_other (x.key h.second) k r.2.2.2 _ ne₂,
      Query.Update2.words_other (x.key h.first) k r.2.2.1 _ ne₁]
theorem exact_local {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : h.toCpiUpdate2.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := Query.inputs c ms sg ix pid index
    Exact (h.localModel x slot) ((h.eval x slot).isOk = true) pda ⟨pid, ms, sg⟩ c.acctOrEmpty :=
  exact_of_enabled_iff (h.toCpiUpdate2.localModel_enabled safe index slot)
theorem exact_cpi {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {Q : Prop}
    (safe : h.toCpiUpdate2.Safe) (index : ι → Fin ms.length) (slot : UInt64)
    (hBody : (h.eval (Query.inputs c ms sg ix pid index) slot).isOk = true →
      Exact body Q pda child ((h.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty)) :
    let x := Query.inputs c ms sg ix pid index
    Exact (h.cpiModel x slot child body)
      ((h.eval x slot).isOk = true ∧ (⟨pid, ms, sg⟩ : Scope).grants child pda ∧ Q)
      pda ⟨pid, ms, sg⟩ c.acctOrEmpty :=
  Exact.of_seq (h.exact_local safe index slot) fun hOk => Exact.of_invoke (hBody hOk)
end FrameAndExact

section PrefixCompose
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n m : Nat}
  (h : VerifiedCpiHandler2 (Fin n) len α β)
local notation "pIn " hL:max => Query.inputs c ms sg ix pid (prefixIndex n hL)
local notation "pCur " b:max hL:max => Query.slotCursor b (prefixIndex n hL)
/-- Shared CPI-success precondition: whenever `h.after` returns `.ok`, `child` is granted and enabled. -/
abbrev AfterReq (S : StrictInput.Prefix n c ms sg ix pid) (hLen : n ≤ ms.length) (slot : UInt64)
    (w : SvmState) (child : Scope) (body : Contract) (pda : Pubkey → Pubkey → Prop) : Prop :=
  ∀ v res fs₁ fs₂ t, h.eval (pIn hLen) slot = .ok (v, res, fs₁, fs₂) →
    h.after v slot res (pCur S.slots hLen) (h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂) = .ok () t →
    (⟨pid, ms, sg⟩ : Scope).grants child pda ∧
      body.Enabled pda child ((h.localModel (pIn hLen) slot).apply c.acctOrEmpty)
theorem backward_ok_prefix (bound : h.toCpiUpdate2.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (dupErr : UInt64) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock st = .ok slot w) (hOk : h.entry clock dupErr ACC_MEM_LO st = .ok () post) :
    h.PostSpec (pIn hLen) slot (pCur b hLen) w post := by
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem n dupErr b hLen hNd hMem)] at hOk
  exact h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b (prefixIndex n hLen) hNd (Query.Update.memStackOr_of_mem_eq hMem) hIx) time hOk
private theorem entry_route_prefix (S : StrictInput.Prefix n c ms sg ix pid)
    {st : SvmState} (hMem : st.mem = S.slots.sPre.mem) (dupErr : UInt64) (hLen : n ≤ ms.length)
    (clock : SolanaM UInt64) :
    h.entry clock dupErr ACC_MEM_LO st = h.toCpiUpdate2.run clock (pCur S.slots hLen) st := by
  dsimp only [entry, run]
  rw [bind_ok (parsePrefixStrict_valid_mem n dupErr S.slots hLen (fun j => S.full _ j.isLt) hMem)]
/-- Local no-CPI branch (`payout = 0`) validation on `StrictInput.Prefix n` from any `st` matching `sPre.mem`. -/
theorem verify_local_prefix (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (dupErr slot : UInt64) (hLen : n ≤ ms.length) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (after_mem : ∀ v res fs₁ fs₂, h.eval (pIn hLen) slot = .ok (v, res, fs₁, fs₂) →
      let mid := h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂
      ∃ t, h.after v slot res (pCur S.slots hLen) mid = .ok () t ∧ t.mem = mid.mem) :
    (h.localModel (pIn hLen) slot).Validates (fun _ _ => False)
      ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO st) :=
  h.toCpiUpdate2.verify_local_state safe bound S.slots (prefixIndex n hLen)
    (fun j => S.full _ j.isLt) hMem slot time (h.entry_route_prefix S hMem dupErr hLen clock) after_mem
/-- Generic two-program CPI composition lifting `Query.CpiUpdate2.verify_cpi_state` onto `h.entry`
    for any initial state `st` matching `S.slots.sPre.mem` (including linked-CPI states). -/
theorem cpi_compose_prefix (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (dupErr slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState} {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w) (after_req : h.AfterReq S hLen slot w child body pda)
    (after_ok : ∀ v res fs₁ fs₂, h.eval (pIn hLen) slot = .ok (v, res, fs₁, fs₂) →
      (⟨pid, ms, sg⟩ : Scope).grants child pda →
      body.Enabled pda child ((h.localModel (pIn hLen) slot).apply c.acctOrEmpty) →
      let mid := h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂
      ∃ t, h.after v slot res (pCur S.slots hLen) mid = .ok () t ∧
        Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ child (h.localModel (pIn hLen) slot) body mid t) :
    (h.cpiModel (pIn hLen) slot child body).Validates pda ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO st) :=
  h.toCpiUpdate2.verify_cpi_state safe bound S.slots (prefixIndex n hLen)
    (fun j => S.full _ j.isLt) hMem slot time (h.entry_route_prefix S hMem dupErr hLen clock) after_req after_ok
/-- Forwarded-CPI composition wiring `verify_cpi_state` directly through `CpiWriteback.of_forwarded`. -/
theorem cpi_compose_forwarded (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (dupErr slot : UInt64) (hLen : n ≤ ms.length) (route : Fin m → Fin n × UInt8 × UInt8)
    {clock : SolanaM UInt64} {w : SvmState} {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hChildRo : ChildRoUnforwarded c ms sg child route) (after_req : h.AfterReq S hLen slot w child body pda)
    (after_fwd : ∀ v res fs₁ fs₂, h.eval (pIn hLen) slot = .ok (v, res, fs₁, fs₂) →
      let aLoc := h.localModel (pIn hLen) slot
      (⟨pid, ms, sg⟩ : Scope).grants child pda → body.Enabled pda child (aLoc.apply c.acctOrEmpty) →
      FwdStep S hLen route aLoc (h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂)
        (h.after v slot res (pCur S.slots hLen)) (fun F => FwdWritableSlots F body)) :
    (h.cpiModel (pIn hLen) slot child body).Validates pda ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO st) := by
  refine h.cpi_compose_prefix safe bound S hMem dupErr slot hLen time after_req fun v res fs₁ fs₂ hEv hGr hEn => ?_
  obtain ⟨post, _, _, _, _, _, _, _, _, _, _, F, hAfter, hWr⟩ := after_fwd v res fs₁ fs₂ hEv hGr hEn
  exact ⟨post, hAfter, CpiWriteback.of_forwarded F hChildRo hWr⟩
/-- One-call composition for the 2-account word-patch + SPL Token transfer callee pattern. -/
theorem cpi_compose_words2_spl (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (dupErr slot : UInt64) (hLen : n ≤ ms.length) (route : Fin m → Fin n × UInt8 × UInt8)
    (j1 j2 jSrc jDst : Fin m) (len1 len2 lenSrc lenDst o1a v1a o1b v1b o2 v2 amt : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {child : Scope} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w) (hChildRo : ChildRoUnforwarded c ms sg child route)
    (after_req : h.AfterReq S hLen slot w child
      (words2SplBody c hLen route (h.localModel (pIn hLen) slot) j1 j2 jSrc jDst o1a v1a o1b v1b o2 v2 amt) pda)
    (after_w2s : ∀ v res fs₁ fs₂, h.eval (pIn hLen) slot = .ok (v, res, fs₁, fs₂) →
      let aLoc := h.localModel (pIn hLen) slot
      let bodyC := words2SplBody c hLen route aLoc j1 j2 jSrc jDst o1a v1a o1b v1b o2 v2 amt
      (⟨pid, ms, sg⟩ : Scope).grants child pda → bodyC.Enabled pda child (aLoc.apply c.acctOrEmpty) →
      FwdStep S hLen route aLoc (h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂)
        (h.after v slot res (pCur S.slots hLen)) (fun {_ _ uSt _ cs tCal call _ _ _ _} F =>
          (∀ j : Fin m, FwdCalleeNonDup F j) ∧
          ∃ stg : SvmState, Words2SplCallee c hLen route aLoc cs stg tCal
            (cpiCalleeAccSpecs uSt.mem (call.inv uSt))
            j1 j2 jSrc jDst len1 len2 lenSrc lenDst o1a v1a o1b v1b o2 v2 amt)) :
    (h.cpiModel (pIn hLen) slot child
      (words2SplBody c hLen route (h.localModel (pIn hLen) slot)
        j1 j2 jSrc jDst o1a v1a o1b v1b o2 v2 amt)).Validates pda
      ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO st) := by
  refine h.cpi_compose_prefix safe bound S hMem dupErr slot hLen time after_req fun v res fs₁ fs₂ hEv hGr hEn => ?_
  obtain ⟨post, _, _, _, _, _, _, _, _, _, _, F, hAfter, hNdAll, _, hW⟩ := after_w2s v res fs₁ fs₂ hEv hGr hEn
  exact ⟨post, hAfter, CpiWriteback.of_forwarded_words2_spl F hChildRo hNdAll hW⟩
/-- Direct caller-`VerifiedCpiHandler2` -> callee-`VerifiedHandler` composition for arbitrary
    word lists over any linked-CPI state `st` matching `S.slots.sPre.mem`. -/
theorem cpi_compose_handler {cLen : UInt64} {cα cβ : Type}
    (callee : VerifiedHandler (Fin m) cLen cα cβ)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded) (calleeSafe : callee.toUpdate.Safe)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (dupErr slot cSlot : UInt64) (hLen : n ≤ ms.length) (route : Fin m → Fin n × UInt8 × UInt8)
    {clock : SolanaM UInt64} {w : SvmState} {child : Scope} {cx : Query.Inputs (Fin m)}
    {pda : Pubkey → Pubkey → Prop} (time : TxExecState (fun _ => False) clock st slot w)
    (hCxKey : ∀ j : Fin m, cx.key j = routeKey hLen route j)
    (hCxAcct : ∀ j : Fin m, cx.acct j = (h.localModel (pIn hLen) slot).apply c.acctOrEmpty (routeKey hLen route j))
    (hChildRo : ChildRoUnforwarded c ms sg child route)
    (after_req : h.AfterReq S hLen slot w child (callee.model cx cSlot) pda)
    (after_callee : ∀ v res fs₁ fs₂ cFs, h.eval (pIn hLen) slot = .ok (v, res, fs₁, fs₂) →
      callee.toUpdate.eval cx cSlot = .ok cFs →
      let aLoc := h.localModel (pIn hLen) slot
      (⟨pid, ms, sg⟩ : Scope).grants child pda → (callee.model cx cSlot).Enabled pda child (aLoc.apply c.acctOrEmpty) →
      FwdStep S hLen route aLoc (h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂)
        (h.after v slot res (pCur S.slots hLen)) (fun F => CalleeHandlerSlots F callee.target cFs)) :
    (h.cpiModel (pIn hLen) slot child (callee.model cx cSlot)).Validates pda
      ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO st) := by
  refine h.cpi_compose_forwarded safe bound S hMem dupErr slot hLen route time hChildRo after_req
    fun v res fs₁ fs₂ hEv hGr hEn => ?_
  cases hCEv : callee.toUpdate.eval cx cSlot with
  | error _ =>
    exfalso
    simp only [VerifiedHandler.model, Query.Update.model] at hEn
    rw [hCEv] at hEn
    exact Bool.noConfusion hEn
  | ok cFs =>
    obtain ⟨post, vSt, uSt, tSt, cs, tCal, call, prog, cpiIx, reserve, ixLen, F, hAfter, hSlots⟩ :=
      after_callee v res fs₁ fs₂ cFs hEv hCEv hGr hEn
    refine ⟨post, vSt, uSt, tSt, cs, tCal, call, prog, cpiIx, reserve, ixLen, F, hAfter, fun j hW _ mkCom => ?_⟩
    obtain ⟨lenJ, hNdJ, hSzJ, hMaxJ, hImgJ, hTgt, hOther⟩ := hSlots j hW
    have hCom := mkCom lenJ hNdJ hSzJ hMaxJ hImgJ
    let aLoc := h.localModel (pIn hLen) slot
    rw [(aLoc.metadata c.acctOrEmpty (routeKey hLen route j)).2.2.1.symm]
    by_cases hEq : j = callee.target
    · subst hEq
      obtain ⟨hNW, hTCal⟩ := hTgt rfl
      have hFit : Contract.Fits (aLoc.apply c.acctOrEmpty (routeKey hLen route callee.target)).data.size cFs :=
        hCxAcct callee.target ▸ (calleeSafe cx cSlot cFs hCEv).2.2
      refine (slot_committed_of_writeWords hCom (hSzJ.symm ▸ hNW) hFit
        (fun off hoff => (hImgJ.data hSzJ off (hSzJ ▸ hoff)).symm) hTCal).trans ?_
      simp only [VerifiedHandler.model, Query.Update.model, VerifiedHandler.toUpdate] at hCEv ⊢
      rw [hCEv, hCxKey callee.target]
      rfl
    · have hKeyNe : routeKey hLen route j ≠ cx.key callee.target := (hCxKey callee.target).symm ▸ F.routeKey_ne hEq
      exact (slot_committed_unchanged hCom fun off hoff =>
        (hOther hEq off hoff).trans (hImgJ.data hSzJ off hoff).symm).trans
        (callee.nonTarget_apply_eq cx cSlot (aLoc.apply c.acctOrEmpty) hKeyNe).symm
end PrefixCompose
end VerifiedCpiHandler2

/-! ### 4. Layer-2 `VerifiedCloseHandler` (Backed by `Query.Close`) -/

/-- Declarative account-close handler: writes clearing/tombstone `fields` to `target`, drains
    `target`'s lamports to `dest` (`target.lamports := 0`), and leaves `owner` and `data.size`
    unchanged. Matches Agave semantics: `target` is reaped to `none` ONLY at end-of-transaction
    (`commitTx` / `reapZeroLamportAccounts`) if no subsequent instruction in the same transaction
    refunds lamports to `target`. Mid-transaction (`commitIx`), `target` stays alive at 0 lamports
    with its program owner, written `fields`, and any uncleared data bytes intact (so callers
    MUST clear/tombstone discriminator bytes in `fields` to defend against same-tx revival!). -/
structure VerifiedCloseHandler (ι : Type) (len : UInt64) (α β : Type) where
  target   : ι
  dest     : ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Scalar β
  fields   : α → UInt64 → β → LeanSVM.Writes
  event    : α → UInt64 → β → UInt64 → Event

namespace VerifiedCloseHandler
variable {ι α β : Type} {len : UInt64} (h : VerifiedCloseHandler ι len α β)
@[inline] def toClose : Query.Close ι len α β :=
  ⟨h.target, h.dest, guardedRead h.specs h.errAlias h.distinct h.read, h.compute, h.fields, h.event⟩
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := h.toClose.run clock p
def eval (x : Query.Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words := h.toClose.eval x slot
def model (x : Query.Inputs ι) (slot : UInt64) : Contract := h.toClose.model x slot
@[inline] def entry {n : Nat} (h : VerifiedCloseHandler (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur
@[inline] def entryNoClock {n : Nat} (h : VerifiedCloseHandler (Fin n) len α β)
    (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := h.entry noClock dupErr input
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.toClose.Bounded := guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead
theorem safe {specT specD : AccountSpec ι}
    (hDist : (h.target, h.dest) ∈ h.distinct ∨ (h.dest, h.target) ∈ h.distinct)
    (hMemT : (h.target, specT) ∈ h.specs) (hWrT : specT.writable = true) (hOwnT : specT.owner = .program)
    (hMemD : (h.dest, specD) ∈ h.specs) (hWrD : specD.writable = true)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits specT.minSize.toNat (h.fields a slot b).words) : h.toClose.Safe := by
  intro x slot fs hOk
  obtain ⟨hIx, _, a, hFull, b, hComp, rfl⟩ := (Query.Close.eval_ok ..).mp hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  have hSatT := hSatAll (h.target, specT) hMemT
  have hSatD := hSatAll (h.dest, specD) hMemD
  exact ⟨hDist.elim (fun hm => hDistAll _ hm) (fun hm => (hDistAll _ hm).symm),
    hSatT.writable hWrT, hSatD.writable hWrD, by simpa [hOwnT, toClose] using hSatT.owner,
    hSatT.fitsWords (hFields x a slot b hIx hSatAll hDistAll hReadOk hComp)⟩
/-- Existential-free backward post-specification for close handlers. -/
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (w post : SvmState) (target dest : AccountView) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  (x.acct h.dest).lamports.toNat + (x.acct h.target).lamports.toNat < 2 ^ 64 ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
    | .error _ => False
    | .ok b =>
      post.mem = (((Contract.writeWords (dataPtr target) w (h.fields a slot b).words).writeU64
        (dest + ABI.accLamportsOffset) ((x.acct h.dest).lamports + (x.acct h.target).lamports)).writeU64
        (target + ABI.accLamportsOffset) 0).mem
theorem backward_ok (bound : h.toClose.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w)
    (lamT : AccountView.lamports (cur.slot h.target) w = .ok (x.acct h.target).lamports w)
    (lamD : AccountView.lamports (cur.slot h.dest) w = .ok (x.acct h.dest).lamports w)
    (hOk : h.run clock cur s = .ok () post) : h.PostSpec x slot w post (cur.slot h.target) (cur.slot h.dest) := by
  have hPerf := h.toClose.performs bound packet reads time lamT lamD
  cases hEv : h.toClose.eval x slot with
  | error _ =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [show h.toClose.run clock cur s = .ok () post from hOk] at hErr
    cases hErr
  | ok fs =>
    rw [hEv] at hPerf
    obtain ⟨ev, hRun⟩ := hPerf
    obtain ⟨hIx, hNw, a, hFull, b, hComp, hFs⟩ := (h.toClose.eval_ok x slot fs).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toClose.run clock cur s = .ok () post from hOk] at hRun
    have hTail := wordStores_ok_tail hRun.symm
    unfold Query.Close.tail AccountView.setLamports Event.emit at hTail
    simp only [Bind.bind, SolanaM.bind, rawStoreU64] at hTail
    obtain ⟨tL, hLog, hMemL⟩ := Contract.logged ev.id ev.a ev.b ev.c ev.d _
    rw [hLog.run] at hTail
    cases hTail
    refine ⟨hIx, hSat, hDist, hNw, ?_⟩
    dsimp only [toClose] at hComp hFs
    simp only [hRead, hComp]
    simpa [toClose, hFs] using hMemL
theorem protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {owner : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := step.protects (h.toClose.foreign x slot other) live
theorem nonTarget_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {k : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (neT : k ≠ x.key h.target)
    (neD : k ≠ x.key h.dest) (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  refine outcome_unchanged_of_apply_eq step ?_ live
  unfold model Query.Close.model
  cases h.toClose.eval x slot with
  | error => rfl
  | ok fs =>
    simp only [Query.Close.contract, Contract.apply, toClose, neT, neD, ↓reduceIte]
    exact Query.Update2.words_other (x.key h.target) k fs c.acctOrEmpty neT
theorem exact {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : h.toClose.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := Query.inputs c ms sg ix pid index
    Exact (h.model x slot) ((h.eval x slot).isOk = true) (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
  exact_of_enabled_iff (h.toClose.enabled safe index slot)
/-- End-of-transaction rent-reclaim theorem: on an enabled close (when no subsequent instruction in
    the same transaction refunds `target`), end-of-tx commit (`Contract.commit` / `commitTx`) reaps
    `target` to `none`, credits `dest` with `dest.lamports + target.lamports`, and `h.model.apply`
    gives `target`'s mid-transaction pre-reap state (`lamports = 0`, `data` patched by `fs`). -/
theorem outcome_reclaimed {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {ok : Bool} {result : Pubkey → Option ChainAcct} {fs : Contract.Words}
    (safe : h.toClose.Safe) (index : ι → Fin ms.length) (slot : UInt64)
    (hEv : h.eval (Query.inputs c ms sg ix pid index) slot = .ok fs)
    (hDestLive : (c.acctOrEmpty ((Query.inputs c ms sg ix pid index).key h.dest)).lamports +
      (c.acctOrEmpty ((Query.inputs c ms sg ix pid index).key h.target)).lamports ≠ 0)
    (step : (h.model (Query.inputs c ms sg ix pid index) slot).Outcome (fun _ _ => False)
      ⟨pid, ms, sg⟩ c ok result) :
    let x := Query.inputs c ms sg ix pid index
    ok = true ∧ result (x.key h.target) = none ∧
    result (x.key h.dest) = some
      { x.acct h.dest with lamports := (x.acct h.dest).lamports + (x.acct h.target).lamports } ∧
    ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).lamports = 0 ∧
    ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).data =
      ((Contract.words (x.key h.target) fs).apply c.acctOrEmpty (x.key h.target)).data := by
  let x := Query.inputs c ms sg ix pid index
  have hOk : ok = true := step.1.mpr ((h.toClose.enabled safe index slot).mpr ⟨fs, hEv⟩)
  have hRes : result = (h.model x slot).commit ⟨pid, ms, sg⟩ c := by simpa [hOk] using step.2
  obtain ⟨hNe, _, hWrD, _, _⟩ := safe x slot fs hEv
  have hNe' : x.key h.dest ≠ x.key h.target := hNe.symm
  have hEval : h.toClose.eval x slot = .ok fs := hEv
  have hDestApply : (h.model x slot).apply c.acctOrEmpty (x.key h.dest) =
      { x.acct h.dest with lamports := (x.acct h.dest).lamports + (x.acct h.target).lamports } := by
    unfold model Query.Close.model
    rw [hEval]
    simp only [Query.Close.contract, Contract.apply, toClose, hNe', ↓reduceIte]
    rw [Query.Update2.words_other (x.key h.target) (x.key h.dest) fs c.acctOrEmpty hNe']
    rfl
  refine ⟨hOk, hRes ▸ h.toClose.reaped safe index slot ⟨fs, hEv⟩, ?_, ?_, ?_⟩
  · change result (x.key h.dest) = _
    rw [hRes]
    have hWrD' : metaIsWritable ms (x.key h.dest) = true := hWrD
    simp only [Contract.commit, hWrD', ↓reduceIte, hDestApply, beq_iff_eq]
    rw [ite_eq_right (show (x.acct h.dest).lamports + (x.acct h.target).lamports ≠ 0 from hDestLive)]
  · change ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).lamports = 0
    unfold model Query.Close.model
    rw [hEval]
    simp only [Query.Close.contract, Contract.apply, toClose, ↓reduceIte, Contract.words_lamports]
    exact UInt64.sub_self _
  · change ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).data = _
    unfold model Query.Close.model
    rw [hEval]
    simp only [Query.Close.contract, Contract.apply, toClose, ↓reduceIte]
    rfl

/-- Mid-transaction (pre-reap) state of a close handler: before end-of-transaction reaping, `target`
    retains its original `owner` and `data.size` at `lamports = 0`, with `data` patched ONLY by the
    written `fields` (any uncleared bytes survive if a subsequent instruction in the same tx
    credits lamports back to `target`!). -/
theorem midTx_preserved {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {fs : Contract.Words}
    (index : ι → Fin ms.length) (slot : UInt64)
    (hEv : h.eval (Query.inputs c ms sg ix pid index) slot = .ok fs) :
    let x := Query.inputs c ms sg ix pid index
    let preReap := (h.model x slot).apply c.acctOrEmpty (x.key h.target)
    preReap.owner = (x.acct h.target).owner ∧
    preReap.lamports = 0 ∧
    preReap.data.size = (x.acct h.target).data.size ∧
    preReap.data = ((Contract.words (x.key h.target) fs).apply c.acctOrEmpty (x.key h.target)).data := by
  let x := Query.inputs c ms sg ix pid index
  have hEval : h.toClose.eval x slot = .ok fs := hEv
  have hMeta := (Contract.words (x.key h.target) fs).metadata c.acctOrEmpty (x.key h.target)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).owner = _
    unfold model Query.Close.model
    rw [hEval]
    simp only [Query.Close.contract, Contract.apply, toClose, ↓reduceIte]
    exact hMeta.2.1
  · change ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).lamports = 0
    unfold model Query.Close.model
    rw [hEval]
    simp only [Query.Close.contract, Contract.apply, toClose, ↓reduceIte, Contract.words_lamports]
    exact UInt64.sub_self _
  · change ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).data.size = _
    unfold model Query.Close.model
    rw [hEval]
    simp only [Query.Close.contract, Contract.apply, toClose, ↓reduceIte]
    exact hMeta.2.2.2
  · change ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).data = _
    unfold model Query.Close.model
    rw [hEval]
    simp only [Query.Close.contract, Contract.apply, toClose, ↓reduceIte]
    rfl

section ClosePrefix
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
  (h : VerifiedCloseHandler (Fin n) len α β)

theorem backward_ok_prefix (bound : h.toClose.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp dupErr : UInt64) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock { b.sPreCpi hCpi with stackSp := sp } slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex n hLen
    h.PostSpec (Query.inputs c ms sg ix pid idx) slot w post
      (b.slotPtr (idx h.target)) (b.slotPtr (idx h.dest)) := by
  let idx := prefixIndex n hLen
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem n dupErr b hLen hNd (s := { b.sPreCpi hCpi with stackSp := sp }) rfl)] at hOk
  have readLam (k : Fin n) : AccountView.lamports ((Query.slotCursor b idx).slot k) w =
      .ok ((Query.inputs c ms sg ix pid idx).acct k).lamports w := by
    have info := b.slot_info (hNd k)
    have hdr : SpanValid (b.slotPtr (prefixIndex n hLen k)) 88 := ⟨Nat.le_trans (by decide) info.1, by
      change _ + 88 < _
      omega⟩
    have hWPre : MemStackOr b.sPre w (fun _ => False) := fun x hx => time.mem x hx
    exact congrArg (fun v => SvmStep.ok v w)
      ((hWPre.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (fun _ _ => id)).trans
        info.2.2.2.2.2.1)
  exact h.backward_ok (x := Query.inputs c ms sg ix pid idx) (cur := Query.slotCursor b idx)
    (s := { b.sPreCpi hCpi with stackSp := sp }) bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b idx hNd (memStackOr_sPreCpi b hCpi sp) hIx)
    time.run (readLam h.target) (readLam h.dest) hOk

theorem verify_prefix (safe : h.toClose.Safe) (bound : h.toClose.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    Verified (h.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      (h.entry clock dupErr ACC_MEM_LO) (Query.Close.dirty S.slots (idx h.target) (idx h.dest))
      (h.toClose.Written x slot (S.slots.slotPtr (idx h.target)) (S.slots.slotPtr (idx h.dest)) S.slots.sPre) :=
  h.toClose.verifySlots safe bound S.slots (prefixIndex n hLen) (fun j => S.full _ j.isLt) sp slot time (by
    dsimp only [entry, run]
    rw [bind_ok (parsePrefixStrict_valid_mem n dupErr S.slots hLen (fun j => S.full _ j.isLt)
      (s := { S.slots.sPre with stackSp := sp }) rfl)])

theorem verify_prefix_noClock (safe : h.toClose.Safe) (bound : h.toClose.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp : UInt64) (hLen : n ≤ ms.length) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    Verified (h.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      (h.entryNoClock dupErr ACC_MEM_LO) (Query.Close.dirty S.slots (idx h.target) (idx h.dest))
      (h.toClose.Written x 0 (S.slots.slotPtr (idx h.target)) (S.slots.slotPtr (idx h.dest)) S.slots.sPre) :=
  h.verify_prefix safe bound S dupErr sp 0 hLen (noClock_exec _)

end ClosePrefix
end VerifiedCloseHandler

/-! ### 5. Declarative SPL `TransferChecked` CPI Combinator (`SplTransferCall`, `splAfter`) -/

/-- Authorization mode for a declarative SPL `TransferChecked` CPI call:
    either a transaction signer or a 3-seed PDA `[tag(4B), key(seedAcct)(32B), bump(1B)]`. -/
inductive SplAuthKind (ι α : Type) where
  | signer (auth : ι)
  | pda (auth : ι) (tag : UInt32) (seedAcct : ι) (bump : α → UInt8)

namespace SplAuthKind
variable {ι α : Type}

/-- Authority account index for both signer- and PDA-authorized SPL transfers. -/
@[inline] def acct : SplAuthKind ι α → ι
  | .signer auth => auth
  | .pda auth _ _ _ => auth

/-- Minimum caller stack headroom required by `CPI.tokenTransferChecked` / `tokenTransferCheckedSigned`. -/
def minStack : SplAuthKind ι α → Nat
  | .signer _ => 376
  | .pda _ _ _ _ => 449

/-- Post-CPI authorization fact extracted from a successful `TransferChecked`:
    either the authority signed the outer transaction or it derives from the declared 3-seed PDA. -/
def AuthOk (auth : SplAuthKind ι α) (x : Query.Inputs ι) (sg : List Pubkey) (a : α) : Prop :=
  match auth with
  | .signer k => x.key k ∈ sg
  | .pda k tag seedAcct bump =>
    x.key k ∉ sg →
      pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump a)) (pubkeyToBytes x.pid) =
        pubkeyToBytes (x.key k)

/-- PDA authorization predicate matching a `SplAuthKind` for `HandlerContract.Scope.grants`. -/
def pdaPred (auth : SplAuthKind ι α) (x : Query.Inputs ι) (a : α) : Pubkey → Pubkey → Prop :=
  match auth with
  | .signer _ => fun _ _ => False
  | .pda _ tag seedAcct bump => fun pid k =>
    pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump a)) (pubkeyToBytes pid) = pubkeyToBytes k

end SplAuthKind

/-- Which token programs a declared call accepts. -/
inductive TokenPrograms where
  /-- Only the SPL Token program. -/
  | classic
  /-- The SPL Token program or Token-2022. -/
  | tokenOr2022

namespace TokenPrograms

/-- Whether program `k` is accepted. -/
def allows : TokenPrograms → Pubkey → Bool
  | .classic, k => k == splTokenProgId
  | .tokenOr2022, k => k == splTokenProgId || k == splToken2022ProgId

/-- Fail with `Err.incorrectProgramId` unless `tokProg` is an accepted program. -/
@[inline] def check (t : TokenPrograms) (tokProg : AccountView) : SolanaM Unit :=
  match t with
  | .classic => CPI.checkTokenProg tokProg
  | .tokenOr2022 => CPI.checkTokenOr2022Prog tokProg

/-- The run-time check decides exactly `allows`, and changes nothing. -/
theorem check_eq (t : TokenPrograms) (tokProg : AccountView) (s : SvmState) :
    t.check tokProg s =
      if t.allows (accKey s tokProg) then .ok () s else .err Err.incorrectProgramId s := by
  cases t with
  | classic =>
    simp only [check, allows, CPI.checkTokenProg, loadU64, rawLoadU64, SolanaM.require,
      Bind.bind, SolanaM.bind, u64_add_0, accKey, readPubkey, splTokenProgId, beq_iff_eq, Pubkey.mk.injEq,
      Bool.and_eq_true, and_assoc]
    split
    · rfl
    · rfl
  | tokenOr2022 =>
    simp only [check, allows, CPI.checkTokenOr2022Prog, loadU64, rawLoadU64, SolanaM.require,
      Bind.bind, SolanaM.bind, u64_add_0, accKey, readPubkey, splTokenProgId, splToken2022ProgId, beq_iff_eq,
      Pubkey.mk.injEq, Bool.and_eq_true, Bool.or_eq_true, and_assoc]
    split
    · rfl
    · rfl

/-- Every declaration accepts the SPL Token program. -/
theorem allows_token (t : TokenPrograms) : t.allows splTokenProgId = true := by
  cases t
  · decide
  · decide

/-- What a declaration that accepts Token-2022 accepts. -/
theorem allows_either {t : TokenPrograms} (t22 : t.allows splToken2022ProgId = true) {k : Pubkey}
    (key : k = splTokenProgId ∨ k = splToken2022ProgId) : t.allows k = true := by
  rcases key with rfl | rfl
  · exact t.allows_token
  · exact t22

theorem allows_classic {k : Pubkey} : allows .classic k = true ↔ k = splTokenProgId := beq_iff_eq

end TokenPrograms

/-- Declarative specification of an SPL Token / Token-2022 `TransferChecked` CPI call
    for use as `VerifiedCpiHandler2.after` via `splAfter` (no raw `SolanaM` boilerplate).
    `programs` says which program the call accepts in slot `tokProg`. Any other program is rejected
    before the call. The default accepts SPL Token and Token-2022, but the model moves exactly `amount`,
    as SPL Token does. A Token-2022 mint with a transfer fee can deliver less to `dst`. -/
structure SplTransferCall (ι α β : Type) where
  tokProg  : ι
  src      : ι
  mint     : ι
  dst      : ι
  auth     : SplAuthKind ι α
  amount   : α → β → UInt64
  decimals : α → UInt8
  /-- Which token programs the call accepts. With Token-2022 nothing is promised about a successful instruction, not
      even balances (`SplTransferCall.transferred`): a promise about amounts must require `programs := .classic`. -/
  programs : TokenPrograms := .tokenOr2022

namespace SplTransferCall
variable {ι α β : Type} (spl : SplTransferCall ι α β)

/-- Authority account index of the transfer. -/
@[inline] def authAcct : ι := spl.auth.acct

/-- The CPI alone, without the check of the token program. Only `run` should call it. -/
@[inline] def send (a : α) (b : β) (p : Query.Cursor ι) : SolanaM Unit :=
  match spl.auth with
  | .signer auth =>
    CPI.tokenTransferChecked (p.slot spl.tokProg) (p.slot spl.src) (p.slot spl.mint) (p.slot spl.dst)
      (p.slot auth) (spl.amount a b) (spl.decimals a)
  | .pda auth tag seedAcct bump =>
    CPI.tokenTransferCheckedSigned (p.slot spl.tokProg) (p.slot spl.src) (p.slot spl.mint) (p.slot spl.dst)
      (p.slot auth) (spl.amount a b) (spl.decimals a) tag (AccountView.keyPtr (p.slot seedAcct)) (bump a)

/-- Execute the declarative `TransferChecked` CPI (user-signed or 3-seed PDA-signed). The token program is
    checked first, so no other program is called or receives a signature. -/
@[inline] def run (a : α) (b : β) (p : Query.Cursor ι) : SolanaM Unit := do
  spl.programs.check (p.slot spl.tokProg)
  spl.send a b p

theorem run_eq (a : α) (b : β) (p : Query.Cursor ι) (s : SvmState) :
    spl.run a b p s = if spl.programs.allows (accKey s (p.slot spl.tokProg)) then spl.send a b p s
      else .err Err.incorrectProgramId s := by
  cases h : spl.programs.allows (accKey s (p.slot spl.tokProg)) with
  | true => simp only [run, Bind.bind, SolanaM.bind, TokenPrograms.check_eq, h, ite_true]
  | false => simp only [run, Bind.bind, SolanaM.bind, TokenPrograms.check_eq, h, Bool.false_eq_true, ite_false]

/-- A successful run called an accepted program. -/
theorem run_ok_iff {a : α} {b : β} {p : Query.Cursor ι} {s t : SvmState} :
    spl.run a b p s = .ok () t ↔
      spl.programs.allows (accKey s (p.slot spl.tokProg)) = true ∧ spl.send a b p s = .ok () t := by
  rw [run_eq]
  split
  · next h => simp only [h, true_and]
  · next h => simp only [h, false_and, reduceCtorEq]

/-- Any other program: the run fails in the state it started in, so nothing was called or signed. -/
theorem run_other_program {a : α} {b : β} {p : Query.Cursor ι} {s : SvmState}
    (other : spl.programs.allows (accKey s (p.slot spl.tokProg)) = false) :
    spl.run a b p s = .err Err.incorrectProgramId s := by
  rw [run_eq, other]
  rfl

/-- With the SPL Token program in the slot, the check always passes. -/
theorem run_token {a : α} {b : β} {p : Query.Cursor ι} {s : SvmState}
    (key : accKey s (p.slot spl.tokProg) = splTokenProgId) : spl.run a b p s = spl.send a b p s := by
  rw [run_eq, key, TokenPrograms.allows_token]
  rfl

/-- Drop-in `VerifiedCpiHandler2.after` continuation executing `spl.run`. -/
@[inline] def after : α → UInt64 → β → Query.Cursor ι → SolanaM Unit :=
  fun a _ b p => spl.run a b p

/-- Functional `HandlerContract` model for the SPL transfer against intermediate database `db`.
    Like the run, it is enabled only for an accepted token program. -/
def contract (db : AccountDb) (x : Query.Inputs ι) (a : α) (b : β) : Contract :=
  guardContract (spl.programs.allows (x.key spl.tokProg))
    (Contract.splTransfer db (x.key spl.src) (x.key spl.dst) (spl.amount a b))

/-- For an accepted program, the model is the plain transfer contract. -/
theorem contract_enabled_of {db db' : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} (allowed : spl.programs.allows (x.key spl.tokProg) = true) :
    (spl.contract db x a b).Enabled pda s db' ↔
      (Contract.splTransfer db (x.key spl.src) (x.key spl.dst) (spl.amount a b)).Enabled pda s db' :=
  ⟨fun h => h.2, fun h => ⟨allowed, h⟩⟩

theorem contract_enabled_token {db db' : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} (key : x.key spl.tokProg = splTokenProgId) :
    (spl.contract db x a b).Enabled pda s db' ↔
      (Contract.splTransfer db (x.key spl.src) (x.key spl.dst) (spl.amount a b)).Enabled pda s db' :=
  spl.contract_enabled_of (key ▸ spl.programs.allows_token)

/-- The check writes nothing: an account written back as the transfer model says is written back as
    `contract` says. -/
theorem contract_writeback {c : Chain} {s child : Scope} {before : Contract} {mid post : SvmState}
    {db : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    (h : Query.CpiUpdate2.CpiWriteback c s child before
      (Contract.splTransfer db (x.key spl.src) (x.key spl.dst) (spl.amount a b)) mid post) :
    Query.CpiUpdate2.CpiWriteback c s child before (spl.contract db x a b) mid post := h

/-- The model accepts only an allowed program. -/
theorem allowed_of_contract {db db' : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} (h : (spl.contract db x a b).Enabled pda s db') :
    spl.programs.allows (x.key spl.tokProg) = true := h.1

/-- The model rejects every program that the run rejects. -/
theorem contract_other_program {db db' : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} (other : spl.programs.allows (x.key spl.tokProg) = false) :
    ¬ (spl.contract db x a b).Enabled pda s db' := by
  exact fun h => Bool.noConfusion (other.symm.trans (spl.allowed_of_contract h))

/-- Canonical 4-account SPL `TransferChecked` child `Scope`: `[src(W), mint(R), dst(W), auth(S)]`
    invoked on `x.key spl.tokProg`. -/
def childScope (x : Query.Inputs ι) : Scope where
  program := x.key spl.tokProg
  metas   := [⟨x.key spl.src, true⟩, ⟨x.key spl.mint, false⟩, ⟨x.key spl.dst, true⟩, ⟨x.key spl.authAcct, false⟩]
  signers := [x.key spl.authAcct]

/-- Every account not owned by `x.key spl.tokProg` (e.g. non-SPL/Token-2022 program accounts) is
    foreign-protected across the declarative SPL transfer contract. -/
theorem contract_foreign (db : AccountDb) (x : Query.Inputs ι) (a : α) (b : β)
    {owner : Pubkey} (hNe : x.key spl.tokProg ≠ owner) :
    (spl.contract db x a b).Foreign owner (spl.childScope x).program :=
  guardContract_foreign _ _ hNe (Contract.splTransfer_foreign (x.key spl.src) (x.key spl.dst) (spl.amount a b) hNe)

theorem childScope_grants_iff (x : Query.Inputs ι) (parent : Scope) (pda : Pubkey → Pubkey → Prop) :
    parent.grants (spl.childScope x) pda ↔
      metaIsWritable parent.metas (x.key spl.src) = true ∧
      metaIsWritable parent.metas (x.key spl.dst) = true ∧
      (x.key spl.authAcct ∈ parent.signers ∨ pda parent.program (x.key spl.authAcct)) := by
  constructor
  · rintro ⟨hWr, hSg⟩
    refine ⟨hWr (x.key spl.src) ?_, hWr (x.key spl.dst) ?_, hSg (x.key spl.authAcct) (by simp [childScope])⟩
    · simp [childScope, metaIsWritable]
    · simp [childScope, metaIsWritable]
  · rintro ⟨hSrc, hDst, hAuth⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [childScope, metaIsWritable, List.any_cons, List.any_nil, Bool.and_false,
        Bool.and_true, Bool.or_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with rfl | rfl
      · exact hSrc
      · exact hDst
    · simp only [childScope, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact hk ▸ hAuth

private theorem prefixIndex_inj {ms : List TxAccMeta} {n : Nat} {h : n ≤ ms.length} {a b : Fin n}
    (hEq : prefixIndex n h a = prefixIndex n h b) : a = b :=
  Fin.ext (congrArg (fun x : Fin ms.length => x.val) hEq)

/-- Build `TxCommitFrame.TransferSlots` for a prefix-indexed `SplTransferCall`. -/
def transferSlots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (spl : SplTransferCall (Fin n) α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    (hNeSD : spl.src ≠ spl.dst)
    (hTokKey : b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId) :
    TransferSlots b where
  token := prefixIndex n hLen spl.tokProg
  source := prefixIndex n hLen spl.src
  mint := prefixIndex n hLen spl.mint
  destination := prefixIndex n hLen spl.dst
  authority := prefixIndex n hLen spl.authAcct
  token_nonDup := hNd spl.tokProg
  source_nonDup := hNd spl.src
  mint_nonDup := hNd spl.mint
  destination_nonDup := hNd spl.dst
  authority_nonDup := hNd spl.authAcct
  source_ne_destination := fun hEq => hNeSD (prefixIndex_inj hEq)
  token_key := hTokKey

end SplTransferCall

/-- Drop-in `VerifiedCpiHandler2.after` combinator for a declarative `SplTransferCall`. -/
@[inline] def splAfter {ι α β : Type} (spl : SplTransferCall ι α β) :
    α → UInt64 → β → Query.Cursor ι → SolanaM Unit :=
  spl.after

namespace VerifiedCpiHandler2

section SplCombinators
variable {ι α β : Type} {len : UInt64} (h : VerifiedCpiHandler2 ι len α β)

/-- Child SPL transfer contract evaluated on `h.eval x slot` (disabled when `h.eval` fails). -/
def splBody (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb) : Contract :=
  ofExcept (h.eval x slot) fun r => spl.contract db x r.1 r.2.1

/-- Full caller+child `Contract` model for a `VerifiedCpiHandler2` whose `after` is `splAfter spl`. -/
def splModel (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb) : Contract :=
  h.cpiModel x slot (spl.childScope x) (h.splBody spl x slot ((h.localModel x slot).apply db))

theorem splBody_foreign (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb)
    {owner : Pubkey} (hNe : x.key spl.tokProg ≠ owner) :
    (h.splBody spl x slot db).Foreign owner (spl.childScope x).program :=
  ofExcept_foreign (h.eval x slot) (fun r => spl.contract db x r.1 r.2.1) hNe fun r _ =>
    spl.contract_foreign db x r.1 r.2.1 hNe

theorem protects_spl {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey}
    (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.splModel spl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (otherLocal : s.program ≠ owner) (otherTok : x.key spl.tokProg ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  h.protects_cpi x slot step otherLocal (h.splBody_foreign spl x slot _ otherTok) live

end SplCombinators

private theorem prefixIndex_not_mem_pair {n : Nat} {ms : List TxAccMeta} {hLen : n ≤ ms.length} {a b k : Fin n}
    (h1 : k ≠ a) (h2 : k ≠ b) :
    prefixIndex n hLen k ∉ [prefixIndex n hLen a, prefixIndex n hLen b] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (hEq | hEq)
  · exact h1 (SplTransferCall.prefixIndex_inj hEq)
  · exact h2 (SplTransferCall.prefixIndex_inj hEq)

private theorem memStackOr_writeWords_dirty {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c ms sg ix pid n}
    {dirty : List (Fin n)} {i : Fin n} (hi : i ∈ dirty) (hnd : b.nonDup i = true)
    {s : SvmState} {fs : Contract.Words} (hFit : Contract.Fits (b.acct i).data.size fs) :
    MemStackOr s (Contract.writeWords (b.dataPtr i.val) s fs) (dirtyData b dirty) := by
  induction fs generalizing s with
  | nil => exact MemStackOr.refl s (dirtyData b dirty)
  | cons f rest ih =>
    have hF := hFit f List.mem_cons_self
    have hInfo := (b.slot_info hnd).2.1
    have hData : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    have hStep : MemStackOr s (s.writeU64 (b.dataPtr i.val + f.1) f.2) (dirtyData b dirty) := by
      intro x hx
      refine mem_writeU64_outside_span s (b.dataPtr i.val + f.1) x f.2 (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega) fun hIn => hx (Or.inr (TxCommitFrame.in_dirtyData hi hnd (off := f.1) (size := 8) (by
          change f.1.toNat + 8 ≤ (b.acct i).data.size
          exact hF) hIn))
    exact hStep.trans_same (ih (fun g hg => hFit g (List.mem_cons_of_mem f hg)))

private theorem writeWords_meta (p : Ptr) (s : SvmState) (fs : Contract.Words) :
    (Contract.writeWords p s fs).cpiHandler = s.cpiHandler ∧
    (Contract.writeWords p s fs).callerProgramId = s.callerProgramId ∧
    (Contract.writeWords p s fs).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (Contract.writeWords p s fs).stackSp = s.stackSp := by
  induction fs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

/-- A dirty data write preserves the public key used as a signing seed. -/
theorem seedKeyPtr_props {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c ms sg ix pid n}
    {dirty : List (Fin n)} {i : Fin n} (hnd : b.nonDup i = true) {sMid : SvmState}
    (hPre : MemStackOr b.sPre sMid (dirtyData b dirty)) :
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr i.val)).toNat ∧
    (AccountView.keyPtr (b.slotPtr i.val)).toNat + 32 < 2 ^ 64 ∧
    readPubkey sMid (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
  have hInfo := b.slot_info hnd
  have hKeyPtr : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have hHdr := b.hdr_unchanged_of_inDirtyDataSlots hPre hnd
  have hHdrInfo := b.slot_hdr_info_of_unchanged hnd hHdr
  exact ⟨by omega, by omega, hHdrInfo.1⟩

/-- Data writes to dirty slots do not change the key in a slot's header. -/
theorem slotKey_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {n : Nat} {b : TxSlotBundle c ms sg ix pid n} {dirty : List (Fin n)} {i : Fin n} (hnd : b.nonDup i = true)
    {mid : SvmState} (pre : MemStackOr b.sPre mid (dirtyData b dirty)) : accKey mid (b.slotPtr i.val) = b.key i :=
  (seedKeyPtr_props hnd pre).2.2

/-- `run_token` on the slots of a transaction, after data writes to dirty slots. -/
theorem _root_.LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run_slots {ι α β : Type}
    (spl : SplTransferCall ι α β) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {idx : ι → Fin ms.length}
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β} (hnd : b.nonDup (idx spl.tokProg) = true)
    (pre : MemStackOr b.sPre mid (dirtyData b dirty)) (key : b.key (idx spl.tokProg) = splTokenProgId) :
    spl.run v res (Query.slotCursor b idx) mid = spl.send v res (Query.slotCursor b idx) mid :=
  spl.run_token (p := Query.slotCursor b idx) ((slotKey_mid hnd pre).trans key)

section SplSlots
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Two field writes change only the two selected data regions and the stack.
The slot map need not be a transaction prefix. -/
theorem midState_memStackOr_slots {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : ι → Fin ms.length) (hNd : ∀ j : ι, b.nonDup (idx j) = true) {st w : SvmState}
    (hW : MemStackOr st w (fun _ => False)) {fs₁ fs₂ : Contract.Words}
    (hFit₁ : Contract.Fits (b.acct (idx h.first)).data.size fs₁)
    (hFit₂ : Contract.Fits (b.acct (idx h.second)).data.size fs₂) :
    let mid := h.toCpiUpdate2.midState b idx w fs₁ fs₂
    MemStackOr st mid (dirtyData b [idx h.first, idx h.second]) ∧
    mid.cpiHandler = w.cpiHandler ∧ mid.callerProgramId = w.callerProgramId ∧
    mid.callerSlotPrivileges = w.callerSlotPrivileges ∧ mid.stackSp = w.stackSp := by
  let dirty : List (Fin ms.length) := [idx h.first, idx h.second]
  let mid1 := Contract.writeWords (b.dataPtr (idx h.first).val) w fs₁
  have hPre1 : MemStackOr st w (dirtyData b dirty) := hW.weaken fun _ hF => False.elim hF
  have hPre2 : MemStackOr w mid1 (dirtyData b dirty) :=
    memStackOr_writeWords_dirty (i := idx h.first) (List.mem_cons_self) (hNd h.first) hFit₁
  have hPre3 : MemStackOr mid1 (Contract.writeWords (b.dataPtr (idx h.second).val) mid1 fs₂) (dirtyData b dirty) :=
    memStackOr_writeWords_dirty (i := idx h.second) (List.mem_cons_of_mem _ List.mem_cons_self) (hNd h.second) hFit₂
  obtain ⟨hH1, hC1, hP1, hS1⟩ := writeWords_meta (b.dataPtr (idx h.first).val) w fs₁
  obtain ⟨hH2, hC2, hP2, hS2⟩ := writeWords_meta (b.dataPtr (idx h.second).val) mid1 fs₂
  exact ⟨hPre1.trans_same (hPre2.trans_same hPre3),
    hH2.trans hH1, hC2.trans hC1, hP2.trans hP1, hS2.trans hS1⟩

/-- Build canonical `TxCommitFrame.TransferSlots` from any `SplTransferCall ι α β` and arbitrary
    slot mapping `idx : ι → Fin ms.length`. -/
def transferSlotsOf {ι α β : Type} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTokKey : b.key (idx spl.tokProg) = splTokenProgId) : TransferSlots b where
  token := idx spl.tokProg
  source := idx spl.src
  mint := idx spl.mint
  destination := idx spl.dst
  authority := idx spl.authAcct
  token_nonDup := hNd spl.tokProg
  source_nonDup := hNd spl.src
  mint_nonDup := hNd spl.mint
  destination_nonDup := hNd spl.dst
  authority_nonDup := hNd spl.authAcct
  source_ne_destination := hNeSD
  token_key := hTokKey

/-- Classic SPL Token v1 post-CPI extractor over arbitrary slot index type `ι` (`idx : ι → Fin ms.length`)
    under any `CpiPolicyAgave pid hCpi` (including both `defaultCpiHandler` and `token2022CpiHandler`). -/
theorem spl_after_post_slots {ι α β : Type} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) {dirty : List (Fin ms.length)}
    {st mid post : SvmState} {hCpi : VerifyCpiHandler} {a : α} {bVal : β}
    (hPol : CpiPolicyAgave pid hCpi) (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTokKey : b.key (idx spl.tokProg) = splTokenProgId)
    (hPrefix : MemStackOr st mid (dirtyData b dirty))
    (hHand : mid.cpiHandler = hCpi) (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hwDirty : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (idx spl.src :: idx spl.dst :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ acct, c.accts key = some acct → acct.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hRun : spl.run a bVal (Query.slotCursor b idx) mid = .ok () post) :
    TransferFrame b dirty post (transferSlotsOf spl b idx hNd hNeSD hTokKey) (spl.amount a bVal) ∧
    spl.auth.AuthOk (Query.inputs c ms sg ix pid idx) sg a := by
  let x := Query.inputs c ms sg ix pid idx
  let slots := transferSlotsOf spl b idx hNd hNeSD hTokKey
  have hPreB : MemStackOr b.sPre mid (dirtyData b dirty) := fun z hz => (hPrefix z hz).trans (congrFun hMem z)
  have hRun := (spl.run_slots (idx := idx) (hNd spl.tokProg) hPreB hTokKey).symm.trans hRun
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo
    have hRes := TxCommitFrame.splTransfer_of_memStackOr slots hPol hHand hPriv hMem hPrefix
      (MemStackOr.refl post _) hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst
      hSpLo hSpHi
      (by simpa [SplTransferCall.send, hAuth, slots, transferSlotsOf, SplTransferCall.authAcct,
        SplAuthKind.acct, Query.slotCursor] using hRun)
    exact ⟨hRes.1, by simpa [SplAuthKind.AuthOk, hAuth, x, Query.inputs, slots, transferSlotsOf,
      SplTransferCall.authAcct, SplAuthKind.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using hRes.2⟩
  | pda auth tag seedAcct bump =>
    rw [hAuth] at hSpLo
    obtain ⟨hSeedLo, hSeedNW, hSeedKey⟩ := seedKeyPtr_props (i := idx seedAcct) (hNd seedAcct) hPreB
    have hRes := TxCommitFrame.splTransferSigned_of_memStackOr slots hPol hHand hPriv hMem hPrefix
      (MemStackOr.refl post _) hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst
      hSpLo hSpHi hSeedLo hSeedNW
      (by simpa [SplTransferCall.send, hAuth, slots, transferSlotsOf, SplTransferCall.authAcct,
        SplAuthKind.acct, Query.slotCursor] using hRun)
    refine ⟨hRes.1, fun hNotMem => ?_⟩
    have hDer := hRes.2 (by
      simpa [slots, transferSlotsOf, SplTransferCall.authAcct, SplAuthKind.acct,
        hAuth, TxSlotBundle.key, TxSlotBundle.accMeta, x, Query.inputs] using hNotMem)
    rw [hSeedKey, hCaller] at hDer
    simpa [slots, transferSlotsOf, SplTransferCall.authAcct, SplAuthKind.acct,
      hAuth, TxSlotBundle.key, TxSlotBundle.accMeta, x, Query.inputs] using hDer

end SplSlots

section SplPrefix
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
  {len : UInt64} {α β : Type} (h : VerifiedCpiHandler2 (Fin n) len α β)
local notation "pIn " hL:max => Query.inputs c ms sg ix pid (prefixIndex n hL)
local notation "pCur " b:max hL:max => Query.slotCursor b (prefixIndex n hL)

private theorem midState_memStackOr {b : TxSlotBundle c ms sg ix pid ms.length} {hLen : n ≤ ms.length}
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) {st w : SvmState}
    (hW : MemStackOr st w (fun _ => False)) {fs₁ fs₂ : Contract.Words}
    (hFit₁ : Contract.Fits (b.acct (prefixIndex n hLen h.first)).data.size fs₁)
    (hFit₂ : Contract.Fits (b.acct (prefixIndex n hLen h.second)).data.size fs₂) :
    let idx := prefixIndex n hLen
    let mid := h.toCpiUpdate2.midState b idx w fs₁ fs₂
    MemStackOr st mid (dirtyData b [idx h.first, idx h.second]) ∧
    mid.cpiHandler = w.cpiHandler ∧ mid.callerProgramId = w.callerProgramId ∧
    mid.callerSlotPrivileges = w.callerSlotPrivileges ∧ mid.stackSp = w.stackSp := by
  exact h.midState_memStackOr_slots b (prefixIndex n hLen) hNd hW hFit₁ hFit₂

/-- Existential-free post-CPI specification for a `VerifiedCpiHandler2` with `h.after = splAfter spl`:
    pins `h.PostSpec`, the `TxCommitFrame.TransferFrame` (debit/credit/lamports/untouched accounts),
    and `spl.auth.AuthOk` (signer membership or 3-seed PDA derivation). -/
def SplPostSpec (spl : SplTransferCall (Fin n) α β) (b : TxSlotBundle c ms sg ix pid ms.length)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    (hNeSD : spl.src ≠ spl.dst) (hTokKey : b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId)
    (slot : UInt64) (w post : SvmState) : Prop :=
  let idx := prefixIndex n hLen
  let x := pIn hLen
  let slots := spl.transferSlots b hLen hNd hNeSD hTokKey
  h.PostSpec x slot (pCur b hLen) w post ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
    | .error _ => False
    | .ok bVal =>
      TransferFrame b [idx h.first, idx h.second] post slots (spl.amount a bVal) ∧
      spl.auth.AuthOk x sg a

/-- Standalone post-CPI extractor for a single `spl.run` execution after arbitrary `dirty` data writes
    (usable both unconditionally via `backward_spl_ok_prefix` and inside conditional `after` branches). -/
theorem spl_after_post (spl : SplTransferCall (Fin n) α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) {dirty : List (Fin ms.length)}
    {st mid post : SvmState} {hCpi : VerifyCpiHandler} {a : α} {bVal : β}
    (hPol : CpiPolicyAgave pid hCpi) (hMem : st.mem = b.sPre.mem)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    (hNeSD : spl.src ≠ spl.dst) (hTokKey : b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId)
    (hPrefix : MemStackOr st mid (dirtyData b dirty))
    (hHand : mid.cpiHandler = hCpi) (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hwDirty : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (prefixIndex n hLen spl.src :: prefixIndex n hLen spl.dst :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ acct, c.accts key = some acct → acct.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (prefixIndex n hLen spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (prefixIndex n hLen spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : prefixIndex n hLen spl.src ∉ dirty)
    (hCleanDst : prefixIndex n hLen spl.dst ∉ dirty)
    (hRun : spl.run a bVal (pCur b hLen) mid = .ok () post) :
    TransferFrame b dirty post (spl.transferSlots b hLen hNd hNeSD hTokKey) (spl.amount a bVal) ∧
    spl.auth.AuthOk (pIn hLen) sg a := by
  exact spl_after_post_slots spl b (prefixIndex n hLen) hPol hMem hNd
    (fun eq => hNeSD (SplTransferCall.prefixIndex_inj eq)) hTokKey hPrefix hHand hCaller hPriv
    hSpLo hSpHi hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst hRun

/-- Generic post-CPI extractor for any `VerifiedCpiHandler2` using `h.after = splAfter spl`:
    from `h.entry ... = .ok () post`, extracts BOTH local writes (`h.PostSpec`) AND the committed
    SPL debit/credit/non-overflow/untouched-account `TransferFrame` and signer/PDA authorization. -/
theorem backward_spl_ok_prefix (spl : SplTransferCall (Fin n) α β) (hAfter : h.after = splAfter spl)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) {st : SvmState} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hMem : st.mem = b.sPre.mem) (dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    (hNeSD : spl.src ≠ spl.dst) (hTokKey : b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = hCpi) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b
      [prefixIndex n hLen spl.src, prefixIndex n hLen spl.dst,
       prefixIndex n hLen h.first, prefixIndex n hLen h.second])
    (hLive₁ : (b.acct (prefixIndex n hLen h.first)).lamports ≠ 0)
    (hLive₂ : (b.acct (prefixIndex n hLen h.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (prefixIndex n hLen spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (prefixIndex n hLen spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.entry clock dupErr ACC_MEM_LO st = .ok () post) :
    h.SplPostSpec spl b hLen hNd hNeSD hTokKey slot w post := by
  let idx := prefixIndex n hLen
  let x := pIn hLen
  have hPost := h.backward_ok_prefix bound b hMem dupErr hLen hNd time.run hOk
  refine ⟨hPost, ?_⟩
  obtain ⟨hIx, hSat, hDist, hRest⟩ := hPost
  cases hR : h.read.eval (pIn hLen) with
  | error _ =>
    rw [hR] at hRest
    exact False.elim hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest ⊢
    cases hC : (h.compute a slot).eval with
    | error _ =>
      rw [hC] at hRest
      exact False.elim hRest
    | ok bVal =>
      rw [hC] at hRest
      dsimp only at hRest ⊢
      have hEv : h.toCpiUpdate2.eval x slot =
          .ok (a, bVal, (h.fields₁ a slot bVal).words, (h.fields₂ a slot bVal).words) :=
        (h.toCpiUpdate2.eval_ok x slot a bVal _ _).mpr
          ⟨hIx, (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mpr ⟨hSat, hDist, hR⟩,
            hC, rfl, rfl⟩
      obtain ⟨_, hWr₁, _, hFit₁, hWr₂, _, hFit₂⟩ := safe x slot a bVal _ _ hEv
      let dirty : List (Fin ms.length) := [idx h.first, idx h.second]
      let mid := h.toCpiUpdate2.midState b idx w (h.fields₁ a slot bVal).words (h.fields₂ a slot bVal).words
      obtain ⟨hPrefix, hH, hC, hP, hS⟩ := h.midState_memStackOr hNd time.mem hFit₁ hFit₂
      have hwDirty : ∀ j ∈ dirty, WritableSlot b j := fun j hj => by
        simp only [dirty, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact ⟨hNd h.first, hWr₁⟩
        · exact ⟨hNd h.second, hWr₂⟩
      have hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0 := fun j hj => by
        simp only [dirty, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact hLive₁
        · exact hLive₂
      rw [hAfter] at hRest
      exact spl_after_post spl b hPol hMem hLen hNd hNeSD hTokKey hPrefix
        (hH.trans hHand) (hC.trans hCaller) (hP.trans hPriv) (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi)
        hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam
        (prefixIndex_not_mem_pair hCleanSrc₁ hCleanSrc₂)
        (prefixIndex_not_mem_pair hCleanDst₁ hCleanDst₂) hRest

/-- If the handler succeeded, the token program is one that the declaration accepts. -/
theorem spl_program_of_ok_prefix (spl : SplTransferCall (Fin n) α β) (hAfter : h.after = splAfter spl)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) {st : SvmState} (hMem : st.mem = b.sPre.mem) (dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO st = .ok () post) :
    spl.programs.allows (b.key (prefixIndex n hLen spl.tokProg)) = true := by
  let x := pIn hLen
  obtain ⟨hIx, hSat, hDist, hRest⟩ := h.backward_ok_prefix bound b hMem dupErr hLen hNd time.run hOk
  cases hR : h.read.eval (pIn hLen) with
  | error _ =>
    rw [hR] at hRest
    exact False.elim hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest
    cases hC : (h.compute a slot).eval with
    | error _ =>
      rw [hC] at hRest
      exact False.elim hRest
    | ok bVal =>
      rw [hC] at hRest
      dsimp only at hRest
      have hEv : h.toCpiUpdate2.eval x slot =
          .ok (a, bVal, (h.fields₁ a slot bVal).words, (h.fields₂ a slot bVal).words) :=
        (h.toCpiUpdate2.eval_ok x slot a bVal _ _).mpr
          ⟨hIx, (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mpr ⟨hSat, hDist, hR⟩,
            hC, rfl, rfl⟩
      obtain ⟨_, _, _, hFit₁, _, _, hFit₂⟩ := safe x slot a bVal _ _ hEv
      have hPrefix := (h.midState_memStackOr hNd time.mem hFit₁ hFit₂).1
      rw [hAfter] at hRest
      have key := slotKey_mid (hNd spl.tokProg)
        (show MemStackOr b.sPre _ _ from fun z hz => (hPrefix z hz).trans (congrFun hMem z))
      exact key ▸ (spl.run_ok_iff.mp hRest).1

/-- If the declaration accepts only SPL Token and the handler succeeded, SPL Token was called. This gives
    the `hTokKey` argument of `backward_spl_ok_prefix`. -/
theorem spl_token_of_ok_prefix (spl : SplTransferCall (Fin n) α β) (hAfter : h.after = splAfter spl)
    (classic : spl.programs = .classic) (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) {st : SvmState} (hMem : st.mem = b.sPre.mem) (dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO st = .ok () post) :
    b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId :=
  TokenPrograms.allows_classic.mp
    (classic ▸ h.spl_program_of_ok_prefix spl hAfter safe bound b hMem dupErr hLen hNd time hOk)

/-- Automatic `AfterReq` proof for a `VerifiedCpiHandler2` whose `after` is `splAfter spl`:
    proves both `Scope.grants` and `(spl.contract ...).Enabled` directly from `CpiPolicyAgave`. -/
theorem spl_after_req (spl : SplTransferCall (Fin n) α β) (hAfter : h.after = splAfter spl)
    (safe : h.toCpiUpdate2.Safe)
    (S : StrictInput.Prefix n c ms sg ix pid) (hLen : n ≤ ms.length)
    {slot : UInt64} {w : SvmState} {hCpi : VerifyCpiHandler} {pda : Pubkey → Pubkey → Prop}
    (hPol : CpiPolicyAgave pid hCpi)
    (hWMem : MemStackOr S.slots.sPre w (fun _ => False))
    (hHand : w.cpiHandler = hCpi) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNeSD : spl.src ≠ spl.dst) (hTokKey : S.slots.key (prefixIndex n hLen spl.tokProg) = splTokenProgId)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (pIn hLen) a pid k → pda pid k) :
    h.AfterReq S hLen slot w (spl.childScope (pIn hLen))
      (h.splBody spl (pIn hLen) slot ((h.localModel (pIn hLen) slot).apply c.acctOrEmpty)) pda := by
  let idx := prefixIndex n hLen
  let x := pIn hLen
  have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := fun j => S.full _ j.isLt
  intro v res fs₁ fs₂ t hEv hRun
  have hEv' : h.toCpiUpdate2.eval x slot = .ok (v, res, fs₁, fs₂) := hEv
  obtain ⟨_, _, _, hFit₁, _, _, hFit₂⟩ := safe x slot v res fs₁ fs₂ hEv'
  let dirty : List (Fin ms.length) := [idx h.first, idx h.second]
  let mid := h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂
  obtain ⟨hPreB, hH, hC, hP, hS⟩ := h.midState_memStackOr hNd hWMem hFit₁ hFit₂
  have hKeyNe : ∀ {k₁ k₂ : Fin n}, k₁ ≠ k₂ → x.key k₁ ≠ x.key k₂ := fun {k₁ k₂} hNe =>
    S.slots.key_ne (fun hEq => hNe (SplTransferCall.prefixIndex_inj hEq)) (hNd k₁) (hNd k₂)
  have hMidAcctEq : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second →
      (h.localModel x slot).apply c.acctOrEmpty (x.key k) = x.acct k := fun {k} h1 h2 => by
    unfold localModel Query.CpiUpdate2.localModel
    rw [hEv']
    simp only [Query.CpiUpdate2.localContract, Contract.apply, toCpiUpdate2]
    rw [Query.Update2.words_other (x.key h.second) (x.key k) fs₂ _ (hKeyNe h2),
      Query.Update2.words_other (x.key h.first) (x.key k) fs₁ _ (hKeyNe h1)]
    rfl
  have hMidSrc := hMidAcctEq hCleanSrc₁ hCleanSrc₂
  have hMidDst := hMidAcctEq hCleanDst₁ hCleanDst₂
  let slots := spl.transferSlots S.slots hLen hNd hNeSD hTokKey
  obtain ⟨hTokLo, hTokNW, hTokKeyMid, hSrcLo, hSrcNW, hDstLo, hDstNW, hMintLo, hMintNW,
    hAuthLo, hAuthNW, hKeySD, hDisjSD⟩ := TxCommitFrame.transfer_geometry slots hPreB
  dsimp only [slots, SplTransferCall.transferSlots] at hTokLo hTokNW hTokKeyMid hSrcLo hSrcNW hDstLo hDstNW
  dsimp only [slots, SplTransferCall.transferSlots] at hMintLo hMintNW hAuthLo hAuthNW hKeySD hDisjSD
  have hHdrInfo := fun j => S.slots.slot_hdr_info_of_unchanged (hNd j)
    (S.slots.hdr_unchanged_of_inDirtyDataSlots hPreB (hNd j))
  obtain ⟨_, hSrcOwn, hSrcLen, _, _⟩ := hHdrInfo spl.src
  obtain ⟨_, hDstOwn, hDstLen, _, _⟩ := hHdrInfo spl.dst
  have hBalEq : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second →
      (x.acct k).data.size = 165 →
      splBalance mid (S.slots.slotPtr (idx k).val) = (x.acct k).splAmount := fun {k} h1 h2 hSz => by
    have hCleanData := (S.slots.slot_unchanged_of_memStackOr
      (hPreB.weaken fun _ => S.slots.inDirtyDataSlots_sub_inDirtySlots) (hNd k) (fun hMem =>
        prefixIndex_not_mem_pair h1 h2 (by
          obtain ⟨j, hj, he⟩ := List.mem_map.mp hMem
          exact (Fin.ext he : j = idx k) ▸ hj))).2
    have hFits : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (UInt64.ofNat (S.slots.acct (idx k)).data.size).toNat := by
      change SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (UInt64.ofNat (x.acct k).data.size).toNat
      rw [hSz]
      decide
    have hMemPre := hCleanData.readU64 (S.slots.slot_spanValid (hNd k)).1 hFits
    unfold splBalance ChainAcct.splAmount
    change mid.readU64 (S.slots.dataPtr (idx k).val + 64) = _
    rw [← hMemPre]
    exact serializeTx_slot_readU64 c ms sg ix pid S.slots.hB (idx k).isLt
      (S.slots.hNonDup _ (hNd k)) 64 (by
        change 72 ≤ (x.acct k).data.size
        omega)
  have hPrivMid : mid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := hP.trans hPriv
  have hMkGoal : ∀ (hBalLe : (spl.amount v res).toNat ≤ (splBalance mid (S.slots.slotPtr (idx spl.src).val)).toNat)
      (hNoOv : (splBalance mid (S.slots.slotPtr (idx spl.dst).val)).toNat + (spl.amount v res).toNat < 2 ^ 64)
      (hSW : SplTokenSpecs.accCallerWritable mid (S.slots.slotPtr (idx spl.src).val) = true)
      (hDW : SplTokenSpecs.accCallerWritable mid (S.slots.slotPtr (idx spl.dst).val) = true)
      (hOwnS : accOwner mid (S.slots.slotPtr (idx spl.src).val) = splTokenProgId)
      (hOwnD : accOwner mid (S.slots.slotPtr (idx spl.dst).val) = splTokenProgId)
      (hLenS : mid.readU64 (S.slots.slotPtr (idx spl.src).val + ABI.accDataLenOffset) = 165)
      (hLenD : mid.readU64 (S.slots.slotPtr (idx spl.dst).val + ABI.accDataLenOffset) = 165)
      (hAuth : x.key spl.authAcct ∈ sg ∨ pda pid (x.key spl.authAcct)),
      (⟨pid, ms, sg⟩ : Scope).grants (spl.childScope x) pda ∧
        (h.splBody spl x slot ((h.localModel x slot).apply c.acctOrEmpty)).Enabled pda
          (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
    intro hBalLe hNoOv hSW hDW hOwnS hOwnD hLenS hLenD hAuth
    have hWrSrc : metaIsWritable ms (x.key spl.src) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.slots.hB hPrivMid
        (idx spl.src).isLt (S.slots.hNonDup _ (hNd spl.src))).mp hSW
    have hWrDst : metaIsWritable ms (x.key spl.dst) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.slots.hB hPrivMid
        (idx spl.dst).isLt (S.slots.hNonDup _ (hNd spl.dst))).mp hDW
    have hSzS : (x.acct spl.src).data.size = 165 := by
      have hBnd := (S.slots.slot_info (hNd spl.src)).2.1
      have hEq := congrArg UInt64.toNat (hSrcLen.symm.trans hLenS)
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hEq
    have hSzD : (x.acct spl.dst).data.size = 165 := by
      have hBnd := (S.slots.slot_info (hNd spl.dst)).2.1
      have hEq := congrArg UInt64.toNat (hDstLen.symm.trans hLenD)
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hEq
    have hBS := hBalEq hCleanSrc₁ hCleanSrc₂ hSzS
    have hBD := hBalEq hCleanDst₁ hCleanDst₂ hSzD
    rw [hBS] at hBalLe
    rw [hBD] at hNoOv
    refine ⟨(spl.childScope_grants_iff x ⟨pid, ms, sg⟩ pda).mpr ⟨hWrSrc, hWrDst, hAuth⟩, ?_⟩
    unfold splBody ofExcept
    rw [hEv]
    rw [spl.contract_enabled_token hTokKey, Contract.splTransfer_enabled, hMidSrc, hMidDst]
    refine ⟨hKeyNe hNeSD, UInt64.le_iff_toNat_le.mpr hBalLe, hNoOv, ?_, ?_, by omega, ?_, ?_, by omega⟩
    · simp [SplTransferCall.childScope, metaIsWritable]
    · exact (hSrcOwn.symm.trans hOwnS).trans hTokKey.symm
    · simp [SplTransferCall.childScope, metaIsWritable]
    · exact (hDstOwn.symm.trans hOwnD).trans hTokKey.symm
  rw [hAfter] at hRun
  change spl.run v res (pCur S.slots hLen) mid = .ok () t at hRun
  have hRun := (spl.run_slots (idx := prefixIndex n hLen) (hNd spl.tokProg) hPreB hTokKey).symm.trans hRun
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo
    obtain ⟨_, _, _, _, hBalLe, hNoOv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hSW, hDW, hSig, _, _, hOwnS, hOwnD, hLenS, hLenD, _, _⟩ :=
      SplTokenSpecs.tokenTransferChecked_general_ok hPol (hH.trans hHand)
        (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi)
        hTokLo hTokNW hTokKeyMid
        hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hKeySD hDisjSD
        (by simpa [SplTransferCall.send, hAuth, SplTransferCall.authAcct, SplAuthKind.acct,
          Query.slotCursor] using hRun)
    rcases hSig with ⟨a, hMem, hKeyEq, hSigA⟩
    rw [TxCommitFrame.transfer_slot_key_eq_authority slots hPreB (a := a)
      (by simpa [slots, SplTransferCall.transferSlots, SplTransferCall.authAcct, SplAuthKind.acct, hAuth] using hMem)
      (by simpa [slots, SplTransferCall.transferSlots, SplTransferCall.authAcct, SplAuthKind.acct, hAuth] using hKeyEq)]
      at hSigA
    have hInSg : x.key spl.authAcct ∈ sg :=
      (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid S.slots.hB hPrivMid
        (idx spl.authAcct).isLt (S.slots.hNonDup _ (hNd spl.authAcct))).mp hSigA
    exact hMkGoal hBalLe hNoOv hSW hDW hOwnS hOwnD hLenS hLenD (Or.inl hInSg)
  | pda auth tag seedAcct bump =>
    rw [hAuth] at hSpLo
    obtain ⟨hSeedLo, hSeedNW, hSeedKey⟩ := seedKeyPtr_props (i := idx seedAcct) (hNd seedAcct) hPreB
    obtain ⟨_, _, _, _, hBalLe, hNoOv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hSW, hDW, hDerPda, _, _, hOwnS, hOwnD, hLenS, hLenD, _, _⟩ :=
      SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol (hH.trans hHand)
        (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi)
        hTokLo hTokNW hTokKeyMid
        hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hSeedLo hSeedNW hKeySD hDisjSD
        (by simpa [SplTransferCall.send, hAuth, SplTransferCall.authAcct, SplAuthKind.acct,
          Query.slotCursor] using hRun)
    have hAuthOr : x.key spl.authAcct ∈ sg ∨ pda pid (x.key spl.authAcct) := by
      by_cases hMem : x.key spl.authAcct ∈ sg
      · exact Or.inl hMem
      · refine Or.inr (hPda v (x.key spl.authAcct) ?_)
        have hD := hDerPda fun a ha hEq => by
          rw [TxCommitFrame.transfer_slot_key_eq_authority slots hPreB (a := a)
            (by simpa [slots, SplTransferCall.transferSlots, SplTransferCall.authAcct,
              SplAuthKind.acct, hAuth] using ha)
            (by simpa [slots, SplTransferCall.transferSlots, SplTransferCall.authAcct,
              SplAuthKind.acct, hAuth] using hEq)]
          exact Bool.eq_false_iff.mpr fun hT => hMem
            ((SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid S.slots.hB hPrivMid
              (idx spl.authAcct).isLt (S.slots.hNonDup _ (hNd spl.authAcct))).mp hT)
        rw [hSeedKey, hC, hCaller, (hHdrInfo spl.authAcct).1] at hD
        simpa [SplAuthKind.pdaPred, hAuth, SplTransferCall.authAcct, SplAuthKind.acct,
          x, Query.inputs, TxSlotBundle.key, TxSlotBundle.accMeta] using hD
    exact hMkGoal hBalLe hNoOv hSW hDW hOwnS hOwnD hLenS hLenD hAuthOr

/-- One-call `Contract.Validates` composition for any `VerifiedCpiHandler2` using `h.after = splAfter spl`:
    discharges `AfterReq` automatically via `spl_after_req` and composes with the caller's forward
    SPL writeback witness (e.g. via `Query.CpiUpdate2.CpiWriteback.of_splTokenTransferV1`). -/
theorem cpi_compose_spl (spl : SplTransferCall (Fin n) α β) (hAfter : h.after = splAfter spl)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hMem : st.mem = S.slots.sPre.mem)
    (dupErr slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = hCpi) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNeSD : spl.src ≠ spl.dst) (hTokKey : S.slots.key (prefixIndex n hLen spl.tokProg) = splTokenProgId)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (pIn hLen) a pid k → pda pid k)
    (after_ok : ∀ v res fs₁ fs₂, h.eval (pIn hLen) slot = .ok (v, res, fs₁, fs₂) →
      (⟨pid, ms, sg⟩ : Scope).grants (spl.childScope (pIn hLen)) pda →
      (spl.contract ((h.localModel (pIn hLen) slot).apply c.acctOrEmpty) (pIn hLen) v res).Enabled
        pda (spl.childScope (pIn hLen)) ((h.localModel (pIn hLen) slot).apply c.acctOrEmpty) →
      let mid := h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂
      ∃ t, spl.run v res (pCur S.slots hLen) mid = .ok () t ∧
        Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ (spl.childScope (pIn hLen))
          (h.localModel (pIn hLen) slot)
          (spl.contract ((h.localModel (pIn hLen) slot).apply c.acctOrEmpty) (pIn hLen) v res) mid t) :
    (h.splModel spl (pIn hLen) slot c.acctOrEmpty).Validates pda ⟨pid, ms, sg⟩ c
      (h.entry clock dupErr ACC_MEM_LO st) := by
  have hWMem : MemStackOr S.slots.sPre w (fun _ => False) := fun z hz => (time.mem z hz).trans (congrFun hMem z)
  refine h.cpi_compose_prefix safe bound S hMem dupErr slot hLen time
    (h.spl_after_req spl hAfter safe S hLen hPol hWMem hHand hCaller hPriv hSpLo hSpHi
      hNeSD hTokKey hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ hPda)
    fun v res fs₁ fs₂ hEv hGr hEn => ?_
  have hEn' : (spl.contract ((h.localModel (pIn hLen) slot).apply c.acctOrEmpty) (pIn hLen) v res).Enabled
      pda (spl.childScope (pIn hLen)) ((h.localModel (pIn hLen) slot).apply c.acctOrEmpty) := by
    simpa [splBody, ofExcept, hEv] using hEn
  obtain ⟨t, hRun, hWb⟩ := after_ok v res fs₁ fs₂ hEv hGr hEn'
  refine ⟨t, ?_, ?_⟩
  · simpa [hAfter, splAfter, SplTransferCall.after] using hRun
  · simpa [splBody, ofExcept, hEv] using hWb

end SplPrefix
end VerifiedCpiHandler2

end LeanSVM.Verify.VerifiedCpiHandler
