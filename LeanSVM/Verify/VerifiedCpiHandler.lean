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
  cases res with
  | error _ => simp [ofExcept, Contract.Enabled]
  | ok _ => simp [ofExcept]

theorem ofExcept_foreign (res : Except ε α) (body : α → Contract) (hNe : pid ≠ owner)
    (hBody : ∀ v, res = .ok v → (body v).Foreign owner pid) :
    (ofExcept res body).Foreign owner pid := by
  cases hR : res with
  | error _ => exact hNe
  | ok v => exact hBody v hR

theorem Exact.of_guard (cond : Bool) (body : Contract) (hBody : cond = true → body.Enabled pda s db) :
    Exact (guardContract cond body) (cond = true) pda s db := ⟨fun h => h.1, fun hc => ⟨hc, hBody hc⟩⟩

theorem Exact.of_except (res : Except ε α) (body : α → Contract)
    (hBody : ∀ v, res = .ok v → (body v).Enabled pda s db) :
    Exact (ofExcept res body) (res.isOk = true) pda s db := by
  cases res with
  | error _ => simp [Exact, ofExcept, Contract.Enabled, Except.isOk, Except.toBool]
  | ok v =>
    simp only [Exact, ofExcept, Except.isOk, Except.toBool, iff_true]
    exact hBody v rfl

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
    (h : a.Enabled pda s db ↔ ∃ v, r = .ok v) : Exact a (r.isOk = true) pda s db := by
  refine h.trans ?_
  cases r with
  | error _ => simp [Except.isOk, Except.toBool]
  | ok _ => simp [Except.isOk, Except.toBool]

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
      (s.writeU64 (dp + o) v).mem (dp + UInt64.ofNat j) = byteArrayRead ba j := by
    intro j hj hJ
    have hL : (dp + UInt64.ofNat j).toNat = dp.toNat + j := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hNotIn : ¬ inSpan (dp + o) 8 (dp + UInt64.ofNat j) := by
      intro hIn
      have : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan at hIn
      omega
    exact (mem_writeU64_outside_span s (dp + o) _ v (by omega) hNotIn).trans (hPre j hj)
  have hRB := readByteArray_patch_one hNW (SvmState.readU64_writeU64_same s (dp + o) v) hOut
  intro off hoff
  rw [patch_size] at hoff
  have hlt : off < (readByteArray (s.writeU64 (dp + o) v) dp ba.size).size := by
    simpa only [readByteArray, ByteArray.size, Array.size_ofFn] using hoff
  have hL : byteArrayRead (readByteArray (s.writeU64 (dp + o) v) dp ba.size) off =
      (s.writeU64 (dp + o) v).mem (dp + UInt64.ofNat off) := by
    rw [byteArrayRead, dite_eq_left hlt]
    change (Array.ofFn _)[off]'_ = _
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
    have hPre' : ∀ off, off < (db' k).data.size →
        (s.writeU64 (dp + f.1) f.2).mem (dp + UInt64.ofNat off) = byteArrayRead (db' k).data off := by
      rw [hData']
      exact mem_writeU64_patch_byte hNW (hFit f List.mem_cons_self) hPre
    intro off hoff
    exact ih (s := s.writeU64 (dp + f.1) f.2) (db := db') (hSz'.symm ▸ hNW)
      (hSz'.symm ▸ fun g hg => hFit g (List.mem_cons_of_mem f hg)) hPre' off (hSz'.symm ▸ hoff)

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
  have hData : readByteArray post (dataPtr slot) len.toNat = ((Contract.words key fs).apply db key).data := by
    refine readByteArray_eq_of_bytes (hMeta.2.2.2.trans cSlot.size) fun off hoff => ?_
    rw [cSlot.data off hoff, hTCal]
    exact mem_writeWords_eq_words fs hCalNW hFit hCsMem off (cSlot.size.symm ▸ hoff)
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
      (∀ off, off < lenJ.toNat →
        cs.mem (dataPtr (accPtr ACC_MEM_LO cSpecs j.val) + UInt64.ofNat off) =
          byteArrayRead (aLoc.apply c.acctOrEmpty (routeKey hLen route j)).data off) ∧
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

@[inline] def toCpiUpdate2 : Query.CpiUpdate2 ι len α β where
  first := h.first
  second := h.second
  read := guardedRead h.specs h.errAlias h.distinct h.read
  compute := h.compute
  fields₁ := h.fields₁
  fields₂ := h.fields₂
  after := h.after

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
  rw [Query.CpiUpdate2.eval_ok] at hOk
  obtain ⟨hIx, hFull, hComp, rfl, rfl⟩ := hOk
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

/-- Shared CPI-success precondition: whenever `h.after` returns `.ok`, `child` is granted and enabled. -/
abbrev AfterReq (S : StrictInput.Prefix n c ms sg ix pid) (hLen : n ≤ ms.length) (slot : UInt64)
    (w : SvmState) (child : Scope) (body : Contract) (pda : Pubkey → Pubkey → Prop) : Prop :=
  ∀ v res fs₁ fs₂ t, h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
    h.after v slot res (Query.slotCursor S.slots (prefixIndex n hLen))
      (h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂) = .ok () t →
    (⟨pid, ms, sg⟩ : Scope).grants child pda ∧
      body.Enabled pda child
        ((h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot).apply c.acctOrEmpty)

theorem backward_ok_prefix (bound : h.toCpiUpdate2.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp dupErr : UInt64) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex n hLen
    h.PostSpec (Query.inputs c ms sg ix pid idx) slot (Query.slotCursor b idx) w post := by
  let st := { b.sPreCpi hCpi with stackSp := sp }
  have hParse := parsePrefixStrict_valid (s := st)
    n dupErr b (validSerializedInput_of_mem_eq (s1 := b.sPre) (s2 := st) rfl b.validInput) hLen hNd
  unfold entry at hOk
  rw [bind_ok hParse] at hOk
  exact h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b (prefixIndex n hLen) hNd (memStackOr_sPreCpi b hCpi sp) hIx) time hOk

private theorem entry_route_prefix (S : StrictInput.Prefix n c ms sg ix pid)
    (dupErr sp : UInt64) (hLen : n ≤ ms.length) (clock : SolanaM UInt64) :
    let st := { S.slots.sPre with stackSp := sp }
    h.entry clock dupErr ACC_MEM_LO st =
      h.toCpiUpdate2.run clock (Query.slotCursor S.slots (prefixIndex n hLen)) st := by
  dsimp only [entry, run]
  rw [bind_ok (parsePrefixStrict_valid (s := { S.slots.sPre with stackSp := sp })
    n dupErr S.slots (validSerializedInput_of_mem_eq (s1 := S.slots.sPre)
      (s2 := { S.slots.sPre with stackSp := sp }) rfl S.slots.validInput)
    hLen (fun j => S.full _ j.isLt))]

/-- Local no-CPI branch (`payout = 0`) validation on `StrictInput.Prefix n`. -/
theorem verify_local_prefix (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (after_mem : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      let mid := h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂
      ∃ t, h.after v slot res (Query.slotCursor S.slots (prefixIndex n hLen)) mid = .ok () t ∧
        t.mem = mid.mem) :
    (h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot).Validates (fun _ _ => False)
      ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO { S.slots.sPre with stackSp := sp }) :=
  h.toCpiUpdate2.verify_local safe bound S.slots (prefixIndex n hLen)
    (fun j => S.full _ j.isLt) sp slot time (h.entry_route_prefix S dupErr sp hLen clock) after_mem

/-- Generic two-program CPI composition lifting `Query.CpiUpdate2.verify_cpi` onto `h.entry`. -/
theorem cpi_compose_prefix (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState} {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (after_req : h.AfterReq S hLen slot w child body pda)
    (after_ok : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      (⟨pid, ms, sg⟩ : Scope).grants child pda →
      body.Enabled pda child
        ((h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot).apply c.acctOrEmpty) →
      let mid := h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂
      ∃ t, h.after v slot res (Query.slotCursor S.slots (prefixIndex n hLen)) mid = .ok () t ∧
        Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ child
          (h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot) body mid t) :
    (h.cpiModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot child body).Validates pda
      ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO { S.slots.sPre with stackSp := sp }) :=
  h.toCpiUpdate2.verify_cpi safe bound S.slots (prefixIndex n hLen)
    (fun j => S.full _ j.isLt) sp slot time (h.entry_route_prefix S dupErr sp hLen clock)
    after_req after_ok

/-- Forwarded-CPI composition wiring `verify_cpi` directly through `CpiWriteback.of_forwarded`. -/
theorem cpi_compose_forwarded (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    (route : Fin m → Fin n × UInt8 × UInt8)
    {clock : SolanaM UInt64} {w : SvmState} {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (hChildRo : ChildRoUnforwarded c ms sg child route) (after_req : h.AfterReq S hLen slot w child body pda)
    (after_fwd : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      let aLoc := h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot
      let mid := h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂
      (⟨pid, ms, sg⟩ : Scope).grants child pda → body.Enabled pda child (aLoc.apply c.acctOrEmpty) →
      ∃ (post vSt uSt tSt cs tCal : SvmState) (call : CpiCallArgs) (prog : AccountView)
        (cpiIx : ByteSlice) (reserve : Nat) (ixLen : UInt64)
        (F : ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen),
        h.after v slot res (Query.slotCursor S.slots (prefixIndex n hLen)) mid = .ok () post ∧
        FwdWritableSlots F body) :
    (h.cpiModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot child body).Validates pda
      ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO { S.slots.sPre with stackSp := sp }) := by
  refine h.cpi_compose_prefix safe bound S dupErr sp slot hLen time after_req fun v res fs₁ fs₂ hEv hGr hEn => ?_
  obtain ⟨post, _, _, _, _, _, _, _, _, _, _, F, hAfter, hWr⟩ := after_fwd v res fs₁ fs₂ hEv hGr hEn
  exact ⟨post, hAfter, CpiWriteback.of_forwarded F hChildRo hWr⟩

/-- One-call composition for the 2-account word-patch + SPL Token transfer callee pattern. -/
theorem cpi_compose_words2_spl (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    (route : Fin m → Fin n × UInt8 × UInt8)
    (j1 j2 jSrc jDst : Fin m) (len1 len2 lenSrc lenDst o1a v1a o1b v1b o2 v2 amt : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {child : Scope} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (hChildRo : ChildRoUnforwarded c ms sg child route)
    (after_req : h.AfterReq S hLen slot w child
      (.seq (.words (routeKey hLen route j1) [(o1a, v1a), (o1b, v1b)])
        (.seq (.words (routeKey hLen route j2) [(o2, v2)])
          (.splTransfer ((h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot).apply c.acctOrEmpty)
            (routeKey hLen route jSrc) (routeKey hLen route jDst) amt))) pda)
    (after_w2s : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      let aLoc := h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot
      let bodyC : Contract := .seq (.words (routeKey hLen route j1) [(o1a, v1a), (o1b, v1b)])
        (.seq (.words (routeKey hLen route j2) [(o2, v2)])
          (.splTransfer (aLoc.apply c.acctOrEmpty) (routeKey hLen route jSrc) (routeKey hLen route jDst) amt))
      (⟨pid, ms, sg⟩ : Scope).grants child pda → bodyC.Enabled pda child (aLoc.apply c.acctOrEmpty) →
      let mid := h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂
      ∃ (post vSt uSt tSt cs stg tCal : SvmState) (call : CpiCallArgs) (prog : AccountView)
        (cpiIx : ByteSlice) (reserve : Nat) (ixLen : UInt64)
        (F : ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen),
        h.after v slot res (Query.slotCursor S.slots (prefixIndex n hLen)) mid = .ok () post ∧
        (∀ j : Fin m, FwdCalleeNonDup F j) ∧
        Words2SplCallee c hLen route aLoc cs stg tCal (cpiCalleeAccSpecs uSt.mem (call.inv uSt))
          j1 j2 jSrc jDst len1 len2 lenSrc lenDst o1a v1a o1b v1b o2 v2 amt) :
    let aLoc := h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot
    let bodyC : Contract := .seq (.words (routeKey hLen route j1) [(o1a, v1a), (o1b, v1b)])
      (.seq (.words (routeKey hLen route j2) [(o2, v2)])
        (.splTransfer (aLoc.apply c.acctOrEmpty) (routeKey hLen route jSrc) (routeKey hLen route jDst) amt))
    (h.cpiModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot child bodyC).Validates pda
      ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO { S.slots.sPre with stackSp := sp }) := by
  refine h.cpi_compose_prefix safe bound S dupErr sp slot hLen time after_req fun v res fs₁ fs₂ hEv hGr hEn => ?_
  obtain ⟨post, _, _, _, _, _, _, _, _, _, _, _, F, hAfter, hNdAll, hW⟩ := after_w2s v res fs₁ fs₂ hEv hGr hEn
  exact ⟨post, hAfter, CpiWriteback.of_forwarded_words2_spl F hChildRo hNdAll hW⟩

/-- Direct caller-`VerifiedCpiHandler2` -> callee-`VerifiedHandler` composition for arbitrary
    word lists via `ForwardedCpi` + `slot_committed_of_writeWords`. -/
theorem cpi_compose_handler {cLen : UInt64} {cα cβ : Type}
    (callee : VerifiedHandler (Fin m) cLen cα cβ)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded) (calleeSafe : callee.toUpdate.Safe)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot cSlot : UInt64) (hLen : n ≤ ms.length)
    (route : Fin m → Fin n × UInt8 × UInt8) {clock : SolanaM UInt64} {w : SvmState}
    {child : Scope} {cx : Query.Inputs (Fin m)} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (hCxKey : ∀ j : Fin m, cx.key j = routeKey hLen route j)
    (hCxAcct : ∀ j : Fin m,
      cx.acct j = (h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot).apply
        c.acctOrEmpty (routeKey hLen route j))
    (hChildRo : ChildRoUnforwarded c ms sg child route)
    (after_req : h.AfterReq S hLen slot w child (callee.model cx cSlot) pda)
    (after_callee : ∀ v res fs₁ fs₂ cFs,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      callee.toUpdate.eval cx cSlot = .ok cFs →
      let aLoc := h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot
      let mid := h.toCpiUpdate2.midState S.slots (prefixIndex n hLen) w fs₁ fs₂
      (⟨pid, ms, sg⟩ : Scope).grants child pda → (callee.model cx cSlot).Enabled pda child (aLoc.apply c.acctOrEmpty) →
      ∃ (post vSt uSt tSt cs tCal : SvmState) (call : CpiCallArgs) (prog : AccountView)
        (cpiIx : ByteSlice) (reserve : Nat) (ixLen : UInt64)
        (F : ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen),
        h.after v slot res (Query.slotCursor S.slots (prefixIndex n hLen)) mid = .ok () post ∧
        CalleeHandlerSlots F callee.target cFs) :
    (h.cpiModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot child (callee.model cx cSlot)).Validates pda
      ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO { S.slots.sPre with stackSp := sp }) := by
  refine h.cpi_compose_forwarded safe bound S dupErr sp slot hLen route time hChildRo after_req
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
    obtain ⟨lenJ, hNdJ, hSzJ, hMaxJ, hImgJ, hCsMemJ, hTgt, hOther⟩ := hSlots j hW
    have hCom := mkCom lenJ hNdJ hSzJ hMaxJ hImgJ
    let aLoc := h.localModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot
    rw [(aLoc.metadata c.acctOrEmpty (routeKey hLen route j)).2.2.1.symm]
    by_cases hEq : j = callee.target
    · subst hEq
      obtain ⟨hNW, hTCal⟩ := hTgt rfl
      have hFit : Contract.Fits (aLoc.apply c.acctOrEmpty (routeKey hLen route callee.target)).data.size cFs := by
        have hSafe : Contract.Fits (cx.acct callee.target).data.size cFs := (calleeSafe cx cSlot cFs hCEv).2.2
        rwa [hCxAcct callee.target] at hSafe
      refine (slot_committed_of_writeWords hCom (hSzJ.symm ▸ hNW) hFit
        (fun off hoff => hCsMemJ off (hSzJ ▸ hoff)) hTCal).trans ?_
      simp only [VerifiedHandler.model, Query.Update.model, VerifiedHandler.toUpdate] at hCEv ⊢
      rw [hCEv, hCxKey callee.target]
      rfl
    · have hKeyNe : routeKey hLen route j ≠ cx.key callee.target := by
        rw [hCxKey callee.target]
        exact txAccSpecs_nonDup_key_ne c ms sg
          (Nat.lt_of_lt_of_le (route j).1.isLt hLen) (Nat.lt_of_lt_of_le (route callee.target).1.isLt hLen)
          (fun hEq' => hEq (F.routeInj (Fin.ext hEq')))
          (of_decide_eq_true (S.full ⟨_, Nat.lt_of_lt_of_le (route j).1.isLt hLen⟩ (route j).1.isLt))
          (of_decide_eq_true
            (S.full ⟨_, Nat.lt_of_lt_of_le (route callee.target).1.isLt hLen⟩ (route callee.target).1.isLt))
      exact (slot_committed_unchanged hCom fun off hoff => (hOther hEq off hoff).trans (hCsMemJ off hoff)).trans
        (callee.nonTarget_apply_eq cx cSlot (aLoc.apply c.acctOrEmpty) hKeyNe).symm

/-- Lift any `cpiModel` `Validates` (from `cpi_compose_*`) straight to certified ELF `CheckedResult`. -/
theorem cpi_checked_result {sz hex} (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (hVal : (h.cpiModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot child body).Validates
      pda ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO { S.slots.sPre with stackSp := sp }))
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn
      (h.cpiModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot child body) pda ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ hVal).checked_result art obs S.bounds

end PrefixCompose
end VerifiedCpiHandler2

/-! ### 4. Layer-2 `VerifiedCloseHandler` (Backed by `Query.Close`) -/

/-- Anchor-like declarative account-close handler (clears `target`, drains lamports to `dest`, reaps). -/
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

@[inline] def toClose : Query.Close ι len α β where
  target := h.target
  dest := h.dest
  read := guardedRead h.specs h.errAlias h.distinct h.read
  compute := h.compute
  fields := h.fields
  event := h.event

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
  rw [Query.Close.eval_ok] at hOk
  obtain ⟨hIx, _, a, hFull, b, hComp, rfl⟩ := hOk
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
  | error e =>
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
    (neD : k ≠ x.key h.dest) (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    result k = c.accts k := by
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

/-- Rent-reclaim theorem: on an enabled close, `target` is reaped to `none`, `dest` receives
    `dest.lamports + target.lamports`, and `target`'s pre-reap data reflects clearing words `fs`. -/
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
  have hWrD' : metaIsWritable ms (x.key h.dest) = true := hWrD
  have hLive' : (x.acct h.dest).lamports + (x.acct h.target).lamports ≠ 0 := hDestLive
  have hDestApply : (h.model x slot).apply c.acctOrEmpty (x.key h.dest) =
      { x.acct h.dest with lamports := (x.acct h.dest).lamports + (x.acct h.target).lamports } := by
    unfold model Query.Close.model
    rw [show h.toClose.eval x slot = .ok fs from hEv]
    simp only [Query.Close.contract, Contract.apply, toClose, hNe', ↓reduceIte]
    rw [Query.Update2.words_other (x.key h.target) (x.key h.dest) fs c.acctOrEmpty hNe']
    rfl
  have hDestCommit : result (x.key h.dest) = some
      { x.acct h.dest with lamports := (x.acct h.dest).lamports + (x.acct h.target).lamports } := by
    rw [hRes]
    simp only [Contract.commit, hWrD', ↓reduceIte, hDestApply, beq_iff_eq]
    rw [ite_eq_right hLive']
  have hTgtApply : ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).lamports = 0 ∧
      ((h.model x slot).apply c.acctOrEmpty (x.key h.target)).data =
        ((Contract.words (x.key h.target) fs).apply c.acctOrEmpty (x.key h.target)).data := by
    unfold model Query.Close.model
    rw [show h.toClose.eval x slot = .ok fs from hEv]
    simp only [Query.Close.contract, Contract.apply, toClose, ↓reduceIte, Contract.words_lamports]
    exact ⟨UInt64.sub_self _, trivial⟩
  exact ⟨hOk, hRes ▸ h.toClose.reaped safe index slot ⟨fs, hEv⟩, hDestCommit, hTgtApply.1, hTgtApply.2⟩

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
  let st := { b.sPreCpi hCpi with stackSp := sp }
  let idx := prefixIndex n hLen
  have hParse := parsePrefixStrict_valid (s := st)
    n dupErr b (validSerializedInput_of_mem_eq (s1 := b.sPre) (s2 := st) rfl b.validInput) hLen hNd
  unfold entry at hOk
  rw [bind_ok hParse] at hOk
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
  exact h.backward_ok (x := Query.inputs c ms sg ix pid idx) (cur := Query.slotCursor b idx) (s := st)
    bound b.ixSlice_len_toNat (fun hIx => Query.decodeSlots b idx hNd (memStackOr_sPreCpi b hCpi sp) hIx)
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
    rw [bind_ok (parsePrefixStrict_valid (s := { S.slots.sPre with stackSp := sp })
      n dupErr S.slots (validSerializedInput_of_mem_eq (s1 := S.slots.sPre)
        (s2 := { S.slots.sPre with stackSp := sp }) rfl S.slots.validInput)
      hLen (fun j => S.full _ j.isLt))])

theorem verify_prefix_noClock (safe : h.toClose.Safe) (bound : h.toClose.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp : UInt64) (hLen : n ≤ ms.length) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    Verified (h.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      (h.entryNoClock dupErr ACC_MEM_LO) (Query.Close.dirty S.slots (idx h.target) (idx h.dest))
      (h.toClose.Written x 0 (S.slots.slotPtr (idx h.target)) (S.slots.slotPtr (idx h.dest)) S.slots.sPre) :=
  h.verify_prefix safe bound S dupErr sp 0 hLen (noClock_exec _)

theorem checked_result {sz hex} (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (safe : h.toClose.Safe) (bound : h.toClose.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn (h.model (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ (h.verify_prefix safe bound S dupErr sp slot hLen time).valid).checked_result art obs S.bounds

end ClosePrefix
end VerifiedCloseHandler

end LeanSVM.Verify.VerifiedCpiHandler
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedCpiHandler."
