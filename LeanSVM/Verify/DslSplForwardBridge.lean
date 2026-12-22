import LeanSVM.Verify.DslSplForward2022

/-!
Bridges for Item `#24` (`SafeDistinct` / `verify_cpi_state_distinct` using parse-level slot
distinctness) and Item `#22` (`TxSlotBundle` geometry, `Token2022DataApart`, universal
`CpiWriteback.of_splTransferFwdPost`, and forward `requireSafeCollateralMint` for 82B base mints).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### Section 1: Parse-Level Distinctness `SafeDistinct` & `verify_cpi_state_distinct` (Item #24) -/

/-- Like `Query.CpiUpdate2.Safe`, but takes parse-level distinctness `x.key u.first ≠ x.key u.second`
    as a premise so handlers parsed with strict non-duplicate accounts never need dead runtime
    alias checks between their two program-owned target accounts. -/
def SafeDistinct {ι α β : Type} {len : UInt64} (u : Query.CpiUpdate2 ι len α β) : Prop :=
  ∀ x slot a b fs₁ fs₂, x.key u.first ≠ x.key u.second → u.eval x slot = .ok (a, b, fs₁, fs₂) →
    x.writable u.first = true ∧ (x.acct u.first).owner = x.pid ∧ Contract.Fits (x.acct u.first).data.size fs₁ ∧
    x.writable u.second = true ∧ (x.acct u.second).owner = x.pid ∧ Contract.Fits (x.acct u.second).data.size fs₂

theorem Safe.toSafeDistinct {ι α β : Type} {len : UInt64} {u : Query.CpiUpdate2 ι len α β}
    (safe : u.Safe) : SafeDistinct u := fun x slot a b fs₁ fs₂ _ hEv => (safe x slot a b fs₁ fs₂ hEv).2

/-- The local and CPI handlers share the same guarded read. Once the handler's
    field proof supplies the two size bounds, the account specs justify both writes. -/
theorem guardedRead_writeTargets {ι α : Type} {l : Nat}
    (specs : List (ι × AccountSpec ι)) (errAlias : UInt64) (distinct : List (ι × ι))
    (read : Query ι l α) {x : Query.Inputs ι} {a : α} {first second : ι}
    {spec₁ spec₂ : AccountSpec ι} {fs₁ fs₂ : Contract.Words}
    (hMem₁ : (first, spec₁) ∈ specs) (hWr₁ : spec₁.writable = true) (hOwn₁ : spec₁.owner = .program)
    (hMem₂ : (second, spec₂) ∈ specs) (hWr₂ : spec₂.writable = true) (hOwn₂ : spec₂.owner = .program)
    (hR : (guardedRead specs errAlias distinct read).eval x = .ok a)
    (hFields : (∀ p ∈ specs, p.2.Sat x p.1) → (∀ p ∈ distinct, x.key p.1 ≠ x.key p.2) →
      read.eval x = .ok a → Contract.Fits spec₁.minSize.toNat fs₁ ∧ Contract.Fits spec₂.minSize.toNat fs₂) :
    x.writable first = true ∧ (x.acct first).owner = x.pid ∧ Contract.Fits (x.acct first).data.size fs₁ ∧
    x.writable second = true ∧ (x.acct second).owner = x.pid ∧ Contract.Fits (x.acct second).data.size fs₂ := by
  obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff specs errAlias distinct read x a).mp hR
  obtain ⟨hFit₁, hFit₂⟩ := hFields hSat hDist hRead
  have hS₁ := hSat (first, spec₁) hMem₁
  have hS₂ := hSat (second, spec₂) hMem₂
  have hO₁ : (x.acct first).owner = x.pid := by simpa [hOwn₁] using hS₁.owner
  have hO₂ : (x.acct second).owner = x.pid := by simpa [hOwn₂] using hS₂.owner
  exact ⟨hS₁.writable hWr₁, hO₁, hS₁.fitsWords hFit₁, hS₂.writable hWr₂, hO₂, hS₂.fitsWords hFit₂⟩

theorem VerifiedCpiHandler2.safeDistinct {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) {spec₁ spec₂ : AccountSpec ι}
    (hMem₁ : (h.first, spec₁) ∈ h.specs) (hWr₁ : spec₁.writable = true) (hOwn₁ : spec₁.owner = .program)
    (hMem₂ : (h.second, spec₂) ∈ h.specs) (hWr₂ : spec₂.writable = true) (hOwn₂ : spec₂.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → x.key h.first ≠ x.key h.second →
      h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits spec₁.minSize.toNat (h.fields₁ a slot b).words ∧
      Contract.Fits spec₂.minSize.toNat (h.fields₂ a slot b).words) :
    SafeDistinct h.toCpiUpdate2 := by
  intro x slot a b fs₁ fs₂ hNe hEv
  obtain ⟨hIx, hR, hC, rfl, rfl⟩ := (h.toCpiUpdate2.eval_ok x slot a b fs₁ fs₂).mp hEv
  exact guardedRead_writeTargets h.specs h.errAlias h.distinct h.read
    hMem₁ hWr₁ hOwn₁ hMem₂ hWr₂ hOwn₂ hR fun hSat hDist hRead =>
      hFields x a slot b hIx hSat hDist hNe hRead hC

theorem VerifiedCpiEffectHandler.safeDistinct {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiEffectHandler ι len α β) {spec₁ spec₂ : AccountSpec ι}
    (hMem₁ : (h.first, spec₁) ∈ h.specs) (hWr₁ : spec₁.writable = true) (hOwn₁ : spec₁.owner = .program)
    (hMem₂ : (h.second, spec₂) ∈ h.specs) (hWr₂ : spec₂.writable = true) (hOwn₂ : spec₂.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → x.key h.first ≠ x.key h.second →
      h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits spec₁.minSize.toNat (h.fields₁ a slot b).words ∧
      Contract.Fits spec₂.minSize.toNat (h.fields₂ a slot b).words) :
    SafeDistinct h.toCpiUpdate2 :=
  VerifiedCpiHandler2.safeDistinct h.toCpiHandler hMem₁ hWr₁ hOwn₁ hMem₂ hWr₂ hOwn₂ hFields

private theorem wordStores_eq_local (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit) (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem localModel_enabled_distinct {ι α β : Type} {len : UInt64} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {pda : Pubkey → Pubkey → Prop} (u : Query.CpiUpdate2 ι len α β) (safe : SafeDistinct u)
    (index : ι → Fin ms.length) (slot : UInt64)
    (hKeyNe : (Query.inputs c ms sg ix pid index).key u.first ≠
      (Query.inputs c ms sg ix pid index).key u.second) :
    let x := Query.inputs c ms sg ix pid index
    (u.localModel x slot).Enabled pda ⟨pid, ms, sg⟩ c.acctOrEmpty ↔ ∃ r, u.eval x slot = .ok r := by
  let x := Query.inputs c ms sg ix pid index
  dsimp only [Query.CpiUpdate2.localModel]
  cases eq : u.eval x slot with
  | error => simp [Query.CpiUpdate2.localContract, Contract.Enabled]
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨wr₁, own₁, fit₁, wr₂, own₂, fit₂⟩ := safe x slot v res fs₁ fs₂ hKeyNe eq
    have same₂ := Update2.words_other (x.key u.first) (x.key u.second) fs₁ c.acctOrEmpty hKeyNe.symm
    exact ⟨fun _ => ⟨(v, res, fs₁, fs₂), rfl⟩, fun _ =>
      ⟨Contract.words_enabled wr₁ own₁ fit₁, Contract.words_enabled wr₂ (same₂ ▸ own₂) (same₂ ▸ fit₂)⟩⟩

theorem run_to_mid_state_distinct {ι α β : Type} {len : UInt64} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {clock : SolanaM UInt64} {w : SvmState}
    (u : Query.CpiUpdate2 ι len α β) (safe : SafeDistinct u) (bound : u.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true) (hNe : index u.first ≠ index u.second)
    {st : SvmState} (hMem : st.mem = bs.sPre.mem) (slot : UInt64)
    {v : α} {res : β} {fs₁ fs₂ : Contract.Words}
    (time : TxExecState (fun _ => False) clock st slot w)
    (ok : u.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂)) :
    let mid := u.midState bs index w fs₁ fs₂
    u.run clock (Query.slotCursor bs index) st = u.after v slot res (Query.slotCursor bs index) mid ∧
    Contract.Encodes c ⟨pid, ms, sg⟩ ((u.localModel (inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) mid := by
  have hKeyNe : (Query.inputs c ms sg ix pid index).key u.first ≠
      (Query.inputs c ms sg ix pid index).key u.second :=
    bs.key_ne hNe (full u.first) (full u.second)
  obtain ⟨_, _, fit₁, _, _, fit₂⟩ := safe (Query.inputs c ms sg ix pid index) slot v res fs₁ fs₂ hKeyNe ok
  have hPerf := u.performs bound (x := Query.inputs c ms sg ix pid index) (p := Query.slotCursor bs index)
    bs.ixSlice_len_toNat (Query.decodeSlots (t := st) bs index full (Update.memStackOr_of_mem_eq hMem)) time.run
  rw [ok] at hPerf
  have hWMem : MemStackOr bs.sPre w (fun _ => False) := fun x hx => (time.mem x hx).trans (congrFun hMem x)
  refine ⟨hPerf.trans ((wordStores_eq_local ..).trans (wordStores_eq_local ..)), ?_⟩
  dsimp only [Query.CpiUpdate2.localModel]
  rw [ok]
  exact Update2.encode_words2 (s := ⟨pid, ms, sg⟩) (b := bs) (full u.first) (full u.second)
    hKeyNe fit₁ fit₂ hWMem rfl

/-- **THEOREM (`verify_cpi_state_distinct`, Item #24)**: Exact twin of `Query.CpiUpdate2.verify_cpi_state`
    requiring only `SafeDistinct` + parse-level slot distinctness `index u.first ≠ index u.second`,
    eliminating dead runtime alias checks between program-owned target accounts! -/
theorem verify_cpi_state_distinct {ι α β : Type} {len : UInt64} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (u : Query.CpiUpdate2 ι len α β) (safe : SafeDistinct u) (bound : u.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true) (hNe : index u.first ≠ index u.second)
    {st : SvmState} (hMem : st.mem = bs.sPre.mem) (slot : UInt64)
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (Query.slotCursor bs index) st)
    (after_req : ∀ v res fs₁ fs₂ t, u.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
      u.after v slot res (Query.slotCursor bs index) (u.midState bs index w fs₁ fs₂) = .ok () t →
      (⟨pid, ms, sg⟩ : Scope).grants child pda ∧
        body.Enabled pda child ((u.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty))
    (after_ok : ∀ v res fs₁ fs₂, u.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
      (⟨pid, ms, sg⟩ : Scope).grants child pda →
      body.Enabled pda child ((u.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) →
      ∃ t, u.after v slot res (Query.slotCursor bs index) (u.midState bs index w fs₁ fs₂) = .ok () t ∧
        Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ child
          (u.localModel (Query.inputs c ms sg ix pid index) slot) body
          (u.midState bs index w fs₁ fs₂) t) :
    (Contract.seq (u.localModel (Query.inputs c ms sg ix pid index) slot) (.invoke child body)).Validates
      pda ⟨pid, ms, sg⟩ c (prog st) := by
  have hKeyNe : (Query.inputs c ms sg ix pid index).key u.first ≠
      (Query.inputs c ms sg ix pid index).key u.second :=
    bs.key_ne hNe (full u.first) (full u.second)
  rw [route]
  cases eq : u.eval (Query.inputs c ms sg ix pid index) slot with
  | error e =>
    have hErr := u.run_error bound (x := Query.inputs c ms sg ix pid index) (p := Query.slotCursor bs index)
      bs.ixSlice_len_toNat
      (Query.decodeSlots (t := st) bs index full (Update.memStackOr_of_mem_eq hMem)) time.run eq
    exact hErr.choose_spec ▸ .err fun en => by
      have hDis : ¬ (u.localModel (Query.inputs c ms sg ix pid index) slot).Enabled pda ⟨pid, ms, sg⟩
          c.acctOrEmpty := by
        simp [Query.CpiUpdate2.localModel, eq, Query.CpiUpdate2.localContract, Contract.Enabled]
      exact hDis en.1
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨hRun, midEnc⟩ := run_to_mid_state_distinct u safe bound bs index full hNe hMem slot time eq
    rw [hRun]
    exact Contract.Validates.seq_invoke_of_runs (a := u.localModel _ slot) (child := child) (body := body)
      (fun t hOk => ⟨(localModel_enabled_distinct u safe index slot hKeyNe).mpr ⟨_, eq⟩,
        after_req v res fs₁ fs₂ t eq hOk⟩)
      fun _ grants bodyEn =>
        let ⟨t, hAfter, hSlots⟩ := after_ok v res fs₁ fs₂ eq grants bodyEn
        ⟨t, hAfter, Contract.Encodes.of_cpi_writeback midEnc bodyEn hSlots⟩

/-! ### Section 2: `TxSlotBundle` Geometry & Universal `CpiWriteback` Bridges -/

theorem slot_accPtrOk {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true) :
    AccPtrOk (b.slotPtr i.val) := by
  obtain ⟨hLo, hHi, _⟩ := b.slot_info hnd
  exact ⟨hLo, by omega⟩

theorem slot_size_lt64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) (i : Fin n) :
    (b.acct i).data.size < 2 ^ 64 := by
  have h := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + _ < _ at h
  omega

theorem slot_dataLen_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    {mid : SvmState} {i : Fin n} (hnd : b.nonDup i = true)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) :
    mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size :=
  (b.slot_hdr_info_of_unchanged hnd (b.hdr_unchanged_of_inDirtyDataSlots hPre hnd)).2.2.1

theorem slot_key_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    {mid : SvmState} {i : Fin n} (hnd : b.nonDup i = true)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) :
    accKey mid (b.slotPtr i.val) = b.key i :=
  (b.slot_hdr_info_of_unchanged hnd (b.hdr_unchanged_of_inDirtyDataSlots hPre hnd)).1

theorem slot_owner_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    {mid : SvmState} {i : Fin n} (hnd : b.nonDup i = true)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) :
    accOwner mid (b.slotPtr i.val) = (b.acct i).owner :=
  (b.slot_hdr_info_of_unchanged hnd (b.hdr_unchanged_of_inDirtyDataSlots hPre hnd)).2.1

theorem slot_span_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    {mid : SvmState} {i : Fin n} (hnd : b.nonDup i = true)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) :
    (AccountView.dataPtr (b.slotPtr i.val)).toNat +
      (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
  obtain ⟨_, hHi, _⟩ := b.slot_info hnd
  have hLen := slot_dataLen_mid b hnd hPre
  rw [hLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b i)]
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  omega

/-- Construct `TransferViewsGeom` automatically from a `TxSlotBundle` and a dirty-data-slot frame. -/
theorem TxSlotBundle.transferViewsGeom_of_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List Nat} {mid : SvmState} {iTok iSrc iMint iDst iAuth : Fin n}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true) (hNdMint : b.nonDup iMint = true)
    (hNdDst : b.nonDup iDst = true) (hNdAuth : b.nonDup iAuth = true)
    (hNodupIdx : ([iSrc, iMint, iDst, iAuth] : List (Fin n)).Nodup)
    (hSrcWr : metaIsWritable ms (b.key iSrc) = true)
    (hDstWr : metaIsWritable ms (b.key iDst) = true)
    (hSrcNonExec : (b.acct iSrc).executable = false)
    (hDstNonExec : (b.acct iDst).executable = false)
    (hLensMax : ∀ j ∈ ([iSrc, iMint, iDst, iAuth] : List (Fin n)), (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes (b.key iTok) ∉ mid.linkedCalleeProgs) :
    TransferViewsGeom mid (b.slotPtr iTok.val) (b.slotPtr iSrc.val) (b.slotPtr iMint.val)
      (b.slotPtr iDst.val) (b.slotPtr iAuth.val) := by
  have hCaller : ∀ i : Fin n, b.nonDup i = true → CallerAccount mid (b.slotPtr i.val) := fun i hi => by
    obtain ⟨hLo, hHi, _⟩ := b.slot_info hi
    refine ⟨hLo, by omega, ?_⟩
    rw [hPriv, b.bundle_callerSlotPrivileges_at hi]
    simp
  have hCon : ∀ (i : Fin n) (w : Bool), b.nonDup i = true → (!w || !(b.acct i).executable) = true →
      AgaveAuto.CallerSlotConsistent mid (b.slotPtr i.val) w := fun i w hi hEx =>
    (CpiCallerTransport.callerSlotCert_of_serialized b hi hEx).of_memStackOr hOrig hPre
      fun _ hx => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b hx
  have hDisjSlot : ∀ (t a : Fin n), b.nonDup t = true → b.nonDup a = true →
      ∀ k : UInt64, k.toNat < 8 →
        ¬ inSpanNat (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (b.slotPtr a.val + ABI.accDataLenOffset + k) := by
    intro t a ht ha k hk hIn
    obtain ⟨_, hTHi, _⟩ := b.slot_info ht
    obtain ⟨_, hAHi, _⟩ := b.slot_info ha
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hTD := dataPtr_toNat_of_lt (a := b.slotPtr t.val) (by omega)
    have hT64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr t.val)) (c := 64) (k := 64) rfl (by omega)
    have hA80 := u64_add_k_toNat (p := b.slotPtr a.val) (c := ABI.accDataLenOffset) (k := 80) rfl (by omega)
    have hA80k := u64_add_toNat_noWrap (a := b.slotPtr a.val + ABI.accDataLenOffset) (b := k) (by omega)
    unfold inSpanNat at hIn
    by_cases hEq : t = a
    · subst hEq
      omega
    · have hD := TxCommitFrame.slotDisjoint hEq ht ha
      unfold TxCommitFrame.SlotDisjoint at hD
      omega
  have hKeyEq : ∀ i : Fin n, b.nonDup i = true → accKey mid (b.slotPtr i.val) = b.key i :=
    fun i hi => slot_key_mid b hi hPre
  refine {
    tokOk := slot_accPtrOk b hNdTok
    srcOk := slot_accPtrOk b hNdSrc
    mintOk := slot_accPtrOk b hNdMint
    dstOk := slot_accPtrOk b hNdDst
    authOk := slot_accPtrOk b hNdAuth
    caller := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hCaller iSrc hNdSrc
      · exact hCaller iMint hNdMint
      · exact hCaller iDst hNdDst
      · exact hCaller iAuth hNdAuth
    nodup := by
      have hKeys : ([b.slotPtr iSrc.val, b.slotPtr iMint.val, b.slotPtr iDst.val, b.slotPtr iAuth.val].map
          (accKey mid)) = ([iSrc, iMint, iDst, iAuth].map b.key) := by
        simp only [List.map_cons, List.map_nil, hKeyEq iSrc hNdSrc, hKeyEq iMint hNdMint,
          hKeyEq iDst hNdDst, hKeyEq iAuth hNdAuth]
      rw [hKeys]
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ hNodupIdx
      intro x y hx hy hNe hEq
      have hNdOf : ∀ j ∈ ([iSrc, iMint, iDst, iAuth] : List (Fin n)), b.nonDup j = true := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact hNdSrc
        · exact hNdMint
        · exact hNdDst
        · exact hNdAuth
      exact b.key_ne hNe (hNdOf x hx) (hNdOf y hy) hEq
    srcCon := hCon iSrc true hNdSrc (by simp [hSrcNonExec])
    mintCon := hCon iMint false hNdMint rfl
    dstCon := hCon iDst true hNdDst (by simp [hDstNonExec])
    authCon := hCon iAuth false hNdAuth rfl
    srcWr := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      (Nat.lt_of_lt_of_le iSrc.isLt b.hLen) (b.hNonDup iSrc hNdSrc)).mpr hSrcWr
    dstWr := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      (Nat.lt_of_lt_of_le iDst.isLt b.hLen) (b.hNonDup iDst hNdDst)).mpr hDstWr
    srcSpan := slot_span_mid b hNdSrc hPre
    dstSpan := slot_span_mid b hNdDst hPre
    lensMax := by
      intro a ha
      have hMk : ∀ j : Fin n, b.nonDup j = true → j ∈ ([iSrc, iMint, iDst, iAuth] : List (Fin n)) →
          mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun j hj hMem => by
        rw [slot_dataLen_mid b hj hPre]
        exact UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b j)]
          exact hLensMax j hMem)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hMk iSrc hNdSrc (by simp)
      · exact hMk iMint hNdMint (by simp)
      · exact hMk iDst hNdDst (by simp)
      · exact hMk iAuth hNdAuth (by simp)
    disjHdr := by
      intro a ha k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨hDisjSlot iSrc iSrc hNdSrc hNdSrc k hk, hDisjSlot iDst iSrc hNdDst hNdSrc k hk⟩
      · exact ⟨hDisjSlot iSrc iMint hNdSrc hNdMint k hk, hDisjSlot iDst iMint hNdDst hNdMint k hk⟩
      · exact ⟨hDisjSlot iSrc iDst hNdSrc hNdDst k hk, hDisjSlot iDst iDst hNdDst hNdDst k hk⟩
      · exact ⟨hDisjSlot iSrc iAuth hNdSrc hNdAuth k hk, hDisjSlot iDst iAuth hNdDst hNdAuth k hk⟩
    txOk := hTxOk
    baseNone := hBaseNone
    unlinked := by
      rw [hKeyEq iTok hNdTok]
      exact hUnlinked
  }

/-- Construct `Token2022DataApart` automatically from a `TxSlotBundle` and pairwise distinct slots. -/
theorem TxSlotBundle.token2022DataApart_of_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List Nat} {mid : SvmState} {iTok iSrc iMint iDst iAuth : Fin n}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true) (hNdMint : b.nonDup iMint = true)
    (hNdDst : b.nonDup iDst = true) (hNdAuth : b.nonDup iAuth = true)
    (hNodup5 : ([iTok, iSrc, iMint, iDst, iAuth] : List (Fin n)).Nodup) :
    Token2022DataApart mid (b.slotPtr iTok.val) (b.slotPtr iSrc.val) (b.slotPtr iMint.val)
      (b.slotPtr iDst.val) (b.slotPtr iAuth.val) := by
  have hSpan : ∀ j : Fin n, b.nonDup j = true →
      (AccountView.dataPtr (b.slotPtr j.val)).toNat +
        (mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat < 2 ^ 64 := fun j hj => by
    have h := slot_span_mid b hj hPre
    omega
  have hLenVal : ∀ j : Fin n, b.nonDup j = true →
      (mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size := fun j hj => by
    rw [slot_dataLen_mid b hj hPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b j)]
  have hApartDataData : ∀ i j : Fin n, i ≠ j → b.nonDup i = true → b.nonDup j = true →
      apart (AccountView.dataPtr (b.slotPtr i.val))
        (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat
        (AccountView.dataPtr (b.slotPtr j.val))
        (mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat := fun i j hNe hi hj => by
    rw [hLenVal i hi, hLenVal j hj]
    obtain ⟨_, hHiI, _⟩ := b.slot_info hi
    obtain ⟨_, hHiJ, _⟩ := b.slot_info hj
    have hDI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hDJ := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have hD := TxCommitFrame.slotDisjoint hNe hi hj
    unfold TxCommitFrame.SlotDisjoint at hD
    unfold apart
    omega
  have hApartDataKey : ∀ i j : Fin n, i ≠ j → b.nonDup i = true → b.nonDup j = true →
      apart (AccountView.dataPtr (b.slotPtr i.val))
        (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat
        (AccountView.keyPtr (b.slotPtr j.val)) 32 := fun i j hNe hi hj => by
    rw [hLenVal i hi]
    obtain ⟨_, hHiI, _⟩ := b.slot_info hi
    obtain ⟨_, hHiJ, _⟩ := b.slot_info hj
    have hDI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hKJ := keyPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have hD := TxCommitFrame.slotDisjoint hNe hi hj
    unfold TxCommitFrame.SlotDisjoint at hD
    unfold apart
    omega
  have hApartBalHdr : ∀ t a : Fin n, b.nonDup t = true → b.nonDup a = true →
      apart (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (b.slotPtr a.val + ABI.accLamportsOffset) 16 ∧
      apart (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (AccountView.ownerPtr (b.slotPtr a.val)) 32 ∧
      apart (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (AccountView.keyPtr (b.slotPtr a.val)) 32 :=
    fun t a ht ha => by
      obtain ⟨_, hHiT, _⟩ := b.slot_info ht
      obtain ⟨_, hHiA, _⟩ := b.slot_info ha
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hDT := dataPtr_toNat_of_lt (a := b.slotPtr t.val) (by omega)
      have hT64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr t.val)) (c := 64) (k := 64) rfl (by omega)
      have hLA := u64_add_k_toNat (p := b.slotPtr a.val) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
      have hOA := ownerPtr_toNat_of_lt (a := b.slotPtr a.val) (by omega)
      have hKA := keyPtr_toNat_of_lt (a := b.slotPtr a.val) (by omega)
      by_cases hEq : t = a
      · subst hEq
        unfold apart
        exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
      · have hD := TxCommitFrame.slotDisjoint hEq ht ha
        unfold TxCommitFrame.SlotDisjoint at hD
        unfold apart
        refine ⟨?_, ?_, ?_⟩
        · rcases hD with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · rcases hD with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · rcases hD with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
  have hApartBalData : ∀ t a : Fin n, t ≠ a → b.nonDup t = true → b.nonDup a = true →
      apart (AccountView.dataPtr (b.slotPtr t.val) + 64) 8
        (AccountView.dataPtr (b.slotPtr a.val))
        (mid.readU64 (b.slotPtr a.val + ABI.accDataLenOffset)).toNat := fun t a hNe ht ha => by
    rw [hLenVal a ha]
    obtain ⟨_, hHiT, _⟩ := b.slot_info ht
    obtain ⟨_, hHiA, _⟩ := b.slot_info ha
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDT := dataPtr_toNat_of_lt (a := b.slotPtr t.val) (by omega)
    have hT64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr t.val)) (c := 64) (k := 64) rfl (by omega)
    have hDA := dataPtr_toNat_of_lt (a := b.slotPtr a.val) (by omega)
    have hD := TxCommitFrame.slotDisjoint hNe ht ha
    unfold TxCommitFrame.SlotDisjoint at hD
    unfold apart
    rcases hD with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup5
  obtain ⟨⟨hTS, hTM, hTD, hTA⟩, ⟨hSM, hSD, hSA⟩, ⟨hMD, hMA⟩, hDA, _⟩ := hNodup5
  refine {
    mintSpan := hSpan iMint hNdMint
    authSpan := hSpan iAuth hNdAuth
    apartTok := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hApartDataKey iSrc iTok (Ne.symm hTS) hNdSrc hNdTok
      · exact hApartDataKey iMint iTok (Ne.symm hTM) hNdMint hNdTok
      · exact hApartDataKey iDst iTok (Ne.symm hTD) hNdDst hNdTok
      · exact hApartDataKey iAuth iTok (Ne.symm hTA) hNdAuth hNdTok
    apartSD := hApartDataData iSrc iDst hSD hNdSrc hNdDst
    apartBalHdr := by
      intro t ht a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ha
      rcases ht with rfl | rfl
      · rcases ha with rfl | rfl | rfl | rfl
        · exact hApartBalHdr iSrc iSrc hNdSrc hNdSrc
        · exact hApartBalHdr iSrc iMint hNdSrc hNdMint
        · exact hApartBalHdr iSrc iDst hNdSrc hNdDst
        · exact hApartBalHdr iSrc iAuth hNdSrc hNdAuth
      · rcases ha with rfl | rfl | rfl | rfl
        · exact hApartBalHdr iDst iSrc hNdDst hNdSrc
        · exact hApartBalHdr iDst iMint hNdDst hNdMint
        · exact hApartBalHdr iDst iDst hNdDst hNdDst
        · exact hApartBalHdr iDst iAuth hNdDst hNdAuth
    apartBalRo := by
      intro t ht a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ha
      rcases ht with rfl | rfl
      · rcases ha with rfl | rfl
        · exact hApartBalData iSrc iMint hSM hNdSrc hNdMint
        · exact hApartBalData iSrc iAuth hSA hNdSrc hNdAuth
      · rcases ha with rfl | rfl
        · exact hApartBalData iDst iMint (Ne.symm hMD) hNdDst hNdMint
        · exact hApartBalData iDst iAuth hDA hNdDst hNdAuth
  }

/-- Universal `CpiWriteback` builder from ANY `SplTransferFwdPost` (works identically for 165B
    classic SPL v1 AND 165B / 170B Token-2022 ATAs!). -/
theorem CpiWriteback.of_splTransferFwdPost {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {child : Scope} {a : Contract} {dirty : List Nat}
    {mid post : SvmState} (b : TxSlotBundle c ms sg ix pid ms.length) {iSrc iDst : Fin ms.length}
    {amt stackUsed : UInt64}
    (midEnc : Contract.Encodes c ⟨pid, ms, sg⟩ (a.apply c.acctOrEmpty) mid)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hNdSrc : b.nonDup iSrc = true) (hNdDst : b.nonDup iDst = true) (hNeSD : iSrc ≠ iDst)
    (hSrcBalMid : splBalance mid (b.slotPtr iSrc.val) = (a.apply c.acctOrEmpty (b.key iSrc)).splAmount)
    (hDstBalMid : splBalance mid (b.slotPtr iDst.val) = (a.apply c.acctOrEmpty (b.key iDst)).splAmount)
    (hSrcSz : 72 ≤ (b.acct iSrc).data.size) (hDstSz : 72 ≤ (b.acct iDst).data.size)
    (hPost : SplTransferFwdPost mid post (b.slotPtr iSrc.val) (b.slotPtr iDst.val) amt stackUsed) :
    Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ child a
      (Contract.splTransfer (a.apply c.acctOrEmpty) (b.key iSrc) (b.key iDst) amt) mid post := by
  let midDb := a.apply c.acctOrEmpty
  have hKeyNe : b.key iSrc ≠ b.key iDst := b.key_ne hNeSD hNdSrc hNdDst
  have hSrcInfo := b.slot_info hNdSrc
  have hDstInfo := b.slot_info hNdDst
  have hSrcD := dataPtr_toNat_of_lt (a := b.slotPtr iSrc.val) (by omega)
  have hDstD := dataPtr_toNat_of_lt (a := b.slotPtr iDst.val) (by omega)
  have hSrc64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr iSrc.val)) (c := 64) (k := 64) rfl (by omega)
  have hDst64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr iDst.val)) (c := 64) (k := 64) rfl (by omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSlotMemEq : ∀ (q : Nat) (hq : q < ms.length),
      ((txAccSpecs c ms sg)[q]'(txAccSpecs_length c ms sg ▸ hq)).isDup = false →
      q ≠ iSrc.val → q ≠ iDst.val →
      readChainAcctFromSlot post (ms[q]'hq).key (accPtr ACC_MEM_LO (txAccSpecs c ms sg) q)
        (c.acctOrEmpty (ms[q]'hq).key).executable =
        readChainAcctFromSlot mid (ms[q]'hq).key (accPtr ACC_MEM_LO (txAccSpecs c ms sg) q)
          (c.acctOrEmpty (ms[q]'hq).key).executable :=
    fun q hq ndQ hNeS hNeD => by
      have hQInfo := serializeTx_slot_info c ms sg ix pid b.hB hq ndQ
      let pQ := accPtr ACC_MEM_LO (txAccSpecs c ms sg) q
      have hQLo : ACC_MEM_LO.toNat ≤ pQ.toNat := hQInfo.1
      have hQHi : pQ.toNat + 88 + (c.acctOrEmpty (ms[q]'hq).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hQInfo.2.1
      have hQD := dataPtr_toNat_of_lt (a := pQ) (by omega)
      have hDS := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB hq iSrc.isLt hNeS ndQ (b.hNonDup iSrc hNdSrc)
      have hDD := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB hq iDst.isLt hNeD ndQ (b.hNonDup iDst hNdDst)
      change pQ.toNat + 88 + (c.acctOrEmpty (ms[q]'hq).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr iSrc.val).toNat ∨
        (b.slotPtr iSrc.val).toNat + 88 + (b.acct iSrc).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        pQ.toNat at hDS
      change pQ.toNat + 88 + (c.acctOrEmpty (ms[q]'hq).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr iDst.val).toNat ∨
        (b.slotPtr iDst.val).toNat + 88 + (b.acct iDst).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        pQ.toNat at hDD
      have hRange : ∀ x : UInt64, pQ.toNat + 40 ≤ x.toNat →
          x.toNat < pQ.toNat + 88 + (c.acctOrEmpty (ms[q]'hq).key).data.size → post.mem x = mid.mem x :=
        fun x hxLo hxHi => hPost.frame x (by omega)
          (by unfold inSpanNat
              omega)
          (by unfold inSpanNat
              omega)
      have hOwnEq : readPubkey post (AccountView.ownerPtr pQ) = readPubkey mid (AccountView.ownerPtr pQ) := by
        unfold readPubkey
        have hO := ownerPtr_toNat_of_lt (a := pQ) (by omega)
        have hW : ∀ c : UInt64, c.toNat ≤ 24 → post.readU64 (AccountView.ownerPtr pQ + c) =
            mid.readU64 (AccountView.ownerPtr pQ + c) := fun c hc => by
          rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
          have hC := u64_add_toNat_noWrap (a := AccountView.ownerPtr pQ) (b := c) (by omega)
          exact Token2022Cpi.read_congr fun k hk => by
            have hK := u64_add_toNat_noWrap (a := AccountView.ownerPtr pQ + c) (b := k) (by omega)
            exact hRange _ (by omega) (by omega)
        have h0 := hW 0 (by decide)
        rw [u64_add_0] at h0
        rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
      have hLamEq : post.readU64 (pQ + ABI.accLamportsOffset) = mid.readU64 (pQ + ABI.accLamportsOffset) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        have hL := u64_add_k_toNat (p := pQ) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
        exact Token2022Cpi.read_congr fun k hk => by
          have hK := u64_add_toNat_noWrap (a := pQ + ABI.accLamportsOffset) (b := k) (by omega)
          exact hRange _ (by omega) (by omega)
      have hLenEq : post.readU64 (pQ + ABI.accDataLenOffset) = mid.readU64 (pQ + ABI.accDataLenOffset) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        have hL := u64_add_k_toNat (p := pQ) (c := ABI.accDataLenOffset) (k := 80) rfl (by omega)
        exact Token2022Cpi.read_congr fun k hk => by
          have hK := u64_add_toNat_noWrap (a := pQ + ABI.accDataLenOffset) (b := k) (by omega)
          exact hRange _ (by omega) (by omega)
      have hMidLenEq : mid.readU64 (pQ + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (ms[q]'hq).key).data.size := by
        have hL := u64_add_k_toNat (p := pQ) (c := ABI.accDataLenOffset) (k := 80) rfl (by omega)
        have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        have hEqPre : mid.readU64 (pQ + ABI.accDataLenOffset) = b.sPre.readU64 (pQ + ABI.accDataLenOffset) := by
          rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
          exact Token2022Cpi.read_congr fun k hk => by
            have hK := u64_add_toNat_noWrap (a := pQ + ABI.accDataLenOffset) (b := k) (by omega)
            apply hPre _
            rintro (hStk | ⟨d, _, hdNd, hIn⟩)
            · omega
            · have hDInfo := b.slot_info hdNd
              have hDDt := dataPtr_toNat_of_lt (a := b.slotPtr d.val) (by omega)
              unfold inSpanNat at hIn
              change (AccountView.dataPtr (b.slotPtr d.val)).toNat ≤ (pQ + ABI.accDataLenOffset + k).toNat ∧
                (pQ + ABI.accDataLenOffset + k).toNat <
                  (AccountView.dataPtr (b.slotPtr d.val)).toNat +
                    ((b.acct d).data.size + ABI.maxPermittedDataIncrease.toNat) at hIn
              by_cases hDQ : d.val = q
              · have hPEq : b.slotPtr d.val = pQ := by
                  simp only [TxSlotBundle.slotPtr, TxSlotBundle.specs, hDQ, pQ]
                rw [hPEq] at hDDt hIn
                omega
              · have hDDisj := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB d.isLt hq hDQ (b.hNonDup d hdNd) ndQ
                change (b.slotPtr d.val).toNat + 88 + (b.acct d).data.size + ABI.maxPermittedDataIncrease.toNat ≤
                  pQ.toNat ∨
                  pQ.toNat + 88 + (c.acctOrEmpty (ms[q]'hq).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
                  (b.slotPtr d.val).toNat at hDDisj
                omega
        exact hEqPre.trans hQInfo.2.2.2.2.2.2.1
      have hLenMid : (mid.readU64 (pQ + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty (ms[q]'hq).key).data.size := by
        rw [hMidLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hDataEq : readByteArray post (AccountView.dataPtr pQ) (mid.readU64 (pQ + ABI.accDataLenOffset)).toNat =
          readByteArray mid (AccountView.dataPtr pQ) (mid.readU64 (pQ + ABI.accDataLenOffset)).toNat := by
        apply ByteArray.ext
        apply Array.ext
        · simp only [readByteArray, Array.size_ofFn]
        · intro i hi1 hi2
          have hLt : i < (c.acctOrEmpty (ms[q]'hq).key).data.size := by
            simpa only [readByteArray, Array.size_ofFn, hLenMid] using hi1
          have hI := u64_add_k_toNat (p := AccountView.dataPtr pQ) (c := UInt64.ofNat i) (k := i)
            (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]) (by omega)
          simpa only [readByteArray, Array.getElem_ofFn] using hRange _ (by omega) (by omega)
      unfold readChainAcctFromSlot
      dsimp only
      rw [hOwnEq, hLamEq, hLenEq, hDataEq]
  have hPatchTarget : ∀ (t other : Fin ms.length) (newBal : UInt64),
      t ≠ other → b.nonDup t = true → b.nonDup other = true →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 x →
        ¬ inSpanNat (AccountView.dataPtr (b.slotPtr other.val) + 64) 8 x → post.mem x = mid.mem x) →
      splBalance post (b.slotPtr t.val) = newBal →
      metaIsWritable ms (b.key t) = true →
      72 ≤ (b.acct t).data.size →
      readChainAcctFromSlot post (b.key t) (b.slotPtr t.val) (c.acctOrEmpty (b.key t)).executable =
        { midDb (b.key t) with data := patch (midDb (b.key t)).data 64 (u64ToLeBytes newBal) } :=
    fun t other newBal hNe ht ho hFr hBal hWr hSz72 => by
      have hMidRead : readChainAcctFromSlot mid (b.key t) (b.slotPtr t.val) (c.acctOrEmpty (b.key t)).executable =
          midDb (b.key t) :=
        midEnc t.val t.isLt hWr (b.hNonDup t ht)
      have hTInfo := b.slot_info ht
      have hTD := dataPtr_toNat_of_lt (a := b.slotPtr t.val) (by omega)
      have hT64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr t.val)) (c := 64) (k := 64) rfl (by omega)
      have hOInfo := b.slot_info ho
      have hOD := dataPtr_toNat_of_lt (a := b.slotPtr other.val) (by omega)
      have hO64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr other.val)) (c := 64) (k := 64) rfl (by omega)
      have hDO := TxCommitFrame.slotDisjoint hNe ht ho
      unfold TxCommitFrame.SlotDisjoint at hDO
      have hHdr : ∀ x : UInt64, (b.slotPtr t.val).toNat + 40 ≤ x.toNat → x.toNat < (b.slotPtr t.val).toNat + 88 →
          post.mem x = mid.mem x := fun x hxLo hxHi =>
        hFr x (by omega) (by unfold inSpanNat
                             omega)
          (by unfold inSpanNat
              omega)
      have hOwnEq : readPubkey post (AccountView.ownerPtr (b.slotPtr t.val)) =
          readPubkey mid (AccountView.ownerPtr (b.slotPtr t.val)) := by
        unfold readPubkey
        have hO := ownerPtr_toNat_of_lt (a := b.slotPtr t.val) (by omega)
        have hW : ∀ c : UInt64, c.toNat ≤ 24 → post.readU64 (AccountView.ownerPtr (b.slotPtr t.val) + c) =
            mid.readU64 (AccountView.ownerPtr (b.slotPtr t.val) + c) := fun c hc => by
          rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
          have hC := u64_add_toNat_noWrap (a := AccountView.ownerPtr (b.slotPtr t.val)) (b := c) (by omega)
          exact Token2022Cpi.read_congr fun k hk => by
            have hK := u64_add_toNat_noWrap (a := AccountView.ownerPtr (b.slotPtr t.val) + c) (b := k) (by omega)
            exact hHdr _ (by omega) (by omega)
        have h0 := hW 0 (by decide)
        rw [u64_add_0] at h0
        rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
      have hLamEq : post.readU64 (b.slotPtr t.val + ABI.accLamportsOffset) =
          mid.readU64 (b.slotPtr t.val + ABI.accLamportsOffset) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        have hL := u64_add_k_toNat (p := b.slotPtr t.val) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
        exact Token2022Cpi.read_congr fun k hk => by
          have hK := u64_add_toNat_noWrap (a := b.slotPtr t.val + ABI.accLamportsOffset) (b := k) (by omega)
          exact hHdr _ (by omega) (by omega)
      have hLenEq : post.readU64 (b.slotPtr t.val + ABI.accDataLenOffset) =
          mid.readU64 (b.slotPtr t.val + ABI.accDataLenOffset) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        have hL := u64_add_k_toNat (p := b.slotPtr t.val) (c := ABI.accDataLenOffset) (k := 80) rfl (by omega)
        exact Token2022Cpi.read_congr fun k hk => by
          have hK := u64_add_toNat_noWrap (a := b.slotPtr t.val + ABI.accDataLenOffset) (b := k) (by omega)
          exact hHdr _ (by omega) (by omega)
      have hDataMid : readByteArray mid (AccountView.dataPtr (b.slotPtr t.val))
          (mid.readU64 (b.slotPtr t.val + ABI.accDataLenOffset)).toNat = (midDb (b.key t)).data :=
        congrArg ChainAcct.data hMidRead
      have hLenNat : (mid.readU64 (b.slotPtr t.val + ABI.accDataLenOffset)).toNat = (b.acct t).data.size := by
        rw [slot_dataLen_mid b ht hPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b t)]
      have hSzMid : (midDb (b.key t)).data.size = (b.acct t).data.size := by
        rw [← hDataMid, hLenNat]
        simp only [readByteArray, ByteArray.size, Array.size_ofFn]
      have hDataEq : readByteArray post (AccountView.dataPtr (b.slotPtr t.val))
          (post.readU64 (b.slotPtr t.val + ABI.accDataLenOffset)).toNat =
          patch (midDb (b.key t)).data 64 (u64ToLeBytes newBal) := by
        rw [hLenEq, hLenNat, ← hSzMid]
        refine HandlerCpiWriteback.readByteArray_patch_one (by omega) hBal fun j hj hOut => ?_
        have hOff64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        have hJ := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr t.val)) (c := UInt64.ofNat j) (k := j)
          (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]) (by omega)
        have hPostJ : post.mem (AccountView.dataPtr (b.slotPtr t.val) + UInt64.ofNat j) =
            mid.mem (AccountView.dataPtr (b.slotPtr t.val) + UInt64.ofNat j) :=
          hFr _ (by omega)
            (by unfold inSpanNat
                omega)
            (by unfold inSpanNat
                omega)
        rw [hPostJ, ← hDataMid, hLenNat]
        unfold byteArrayRead
        have hLtB : j < (b.acct t).data.size := hSzMid ▸ hj
        have hLt : j < (readByteArray mid (AccountView.dataPtr (b.slotPtr t.val)) (b.acct t).data.size).size := by
          simpa only [readByteArray, ByteArray.size, Array.size_ofFn] using hLtB
        rw [dite_eq_left hLt]
        exact (Array.getElem_ofFn (f := fun i : Fin (b.acct t).data.size =>
          mid.mem (AccountView.dataPtr (b.slotPtr t.val) + UInt64.ofNat i.val)) (i := j)
          (by simpa only [Array.size_ofFn] using hLtB)).symm
      have hMidFields : (midDb (b.key t)).key = b.key t ∧
          (midDb (b.key t)).owner = readPubkey mid (AccountView.ownerPtr (b.slotPtr t.val)) ∧
          (midDb (b.key t)).lamports = mid.readU64 (b.slotPtr t.val + ABI.accLamportsOffset) ∧
          (midDb (b.key t)).executable = (c.acctOrEmpty (b.key t)).executable :=
        ⟨(congrArg ChainAcct.key hMidRead).symm, (congrArg ChainAcct.owner hMidRead).symm,
         (congrArg ChainAcct.lamports hMidRead).symm, (congrArg ChainAcct.executable hMidRead).symm⟩
      unfold readChainAcctFromSlot
      dsimp only
      rw [hOwnEq, hLamEq, hDataEq]
      cases hM : midDb (b.key t) with
      | mk k o l d e =>
        rw [hM] at hMidFields
        simp only at hMidFields
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hMidFields
        rfl
  intro q hq
  dsimp only
  intro wr nd
  let qF : Fin ms.length := ⟨q, hq⟩
  by_cases hQS : q = iSrc.val
  · have hQEq : qF = iSrc := Fin.ext hQS
    subst hQEq
    refine Or.inr ?_
    have hP := hPatchTarget qF iDst ((midDb (b.key qF)).splAmount - amt) hNeSD hNdSrc hNdDst hPost.frame
      (hPost.srcBal.trans (by rw [hSrcBalMid])) wr hSrcSz
    let aS := midDb (b.key qF)
    have hApp : (Contract.splTransfer midDb (b.key qF) (b.key iDst) amt).apply midDb (b.key qF) =
        { aS with data := patch aS.data 64 (u64ToLeBytes (aS.splAmount - amt)) } := by
      simp [Contract.splTransfer, Contract.apply, hKeyNe, aS]
    exact hP.trans hApp.symm
  · by_cases hQD : q = iDst.val
    · have hQEq : qF = iDst := Fin.ext hQD
      subst hQEq
      refine Or.inr ?_
      have hP := hPatchTarget qF iSrc ((midDb (b.key qF)).splAmount + amt) (Ne.symm hNeSD) hNdDst hNdSrc
        (fun x hx hND hNS => hPost.frame x hx hNS hND)
        (hPost.dstBal.trans (by rw [hDstBalMid])) wr hDstSz
      let aD := midDb (b.key qF)
      have hApp : (Contract.splTransfer midDb (b.key iSrc) (b.key qF) amt).apply midDb (b.key qF) =
          { aD with data := patch aD.data 64 (u64ToLeBytes (aD.splAmount + amt)) } := by
        simp [Contract.splTransfer, Contract.apply, hKeyNe.symm, aD]
      exact hP.trans hApp.symm
    · refine Or.inr ?_
      have hNeKS : (ms[q]'hq).key ≠ b.key iSrc :=
        txAccSpecs_nonDup_key_ne c ms sg hq iSrc.isLt hQS nd (b.hNonDup iSrc hNdSrc)
      have hNeKD : (ms[q]'hq).key ≠ b.key iDst :=
        txAccSpecs_nonDup_key_ne c ms sg hq iDst.isLt hQD nd (b.hNonDup iDst hNdDst)
      have hEq := hSlotMemEq q hq nd hQS hQD
      have hMid := midEnc q hq wr nd
      exact hEq.trans (hMid.trans (Contract.splTransfer_apply_other hNeKS hNeKD).symm)

end LeanSVM.Verify.DslSplForward
