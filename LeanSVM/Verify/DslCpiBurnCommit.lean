import LeanSVM.Verify.DslCpiBurnSigned
import LeanSVM.Verify.DslMultiWrite

/-!
# LeanSVM.Verify.DslCpiBurnCommit

Lifts `SplBurnSignedCall.backward_effect` to the committed chain. `SplBurnSignedCall.success_commits`:
if a handler whose effect is a skip-when-zero signed burn succeeds, its model was enabled and the
committed accounts are exactly the model's. The converse holds when the burn runs (`validates`). It is
not true in general: the token program also rejects uninitialized, frozen, native or foreign-mint
accounts, which the burn contract does not model.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurn

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.DslSplForward TxForward TxCommitFrame

section Slots
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)} {mid : SvmState}

/-- Chain data of an account that the handler has not written, read from the state before the CPI. -/
private theorem clean_data (pre : MemStackOr b.sPre mid (dirtyData b dirty)) {i : Fin ms.length}
    (nd : b.nonDup i = true) (clean : i ∉ dirty) :
    ∀ x, inSpan (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) x → b.sPre.mem x = mid.mem x :=
  (b.slot_unchanged_of_memStackOr (pre.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) nd (fun h => by
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    exact clean ((Fin.ext e : j = i) ▸ hj))).2

private theorem clean_span (pre : MemStackOr b.sPre mid (dirtyData b dirty)) {i : Fin ms.length}
    (nd : b.nonDup i = true) (clean : i ∉ dirty) (off : UInt64) {w : UInt64}
    (fit : off.toNat + w.toNat ≤ (b.acct i).data.size) :
    (b.dataPtr i.val + off).toNat + w.toNat ≤ 2 ^ 64 ∧
      memEqRange mid.mem b.sPre.mem (b.dataPtr i.val + off) w := by
  have info := (b.slot_info nd).2.1
  have hD : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hO : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨by omega, fun x hx => (clean_data pre nd clean x ?_).symm⟩
  unfold inSpan at hx ⊢
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

private theorem clean_u64 (pre : MemStackOr b.sPre mid (dirtyData b dirty)) {i : Fin ms.length}
    (nd : b.nonDup i = true) (clean : i ∉ dirty) (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
    mid.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat := by
  have e := clean_span pre nd clean off (w := 8) fit
  have r := serializeTx_slot_readU64 c ms sg ix pid b.hB i.isLt (b.hNonDup i nd) off.toNat fit
  rw [UInt64.ofNat_toNat] at r
  exact (readU64_eq_of_memEqRange e.1 e.2).trans r

private theorem clean_u32 (pre : MemStackOr b.sPre mid (dirtyData b dirty)) {i : Fin ms.length}
    (nd : b.nonDup i = true) (clean : i ∉ dirty) (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
    mid.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat := by
  have e := clean_span pre nd clean off (w := 4) fit
  have r := serializeTx_slot_readU32 c ms sg ix pid b.hB i.isLt (b.hNonDup i nd) off.toNat fit
  rw [UInt64.ofNat_toNat] at r
  exact (readU32_eq_of_memEqRange e.1 e.2).trans r

private theorem clean_key (pre : MemStackOr b.sPre mid (dirtyData b dirty)) {i : Fin ms.length}
    (nd : b.nonDup i = true) (clean : i ∉ dirty) (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
    readPubkey mid (b.dataPtr i.val + off) = byteArrayReadPubkey (b.acct i).data off.toNat := by
  have e := clean_span pre nd clean off (w := 32) fit
  have r := serializeTx_slot_readPubkey c ms sg ix pid b.hB i.isLt (b.hNonDup i nd) off.toNat fit
  rw [UInt64.ofNat_toNat] at r
  exact (readPubkey_eq_of_memEqRange e.1 e.2).trans r

private theorem size_of_len {i : Fin ms.length} {s : SvmState} {n : UInt64}
    (len : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size)
    (eq : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = n) : (b.acct i).data.size = n.toNat := by
  rw [← eq, len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (TxCommitFrame.slot_size_lt b i)]

private theorem mem_eq_of_word {s u : SvmState} {p x : Ptr} (h : s.readU64 p = u.readU64 p)
    (nw : p.toNat + 8 ≤ 2 ^ 64) (hx : inSpan p 8 x) : s.mem x = u.mem x := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hx
  have e : x = p + UInt64.ofNat (x.toNat - p.toNat) := UInt64.toNat_inj.mp (by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega)
  rw [e]
  exact HandlerCpiWriteback.byte_eq_of_memReadU64_eq h (by omega)

/-- Account memory determines the encoded accounts: a state that agrees there encodes the same database. -/
private theorem encodes_congr {db : AccountDb} {s u : SvmState}
    (frame : MemStackOr b.sPre s (dirtyData b dirty)) (enc : Contract.Encodes c ⟨pid, ms, sg⟩ db s)
    (same : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) : Contract.Encodes c ⟨pid, ms, sg⟩ db u := by
  let all := canonical b.hB pid
  have pre : MemStackOr all.sPre s (all.inDirtyDataSlots (dirty.map Fin.val)) :=
    frame.weaken fun _ ⟨k, hk, nd, span⟩ => ⟨k, hk, by simp [all, canonical, b.hNonDup k nd], span⟩
  intro j hj _ wr full
  have nd : all.nonDup ⟨j, hj⟩ = true := by simpa [all, canonical] using full
  have info := all.slot_hdr_info_of_unchanged nd (all.hdr_unchanged_of_inDirtyDataSlots pre nd)
  refine (Contract.readChainAcctFromSlot_eq_of_mem_eq info.2.2.2.2 fun x lo _ => same x ?_).trans (enc j hj wr full)
  exact Nat.le_trans info.2.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) lo)

private theorem writeWords_frame {i : Fin ms.length} (nd : b.nonDup i = true) {s : SvmState}
    {fs : Contract.Words} (fits : Contract.Fits (b.acct i).data.size fs) :
    MemStackOr s (Contract.writeWords (b.dataPtr i.val) s fs) (dirtyData b [i]) :=
  (Contract.run_stores (b := b) (i := i) (fields := fs) (st := s) nd fits
    (fwd_pure (Contract.writeWords (b.dataPtr i.val) s fs) ())).mem

private theorem dirty_mono {d₁ d₂ : List (Fin ms.length)} (sub : ∀ i ∈ d₁, i ∈ d₂) {s u : SvmState}
    (frame : MemStackOr s u (dirtyData b d₁)) : MemStackOr s u (dirtyData b d₂) :=
  frame.weaken fun _ h => WireAuto.dirtyData_subset_of_mem sub h

private theorem frame_words {i : Fin ms.length} (nd : b.nonDup i = true) (mem : i ∈ dirty) {s u : SvmState}
    {fs : Contract.Words} (fits : Contract.Fits (b.acct i).data.size fs)
    (frame : MemStackOr s u (dirtyData b dirty)) :
    MemStackOr s (Contract.writeWords (b.dataPtr i.val) u fs) (dirtyData b dirty) :=
  frame.trans_same (dirty_mono (fun j hj => by
    rw [List.mem_singleton.mp hj]
    exact mem) (writeWords_frame nd fits))

private theorem fields_disjoint {i j : Fin ms.length} (ne : i ≠ j) (hi : b.nonDup i = true)
    (hj : b.nonDup j = true) (szI : (b.acct i).data.size = 165) (szJ : (b.acct j).data.size = 82) :
    spansDisjoint (b.dataPtr i.val + 64) 8 (b.dataPtr j.val + 36) 8 := by
  have ii := (b.slot_info hi).2.1
  have ij := (b.slot_info hj).2.1
  have di : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have dj : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ei : (b.dataPtr i.val + 64).toNat = (b.dataPtr i.val).toNat + 64 := u64_add_toNat_noWrap (by omega)
  have ej : (b.dataPtr j.val + 36).toNat = (b.dataPtr j.val).toNat + 36 := u64_add_toNat_noWrap (by omega)
  have disj := slotDisjoint ne hi hj
  unfold TxCommitFrame.SlotDisjoint at disj
  unfold spansDisjoint
  omega

private theorem writeWords_config (p : Ptr) (s : SvmState) (fs : Contract.Words) :
    (Contract.writeWords p s fs).cpiHandler = s.cpiHandler ∧
    (Contract.writeWords p s fs).callerProgramId = s.callerProgramId ∧
    (Contract.writeWords p s fs).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (Contract.writeWords p s fs).stackSp = s.stackSp := by
  induction fs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

end Slots

namespace SplBurnSignedCall
variable {ι α β : Type} (call : SplBurnSignedCall ι α)
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The burn's three accounts are distinct, and the handler does not write the token account or the mint. -/
structure Slots (idx : ι → Fin ms.length) (dirty : List (Fin ms.length)) : Prop where
  account_mint : idx call.account ≠ idx call.mint
  account_auth : idx call.account ≠ idx call.auth
  mint_auth : idx call.mint ≠ idx call.auth
  account_clean : idx call.account ∉ dirty
  mint_clean : idx call.mint ∉ dirty

/-- The token account has not delegated to the burn authority. Chain-level, about the initial account. -/
def NoDelegate (x : Query.Inputs ι) : Prop :=
  ¬ (byteArrayReadU32 (x.acct call.account).data 72 = 1 ∧
    byteArrayReadPubkey (x.acct call.account).data 76 = x.key call.auth)

variable {call} {b : TxSlotBundle c ms sg ix pid ms.length} {idx : ι → Fin ms.length}
  {dirty : List (Fin ms.length)} {mid t : SvmState} {a : α}

/-- Serialized transaction slots provide the whole burn layout. -/
theorem burnGeom (full : ∀ i, b.nonDup (idx i) = true) (slots : call.Slots idx dirty)
    (pre : MemStackOr b.sPre mid (dirtyData b dirty)) (room : MathSpecs.StackRoom mid 369) :
    (call.toSignedBurnRequest a (Query.slotCursor b idx)).BurnGeom mid := by
  have hdr (i : ι) := b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots pre (full i))
  have ok (i : ι) : AccPtrOk (b.slotPtr (idx i).val) := slot_accPtrOk b (full i)
  have key (i : ι) := accPtr_key_bounds (ok i)
  have disj := slotDisjoint slots.account_mint (full call.account) (full call.mint)
  have ia := b.slot_info (full call.account)
  have im := b.slot_info (full call.mint)
  have da : (AccountView.dataPtr (b.slotPtr (idx call.account).val)).toNat = _ :=
    dataPtr_toNat_of_lt (by omega)
  have dm : (AccountView.dataPtr (b.slotPtr (idx call.mint).val)).toNat = _ :=
    dataPtr_toNat_of_lt (by omega)
  have la : (mid.readU64 (b.slotPtr (idx call.account).val + ABI.accDataLenOffset)).toNat = _ :=
    (size_of_len (hdr call.account).2.2.1 rfl).symm
  have lm : (mid.readU64 (b.slotPtr (idx call.mint).val + ABI.accDataLenOffset)).toNat = _ :=
    (size_of_len (hdr call.mint).2.2.1 rfl).symm
  refine ⟨room, ok call.tokProg, ok call.account, ok call.mint, ok call.auth, key call.seedAcct,
    slot_span_mid b (full call.account) pre, slot_span_mid b (full call.mint) pre, ?_, ?_⟩
  · unfold TxCommitFrame.SlotDisjoint at disj
    change (AccountView.dataPtr (b.slotPtr (idx call.account).val)).toNat +
        (mid.readU64 (b.slotPtr (idx call.account).val + ABI.accDataLenOffset)).toNat ≤
        (AccountView.dataPtr (b.slotPtr (idx call.mint).val)).toNat ∨
      (AccountView.dataPtr (b.slotPtr (idx call.mint).val)).toNat +
        (mid.readU64 (b.slotPtr (idx call.mint).val + ABI.accDataLenOffset)).toNat ≤
        (AccountView.dataPtr (b.slotPtr (idx call.account).val)).toNat
    rw [da, dm, la, lm]
    omega
  · change ([b.slotPtr (idx call.account).val, b.slotPtr (idx call.mint).val,
      b.slotPtr (idx call.auth).val].map (accKey mid)).Nodup
    simp only [List.map_cons, List.map_nil, (hdr call.account).1, (hdr call.mint).1, (hdr call.auth).1]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨b.key_ne slots.account_mint (full _) (full _), b.key_ne slots.account_auth (full _) (full _)⟩,
      b.key_ne slots.mint_auth (full _) (full _)⟩

/-- A successful burn after local writes `prev`: the child scope was authorized, the burn contract was
    enabled, and the accounts read back after the call are `prev` followed by the burn. -/
theorem burned_slots (full : ∀ i, b.nonDup (idx i) = true) (slots : call.Slots idx dirty)
    (dirtyFull : ∀ i ∈ dirty, b.nonDup i = true)
    (pre : MemStackOr b.sPre mid (dirtyData b dirty)) (room : MathSpecs.StackRoom mid 369)
    (handler : mid.cpiHandler = defaultCpiHandler) (caller : mid.callerProgramId = pubkeyToBytes pid)
    (priv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (noDelegate : call.NoDelegate (Query.inputs c ms sg ix pid idx)) {prev : Contract}
    (enc : Contract.Encodes c ⟨pid, ms, sg⟩ (prev.apply c.acctOrEmpty) mid)
    (keepAccount : prev.apply c.acctOrEmpty (b.key (idx call.account)) = b.acct (idx call.account))
    (keepMint : prev.apply c.acctOrEmpty (b.key (idx call.mint)) = b.acct (idx call.mint))
    (ok : call.run a (Query.slotCursor b idx) mid = .ok () t) :
    let x := Query.inputs c ms sg ix pid idx
    let db := prev.apply c.acctOrEmpty
    (⟨pid, ms, sg⟩ : Scope).grants (call.childScope x) (call.pdaPred x a) ∧
      (call.contract db x a).Enabled (call.pdaPred x a) (call.childScope x) db ∧
      Contract.Encodes c ⟨pid, ms, sg⟩ ((call.contract db x a).apply db) t := by
  intro x db
  let A := idx call.account
  let M := idx call.mint
  have hdr (i : ι) := b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots pre (full i))
  have program : b.key (idx call.tokProg) = splTokenProgId :=
    (hdr call.tokProg).1.symm.trans (call.run_ok_iff.mp ok).1
  have uA := clean_u64 pre (full call.account) slots.account_clean
  have kA := clean_key pre (full call.account) slots.account_clean
  have wA := clean_u32 pre (full call.account) slots.account_clean
  have uM := clean_u64 pre (full call.mint) slots.mint_clean
  have eff := call.backward_effect a (Query.slotCursor b idx) (burnGeom full slots pre room) handler
    (fun len h => by
      have sz : (b.acct A).data.size = 165 := size_of_len (hdr call.account).2.2.1 len
      exact noDelegate ⟨(wA 72 (by rw [sz]
                                   decide)).symm.trans h.1,
        (kA 76 (by rw [sz]
                   decide)).symm.trans (h.2.trans (hdr call.auth).1)⟩) ok
  have szA : (b.acct A).data.size = 165 := size_of_len (hdr call.account).2.2.1 eff.accountSize
  have szM : (b.acct M).data.size = 82 := size_of_len (hdr call.mint).2.2.1 eff.mintSize
  have balance : mid.readU64 (b.dataPtr A.val + 64) = (b.acct A).splAmount := uA 64 (by rw [szA]
                                                                                        decide)
  have supply : mid.readU64 (b.dataPtr M.val + 36) = splSupply (b.acct M) := uM 36 (by rw [szM]
                                                                                       decide)
  have owner : byteArrayReadPubkey (b.acct A).data 32 = b.key (idx call.auth) :=
    (kA 32 (by rw [szA]
               decide)).symm.trans (eff.authority.trans (hdr call.auth).1)
  have wrA : metaIsWritable ms (b.key A) = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB priv A.isLt (b.hNonDup _ (full _))).mp
      eff.accountWritable
  have wrM : metaIsWritable ms (b.key M) = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB priv M.isLt (b.hNonDup _ (full _))).mp
      eff.mintWritable
  have debit : call.amount a ≤ (b.acct A).splAmount := balance ▸ eff.debit
  have supplied : call.amount a ≤ splSupply (b.acct M) := supply ▸ eff.supply
  have ne : b.key A ≠ b.key M := b.key_ne slots.account_mint (full _) (full _)
  refine ⟨(call.childScope_grants_iff x ⟨pid, ms, sg⟩ _).mpr ⟨wrA, wrM, ?_⟩,
    (call.contract_enabled_iff _ db x a).mpr ?_, ?_⟩
  · by_cases signer : b.key (idx call.auth) ∈ sg
    · exact Or.inl signer
    · refine Or.inr ?_
      have no : accCallerSigner mid (b.slotPtr (idx call.auth).val) = false :=
        Bool.eq_false_iff.mpr fun h => signer ((accCallerSigner_iff_mem_signers c ms sg ix pid b.hB priv
          (idx call.auth).isLt (b.hNonDup _ (full _))).mp h)
      have d := eff.signed no
      have seedKey : readPubkey mid (AccountView.keyPtr (b.slotPtr (idx call.seedAcct).val)) =
          b.key (idx call.seedAcct) := (hdr call.seedAcct).1
      change pdaDerive (pda3SeedsBytes call.tag
        (readPubkey mid (AccountView.keyPtr (b.slotPtr (idx call.seedAcct).val))) (call.bump a))
        mid.callerProgramId = pubkeyToBytes (accKey mid (b.slotPtr (idx call.auth).val)) ∧
        ConcreteIsOffCurvePda (accKey mid (b.slotPtr (idx call.auth).val)) at d
      rw [seedKey, caller, (hdr call.auth).1] at d
      exact d
  · change b.key A ≠ b.key M ∧ call.amount a ≤ (db (b.key A)).splAmount ∧
      call.amount a ≤ splSupply (db (b.key M)) ∧
      splOwnerOnlyAuthOk (db (b.key A)) (b.key (idx call.auth)) = true ∧
      (db (b.key A)).owner = b.key (idx call.tokProg) ∧ 72 ≤ (db (b.key A)).data.size ∧
      (db (b.key M)).owner = b.key (idx call.tokProg) ∧ 44 ≤ (db (b.key M)).data.size
    rw [show db (b.key A) = b.acct A from keepAccount, show db (b.key M) = b.acct M from keepMint, szA, szM,
      program]
    refine ⟨ne, debit, supplied, ?_, (hdr call.account).2.1.symm.trans eff.accountOwner, by decide,
      (hdr call.mint).2.1.symm.trans eff.mintOwner, by decide⟩
    unfold splOwnerOnlyAuthOk
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    refine ⟨owner, Bool.eq_false_iff.mpr fun h => noDelegate ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    exact h
  · -- the caller's memory after the call is the state before it plus two word writes
    let fsA : Contract.Words := [(64, (b.acct A).splAmount - call.amount a)]
    let fsM : Contract.Words := [(36, splSupply (b.acct M) - call.amount a)]
    have fitA : Contract.Fits (b.acct A).data.size fsA := by
      intro f hf
      rw [List.mem_singleton.mp hf, szA]
      exact (by decide : (64 : UInt64).toNat + 8 ≤ 165)
    have fitM : Contract.Fits (b.acct M).data.size fsM := by
      intro f hf
      rw [List.mem_singleton.mp hf, szM]
      exact (by decide : (36 : UInt64).toNat + 8 ≤ 82)
    let t1 := Contract.writeWords (b.dataPtr A.val) mid fsA
    let t2 := Contract.writeWords (b.dataPtr M.val) t1 fsM
    have enc1 := DslMultiWrite.encode_words_snoc (s := ⟨pid, ms, sg⟩) (b := b) (j := A) (fsJ := fsA) (full _)
      (fun r hr => ⟨fun e => slots.account_clean (by
        rw [← show r = idx call.account from e]
        exact hr), dirtyFull r hr⟩) fitA pre enc keepAccount
      (post := t1) rfl
    have pre1 : MemStackOr b.sPre t1 (dirtyData b (A :: dirty)) :=
      frame_words (full _) List.mem_cons_self fitA (dirty_mono (fun _ h => List.mem_cons_of_mem _ h) pre)
    have enc2 := DslMultiWrite.encode_words_snoc (s := ⟨pid, ms, sg⟩) (b := b) (j := M) (fsJ := fsM) (full _)
      (prevSlots := A :: dirty) (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨slots.account_mint, full _⟩
        · exact ⟨fun e => slots.mint_clean (by
            rw [← show r = idx call.mint from e]
            exact hr), dirtyFull r hr⟩) fitM pre1 enc1
      ((Update2.words_other (b.key A) (b.key M) fsA _ ne.symm).trans keepMint) (post := t2) rfl
    have pre2 : MemStackOr b.sPre t2 (dirtyData b (M :: A :: dirty)) :=
      frame_words (full _) List.mem_cons_self fitM (dirty_mono (fun _ h => List.mem_cons_of_mem _ h) pre1)
    have spanA := (clean_span pre (full call.account) slots.account_clean 64 (w := 8) (by
      rw [szA]
      decide)).1
    have spanM := (clean_span pre (full call.mint) slots.mint_clean 36 (w := 8) (by
      rw [szM]
      decide)).1
    have dis := fields_disjoint slots.account_mint (full call.account) (full call.mint) szA szM
    have words := ConstructiveTokenOpsAuto.twoWords (mem := mid.mem) ((b.acct A).splAmount - call.amount a)
      (splSupply (b.acct M) - call.amount a) spanA spanM dis
    have t2Mem : t2.mem = memWriteU64 (memWriteU64 mid.mem (b.dataPtr A.val + 64)
        ((b.acct A).splAmount - call.amount a)) (b.dataPtr M.val + 36)
        (splSupply (b.acct M) - call.amount a) := by
      rw [memWriteU64_eq_writeU64_fun mid, memWriteU64_eq_writeU64_fun (mid.writeU64 _ _)]
      rfl
    rw [← t2Mem] at words
    have same : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = t2.mem x := by
      intro x hx
      by_cases inA : inSpan (b.dataPtr A.val + 64) 8 x
      · exact mem_eq_of_word ((eff.balance_after.trans (congrArg (· - call.amount a) balance)).trans
          words.1.symm) spanA inA
      by_cases inM : inSpan (b.dataPtr M.val + 36) 8 x
      · exact mem_eq_of_word ((eff.supply_after.trans (congrArg (· - call.amount a) supply)).trans
          words.2.1.symm) spanM inM
      have sepHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      exact (eff.frame x (Nat.le_trans room.2 (Nat.le_trans sepHi hx)) inA inM).trans
        (words.2.2 x inA inM).symm
    have done := encodes_congr pre2 enc2 same
    have model : (call.contract db x a).apply db =
        (Contract.seq (Contract.seq prev (Contract.words (b.key A) fsA)) (Contract.words (b.key M) fsM)).apply
          c.acctOrEmpty := by
      change (splBurnContract db (b.key A) (b.key M) (b.key (idx call.auth)) (call.amount a)).apply db = _
      unfold splBurnContract
      rw [show db (b.key A) = b.acct A from keepAccount, show db (b.key M) = b.acct M from keepMint]
      rfl
    rw [model]
    exact done

/-- Reduces the handler to one question about the CPI. If every nonzero burn that the model allows runs
    (`runs`, which asks nothing about its effect), the entrypoint validates against the model in both
    directions. The effect and its writeback are proved here, not assumed. -/
theorem validates {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    (effect : h.effect = call.toCpiEffectWhenNonZero h.read) (safe : h.toCpiUpdate2.Safe)
    (bound : h.toCpiUpdate2.Bounded) (full : ∀ i, b.nonDup (idx i) = true)
    (slots : call.Slots idx [idx h.first, idx h.second])
    {st w : SvmState} {clock : SolanaM UInt64} {entry : Ptr → SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (mem : st.mem = b.sPre.mem) (slot : UInt64) (time : TxExecState (fun _ => False) clock st slot w)
    (route : entry ACC_MEM_LO st = h.run clock (Query.slotCursor b idx) st)
    (room : MathSpecs.StackRoom w 369) (handler : w.cpiHandler = defaultCpiHandler)
    (caller : w.callerProgramId = pubkeyToBytes pid)
    (priv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (noDelegate : call.NoDelegate (Query.inputs c ms sg ix pid idx))
    (derives : ∀ a, h.read.eval (Query.inputs c ms sg ix pid idx) = .ok a →
      ∀ k, call.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (runs : ∀ v res fs₁ fs₂,
      let x := Query.inputs c ms sg ix pid idx
      let db := (h.localModel x slot).apply c.acctOrEmpty
      h.eval x slot = .ok (v, res, fs₁, fs₂) → call.amount v ≠ 0 → x.key call.tokProg = splTokenProgId →
      (⟨pid, ms, sg⟩ : Scope).grants (call.childScope x) pda →
      (call.contract db x v).Enabled pda (call.childScope x) db →
      ∃ u, call.run v (Query.slotCursor b idx) (h.toCpiUpdate2.midState b idx w fs₁ fs₂) = .ok () u) :
    (h.model (Query.inputs c ms sg ix pid idx) slot c.acctOrEmpty).Validates pda ⟨pid, ms, sg⟩ c
      (entry ACC_MEM_LO st) := by
  let x := Query.inputs c ms sg ix pid idx
  let s : Scope := ⟨pid, ms, sg⟩
  let spec : CalleePostSpec ι α β := call.nonZeroSpec h.read
  let cs : Scope := { spec.childScope x with program := x.key call.tokProg }
  let db := (h.localModel x slot).apply c.acctOrEmpty
  let mid := h.toCpiUpdate2.midState b idx w
  have wMem : MemStackOr b.sPre w (dirtyData b [idx h.first, idx h.second]) :=
    fun z hz => (time.mem z fun f => hz (f.imp id False.elim)).trans (congrFun mem z)
  have midFrame : ∀ v res fs₁ fs₂, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      MemStackOr b.sPre (mid fs₁ fs₂) (dirtyData b [idx h.first, idx h.second]) := by
    intro v res fs₁ fs₂ ev
    obtain ⟨_, _, _, fit₁, _, _, fit₂⟩ := safe x slot v res fs₁ fs₂ ev
    exact frame_words (full h.second) (List.mem_cons_of_mem _ List.mem_cons_self) fit₂
      (frame_words (full h.first) List.mem_cons_self fit₁ wMem)
  have midKey : ∀ v res fs₁ fs₂, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      accKey (mid fs₁ fs₂) (b.slotPtr (idx call.tokProg).val) = b.key (idx call.tokProg) :=
    fun v res fs₁ fs₂ ev => (b.slot_hdr_info_of_unchanged (full call.tokProg)
      (b.hdr_unchanged_of_inDirtyDataSlots (midFrame v res fs₁ fs₂ ev) (full call.tokProg))).1
  have step : ∀ v res fs₁ fs₂ u, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      accKey (mid fs₁ fs₂) (b.slotPtr (idx call.tokProg).val) = splTokenProgId →
      spec.invoke (b.slotPtr (idx call.tokProg).val) v slot res (Query.slotCursor b idx) (mid fs₁ fs₂) = .ok () u →
      x.key call.tokProg = splTokenProgId ∧ s.grants cs pda ∧ (spec.body db x v slot res).Enabled pda cs db ∧
        Query.CpiUpdate2.CpiWriteback c s cs (h.localModel x slot) (spec.body db x v slot res) (mid fs₁ fs₂) u := by
    intro v res fs₁ fs₂ u ev program run
    obtain ⟨_, read, _, _, _⟩ := (h.toCpiUpdate2.eval_ok x slot v res fs₁ fs₂).mp ev
    obtain ⟨_, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    have active : call.active h.read x = (call.amount v != 0) := call.active_eq read
    obtain ⟨_, enc⟩ := h.toCpiUpdate2.run_to_mid_state safe bound b idx full mem slot time ev
    have pre := midFrame v res fs₁ fs₂ ev
    have key := midKey v res fs₁ fs₂ ev
    have program' : b.key (idx call.tokProg) = splTokenProgId := key.symm.trans program
    refine ⟨program', ?_⟩
    by_cases zero : call.amount v = 0
    · have off : (call.amount v != 0) = false := by simp [zero]
      have same := (whenCalleeSpec_skip_post (fun v _ => call.amount v != 0) (call.active h.read)
        call.toCalleePostSpec off run).1
      subst same
      refine ⟨whenCalleeSpec_skip_childScope_grants _ _ _ s pda (active.trans off),
        whenCalleeSpec_skip_enabled _ _ _ pda _ _ x slot off, fun j hj wr nd => Or.inr ?_⟩
      exact (enc j hj wr nd).trans (whenCalleeSpec_skip_apply _ _ call.toCalleePostSpec db x slot _ off).symm
    · have on : (call.amount v != 0) = true := by simp [zero]
      have scope : cs = call.childScope x := by
        simp only [cs, spec, nonZeroSpec, whenCalleeSpec, active, on, ↓reduceIte]
        rfl
      have body : spec.body db x v slot res = call.contract db x v := by
        simp only [spec, nonZeroSpec, whenCalleeSpec, on, ↓reduceIte]
        rfl
      have sent : call.send (b.slotPtr (idx call.tokProg).val) v (Query.slotCursor b idx)
          (mid fs₁ fs₂) = .ok () u := by
        simp only [spec, nonZeroSpec, whenCalleeSpec, on, ↓reduceIte] at run
        exact run
      have run' := (call.run_ok_iff (cur := Query.slotCursor b idx)).mpr ⟨program, sent⟩
      obtain ⟨g₁, c₁, p₁, sp₁⟩ := writeWords_config (b.dataPtr (idx h.first).val) w fs₁
      obtain ⟨g₂, c₂, p₂, sp₂⟩ := writeWords_config (b.dataPtr (idx h.second).val)
        (Contract.writeWords (b.dataPtr (idx h.first).val) w fs₁) fs₂
      have keep {i : ι} (ne₁ : idx i ≠ idx h.first) (ne₂ : idx i ≠ idx h.second) :
          (h.localModel x slot).apply c.acctOrEmpty (b.key (idx i)) = b.acct (idx i) := by
        unfold VerifiedCpiEffectHandler.localModel VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
        rw [show h.toCpiHandler.toCpiUpdate2.eval x slot = _ from ev]
        exact (Update2.words_other _ _ fs₂ _ (b.key_ne ne₂ (full _) (full _))).trans
          (Update2.words_other _ _ fs₁ _ (b.key_ne ne₁ (full _) (full _)))
      have cleanA := slots.account_clean
      have cleanM := slots.mint_clean
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at cleanA cleanM
      obtain ⟨grants, enabled, after⟩ := burned_slots full slots (by
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact full _
          · exact full _)
        pre (by
          have sp : (mid fs₁ fs₂).stackSp = w.stackSp := sp₂.trans sp₁
          unfold MathSpecs.StackRoom
          rw [sp]
          exact room)
        (g₂.trans (g₁.trans handler)) (c₂.trans (c₁.trans caller)) (p₂.trans (p₁.trans priv)) noDelegate
        enc (keep cleanA.1 cleanA.2) (keep cleanM.1 cleanM.2) run'
      rw [scope, body]
      obtain ⟨wa, wm, sig⟩ := (call.childScope_grants_iff x s _).mp grants
      exact ⟨(call.childScope_grants_iff x s pda).mpr ⟨wa, wm, sig.imp id (derives v read _)⟩,
        (call.contract_enabled_iff pda db x v).mpr ((call.contract_enabled_iff _ db x v).mp enabled),
        fun j hj wr nd => Or.inr (after j hj wr nd)⟩
  refine h.verify_effect_callee effect safe bound b idx full mem slot time route ?_ ?_
  · intro v res fs₁ fs₂ u
    dsimp only
    intro ev program run
    obtain ⟨p, g, e, _⟩ := step v res fs₁ fs₂ u ev program run
    exact ⟨p, g, e⟩
  · intro v res fs₁ fs₂
    dsimp only
    intro ev program grants enabled
    have key := (midKey v res fs₁ fs₂ ev).trans program
    refine Exists.imp (fun u run => ⟨requirePubkeyEq_ok_iff.mpr ⟨rfl, key⟩, run,
      (step v res fs₁ fs₂ u ev key run).2.2.2⟩) ?_
    by_cases zero : call.amount v = 0
    · exact ⟨mid fs₁ fs₂, whenCalleeSpec_skip_invoke _ _ _ (by simp [zero])⟩
    · obtain ⟨_, read, _, _, _⟩ := (h.toCpiUpdate2.eval_ok x slot v res fs₁ fs₂).mp ev
      obtain ⟨_, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
      have on : (call.amount v != 0) = true := by simp [zero]
      have active : call.active h.read (Query.inputs c ms sg ix pid idx) = true := (call.active_eq read).trans on
      simp only [nonZeroSpec, whenCalleeSpec, active, on, ↓reduceIte] at grants enabled ⊢
      exact (runs v res fs₁ fs₂ ev zero program grants enabled).imp fun u run => (call.run_ok_iff.mp run).2

/-- **If the handler succeeded, exactly this was committed.** For a handler whose effect is the
    skip-when-zero signed burn, success implies that the whole model was enabled and that the committed
    accounts are the model's. The local guards always hold. A nonzero amount also requires writable token
    accounts, an authority signed by the transaction or by the three seeds, and enough balance and supply.
    A zero amount skips the CPI and requires no child privileges and none of these token account checks.
    There is no hypothesis about the CPI's outcome. -/
theorem success_commits {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    (effect : h.effect = call.toCpiEffectWhenNonZero h.read) (safe : h.toCpiUpdate2.Safe)
    (bound : h.toCpiUpdate2.Bounded) (full : ∀ i, b.nonDup (idx i) = true)
    (slots : call.Slots idx [idx h.first, idx h.second])
    {st w : SvmState} {clock : SolanaM UInt64} {entry : Ptr → SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (mem : st.mem = b.sPre.mem) (slot : UInt64) (time : TxExecState (fun _ => False) clock st slot w)
    (route : entry ACC_MEM_LO st = h.run clock (Query.slotCursor b idx) st)
    (room : MathSpecs.StackRoom w 369) (handler : w.cpiHandler = defaultCpiHandler)
    (caller : w.callerProgramId = pubkeyToBytes pid)
    (priv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (noDelegate : call.NoDelegate (Query.inputs c ms sg ix pid idx))
    (derives : ∀ a, h.read.eval (Query.inputs c ms sg ix pid idx) = .ok a →
      ∀ k, call.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (ok : entry ACC_MEM_LO st = .ok () t) :
    let model := h.model (Query.inputs c ms sg ix pid idx) slot c.acctOrEmpty
    model.Enabled pda ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      (commitTx c ms sg t).accts = model.commit ⟨pid, ms, sg⟩ c := by
  intro model
  have valid : model.Validates pda ⟨pid, ms, sg⟩ c (entry ACC_MEM_LO st) := by
    refine validates h effect safe bound full slots mem slot time route room handler caller priv noDelegate
      derives ?_
    intro v res fs₁ fs₂
    dsimp only
    intro ev nonzero _ _ _
    obtain ⟨run, _⟩ := h.toCpiUpdate2.run_to_mid_state safe bound b idx full mem slot time ev
    have after := run.symm.trans (route.symm.trans ok)
    have on : (call.amount v != 0) = true := by simp [nonzero]
    simp only [VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiEffectHandler.toCpiHandler,
      VerifiedCpiHandler2.toCpiUpdate2, effect, toCpiEffectWhenNonZero, CpiEffect.toAfter, nonZeroSpec,
      whenCalleeSpec, on, ↓reduceIte] at after
    obtain ⟨_, checked, invoke⟩ := SvmPeel.bind_pureM_ok after
    exact ⟨t, call.run_ok_iff.mpr ⟨(requirePubkeyEq_ok_iff.mp checked).2, invoke⟩⟩
  rw [ok] at valid
  obtain ⟨iff, accts⟩ := outcome_of_validates valid
  exact ⟨iff.mp rfl, accts⟩

end SplBurnSignedCall
end LeanSVM.Verify.DslCpiMintBurn

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurn."
