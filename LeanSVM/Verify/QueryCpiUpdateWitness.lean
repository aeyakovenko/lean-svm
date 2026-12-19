import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.AgaveAuto
/-! Concrete non-vacuous witnesses for `Query.CpiUpdate2`:
    1. `payout = 0` on a 0-byte (reaped) market: `Bounded`, `verify_local`, `ledger_local`, exact post words.
    2. `payout > 0` on a live market with trailing arg: `verify_cpi`, `ledger_cpi`, `protects_cpi`, exact state.
    3. Negative `#235` contrast: unguarded market read before the size check fails `CpiUpdate2.Bounded`. -/
namespace LeanSVM.Verify.QueryCpiUpdateWitness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

inductive Role where | pool | receipt | market | src | dst | third deriving DecidableEq
private abbrev pk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by simp [zeroBytes, ByteArray.size]
private def metas : List TxAccMeta :=
  [⟨pk 10, true⟩, ⟨pk 11, true⟩, ⟨pk 12, false⟩, ⟨pk 13, true⟩, ⟨pk 14, true⟩, ⟨pk 15, true⟩]
private def roleIdx : Role → Fin metas.length
  | .pool => ⟨0, by decide⟩ | .receipt => ⟨1, by decide⟩ | .market => ⟨2, by decide⟩
  | .src => ⟨3, by decide⟩ | .dst => ⟨4, by decide⟩ | .third => ⟨5, by decide⟩
private def coreScope : Scope := ⟨pk 2, [⟨pk 13, true⟩, ⟨pk 14, true⟩], []⟩
private def splScope : Scope := ⟨splTokenProgId, [⟨pk 13, true⟩, ⟨pk 14, true⟩], []⟩
private def poolAcct : ChainAcct := ⟨pk 10, pk 1, 1000, ⟨(u64ToLeBytes 500).toArray⟩, false⟩
private def recAcct : ChainAcct := ⟨pk 11, pk 1, 1000, zeroBytes 8, false⟩
private def srcAcct : ChainAcct := ⟨pk 13, splTokenProgId, 2000, patch (zeroBytes 165) 64 (u64ToLeBytes 500), false⟩
private def dstAcct : ChainAcct := ⟨pk 14, splTokenProgId, 2000, patch (zeroBytes 165) 64 (u64ToLeBytes 100), false⟩
private def thirdAcct : ChainAcct := ⟨pk 15, pk 3, 500, zeroBytes 8, false⟩
private def mktAcct (d : ByteArray) : ChainAcct := ⟨pk 12, pk 2, 1000, d, false⟩
private def mkAccts (d : ByteArray) (k : Pubkey) : Option ChainAcct :=
  [poolAcct, recAcct, mktAcct d, srcAcct, dstAcct, thirdAcct].find? (fun a => a.key == k)
private theorem mkAccts_cases {d : ByteArray} {P : Pubkey → ChainAcct → Prop}
    (h1 : P (pk 10) poolAcct) (h2 : P (pk 11) recAcct) (h3 : P (pk 12) (mktAcct d))
    (h4 : P (pk 13) srcAcct) (h5 : P (pk 14) dstAcct) (h6 : P (pk 15) thirdAcct) :
    ∀ k a, mkAccts d k = some a → P k a := by
  intro k a h
  unfold mkAccts at h
  have hk : a.key = k := eq_of_beq (List.find?_some (p := fun (x : ChainAcct) => x.key == k) h)
  rcases (by simpa using List.mem_of_find?_eq_some h) with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals subst hk
  all_goals first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
private def mkChain (d : ByteArray) : Chain :=
  { accts := mkAccts d, slot := 42, keysConsistent := mkAccts_cases rfl rfl rfl rfl rfl rfl }
def reapedChain : Chain := mkChain ByteArray.empty
def liveChain : Chain := mkChain ⟨(u64ToLeBytes 400).toArray⟩
def ixShort : ByteArray := ⟨(u64ToLeBytes 200).toArray⟩
def ixLong : ByteArray := ⟨(u64ToLeBytes 200 ++ u64ToLeBytes 150).toArray⟩

/-- Guarded 2-account `CpiUpdate2` handler using `branch (size >= ...)`, `ixLen`, `argAt`, `min`, `sub`. -/
def handler : CpiUpdate2 Role 8 (UInt64 × UInt64 × UInt64 × UInt64) UInt64 where
  first := .pool
  second := .receipt
  read := do
    Query.check ((← Query.writable .pool) && (← Query.writable .receipt) &&
      (← Query.same (.owner .pool) .program) && (← Query.same (.owner .receipt) .program) &&
      !(← Query.same (.account .pool) (.account .receipt)) &&
      ((← Query.size .pool) ≥ 8) && ((← Query.size .receipt) ≥ 8)) 1
    let poolBal ← Query.word .pool 0
    let mCap ← Query.branch ((← Query.size .market) ≥ 8) (Query.word .market 0) (Query.pure 0)
    let optCap ← Query.branch ((← Query.ixLen) ≥ 16) (Query.argAt 8) (Query.pure 1000)
    let payout ← Query.min (← Query.arg 0) (← Query.min mCap optCap)
    let remPool ← Query.sub poolBal payout
    let spl ← Query.branch (payout > 0) (do
      Query.check (((← Query.size .src) ≥ 72) && ((← Query.size .dst) ≥ 72)) 2
      Query.pure (← Query.sub (← Query.word .src 64) payout, ← Query.add (← Query.word .dst 64) payout))
      (Query.pure (0, 0))
    Query.pure (remPool, payout, spl.1, spl.2)
  compute v _ := ⟨Pure.pure v.2.1, .ok v.2.1, fun _ => rfl⟩
  fields₁ v _ _ := Writes.put 0 v.1 .nil
  fields₂ _ _ pay := Writes.put 0 pay .nil
  after v _ pay p := if pay == 0 then log64 0 0 0 0 0 else do
    storeU64 (AccountView.dataPtr (p.slot .src)) 64 v.2.2.1
    storeU64 (AccountView.dataPtr (p.slot .dst)) 64 v.2.2.2

/-- Unguarded `#235` contrast: loads `market` word before checking `size .market >= 8`. -/
def unguardedHandler : CpiUpdate2 Role 8 UInt64 UInt64 where
  first := .pool
  second := .receipt
  read := do
    let mCap ← Query.word .market 0
    Query.check ((← Query.size .market) ≥ 8) 7
    Query.pure mCap
  compute v _ := ⟨Pure.pure v, .ok v, fun _ => rfl⟩
  fields₁ _ _ _ := .nil
  fields₂ _ _ _ := .nil
  after _ _ _ _ := Pure.pure ()

private theorem check_ok {b : Bool} {e : UInt64} (h : (if b = true then Except.ok () else .error e) = .ok ()) :
    b = true := by
  cases b
  · cases h
  · rfl
private theorem fits_of_ge {x : Inputs Role} {r : Role} {o : UInt64} {n : Nat}
    (h : UInt64.ofNat (o.toNat + n) ≤ UInt64.ofNat (x.acct r).data.size) (lt : o.toNat + n < 2 ^ 64) :
    Fits x r o n := by
  simp only [Fits, AccountRegion.fits, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt] at h ⊢
  exact h

theorem handler_bounded : handler.Bounded := by
  intro x _
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨trivial, trivial⟩, fun _ _ => ⟨⟨trivial, trivial⟩, fun _ _ =>
    ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ hp => ⟨trivial, fun _ _ => ⟨trivial, fun _ hc => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  have hg := check_ok hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hg
  refine ⟨fits_of_ge (by cases hp
                         exact hg.1.2) (by decide), fun _ _ => ⟨trivial, fun _ hm => ⟨?_, fun _ _ =>
    ⟨trivial, fun _ hi => ⟨?_, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · cases hm
    dsimp only [Query.branch]
    split
    · rename_i h
      exact fits_of_ge (by simpa [ge_iff_le] using h) (by decide)
    · trivial
  · cases hi
    dsimp only [Query.branch]
    split
    · rename_i h
      rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at h
      exact Nat.le_trans h (Nat.mod_le _ _)
    · trivial
  · dsimp only [Query.branch]
    split
    · refine ⟨trivial, fun _ hs => ⟨trivial, fun _ hd => ⟨trivial, fun _ hsd => ?_⟩⟩⟩
      have h2 := (Bool.and_eq_true ..).mp (check_ok hsd)
      refine ⟨fits_of_ge (by cases hs
                             simpa [ge_iff_le] using h2.1) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
        ⟨fits_of_ge (by cases hd
                        simpa [ge_iff_le] using h2.2) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩
    · trivial

theorem handler_safe : handler.Safe := by
  intro x slot v b fs₁ fs₂ hev
  obtain ⟨_, hRead, _, hF1, hF2⟩ := (handler.eval_ok x slot v b fs₁ fs₂).mp hev
  dsimp only [handler, Query.bind, Query.check, Query.writable, Query.same, Query.size, Bind.bind,
    Except.bind, Key.get] at hRead
  split at hRead
  · cases hRead
  rename_i hif
  have hc := check_ok hif
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ge_iff_le] at hc
  have hfit (s : Nat) (hs : (8 : UInt64) ≤ UInt64.ofNat s) (w : UInt64) : Contract.Fits s [(0, w)] := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at hs
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact Nat.le_trans hs (Nat.mod_le _ _)
  exact ⟨of_decide_eq_false hc.1.1.2, hc.1.1.1.1.1.1, of_decide_eq_true hc.1.1.1.1.2, hF1 ▸ hfit _ hc.1.2 _,
    hc.1.1.1.1.1.2, of_decide_eq_true hc.1.1.1.2, hF2 ▸ hfit _ hc.2 _⟩

theorem unguarded_not_bounded : ¬ unguardedHandler.Bounded := by
  intro hb
  have h := hb (inputs reapedChain metas [] ixShort (pk 1) roleIdx) (by decide)
  exact Query.word_past_end (by simp [inputs, reapedChain, mkChain, mkAccts, mktAcct,
    poolAcct, recAcct, Chain.acctOrEmpty, metas, roleIdx]) h.1

private theorem nonNat_patch64 (k : Pubkey) (v : UInt64) :
    ¬ NativeAccount ⟨k, splTokenProgId, 2000, patch (zeroBytes 165) 64 (u64ToLeBytes v), false⟩ := by
  intro h
  have rb (j : Nat) (hj : 109 ≤ j) (hj2 : j < 165) :
      byteArrayRead (patch (zeroBytes 165) 64 (u64ToLeBytes v)) j = 0 := by
    rw [patch_byte (by rw [zeroBytes_size]
                       exact hj2), ite_eq_left (by omega),
      List.getElem?_eq_none (by simp [u64ToLeBytes]
                                omega)]
    exact Array.getElem_replicate ..
  exact h.2.2 (by unfold ChainAcct.splIsNative byteArrayReadU32
                  rw [rb 109 (by decide) (by decide), rb 110 (by decide) (by decide),
                    rb 111 (by decide) (by decide), rb 112 (by decide) (by decide)]
                  rfl)
private theorem mkChain_funds (d : ByteArray) : LedgerFunds (mkChain d) :=
  ⟨mkAccts_cases (by decide) (by decide) (show (1000 : UInt64) ≠ 0 by decide) (by decide) (by decide) (by decide),
   mkAccts_cases (fun n => absurd n.1 (by decide)) (fun n => absurd n.1 (by decide))
     (fun n => absurd n.1 (show pk 2 ≠ splTokenProgId by decide)) (fun n => absurd n (nonNat_patch64 (pk 13) 500))
     (fun n => absurd n (nonNat_patch64 (pk 14) 100)) (fun n => absurd n.1 (by decide))⟩
private theorem mkAccts_lookup (d : ByteArray) :
    (mkChain d).acctOrEmpty (pk 10) = poolAcct ∧ (mkChain d).acctOrEmpty (pk 11) = recAcct ∧
    (mkChain d).acctOrEmpty (pk 12) = mktAcct d ∧ (mkChain d).acctOrEmpty (pk 13) = srcAcct ∧
    (mkChain d).acctOrEmpty (pk 14) = dstAcct ∧ (mkChain d).acctOrEmpty (pk 15) = thirdAcct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Chain.acctOrEmpty, mkChain, mkAccts, poolAcct, recAcct, mktAcct, srcAcct, dstAcct, thirdAcct]
private theorem bounds_mk {d ix : ByteArray} (hd : d.size = 0 ∨ d.size = 8) (hi : ix.size = 8 ∨ ix.size = 16) :
    AgaveTxBounds (mkChain d) metas [] ix := by
  obtain ⟨hP, hR, hM, hS, hD, hT⟩ := mkAccts_lookup d
  refine ⟨by decide, fun m hm => ?_, ?_⟩
  · rcases (by simpa [metas] using hm) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hP.symm ▸ (by decide)
    · exact hR.symm ▸ (by decide)
    · rcases hd with hd | hd
      all_goals rw [hM]
      all_goals simp only [mktAcct, hd, ABI.accStrideRoundAdd]
      all_goals decide
    · rw [hS]
      simp [srcAcct, zeroBytes_size, ABI.accStrideRoundAdd]
    · rw [hD]
      simp [dstAcct, zeroBytes_size, ABI.accStrideRoundAdd]
    · exact hT.symm ▸ (by decide)
  · simp only [txAccSpecs, txAccSpecsAux, totalAccsBytes, metas, Bool.false_eq_true, ↓reduceIte,
      hP, hR, hM, hS, hD, hT, poolAcct, recAcct, mktAcct, srcAcct, dstAcct, thirdAcct, patch_size,
      zeroBytes_size, ACC_MEM_LO]
    rcases hd with hd | hd
    all_goals rcases hi with hi | hi
    all_goals simp only [hd, hi]
    all_goals decide
private theorem nonDup_mk {d ix : ByteArray} (hb : AgaveTxBounds (mkChain d) metas [] ix) (r : Role) :
    (canonical hb (pk 1)).nonDup (roleIdx r) = true := by
  cases r
  all_goals simp only [canonical, roleIdx, txAccSpecs, txAccSpecsAux, metas]
  all_goals rfl
private def mkProg (c : Chain) (ix : ByteArray) (b : TxSlotBundle c metas [] ix (pk 1) metas.length) :
    Ptr → SolanaM Unit := fun _ => handler.run (Pure.pure 42) (Query.slotCursor b roleIdx)
private theorem bounds_reaped : AgaveTxBounds reapedChain metas [] ixShort := bounds_mk (.inl rfl) (.inl (by decide))
private theorem bounds_live : AgaveTxBounds liveChain metas [] ixLong := bounds_mk (.inr (by decide)) (.inr (by decide))
private theorem readSrcAmt : srcAcct.splAmount = 500 := by
  simpa [srcAcct, ChainAcct.splAmount] using Contract.byteArrayReadU64_patch_u64 (ba := zeroBytes 165) (off := 64)
    (v := 500) (by simp [zeroBytes_size])
private theorem readDstAmt : dstAcct.splAmount = 100 := by
  simpa [dstAcct, ChainAcct.splAmount] using Contract.byteArrayReadU64_patch_u64 (ba := zeroBytes 165) (off := 64)
    (v := 100) (by simp [zeroBytes_size])
private theorem readSlot_of_unch {s₁ s₂ : SvmState} {k : Pubkey} {p : Ptr} {e : Bool} {sz : Nat}
    (lenEq : s₁.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat sz)
    (unch : AccMemUnchanged s₁ s₂ p (UInt64.ofNat (88 + sz)))
    (lo : STACK_MEM_HI.toNat ≤ p.toNat) (nw : p.toNat + 88 + sz < 2 ^ 64) :
    readChainAcctFromSlot s₂ k p e = readChainAcctFromSlot s₁ k p e := by
  have hMod : (UInt64.ofNat (88 + sz)).toNat = 88 + sz := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hv : SpanValid p (UInt64.ofNat (88 + sz)) := by
    unfold SpanValid
    omega
  have r8 (off : UInt64) (ho : off.toNat + 8 ≤ 88 + sz) : s₂.readU64 (p + off) = s₁.readU64 (p + off) :=
    (unch.readU64 (off := off) hv (by omega)).symm
  have hSz : (UInt64.ofNat sz).toNat = sz := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  unfold readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
  dsimp only
  rw [r8 ABI.accDataLenOffset (by simp [ABI.accDataLenOffset]), lenEq, hSz,
    r8 ABI.accLamportsOffset (by simp [ABI.accLamportsOffset]
                                 omega),
    (unch.readPubkey (off := ABI.accOwnerOffset) hv (by simp [ABI.accOwnerOffset]
                                                        omega)).symm]
  congr 1
  unfold readByteArray
  congr 1
  apply Array.ext
  · simp
  · intro i hi _
    simp only [Array.size_ofFn] at hi
    simp only [Array.getElem_ofFn]
    rw [show p + ABI.accDataOffset + UInt64.ofNat i = p + UInt64.ofNat (88 + i) by
      apply UInt64.eq_of_toBitVec_eq
      simp [ABI.accDataOffset, BitVec.add_assoc]]
    exact (unch (p + UInt64.ofNat (88 + i)) (by
      unfold inSpan
      rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                                   omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hMod]
      omega)).symm
private theorem unch_writeU64 {s₁ s₂ : SvmState} {p w q v : UInt64} (h : AccMemUnchanged s₁ s₂ p w) :
    AccMemUnchanged (s₁.writeU64 q v) (s₂.writeU64 q v) p w := fun a ha => by
  have w8 {t₁ t₂ : SvmState} (r : Ptr) (b : UInt8) (hm : t₁.mem a = t₂.mem a) :
      (t₁.writeU8 r b).mem a = (t₂.writeU8 r b).mem a := by
    simp only [SvmState.writeU8]
    split
    · rfl
    · exact hm
  exact w8 _ _ (w8 _ _ (w8 _ _ (w8 _ _ (w8 _ _ (w8 _ _ (w8 _ _ (w8 _ _ (h a ha))))))))
private theorem dirty2 {c : Chain} {ix : ByteArray} {b : TxSlotBundle c metas [] ix (pk 1) metas.length}
    {i j : Fin metas.length} {f₁ f₂ : Contract.Words} {st : SvmState} (hi : b.nonDup i = true)
    (hj : b.nonDup j = true) (fit₁ : Contract.Fits (b.acct i).data.size f₁)
    (fit₂ : Contract.Fits (b.acct j).data.size f₂) :
    MemStackOr st (Contract.writeWords (b.dataPtr j) (Contract.writeWords (b.dataPtr i) st f₁) f₂)
      (dirtyData b [i, j]) :=
  (MemStackOr.trans (Contract.run_stores hi fit₁ (fwd_pure _ ())).mem
    (Contract.run_stores hj fit₂ (fwd_pure _ ())).mem).weaken fun _ hp => by
    rcases hp with ⟨k, hk, hnd, hsp⟩ | ⟨k, hk, hnd, hsp⟩
    all_goals exact ⟨k, by simp [List.mem_singleton.mp hk], hnd, hsp⟩
private theorem hdrLen_of_dirty {c : Chain} {ix : ByteArray} {b : TxSlotBundle c metas [] ix (pk 1) metas.length}
    {ds : List (Fin metas.length)} {st : SvmState} (mf : MemStackOr b.sPre st (dirtyData b ds))
    {r : Role} (ndr : b.nonDup (roleIdx r) = true) :
    st.readU64 (b.slotPtr (roleIdx r) + ABI.accDataLenOffset) = UInt64.ofNat (b.acct (roleIdx r)).data.size := by
  have hdr : AccMemUnchanged b.sPre st (b.slotPtr (roleIdx r)) 88 := b.hdr_unchanged_of_inDirtyDataSlots mf ndr
  have info := b.slot_info ndr
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact (hdr.readU64 (off := ABI.accDataLenOffset) (by
    unfold SpanValid
    have := info.1
    have := info.2.1
    change _ ≤ _ ∧ _ + 88 < _
    omega) (by decide)).symm.trans info.2.2.2.2.2.2.1

/-- Path 1 (`payout = 0` on 0-byte reaped market): `verify_local`, `ledger_local`, exact post words. -/
theorem reaped_local_witness :
    let b := canonical bounds_reaped (pk 1)
    let prog := mkProg reapedChain ixShort b
    let x := inputs reapedChain metas [] ixShort (pk 1) roleIdx
    let next := executeChainTxn reapedChain (pk 1) prog metas [] ixShort
    (handler.localModel x 42).Validates (fun _ _ => False) ⟨pk 1, metas, []⟩ reapedChain
      (prog ACC_MEM_LO (serializeTx reapedChain metas [] ixShort (pk 1))) ∧
    LedgerFunds next ∧
    (next.accts (pk 10)).map (fun a => byteArrayReadU64 a.data 0) = some 500 ∧
    (next.accts (pk 11)).map (fun a => byteArrayReadU64 a.data 0) = some 0 := by
  let b := canonical bounds_reaped (pk 1)
  let prog := mkProg reapedChain ixShort b
  let x := inputs reapedChain metas [] ixShort (pk 1) roleIdx
  obtain ⟨hP, hR, hM, _, _, _⟩ := mkAccts_lookup ByteArray.empty
  have hEv : handler.eval x 42 = .ok ((500, 0, 0, 0), 0, [(0, 500)], [(0, 0)]) := by
    have h1 : x.writable .pool = true := rfl
    have h2 : x.writable .receipt = true := rfl
    have h3 : x.key .pool = pk 10 := rfl
    have h4 : x.key .receipt = pk 11 := rfl
    have h5 : x.acct .pool = poolAcct := hP
    have h6 : x.acct .receipt = recAcct := hR
    have h7 : x.acct .market = mktAcct ByteArray.empty := hM
    have h8 : x.pid = pk 1 := rfl
    have h9 : x.ix = ixShort := rfl
    unfold CpiUpdate2.eval handler
    dsimp only [Query.bind, Query.check, Query.writable, Query.same, Query.size, Query.word, Query.branch,
      Query.ixLen, Query.argAt, Query.arg, Query.min, Query.sub, Query.add, Query.pure, Scalar.min,
      Scalar.sub, Scalar.add, Scalar.query, Key.get, Writes.put, Writes.nil, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  have hVal : (handler.localModel x 42).Validates (fun _ _ => False) ⟨pk 1, metas, []⟩ reapedChain
      (prog ACC_MEM_LO (serializeTx reapedChain metas [] ixShort (pk 1))) :=
    handler.verify_local (prog := prog ACC_MEM_LO) handler_safe handler_bounded b roleIdx
      (nonDup_mk bounds_reaped) b.sPre.stackSp 42 (fwd_pure b.sPre 42) rfl
      (fun v res fs₁ fs₂ heq => by
        rw [hEv, Except.ok.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨_, rfl, rfl⟩)
  have hLed := handler.ledger_local (prog := prog) roleIdx 42 hVal (by decide) (mkChain_funds _)
  have hEq : (executeChainTxn reapedChain (pk 1) prog metas [] ixShort).accts =
      (handler.localModel x 42).commit ⟨pk 1, metas, []⟩ reapedChain := by
    have hr := Contract.refines hVal
    simpa [hr.1.mpr ((handler.localModel_enabled handler_safe roleIdx 42).mpr ⟨_, hEv⟩)] using hr.2
  refine ⟨hVal, hLed, ?_, ?_⟩
  · rw [hEq]
    simp only [CpiUpdate2.localModel, hEv, CpiUpdate2.localContract, Contract.commit,
      show metaIsWritable metas (pk 10) = true by decide, ↓reduceIte, Contract.apply, Contract.words,
      show reapedChain.acctOrEmpty (pk 10) = poolAcct from hP, poolAcct]
    exact congrArg some (Contract.byteArrayReadU64_patch_u64 (by decide))
  · rw [hEq]
    simp only [CpiUpdate2.localModel, hEv, CpiUpdate2.localContract, Contract.commit,
      show metaIsWritable metas (pk 11) = true by decide, ↓reduceIte, Contract.apply, Contract.words,
      show reapedChain.acctOrEmpty (pk 11) = recAcct from hR, recAcct]
    exact congrArg some (Contract.byteArrayReadU64_patch_u64 (by decide))

/-- Path 2 (`payout = 150 > 0` on live market with optional trailing cap): `verify_cpi`, `ledger_cpi`,
    `protects_cpi` (zero `CoreRely`), exact post words + SPL balances + untouched third-party account. -/
theorem live_cpi_witness :
    let b := canonical bounds_live (pk 1)
    let prog := mkProg liveChain ixLong b
    let x := inputs liveChain metas [] ixLong (pk 1) roleIdx
    let midDb := (handler.localModel x 42).apply liveChain.acctOrEmpty
    let body := Contract.invoke splScope (Contract.splTransfer midDb (pk 13) (pk 14) 150)
    let next := executeChainTxn liveChain (pk 1) prog metas [] ixLong
    (Contract.seq (handler.localModel x 42) (.invoke coreScope body)).Validates (fun _ _ => False)
      ⟨pk 1, metas, []⟩ liveChain (prog ACC_MEM_LO (serializeTx liveChain metas [] ixLong (pk 1))) ∧
    LedgerFunds next ∧ Contract.Protects (pk 3) liveChain next.accts ∧
    (next.accts (pk 10)).map (fun a => byteArrayReadU64 a.data 0) = some 350 ∧
    (next.accts (pk 11)).map (fun a => byteArrayReadU64 a.data 0) = some 150 ∧
    (next.accts (pk 13)).map ChainAcct.splAmount = some 350 ∧
    (next.accts (pk 14)).map ChainAcct.splAmount = some 250 ∧
    next.accts (pk 15) = some thirdAcct := by
  let b := canonical bounds_live (pk 1)
  let prog := mkProg liveChain ixLong b
  let x := inputs liveChain metas [] ixLong (pk 1) roleIdx
  let midDb := (handler.localModel x 42).apply liveChain.acctOrEmpty
  let body := Contract.invoke splScope (Contract.splTransfer midDb (pk 13) (pk 14) 150)
  obtain ⟨hP, hR, hM, hS, hD, hT⟩ := mkAccts_lookup ⟨(u64ToLeBytes 400).toArray⟩
  have hEv : handler.eval x 42 = .ok ((350, 150, 350, 250), 150, [(0, 350)], [(0, 150)]) := by
    have h1 : x.writable .pool = true := rfl
    have h2 : x.writable .receipt = true := rfl
    have h3 : x.key .pool = pk 10 := rfl
    have h4 : x.key .receipt = pk 11 := rfl
    have h5 : x.acct .pool = poolAcct := hP
    have h6 : x.acct .receipt = recAcct := hR
    have h7 : x.acct .market = mktAcct ⟨(u64ToLeBytes 400).toArray⟩ := hM
    have h8 : x.acct .src = srcAcct := hS
    have h9 : x.acct .dst = dstAcct := hD
    have h10 : x.pid = pk 1 := rfl
    have h11 : x.ix = ixLong := rfl
    have hsSz : srcAcct.data.size = 165 := by simp only [srcAcct, patch_size, zeroBytes_size]
    have hdSz : dstAcct.data.size = 165 := by simp only [dstAcct, patch_size, zeroBytes_size]
    unfold CpiUpdate2.eval handler
    dsimp only [Query.bind, Query.check, Query.writable, Query.same, Query.size, Query.word, Query.branch,
      Query.ixLen, Query.argAt, Query.arg, Query.min, Query.sub, Query.add, Query.pure, Scalar.min,
      Scalar.sub, Scalar.add, Scalar.query, Key.get, Writes.put, Writes.nil, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsSz, hdSz,
      show byteArrayReadU64 srcAcct.data (UInt64.toNat 64) = 500 from readSrcAmt,
      show byteArrayReadU64 dstAcct.data (UInt64.toNat 64) = 100 from readDstAmt]
    rfl
  have hMidOther (k : Pubkey) (h1 : k ≠ pk 10) (h2 : k ≠ pk 11) : midDb k = liveChain.acctOrEmpty k := by
    simp only [midDb, CpiUpdate2.localModel, hEv, CpiUpdate2.localContract, Contract.apply, Contract.words,
      show x.key handler.first = pk 10 from rfl, show x.key handler.second = pk 11 from rfl,
      h1, h2, ↓reduceIte]
  have hMidS : midDb (pk 13) = srcAcct := (hMidOther (pk 13) (by decide) (by decide)).trans hS
  have hMidD : midDb (pk 14) = dstAcct := (hMidOther (pk 14) (by decide) (by decide)).trans hD
  have hGrants : (⟨pk 1, metas, []⟩ : Scope).grants coreScope (fun _ _ => False) :=
    ⟨fun k hk => by
      simp only [coreScope, metas, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk ⊢
      rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inr (.inr (.inr (.inl ⟨rfl, trivial⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, trivial⟩)))),
     fun _ hk => by cases hk⟩
  have hBodyEn : body.Enabled (fun _ _ => False) coreScope midDb := by
    refine ⟨⟨fun k hk => hk, fun _ hk => by cases hk⟩, (Contract.splTransfer_enabled (pk 13) (pk 14) 150).mpr ?_⟩
    rw [hMidS, hMidD, readSrcAmt, readDstAmt]
    exact ⟨by decide, by decide, by decide, by decide, rfl, by simp [srcAcct, zeroBytes_size],
      by decide, rfl, by simp [dstAcct, zeroBytes_size]⟩
  have nd := nonDup_mk bounds_live
  have hVal : (Contract.seq (handler.localModel x 42) (.invoke coreScope body)).Validates (fun _ _ => False)
      ⟨pk 1, metas, []⟩ liveChain (prog ACC_MEM_LO (serializeTx liveChain metas [] ixLong (pk 1))) :=
    handler.verify_cpi (prog := prog ACC_MEM_LO) handler_safe handler_bounded b roleIdx nd
      b.sPre.stackSp 42 (fwd_pure b.sPre 42) rfl (fun _ _ _ _ _ _ _ => ⟨hGrants, hBodyEn⟩)
      (fun v res fs₁ fs₂ heq _ _ => by
        rw [hEv, Except.ok.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        let mid := handler.midState b roleIdx b.sPre [(0, 350)] [(0, 150)]
        have fitP : Contract.Fits (b.acct (roleIdx .pool)).data.size [(0, 350)] := fun f hf => by
          rw [List.mem_singleton.mp hf, show b.acct (roleIdx .pool) = poolAcct from hP]
          decide
        have fitR : Contract.Fits (b.acct (roleIdx .receipt)).data.size [(0, 150)] := fun f hf => by
          rw [List.mem_singleton.mp hf, show b.acct (roleIdx .receipt) = recAcct from hR]
          decide
        have fitS : Contract.Fits (b.acct (roleIdx .src)).data.size [(64, 350)] := fun f hf => by
          rw [List.mem_singleton.mp hf, show b.acct (roleIdx .src) = srcAcct from hS]
          simp [srcAcct, zeroBytes_size]
        have fitD : Contract.Fits (b.acct (roleIdx .dst)).data.size [(64, 250)] := fun f hf => by
          rw [List.mem_singleton.mp hf, show b.acct (roleIdx .dst) = dstAcct from hD]
          simp [dstAcct, zeroBytes_size]
        let post := Contract.writeWords (b.dataPtr (roleIdx .dst))
          (Contract.writeWords (b.dataPtr (roleIdx .src)) mid [(64, 350)]) [(64, 250)]
        have hAfter : handler.after (350, 150, 350, 250) 42 150 (Query.slotCursor b roleIdx) mid = .ok () post := by
          simp [handler, Query.slotCursor, Bind.bind, SolanaM.bind, storeU64, rawStoreU64]
          rfl
        refine ⟨post, hAfter, ?_⟩
        have mMid := dirty2 (st := b.sPre) (nd .pool) (nd .receipt) fitP fitR
        have mPost := dirty2 (st := mid) (nd .src) (nd .dst) fitS fitD
        have mSD := dirty2 (st := b.sPre) (nd .src) (nd .dst) fitS fitD
        have unchSlot {s₁ s₂ : SvmState} {ds : List (Fin metas.length)} (mf : MemStackOr s₁ s₂ (dirtyData b ds))
            (r : Role) (hc : roleIdx r ∉ ds) :
            AccMemUnchanged s₁ s₂ (b.slotPtr (roleIdx r)) (UInt64.ofNat (88 + (b.acct (roleIdx r)).data.size)) :=
          AgaveAuto.cleanSlot_unchanged mf (FrameAuto.slot_base_span (by
            have := (b.slot_info (nd r)).2.1
            unfold FrameAuto.slotSize
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            omega)) (nd r) hc
        let tSD := Contract.writeWords (b.dataPtr (roleIdx .dst))
          (Contract.writeWords (b.dataPtr (roleIdx .src)) b.sPre [(64, 350)]) [(64, 250)]
        have encSD := Update2.encode_words2 (s := ⟨pk 1, metas, []⟩) (b := b) (nd .src) (nd .dst)
          (by decide) fitS fitD (MemStackOr.refl b.sPre _) rfl
        have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have cleanR (r : Role) (hc : roleIdx r ∉ [roleIdx .src, roleIdx .dst]) :
            readChainAcctFromSlot post (b.key (roleIdx r)) (b.slotPtr (roleIdx r)) (b.acct (roleIdx r)).executable =
              readChainAcctFromSlot mid (b.key (roleIdx r)) (b.slotPtr (roleIdx r)) (b.acct (roleIdx r)).executable :=
          readSlot_of_unch (hdrLen_of_dirty mMid (nd r)) (unchSlot mPost r hc)
            (Nat.le_trans hStk (b.slot_info (nd r)).1) (by have := (b.slot_info (nd r)).2.1
                                                           omega)
        intro q hq key wr full
        have hq6 : q < 6 := hq
        have hqCases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
        rcases hqCases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inl ⟨rfl, cleanR .pool (by decide)⟩
        · exact .inl ⟨rfl, cleanR .receipt (by decide)⟩
        · exact absurd wr (show metaIsWritable metas (pk 12) ≠ true by decide)
        · right
          have hEqSD : readChainAcctFromSlot post (pk 13) (b.slotPtr (roleIdx .src)) false =
              readChainAcctFromSlot tSD (pk 13) (b.slotPtr (roleIdx .src)) false :=
            readSlot_of_unch (hdrLen_of_dirty mSD (nd .src))
              (unch_writeU64 (unch_writeU64 (unchSlot mMid .src (by decide))))
              (Nat.le_trans hStk (b.slot_info (nd .src)).1) (by have := (b.slot_info (nd .src)).2.1
                                                                omega)
          have hEnc : readChainAcctFromSlot tSD (pk 13) (b.slotPtr (roleIdx .src)) false =
              ((Contract.words (pk 13) [(64, 350)]).seq (Contract.words (pk 14) [(64, 250)])).apply
                liveChain.acctOrEmpty (pk 13) := encSD 3 hq wr full
          refine hEqSD.trans (hEnc.trans ?_)
          change (Contract.words (pk 14) [(64, 250)]).apply ((Contract.words (pk 13) [(64, 350)]).apply
            liveChain.acctOrEmpty) (pk 13) = body.apply midDb (pk 13)
          simp only [body, Contract.splTransfer, Contract.apply, Contract.words,
            show pk 13 ≠ pk 14 by decide, ↓reduceIte, hMidS,
            show liveChain.acctOrEmpty (pk 13) = srcAcct from hS, readSrcAmt]
          rfl
        · right
          have hEqSD : readChainAcctFromSlot post (pk 14) (b.slotPtr (roleIdx .dst)) false =
              readChainAcctFromSlot tSD (pk 14) (b.slotPtr (roleIdx .dst)) false :=
            readSlot_of_unch (hdrLen_of_dirty mSD (nd .dst))
              (unch_writeU64 (unch_writeU64 (unchSlot mMid .dst (by decide))))
              (Nat.le_trans hStk (b.slot_info (nd .dst)).1) (by have := (b.slot_info (nd .dst)).2.1
                                                                omega)
          have hEnc : readChainAcctFromSlot tSD (pk 14) (b.slotPtr (roleIdx .dst)) false =
              ((Contract.words (pk 13) [(64, 350)]).seq (Contract.words (pk 14) [(64, 250)])).apply
                liveChain.acctOrEmpty (pk 14) := encSD 4 hq wr full
          refine hEqSD.trans (hEnc.trans ?_)
          change (Contract.words (pk 14) [(64, 250)]).apply ((Contract.words (pk 13) [(64, 350)]).apply
            liveChain.acctOrEmpty) (pk 14) = body.apply midDb (pk 14)
          simp only [body, Contract.splTransfer, Contract.apply, Contract.words,
            show pk 14 ≠ pk 13 by decide, ↓reduceIte, hMidD,
            show liveChain.acctOrEmpty (pk 14) = dstAcct from hD, readDstAmt]
          rfl
        · exact .inl ⟨rfl, cleanR .third (by decide)⟩)
  have hSafeBody : body.SplNativeSafe coreScope midDb :=
    .invoke (Contract.splTransfer_splNativeSafe (by rw [hMidS]
                                                    exact nonNat_patch64 (pk 13) 500)
      (by rw [hMidD]
          exact nonNat_patch64 (pk 14) 100))
  have hLed := handler.ledger_cpi (prog := prog) roleIdx 42 hVal (by decide) hSafeBody (mkChain_funds _)
  have hProt := handler.protects_cpi (owner := pk 3) (prog := prog) roleIdx 42 hVal (by decide)
    (Contract.splTransfer_foreign (pk 13) (pk 14) 150 (by decide)) (mkChain_funds _)
  have hEq : (executeChainTxn liveChain (pk 1) prog metas [] ixLong).accts =
      (Contract.seq (handler.localModel x 42) (.invoke coreScope body)).commit ⟨pk 1, metas, []⟩ liveChain := by
    have hr := Contract.refines hVal
    have hEnL : (handler.localModel x 42).Enabled (fun _ _ => False) ⟨pk 1, metas, []⟩ liveChain.acctOrEmpty := by
      rw [CpiUpdate2.localModel, hEv, show x.key handler.first = pk 10 from rfl,
        show x.key handler.second = pk 11 from rfl]
      have hP' : liveChain.acctOrEmpty (pk 10) = poolAcct := hP
      have hR' : liveChain.acctOrEmpty (pk 11) = recAcct := hR
      have hR2 : (Contract.words (pk 10) [(0, 350)]).apply liveChain.acctOrEmpty (pk 11) = recAcct := by
        simp only [Contract.words, Contract.apply, show pk 11 ≠ pk 10 by decide, ↓reduceIte, hR']
      exact ⟨Contract.words_enabled (by decide) (hP' ▸ rfl) (fun f hf => by
        rw [List.mem_singleton.mp hf, hP']
        decide), Contract.words_enabled (by decide) (hR2 ▸ rfl) (fun f hf => by
        rw [List.mem_singleton.mp hf, hR2]
        decide)⟩
    have hEn : (Contract.seq (handler.localModel x 42) (.invoke coreScope body)).Enabled
        (fun _ _ => False) ⟨pk 1, metas, []⟩ liveChain.acctOrEmpty :=
      And.intro hEnL (And.intro hGrants hBodyEn)
    rw [hr.2, hr.1.mpr hEn]
    rfl
  have hSfit : 72 ≤ (midDb (pk 13)).data.size := by
    have h1 : (midDb (pk 13)).data.size = srcAcct.data.size := congrArg (fun a => a.data.size) hMidS
    rw [h1]
    simp only [srcAcct, patch_size, zeroBytes_size]
    decide
  have hDfit : 72 ≤ (midDb (pk 14)).data.size := by
    have h1 : (midDb (pk 14)).data.size = dstAcct.data.size := congrArg (fun a => a.data.size) hMidD
    rw [h1]
    simp only [dstAcct, patch_size, zeroBytes_size]
    decide
  obtain ⟨hSpost, hDpost⟩ := Contract.splTransfer_amounts (db := midDb) (src := pk 13) (dst := pk 14) (amount := 150)
    (by decide) hSfit hDfit
  refine ⟨hVal, hLed, hProt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]
    simp only [CpiUpdate2.localModel, hEv, CpiUpdate2.localContract, body, Contract.commit,
      show metaIsWritable metas (pk 10) = true by decide, ↓reduceIte, Contract.apply, Contract.splTransfer,
      Contract.words, show pk 10 ≠ pk 14 by decide, show pk 10 ≠ pk 13 by decide,
      show liveChain.acctOrEmpty (pk 10) = poolAcct from hP, poolAcct]
    exact congrArg some (Contract.byteArrayReadU64_patch_u64 (by decide))
  · rw [hEq]
    simp only [CpiUpdate2.localModel, hEv, CpiUpdate2.localContract, body, Contract.commit,
      show metaIsWritable metas (pk 11) = true by decide, ↓reduceIte, Contract.apply, Contract.splTransfer,
      Contract.words, show pk 11 ≠ pk 14 by decide, show pk 11 ≠ pk 13 by decide,
      show liveChain.acctOrEmpty (pk 11) = recAcct from hR, recAcct]
    exact congrArg some (Contract.byteArrayReadU64_patch_u64 (by decide))
  · rw [hEq]
    have hLam : (body.apply midDb (pk 13)).lamports = 2000 := by
      simp [body, Contract.splTransfer, Contract.apply, show pk 13 ≠ pk 14 by decide, hMidS, srcAcct]
    simp only [Contract.commit, show metaIsWritable metas (pk 13) = true by decide, ↓reduceIte, Contract.apply]
    change Option.map ChainAcct.splAmount (if ((body.apply midDb (pk 13)).lamports == 0) = true then none
      else some (body.apply midDb (pk 13))) = some 350
    rw [hLam]
    exact congrArg some (by simpa [body, Contract.apply, hMidS, readSrcAmt] using hSpost)
  · rw [hEq]
    have hLam : (body.apply midDb (pk 14)).lamports = 2000 := by
      simp [body, Contract.splTransfer, Contract.apply, show pk 14 ≠ pk 13 by decide, hMidD, dstAcct]
    simp only [Contract.commit, show metaIsWritable metas (pk 14) = true by decide, ↓reduceIte, Contract.apply]
    change Option.map ChainAcct.splAmount (if ((body.apply midDb (pk 14)).lamports == 0) = true then none
      else some (body.apply midDb (pk 14))) = some 250
    rw [hLam]
    exact congrArg some (by simpa [body, Contract.apply, hMidD, readDstAmt] using hDpost)
  · rw [hEq]
    have hMidT : (handler.localModel x 42).apply liveChain.acctOrEmpty (pk 15) = thirdAcct :=
      (hMidOther (pk 15) (by decide) (by decide)).trans hT
    simp [Contract.commit, show metaIsWritable metas (pk 15) = true by decide, Contract.apply, body,
      Contract.splTransfer, show pk 15 ≠ pk 14 by decide, show pk 15 ≠ pk 13 by decide, hMidT, thirdAcct]

end LeanSVM.Verify.QueryCpiUpdateWitness
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.QueryCpiUpdateWitness."
