import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Svm.WitnessKit
/-! Non-vacuous `Query.CpiUpdate2` / `VerifiedCpiHandler2` witnesses with real PDA-signed SPL Token
    CPI via `defaultCpiHandler` + Agave top-level enforcement (`#125`), plus `#235` negative contrast. -/
namespace LeanSVM.Verify.QueryCpiUpdateWitness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Svm.WitnessKit ConstructiveChainAuto TxForward TxCommitFrame

private abbrev pk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def progId : Pubkey := ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
private def poolKey : Pubkey := ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
private def authKey : Pubkey := ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩
private def metas : List TxAccMeta :=
  [⟨poolKey, true⟩, ⟨pk 11, true⟩, ⟨pk 12, false⟩, ⟨splTokenProgId, false⟩,
   ⟨pk 13, true⟩, ⟨pk 14, false⟩, ⟨pk 15, true⟩, ⟨authKey, false⟩, ⟨pk 16, true⟩]
private def poolAcct : ChainAcct := ⟨poolKey, progId, 1000, ⟨(u64ToLeBytes 500).toArray⟩, false⟩
private def recAcct : ChainAcct := ⟨pk 11, progId, 1000, mkZeroBytes 8, false⟩
private def mktAcct (d : ByteArray) : ChainAcct := ⟨pk 12, pk 2, 1000, d, false⟩
private def tokAcct : ChainAcct := ⟨splTokenProgId, systemProgId, 1, ByteArray.empty, true⟩
private def srcAcct : ChainAcct := ⟨pk 13, splTokenProgId, 2000, patchFieldList 165
  [(0, pubkeyToBytes (pk 14)), (32, pubkeyToBytes authKey), (64, u64ToLeBytes 500), (108, [1])], false⟩
private def mintAcct : ChainAcct := ⟨pk 14, splTokenProgId, 1461600, patchFieldList 82 [(44, [6, 1])], false⟩
private def dstAcct : ChainAcct := ⟨pk 15, splTokenProgId, 2000, patchFieldList 165
  [(0, pubkeyToBytes (pk 14)), (32, pubkeyToBytes (pk 11)), (64, u64ToLeBytes 100), (108, [1])], false⟩
private def authAcct : ChainAcct := ⟨authKey, systemProgId, 1000, ByteArray.empty, false⟩
private def thirdAcct : ChainAcct := ⟨pk 16, pk 3, 500, mkZeroBytes 8, false⟩
private def chainEntries (d : ByteArray) : List (Pubkey × ChainAcct) :=
  [(poolKey, poolAcct), (pk 11, recAcct), (pk 12, mktAcct d), (splTokenProgId, tokAcct),
   (pk 13, srcAcct), (pk 14, mintAcct), (pk 15, dstAcct), (authKey, authAcct), (pk 16, thirdAcct)]
private def mkTestChain (d : ByteArray) : Chain := mkChain (chainEntries d) 42
def reapedChain : Chain := mkTestChain ByteArray.empty
def liveChain : Chain := mkTestChain ⟨(u64ToLeBytes 400).toArray⟩
def ixShort : ByteArray := ⟨(u64ToLeBytes 200).toArray⟩
def ixLong : ByteArray := ⟨(u64ToLeBytes 200 ++ u64ToLeBytes 150).toArray⟩
/-- Declarative PDA-signed SPL Token `TransferChecked` CPI descriptor. -/
def splCall : SplTransferCall (Fin 9) UInt64 UInt64 :=
  ⟨3, 4, 5, 6, .pda 7 0x746C7664 0 (fun _ => 255), fun _ pay => pay, fun _ => 6, .classic⟩
private def progSpec : VerifiedHandler.AccountSpec (Fin 9) :=
  { writable := true, owner := .program, minSize := 8, errWritable := 1, errSigner := 2, errOwner := 3,
    errSize := 4, errMagic := 5, errTag := 6 }
/-- Guarded `VerifiedCpiHandler2` (wrapping `Query.CpiUpdate2`) with genuine PDA-signed SPL CPI. -/
def handler : VerifiedCpiHandler2 (Fin 9) 8 UInt64 UInt64 :=
  { first := 0, second := 1, specs := [(0, progSpec), (1, progSpec)], distinct := [(0, 1)], errAlias := 4,
    read := do let mCap ← Query.branch ((← Query.size 2) ≥ 8) (Query.word 2 0) (Query.pure 0)
               let optCap ← Query.branch ((← Query.ixLen) ≥ 16) (Query.argAt 8) (Query.pure 1000)
               Query.min (← Query.arg 0) (← Query.min mCap optCap),
    compute := fun pay _ => ⟨Pure.pure pay, .ok pay, fun _ => rfl⟩,
    fields₁ := fun _ _ _ => .nil, fields₂ := fun _ _ _ => .nil,
    after := fun a _ pay p => if pay == 0 then log64 0 0 0 0 0 else splCall.run a pay p }
/-- Unguarded `#235` contrast: loads `market` word before checking `size 2 >= 8`. -/
def unguardedHandler : CpiUpdate2 (Fin 9) 8 UInt64 UInt64 :=
  ⟨0, 1, Query.bind (Query.word 2 0) fun m => Query.bind (Query.size 2) fun s =>
    Query.bind (Query.check (s ≥ 8) 7) fun _ => Query.pure m,
   fun v _ => ⟨Pure.pure v, .ok v, fun _ => rfl⟩, fun _ _ _ => .nil, fun _ _ _ => .nil, fun _ _ _ _ => Pure.pure ()⟩
theorem handler_safe : handler.toCpiUpdate2.Safe :=
  handler.safe (spec₁ := progSpec) (spec₂ := progSpec) (Or.inl (by simp [handler])) (by simp [handler]) rfl rfl
    (by simp [handler]) rfl rfl fun _ _ _ _ _ _ _ _ _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
theorem handler_bounded : handler.toCpiUpdate2.Bounded :=
  handler.bounded (fun _ hp => by rcases (by simpa [handler] using hp) with rfl | rfl
                                  all_goals decide)
    fun _ _ _ _ => ⟨trivial, fun _ hm => ⟨by
        cases hm
        dsimp only [Query.branch]
        split
        · exact UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp ‹_›)
        · trivial,
      fun _ _ => ⟨trivial, fun _ hi => ⟨by
        cases hi
        dsimp only [Query.branch]
        split
        · exact Nat.le_trans (UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp ‹_›))
            (by rw [UInt64.toNat_ofNat']
                exact Nat.mod_le _ _)
        · trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩
private theorem metas_len : 9 ≤ metas.length := Nat.le_refl 9
private abbrev idx9 : Fin 9 → Fin metas.length := VerifiedHandler.prefixIndex 9 metas_len
theorem unguarded_not_bounded : ¬ unguardedHandler.Bounded := fun hb =>
  Query.word_past_end (by decide) (hb (inputs reapedChain metas [] ixShort progId idx9) (by decide)).1
private theorem pda_valid :
    pdaDerive (pda3SeedsBytes 0x746C7664 poolKey 255) (pubkeyToBytes progId) = pubkeyToBytes authKey ∧
    ConcreteIsOffCurvePda authKey := createProgramAddress_isValidPda _ _ _ (by decide) (by decide)
private theorem readSrcAmt : srcAcct.splAmount = 500 :=
  by simp only [srcAcct, ChainAcct.splAmount, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
     decide
private theorem readDstAmt : dstAcct.splAmount = 100 :=
  by simp only [dstAcct, ChainAcct.splAmount, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
     decide
private theorem splFacts : SplTransferFacts srcAcct mintAcct dstAcct (pk 14) authKey 150 6 := by
  refine ⟨rfl, rfl, rfl, size_patchFieldList 165 _, size_patchFieldList 82 _, size_patchFieldList 165 _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_, readSrcAmt.symm ▸ by decide, readDstAmt.symm ▸ by decide, rfl, rfl⟩
  all_goals simp only [mintAcct, srcAcct, dstAcct, ChainAcct.splState, ChainAcct.splMint, ChainAcct.splIsNative,
    ChainAcct.splOwner, ChainAcct.splDelegateOpt, byteArrayReadPubkey, byteArrayReadU64,
    byteArrayReadU32, byteArrayRead_patchFieldList]
  all_goals decide
private theorem szMax {ba : ByteArray} (n : Nat) (h : ba.size = n) (hn : n ≤ MAX_PERMITTED_DATA_LENGTH := by decide) :
    ba.size ≤ MAX_PERMITTED_DATA_LENGTH := h ▸ hn
private theorem mkSetup {d ix : ByteArray} (hd : d.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hi : ix.size ≤ PACKET_DATA_SIZE) : LocalTxSetup (mkTestChain d) metas [] ix progId := by
  refine ⟨fun m hm => ?_, by decide, hi, by decide⟩
  rcases (by simpa [metas] using hm) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact szMax 8 (show poolAcct.data.size = 8 by decide)
  · exact szMax 8 (size_mkZeroBytes 8)
  · exact hd
  · exact Nat.zero_le _
  · exact szMax 165 (size_patchFieldList 165 _)
  · exact szMax 82 (size_patchFieldList 82 _)
  · exact szMax 165 (size_patchFieldList 165 _)
  · exact Nat.zero_le _
  · exact szMax 8 (size_mkZeroBytes 8)
private theorem reapedSetup : LocalTxSetup reapedChain metas [] ixShort progId := mkSetup (Nat.zero_le _) (by decide)
private theorem liveSetup : LocalTxSetup liveChain metas [] ixLong progId := mkSetup (by decide) (by decide)
private theorem mkChain_live (d : ByteArray) :
    ∀ k, metaIsWritable metas k = true → ∀ a, (mkTestChain d).accts k = some a → a.lamports ≠ 0 := by
  intro k _ a ha
  cases hF : ((chainEntries d).find? fun e => e.1 == k) with
  | none => simp [mkTestChain, mkChain, hF] at ha
  | some e =>
    simp only [mkTestChain, mkChain, hF, Option.map_some, Option.some.injEq] at ha
    subst ha
    rcases (by simpa [chainEntries] using List.mem_of_find?_eq_some hF) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [poolAcct, recAcct, mktAcct, tokAcct, srcAcct, mintAcct, dstAcct, authAcct, thirdAcct]
    all_goals decide
private theorem mkChain_absent (d : ByteArray) :
    ∀ k, (mkTestChain d).accts k = none → metaIsWritable metas k = false := by
  intro k hNone
  cases hF : ((chainEntries d).find? fun e => e.1 == k) with
  | some _ => simp [mkTestChain, mkChain, hF] at hNone
  | none =>
    have hNe (e : Pubkey × ChainAcct) (he : e ∈ chainEntries d) : e.1 ≠ k :=
      mt beq_iff_eq.mpr (List.find?_eq_none.mp hF e he)
    simp only [metaIsWritable, metas, List.any_cons, List.any_nil, Bool.and_false, Bool.or_false,
      Bool.and_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hNe (poolKey, poolAcct) (by simp [chainEntries]), hNe (pk 11, recAcct) (by simp [chainEntries]),
      trivial, trivial, hNe (pk 13, srcAcct) (by simp [chainEntries]), trivial,
      hNe (pk 15, dstAcct) (by simp [chainEntries]), trivial, hNe (pk 16, thirdAcct) (by simp [chainEntries])⟩
private theorem agaveSlots_eq {c : Chain} {ix : ByteArray} (S : LocalTxSetup c metas [] ix progId) :
    agaveSlotSpecs c metas [] =
      (List.finRange 9).map fun i => (S.slots.slotPtr i.val, (metas[i.val]'i.isLt).isWritable) := rfl
private theorem slotLen_bound {c : Chain} {ix : ByteArray} (S : LocalTxSetup c metas [] ix progId) (i : Fin 9) :
    STACK_MEM_HI.toNat ≤ (S.slots.slotPtr i.val).toNat ∧
    (S.slots.slotPtr i.val).toNat + 88 + (memReadU64 S.slots.sPre.mem (S.slots.slotPtr i.val + 80)).toNat < 2 ^ 64 ∧
    (memReadU64 S.slots.sPre.mem (S.slots.slotPtr i.val + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
  have hInfo := S.slots.slot_info (S.nonDup i)
  have hInc : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  have hL : memReadU64 S.slots.sPre.mem (S.slots.slotPtr i.val + 80) = UInt64.ofNat (S.slots.acct i).data.size :=
    hInfo.2.2.2.2.2.2.1
  rw [hL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨Nat.le_trans (by decide) hInfo.1, by omega, by omega⟩
private theorem slotSp88 {c : Chain} {ix : ByteArray} (S : LocalTxSetup c metas [] ix progId) (i : Fin 9) :
    SpanValid (S.slots.slotPtr i.val) 88 :=
  ⟨(slotLen_bound S i).1, Nat.lt_of_le_of_lt (by change _ + 88 ≤ _ + 88 + _ + _
                                                 omega) (S.slots.slot_info (S.nonDup i)).2.1⟩
private theorem foldl_lamports_congr {m1 m2 : UInt64 → UInt8} :
    ∀ (l : List (UInt64 × Bool)) (acc : Nat), (∀ sl ∈ l, memReadU64 m1 (sl.1 + 72) = memReadU64 m2 (sl.1 + 72)) →
      l.foldl (fun a sl => a + (memReadU64 m1 (sl.1 + 72)).toNat) acc =
      l.foldl (fun a sl => a + (memReadU64 m2 (sl.1 + 72)).toNat) acc
  | [], _, _ => rfl
  | sl :: rest, acc, h => by simp only [List.foldl_cons, h sl List.mem_cons_self]
                             exact foldl_lamports_congr rest _ fun x hx => h x (List.mem_cons_of_mem _ hx)
private theorem agavePostCheck_of_dirty {c : Chain} {ix : ByteArray} (S : LocalTxSetup c metas [] ix progId)
    {post : SvmState} {ds : List (Fin metas.length)} (hDirty : MemStackOr S.slots.sPre post (dirtyData S.slots ds))
    (hBase : post.cpiBaselineMem.getD (serializeAgaveTx c metas [] ix progId).mem = post.mem) :
    agavePostCheck (serializeAgaveTx c metas [] ix progId) post progId (agaveSlotSpecs c metas []) = true := by
  have hHdr (i : Fin 9) := S.slots.hdr_unchanged_of_inDirtyDataSlots hDirty (S.nonDup i)
  unfold agavePostCheck sumSlotLamports
  rw [hBase, Bool.and_eq_true, beq_iff_eq]
  refine ⟨CpiCommitAuto.cpiDirectDiffValid_refl post.mem (pubkeyToBytes progId) _ fun _ hMem => ?_,
    foldl_lamports_congr _ 0 fun _ hMem => ?_⟩
  all_goals obtain ⟨i, _, rfl⟩ := List.mem_map.mp (agaveSlots_eq S ▸ hMem)
  · change (post.readU64 (S.slots.slotPtr i.val + 80)).toNat + _ < _
    rw [((hHdr i).readU64 (off := 80) (slotSp88 S i) (by decide)).symm]
    exact (slotLen_bound S i).2.2
  · exact ((hHdr i).readU64 (off := 72) (slotSp88 S i) (by decide)).symm
private abbrev withAgave (s : SvmState) (slots : List (UInt64 × Bool)) : SvmState :=
  { s with cpiBaselineMem := some s.mem, cpiBaselineSlots := slots, cpiHandler := defaultCpiHandler }
private theorem transferInputs_withAgave {s : SvmState} {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec : UInt8} {slots : List (UInt64 × Bool)}
    (hTi : ConstructiveAuto.TransferInputs s tok src mint dst auth amt dec)
    (hBase : ConstructiveAuto.TransferBaseline (withAgave s slots)) :
    ConstructiveAuto.TransferInputs (withAgave s slots) tok src mint dst auth amt dec :=
  ⟨rfl, hTi.budget, hTi.tokenSpan, hTi.sourceSpan, hTi.mintSpan, hTi.destSpan, hTi.authoritySpan, hTi.tokenKey,
   hTi.sourceOwner, hTi.mintOwner, hTi.destOwner, hTi.sourceSize, hTi.mintSize, hTi.destSize, hTi.sourceWritable,
   hTi.destWritable, hTi.mintInitialized, hTi.mintDecimals, hTi.sourceInitialized, hTi.destInitialized, hTi.sourceMint,
   hTi.destMint, hTi.sourceNonNative, hTi.destNonNative, hTi.sourceAuthority, hTi.noMatchingDelegate, hTi.distinct,
   hTi.canonical, hTi.balanceDisjoint, hTi.srcDstDisjoint, hTi.debit, hTi.credit, hBase, hTi.directMode,
   hTi.callerSlots, hTi.sourceSlotOk, hTi.mintSlotOk, hTi.destSlotOk, hTi.authSlotOk⟩
private theorem agave_mem_eq (c : Chain) (ix : ByteArray) :
    (serializeAgaveTx c metas [] ix progId).mem = (serializeTx c metas [] ix progId).mem := rfl
private theorem readPubkey_agave (c : Chain) (ix : ByteArray) (p : Ptr) :
    readPubkey (serializeAgaveTx c metas [] ix progId) p = readPubkey (serializeTx c metas [] ix progId) p := rfl
private theorem after_zero (p : Query.Cursor (Fin 9)) (s : SvmState) :
    ∃ t, handler.after 0 42 0 p s = .ok () t ∧ t.mem = s.mem ∧ t.cpiBaselineMem = s.cpiBaselineMem := ⟨_, rfl, rfl, rfl⟩
private theorem le_slotSize {c : Chain} {ix : ByteArray} (S : LocalTxSetup c metas [] ix progId) (i : Fin 9)
    {w : UInt64} (hw : w.toNat ≤ 88 + 10240) : w.toNat ≤ FrameAuto.slotSize S.slots i :=
  Nat.le_trans hw (Nat.add_le_add_right (Nat.le_add_right 88 _) 10240)
private theorem ge72_165 (fs : List (Nat × List UInt8)) : 72 ≤ (patchFieldList 165 fs).size := by
  rw [size_patchFieldList]
  decide
private theorem execAgave_eq {c : Chain} {ix : ByteArray} {prog : Ptr → SolanaM Unit} {post : SvmState}
    (hRun : prog ACC_MEM_LO (serializeAgaveTx c metas [] ix progId) = .ok () post)
    (hChk : agavePostCheck (serializeAgaveTx c metas [] ix progId) post progId (agaveSlotSpecs c metas []) = true) :
    executeAgaveTxnWithStatus c progId prog metas [] ix = (commitTx c metas [] post, true) := by
  simp only [executeAgaveTxnWithStatus, hRun, hChk, ↓reduceIte]
private def evalPayout (d ix : ByteArray) : UInt64 :=
  let m := if decide (UInt64.ofNat d.size ≥ 8) then byteArrayReadU64 d 0 else 0
  let o := if decide (UInt64.ofNat ix.size ≥ 16) then byteArrayReadU64 ix 8 else 1000
  if byteArrayReadU64 ix 0 ≤ (if m ≤ o then m else o) then byteArrayReadU64 ix 0 else if m ≤ o then m else o
private theorem read_eval_eq {c : Chain} {ix d : ByteArray} {pay : UInt64}
    (hM : (inputs c metas [] ix progId idx9).acct 2 = mktAcct d) (hV : evalPayout d ix = pay) :
    handler.read.eval (inputs c metas [] ix progId idx9) = .ok pay := by
  subst hV
  dsimp only [handler, evalPayout, Query.bind, Query.branch, Query.size, Query.word, Query.ixLen, Query.argAt,
    Query.arg, Query.min, Query.pure, Scalar.min, Scalar.query, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hM]
  dsimp only [mktAcct, Query.inputs]
  by_cases h1 : UInt64.ofNat d.size ≥ 8
  all_goals by_cases h2 : UInt64.ofNat ix.size ≥ 16
  all_goals simp [h1, h2]
private theorem entry_step {c : Chain} {ix : ByteArray} (S : LocalTxSetup c metas [] ix progId)
    (hIx : 8 ≤ ix.size) (hP : (inputs c metas [] ix progId idx9).acct 0 = poolAcct)
    (hR : (inputs c metas [] ix progId idx9).acct 1 = recAcct) {pay : UInt64}
    (hRead : handler.read.eval (inputs c metas [] ix progId idx9) = .ok pay) :
    handler.entry (Pure.pure 42) 4 ACC_MEM_LO (serializeAgaveTx c metas [] ix progId) =
      handler.after pay 42 pay (Query.slotCursor S.slots idx9) (serializeAgaveTx c metas [] ix progId) := by
  let x := inputs c metas [] ix progId idx9
  have hEval : handler.toCpiUpdate2.eval x 42 = .ok (pay, pay, [], []) := by
    refine (handler.toCpiUpdate2.eval_ok x 42 pay pay [] []).mpr ⟨hIx,
      (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x pay).mpr ⟨fun _ hq => ?_, fun _ hq => ?_, hRead⟩,
      rfl, rfl, rfl⟩
    · rcases (by simpa [handler] using hq) with rfl | rfl
      · exact {
          writable := fun _ => rfl, signer := fun h => Bool.noConfusion h
          owner := by rw [hP]
                      rfl
          minSize := fun _ => by rw [hP]
                                 decide
          magic := (fun _ _ h => nomatch h), tag := (fun _ _ h => nomatch h)
          lamports := fun _ => by rw [hP]
                                  decide }
      · exact {
          writable := fun _ => rfl, signer := fun h => Bool.noConfusion h
          owner := by rw [hR]
                      rfl
          minSize := fun _ => by
            rw [hR]
            change (8 : UInt64) ≤ UInt64.ofNat (mkZeroBytes 8).size
            rw [size_mkZeroBytes]
            decide
          magic := (fun _ _ h => nomatch h), tag := (fun _ _ h => nomatch h)
          lamports := fun _ => by rw [hR]
                                  decide }
    · rcases (by simpa [handler] using hq) with rfl
      change poolKey ≠ pk 11
      decide
  unfold VerifiedCpiHandler2.entry
  simp only [Bind.bind, SolanaM.bind,
    VerifiedHandler.parsePrefixStrict_valid_mem 9 4 S.slots metas_len S.nonDup (agave_mem_eq c ix)]
  have hPerf := handler.toCpiUpdate2.performs handler_bounded (x := x) (p := Query.slotCursor S.slots idx9)
    S.slots.ixSlice_len_toNat
    (fun hI => Query.decodeSlots S.slots idx9 S.nonDup (Query.Update.memStackOr_of_mem_eq (agave_mem_eq c ix)) hI)
    (rfl : (Pure.pure 42 : SolanaM UInt64) _ = .ok 42 _)
  rw [hEval] at hPerf
  exact hPerf

/-- Path 1 (`payout = 0`, 0-byte reaped market): `Safe`, `Bounded`, no-CPI local branch, Agave ok. -/
theorem reaped_local_witness :
    let prog := handler.entry (Pure.pure 42) 4
    handler.toCpiUpdate2.Safe ∧ handler.toCpiUpdate2.Bounded ∧
    ∃ next : Chain, executeAgaveTxnWithStatus reapedChain progId prog metas [] ixShort = (next, true) ∧
      ∀ k, next.acctOrEmpty k = reapedChain.acctOrEmpty k := by
  obtain ⟨postAg, hAfter, hMemPost, hBasePost⟩ :=
    after_zero (Query.slotCursor reapedSetup.slots idx9) (serializeAgaveTx reapedChain metas [] ixShort progId)
  have hM : MemStackOr reapedSetup.slots.sPre postAg (dirtyData reapedSetup.slots []) :=
    fun z _ => (congrFun hMemPost z).trans (congrFun (agave_mem_eq reapedChain ixShort) z)
  have hDf := TxCommitFrame.of_memStackOr (b := reapedSetup.slots) (dirty := []) (sPost := postAg)
    (agave_mem_eq reapedChain ixShort) (fun z _ => congrFun hMemPost z) (fun _ h => nomatch h)
    (fun k _ hN => mkChain_absent ByteArray.empty k hN) (fun _ h => nomatch h) (mkChain_live ByteArray.empty)
  exact ⟨handler_safe, handler_bounded, commitTx reapedChain metas [] postAg,
    execAgave_eq ((entry_step reapedSetup (by decide) rfl rfl (read_eval_eq rfl rfl)).trans hAfter)
      (agavePostCheck_of_dirty reapedSetup hM (hBasePost ▸ hMemPost.symm)),
    fun k => hDf.acct_unchanged (by simp [dirtyKeys])⟩

/-- Path 2 (`payout = 150`, live market): real PDA-signed SPL CPI + Agave enforcement + balances. -/
theorem live_cpi_witness :
    let prog := handler.entry (Pure.pure 42) 4
    let x := inputs liveChain metas [] ixLong progId idx9
    ∃ next : Chain,
      executeAgaveTxnWithStatus liveChain progId prog metas [] ixLong = (next, true) ∧
      (liveChain.acctOrEmpty (pk 13)).splAmount = 500 ∧ (liveChain.acctOrEmpty (pk 15)).splAmount = 100 ∧
      (next.acctOrEmpty (pk 13)).splAmount = 350 ∧ (next.acctOrEmpty (pk 15)).splAmount = 250 ∧
      next.acctOrEmpty (pk 16) = thirdAcct ∧ splCall.auth.AuthOk x [] 150 ∧
      (handler.splBody splCall x 42 liveChain.acctOrEmpty).Foreign (pk 3) (splCall.childScope x).program := by
  let sPreAg := serializeAgaveTx liveChain metas [] ixLong progId
  let x := inputs liveChain metas [] ixLong progId idx9
  have f0 := liveSetup.facts 0 (by decide)
  have hBaseAg : ConstructiveAuto.TransferBaseline
      (withAgave liveSetup.slots.sPre (agaveSlotSpecs liveChain metas [])) := fun _ =>
    ⟨CpiCommitAuto.cpiDirectDiffValid_refl liveSetup.slots.sPre.mem (pubkeyToBytes progId) _ fun _ hm =>
      let ⟨i, _, hi⟩ := List.mem_map.mp (agaveSlots_eq liveSetup ▸ hm)
      hi ▸ (slotLen_bound liveSetup i).2.2,
     fun _ hm => let ⟨i, _, hi⟩ := List.mem_map.mp (agaveSlots_eq liveSetup ▸ hm)
                 hi ▸ ⟨(slotLen_bound liveSetup i).1, (slotLen_bound liveSetup i).2.1⟩⟩
  have hTiAg := (transferInputs_withAgave (liveSetup.transferInputs (tok := ⟨3, by decide⟩)
    (src := ⟨4, by decide⟩) (mint := ⟨5, by decide⟩) (dst := ⟨6, by decide⟩) (auth := ⟨7, by decide⟩)
    (srcA := srcAcct) (mintA := mintAcct) (dstA := dstAcct) (mintKey := pk 14) (authKey := authKey)
    (by decide) rfl rfl rfl rfl rfl splFacts) hBaseAg).toGeneral
    (liveSetup.slotSpanDisjoint (i := ⟨4, by decide⟩) (j := ⟨5, by decide⟩) (by decide)
      (le_slotSize liveSetup _ (by decide)) (le_slotSize liveSetup _ (by decide)))
    (liveSetup.slotSpanDisjoint (i := ⟨6, by decide⟩) (j := ⟨5, by decide⟩) (by decide)
      (le_slotSize liveSetup _ (by decide)) (le_slotSize liveSetup _ (by decide)))
  have hSeedSpan : WireAuto.CpiBufAuto.inAccMem (AccountView.keyPtr (liveSetup.slots.slotPtr 0)) 32 := by
    have hK : (AccountView.keyPtr (liveSetup.slots.slotPtr 0)).toNat = (liveSetup.slots.slotPtr 0).toNat + 8 :=
      u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (by change _ + 8 ≤ _ + 88 + _ + _
                                                   omega) f0.fits)
    exact ⟨Nat.le_trans f0.above (by omega), Nat.lt_of_le_of_lt (by omega) f0.fits⟩
  have hRoom := liveSetup.room (k := 449) (by decide)
  have hMemEq := agave_mem_eq liveChain ixLong
  have hKey0 : readPubkey (serializeTx liveChain metas [] ixLong progId)
      (AccountView.keyPtr (liveSetup.slots.slotPtr 0)) = poolKey := f0.key
  have hKey7 : readPubkey (serializeTx liveChain metas [] ixLong progId)
      (AccountView.keyPtr (liveSetup.slots.slotPtr 7)) = authKey := (liveSetup.facts 7 (by decide)).key
  obtain ⟨⟨⟩, postAg, hExec, _, _, hPostBase⟩ :=
    ConstructiveAuto.tokenTransferCheckedSigned_succeeds_linked
      (s := sPreAg) (tag := 0x746C7664) (bump := 255) hTiAg (fun _ _ _ => rfl) hRoom hSeedSpan
      (length_pubkeyToBytes progId)
      (by rw [readPubkey_agave, hKey0, accKey, readPubkey_agave, hKey7]
          exact pda_valid.1)
      (by rw [accKey, readPubkey_agave, hKey7]
          exact pda_valid.2)
  have sent : splCall.send 150 150 (slotCursor liveSetup.slots (VerifiedHandler.prefixIndex 9 metas_len)) sPreAg =
      .ok () postAg := hExec.run
  have run : splCall.run 150 150 (slotCursor liveSetup.slots (VerifiedHandler.prefixIndex 9 metas_len)) sPreAg =
      .ok () postAg :=
    (splCall.run_token (p := slotCursor liveSetup.slots (VerifiedHandler.prefixIndex 9 metas_len))
      hTiAg.tokenKey).trans sent
  have hDirty : MemStackOr liveSetup.slots.sPre postAg (dirtyData liveSetup.slots [⟨4, by decide⟩, ⟨6, by decide⟩]) :=
    fun z hz => ((hExec.mem.weaken (liveSetup.transferWrites_dirty (src := ⟨4, by decide⟩) (dst := ⟨6, by decide⟩)
      (dirty := [⟨4, by decide⟩, ⟨6, by decide⟩]) (by decide) (by decide) (ge72_165 _) (ge72_165 _))) z hz).trans
      (congrFun hMemEq z)
  have hLamPres (i : Fin 9) (hne : (liveSetup.slots.acct i).lamports ≠ 0) :
      postAg.readU64 (liveSetup.slots.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
    rw [← (liveSetup.slots.hdr_unchanged_of_inDirtyDataSlots hDirty (liveSetup.nonDup i)).readU64
      (off := ABI.accLamportsOffset) (slotSp88 liveSetup i) (by decide), (liveSetup.facts i.val i.isLt).lamports]
    exact hne
  obtain ⟨hTf, hAuth⟩ := VerifiedCpiHandler2.spl_after_post splCall liveSetup.slots (dirty := [])
    (st := sPreAg) (mid := sPreAg) (post := postAg) (a := 150) (bVal := 150)
    (defaultCpiHandler_satisfies_cpiPolicyAgave progId) hMemEq metas_len liveSetup.nonDup
    (by decide) rfl (MemStackOr.refl _ _) rfl rfl rfl hRoom.1 hRoom.2
    (fun _ h => nomatch h) (fun k _ hN => mkChain_absent _ k hN) (fun _ h => nomatch h) (mkChain_live _)
    (hLamPres ⟨4, by decide⟩ (by decide)) (hLamPres ⟨6, by decide⟩ (by decide)) (by simp) (by simp) run
  exact ⟨commitTx liveChain metas [] postAg,
    execAgave_eq ((entry_step liveSetup (by decide) rfl rfl (read_eval_eq rfl rfl)).trans run)
      (agavePostCheck_of_dirty liveSetup hDirty ((congrArg (Option.getD · sPreAg.mem) (hPostBase rfl)).trans rfl)),
    readSrcAmt, readDstAmt,
    (hTf.source_amount : ((commitTx liveChain metas [] postAg).acctOrEmpty (pk 13)).splAmount =
      srcAcct.splAmount - 150).trans (readSrcAmt ▸ rfl),
    (hTf.destination_amount : ((commitTx liveChain metas [] postAg).acctOrEmpty (pk 15)).splAmount =
      dstAcct.splAmount + 150).trans (readDstAmt ▸ rfl),
    hTf.acct_unchanged (key := pk 16) (by simp only [dirtyKeys, SplTransferCall.transferSlots, splCall,
      VerifiedHandler.prefixIndex, List.map, List.mem_cons, List.not_mem_nil, or_false]
                                          decide),
    hAuth, handler.splBody_foreign splCall x 42 liveChain.acctOrEmpty (by decide)⟩

end LeanSVM.Verify.QueryCpiUpdateWitness
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.QueryCpiUpdateWitness."
