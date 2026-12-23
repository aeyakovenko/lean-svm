/-
  LeanSVM.Svm.CloseRevivalTest — Agave same-tx 0-lamport account revival witnesses (#131):
  (1) `close_midTx_keeps_zero_lamport_account`, (2) `close_then_transfer_revives_account` (rent-valid!),
  (3) `close_single_ix_reaped_at_tx_end`, (4) `tombstone_blocks_sameTx_reaccept`.
  Pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.MessageLayer
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Svm.CloseRevivalTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslLifecycle
def RECEIPT_MAGIC : UInt64 := 0x5245435430303031
def TOMBSTONE_CLOSED : UInt64 := 0x44454144434C4F53
def PAYLOAD_WORD : UInt64 := 0x0807060504030201
def closePid : Pubkey := ⟨40, 0, 0, 0⟩
def receiptKey : Pubkey := ⟨41, 0, 0, 0⟩
def aliceKey : Pubkey := ⟨42, 0, 0, 0⟩
def testOffCurve : IsOffCurvePda := fun k => k = ⟨99, 0, 0, 0⟩
private theorem alice_ne_receipt : aliceKey ≠ receiptKey := by decide
def receiptSpec : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 16, magic := some (0, RECEIPT_MAGIC) }
def aliceSpec : AccountSpec (Fin 2) := { writable := true, signer := true }
def receiptClose : CloseWithTombstone (Fin 2) 0 Unit Unit :=
  { target := 0, dest := 1, specs := [(0, receiptSpec), (1, aliceSpec)], distinct := [(0, 1)]
    tombstoneOff := 0, tombstone := TOMBSTONE_CLOSED, tombstone_ne := by decide
    read := Pure.pure (), compute := fun _ _ => Pure.pure ()
    clearFields := fun _ _ _ => Writes.nil, event := fun _ _ _ lam => ⟨99, lam, 0, 0, 0⟩ }
@[inline] def receiptCloseEntry (input : Ptr) : SolanaM Unit :=
  receiptClose.toCloseHandler.entryNoClock Err.invalidAccountData input
theorem receiptClose_bounded : receiptClose.toCloseHandler.toClose.Bounded :=
  receiptClose.toCloseHandler.bounded (fun _ hp => by
    simp only [receiptClose, CloseWithTombstone.toCloseHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals decide) (fun _ _ _ _ => trivial)
theorem receiptClose_safe : receiptClose.toCloseHandler.toClose.Safe :=
  receiptClose.toCloseHandler.safe (specT := receiptSpec) (specD := aliceSpec)
    (Or.inl (by simp [receiptClose, CloseWithTombstone.toCloseHandler]))
    (by simp [receiptClose, CloseWithTombstone.toCloseHandler]) rfl rfl
    (by simp [receiptClose, CloseWithTombstone.toCloseHandler]) rfl
    (fun _ _ _ _ _ _ _ _ _ _ hp => by
      simp [receiptClose, CloseWithTombstone.toCloseHandler, writesSnoc, Writes.nil] at hp
      exact hp ▸ by decide)
def initReceiptData : ByteArray :=
  patch (patch (ByteArray.mk (Array.replicate 16 0)) 0 (u64ToLeBytes RECEIPT_MAGIC)) 8 (u64ToLeBytes PAYLOAD_WORD)
def closedReceiptData : ByteArray :=
  patch (patch (ByteArray.mk (Array.replicate 16 0)) 0 (u64ToLeBytes TOMBSTONE_CLOSED)) 8 (u64ToLeBytes PAYLOAD_WORD)
private theorem keysConsistent_upd2 (a b : ChainAcct) {base : Pubkey → Option ChainAcct}
    (hBase : ∀ k x, base k = some x → x.key = k) :
    ∀ k x, (if k == a.key then some a else if k == b.key then some b else base k) = some x → x.key = k := by
  intro k x h
  simp only [beq_iff_eq] at h
  split at h
  · exact Option.some.inj h ▸ Eq.symm ‹_›
  · split at h
    · exact Option.some.inj h ▸ Eq.symm ‹_›
    · exact hBase k x h
def mkTwoChain (a b : ChainAcct) : Chain :=
  { accts := fun k => if k == a.key then some a else if k == b.key then some b else none
    slot := 0, keysConsistent := keysConsistent_upd2 a b (fun _ _ h => by cases h) }
private theorem two_fst (a b : ChainAcct) : (mkTwoChain a b).accts a.key = some a := by simp [mkTwoChain]
private theorem two_snd {a b : ChainAcct} (h : b.key ≠ a.key) : (mkTwoChain a b).accts b.key = some b := by
  simp [mkTwoChain, h]
private theorem upd2_swap {a b a' b' : ChainAcct} (h1 : a'.key = a.key) (h2 : b'.key = b.key) (hNe : b.key ≠ a.key)
    (k : Pubkey) : (if k == b.key then some b' else if k == a.key then some a' else
      if k == a.key then some a else if k == b.key then some b else none) =
    if k == a'.key then some a' else if k == b'.key then some b' else none := by
  rw [h1, h2]
  by_cases hb : k = b.key
  · subst hb
    simp [hNe]
  · by_cases ha : k = a.key
    all_goals simp [hb, ha, hNe.symm]
-- Rent-exempt lamports: 16B min = 1,002,240, 0B min = 890,880.
def initReceiptAcct : ChainAcct := ⟨receiptKey, closePid, 1500000, initReceiptData, false⟩
def initAliceAcct : ChainAcct := ⟨aliceKey, systemProgId, 5000000, ByteArray.empty, false⟩
def initChain : Chain := mkTwoChain initReceiptAcct initAliceAcct
def midReceiptAcct : ChainAcct := ⟨receiptKey, closePid, 0, closedReceiptData, false⟩
def midAliceAcct : ChainAcct := ⟨aliceKey, systemProgId, 6500000, ByteArray.empty, false⟩
def midChain : Chain := mkTwoChain midReceiptAcct midAliceAcct
def revivedReceiptAcct : ChainAcct := ⟨receiptKey, closePid, 1100000, closedReceiptData, false⟩
def revivedAliceAcct : ChainAcct := ⟨aliceKey, systemProgId, 5400000, ByteArray.empty, false⟩
def revivedChain : Chain := mkTwoChain revivedReceiptAcct revivedAliceAcct
def closeMetas : List TxAccMeta := [{ key := receiptKey, isWritable := true }, { key := aliceKey, isWritable := true }]
/-- Standard 12-byte LE System Program `Transfer` wire payload (`[2, 0, 0, 0] ++ u64ToLeBytes amt`). -/
def systemTransferIxData (amt : UInt64) : ByteArray :=
  ByteArray.mk #[2, 0, 0, 0,
    (amt &&& 0xFF).toUInt8, ((amt >>> 8) &&& 0xFF).toUInt8,
    ((amt >>> 16) &&& 0xFF).toUInt8, ((amt >>> 24) &&& 0xFF).toUInt8,
    ((amt >>> 32) &&& 0xFF).toUInt8, ((amt >>> 40) &&& 0xFF).toUInt8,
    ((amt >>> 48) &&& 0xFF).toUInt8, ((amt >>> 56) &&& 0xFF).toUInt8]
/-- Generic System Program `Transfer` semantics matching `LeanSVM/Runtime.lean:1233-1255`: checks
    `pid = systemProgId`, 12-byte LE payload with opcode `2`, `metas = mSrc :: mDst :: _`,
    `mSrc` signer + writable + system-owned + 0-byte data, `mDst` writable, balance/overflow bounds. -/
def systemTransferExtExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain :=
  fun pid c metas signers ixData =>
    if pid == systemProgId && decide (12 ≤ ixData.size) && (byteArrayReadU32 ixData 0 == 2) then
      match metas with
      | mSrc :: mDst :: _ =>
        let aSrc := c.acctOrEmpty mSrc.key
        let aDst := c.acctOrEmpty mDst.key
        let amt := byteArrayReadU64 ixData 4
        if signers.contains mSrc.key && metaIsWritable metas mSrc.key && metaIsWritable metas mDst.key &&
           (aSrc.data.size == 0) && (aSrc.owner == systemProgId) &&
           !(aSrc.lamports < amt) && !(aDst.lamports + amt < aDst.lamports) then
          if mSrc.key == mDst.key then some c
          else
            let aSrc' : ChainAcct := { aSrc with key := mSrc.key, lamports := aSrc.lamports - amt }
            let aDst' : ChainAcct := { aDst with key := mDst.key, lamports := aDst.lamports + amt }
            some { c with
              accts := fun k => if k == aSrc'.key then some aSrc' else if k == aDst'.key then some aDst' else c.accts k
              keysConsistent := keysConsistent_upd2 aSrc' aDst' c.keysConsistent }
        else none
      | _ => none
    else none
private theorem not_fresh_same {targetProg : Pubkey} {old : Option ChainAcct} {a : ChainAcct}
    (hOld : old = some a) (hOwn : a.owner = targetProg)
    (hWas : old = none ∨ ∃ x, old = some x ∧ x.owner ≠ targetProg) : False :=
  hWas.elim (fun hN => by cases hOld.symm.trans hN)
    (fun ⟨_, hS, hNe⟩ => (Option.some.inj (hOld.symm.trans hS) ▸ hNe) hOwn)
private theorem u64_no_wrap {a b : UInt64} (h : !(decide (a + b < a)) = true) : a.toNat + b.toNat < 2 ^ 64 := by
  have hGe : a.toNat ≤ (a + b).toNat := Nat.le_of_not_lt fun hLt => by
    have hT : decide (a + b < a) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hLt)
    simp [hT] at h
  rw [UInt64.toNat_add] at hGe
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  omega
theorem systemTransferExtExec_sound {extPid : Pubkey} {c1 c2 : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ixData : ByteArray}
    (hRun : systemTransferExtExec extPid c1 metas signers ixData = some c2) :
    AgaveExternalIxStep extPid testOffCurve testOffCurve (fun k => k = aliceKey) c1 c2 := by
  unfold systemTransferExtExec at hRun
  split at hRun
  · rename_i hHdr
    have hPid : extPid = Pubkey.zero := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp hHdr).1).1
    subst hPid
    cases metas with
    | nil => cases hRun
    | cons mSrc rest =>
      cases rest with
      | nil => cases hRun
      | cons mDst tail =>
        dsimp only at hRun
        split at hRun
        · rename_i hCond
          have hSrcOwn : (c1.acctOrEmpty mSrc.key).owner = Pubkey.zero := beq_iff_eq.mp
            (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp hCond).1).1).2
          have hDstOv : (c1.acctOrEmpty mDst.key).lamports.toNat + (byteArrayReadU64 ixData 4).toNat < 2 ^ 64 :=
            u64_no_wrap (Bool.and_eq_true .. |>.mp hCond).2
          split at hRun
          · cases hRun
            exact ⟨Nat.le_refl _, fun _ a hG _ => ⟨a.lamports, Nat.le_refl _, hG⟩,
              fun _ _ _ _ hW hP hO => False.elim (not_fresh_same hP hO hW),
              fun hE => absurd hE (by decide : Pubkey.zero ≠ splTokenProgId)⟩
          · cases hRun
            refine ⟨Nat.le_refl _, fun k a hGet hOwnNe => ?_, fun targetProg k a' hTgtNe hWas hPost hOwn' => ?_,
              fun hEq => absurd hEq (by decide : Pubkey.zero ≠ splTokenProgId)⟩
            · by_cases hks : k = mSrc.key
              · subst hks
                have hA : c1.acctOrEmpty mSrc.key = a := by simp [Chain.acctOrEmpty, hGet]
                exact absurd (hA ▸ hSrcOwn) hOwnNe
              · by_cases hkd : k = mDst.key
                · subst hkd
                  have hA : c1.acctOrEmpty mDst.key = a := by simp [Chain.acctOrEmpty, hGet]
                  have hGe : a.lamports.toNat ≤ (a.lamports + byteArrayReadU64 ixData 4).toNat := by
                    rw [u64_add_toNat_noWrap (hA ▸ hDstOv)]
                    omega
                  refine ⟨a.lamports + byteArrayReadU64 ixData 4, hGe, ?_⟩
                  simp only [beq_false_of_ne hks, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq]
                  rw [hA, ← c1.keysConsistent _ a hGet]
                · exact ⟨a.lamports, Nat.le_refl _, by simp [hks, hkd, hGet]⟩
            · by_cases hks : k = mSrc.key
              · subst hks
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hPost
                subst hPost
                exact absurd (hOwn'.symm.trans hSrcOwn) hTgtNe
              · by_cases hkd : k = mDst.key
                · subst hkd
                  simp only [beq_false_of_ne hks, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                    Option.some.injEq] at hPost
                  subst hPost
                  cases hOld : c1.accts mDst.key with
                  | none =>
                    have hZ : (c1.acctOrEmpty mDst.key).owner = Pubkey.zero := by simp [Chain.acctOrEmpty, hOld]
                    exact absurd (hOwn'.symm.trans hZ) hTgtNe
                  | some a0 =>
                    have hEq : c1.acctOrEmpty mDst.key = a0 := by simp [Chain.acctOrEmpty, hOld]
                    exact False.elim (not_fresh_same hOld (hEq ▸ hOwn') hWas)
                · simp only [beq_false_of_ne hks, beq_false_of_ne hkd, Bool.false_eq_true, ↓reduceIte] at hPost
                  exact False.elim (not_fresh_same hPost hOwn' hWas)
        · cases hRun
  · cases hRun
def verifySigTest : Ed25519Verifier := fun pk _ sig => pk = aliceKey ∧ sig = ByteArray.mk #[1]
def testSigs : List ByteArray := [ByteArray.mk #[1]]
def testMsgBytes : ByteArray := ByteArray.mk #[42]
def ixClose : CompiledIx := { programIdIdx := 3, acctIdxs := [1, 0], data := ByteArray.empty }
def ixTransfer : CompiledIx := { programIdIdx := 2, acctIdxs := [0, 1], data := systemTransferIxData 1100000 }
def mkTestMsg (ixs : List CompiledIx) : SolanaMessage :=
  { numRequiredSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 2
    accountKeys := [aliceKey, receiptKey, Pubkey.zero, closePid], instructions := ixs }
local notation "runIx" => execCompiledIx closePid receiptCloseEntry defaultCpiHandler systemTransferExtExec
local notation "runIxs" => execCompiledIxs closePid receiptCloseEntry defaultCpiHandler systemTransferExtExec
local notation "runTx" => execMultiIxTx closePid receiptCloseEntry defaultCpiHandler systemTransferExtExec
private theorem runIxs_some {msg c c1 ix rest} (h : runIx msg c ix = some c1) :
    runIxs msg c (ix :: rest) = runIxs msg c1 rest := by rw [execCompiledIxs, h]
private theorem runIxs_none {msg c ix rest} (h : runIx msg c ix = none) :
    runIxs msg c (ix :: rest) = none := by rw [execCompiledIxs, h]
private theorem runIx_close_eq (ixs : List CompiledIx) (c : Chain) :
    runIx (mkTestMsg ixs) c ixClose = match receiptCloseEntry ACC_MEM_LO
        (serializeTxWithCpi c closeMetas [aliceKey] ByteArray.empty closePid defaultCpiHandler) with
      | .ok () sPost => some (commitIx c closeMetas [aliceKey] sPost) | .err _ _ => none := by
  unfold execCompiledIx
  dsimp only [mkTestMsg, ixProgramId, toTxAccMetas, msgSigners, ixClose, SolanaMessage.isWritableIndex,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.take, List.map, Option.getD]
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl
private theorem initChain_cases {k : Pubkey} {a : ChainAcct} (hGet : initChain.accts k = some a) :
    a = initReceiptAcct ∨ a = initAliceAcct := by
  dsimp only [initChain, mkTwoChain, initReceiptAcct, initAliceAcct] at hGet
  simp only [beq_iff_eq] at hGet
  split at hGet
  · exact Or.inl (Option.some.inj hGet).symm
  · split at hGet
    · exact Or.inr (Option.some.inj hGet).symm
    · cases hGet
private theorem mkTestMsg_sanitized (ixs : List CompiledIx) (hIxs : ∀ ix ∈ ixs, ix = ixClose ∨ ix = ixTransfer) :
    SanitizedTx verifySigTest testMsgBytes initChain (mkTestMsg ixs) testSigs :=
  ⟨by simp only [mkTestMsg, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
      exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, ⟨not_false, trivial⟩⟩⟩,
   show 4 ≤ MAX_TX_ACCOUNTS by decide, show 1 ≤ 4 by decide, show 0 ≤ 1 by decide, show 2 ≤ 4 - 1 by decide, rfl,
   fun i hi => by
     have h0 : i = 0 := Nat.lt_one_iff.mp hi
     subst h0
     exact ⟨rfl, rfl⟩,
   fun ix hIn => by
     rcases hIxs ix hIn with rfl | rfl
     all_goals
       refine ⟨show _ < 4 by decide, fun idx hidx => ?_, by decide, by decide⟩
       simp only [ixClose, ixTransfer, List.mem_cons, List.not_mem_nil, or_false] at hidx
       rcases hidx with rfl | rfl
       all_goals exact show _ < 4 by decide,
   fun _ _ hGet => (initChain_cases hGet).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)⟩
private theorem testCrypto : Ed25519CryptoAssumptions verifySigTest testOffCurve (fun k => k = aliceKey) :=
  ⟨fun _ _ _ hOff hVer => (by decide : aliceKey ≠ ⟨99, 0, 0, 0⟩) (hVer.1 ▸ hOff), fun _ _ _ hN hV => hN hV.1⟩
private theorem initChain_live : LiveChain initChain :=
  fun _ _ hGet => (initChain_cases hGet).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
private theorem closeSetup_of_chain (c : Chain) (rData : ByteArray) (rLam aLam : UInt64)
    (hR : c.accts receiptKey = some ⟨receiptKey, closePid, rLam, rData, false⟩)
    (hA : c.accts aliceKey = some ⟨aliceKey, systemProgId, aLam, ByteArray.empty, false⟩)
    (hSz : rData.size = 16) : LocalTxSetup c closeMetas [aliceKey] ByteArray.empty closePid := by
  refine ⟨fun m hm => ?_, by decide, by decide, by decide⟩
  simp only [closeMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (by simp only [Chain.acctOrEmpty, hR, hSz]
              decide)
  · simp [Chain.acctOrEmpty, hA]
private theorem commitIx_two_eq {c : Chain} {post : SvmState} {db : AccountDb}
    (hEnc : Contract.Encodes c ⟨closePid, closeMetas, [aliceKey]⟩ db post) (k : Pubkey) :
    (commitIx c closeMetas [aliceKey] post).accts k =
      if k == aliceKey then some (db aliceKey) else if k == receiptKey then some (db receiptKey) else c.accts k := by
  let a0 := c.acctOrEmpty receiptKey
  let a1 := c.acctOrEmpty aliceKey
  have hS0 : readChainAcctFromSlot post receiptKey (accPtr ACC_MEM_LO (txAccSpecs c closeMetas [aliceKey]) 0)
      a0.executable = db receiptKey := hEnc 0 (by decide) (by decide) rfl
  have hS1 : readChainAcctFromSlot post aliceKey (accPtr ACC_MEM_LO (txAccSpecs c closeMetas [aliceKey]) 1)
      a1.executable = db aliceKey :=
    hEnc 1 (by decide) (by decide) (show (if (receiptKey == aliceKey) = true then true else false) = false by decide)
  have hEx : ∀ b : Bool, ((if b then (1 : UInt8) else 0) != 0) = b := fun b => by
    cases b
    all_goals rfl
  change commitIxAcctsGo closeMetas (txAccSpecs c closeMetas [aliceKey]) post 0 [⟨receiptKey, true⟩, ⟨aliceKey, true⟩]
    [⟨false, ABI.nonDupMarker, 0, 1, if a0.executable then 1 else 0, receiptKey, a0.owner, a0.lamports,
      UInt64.ofNat a0.data.size⟩, ⟨false, ABI.nonDupMarker, 1, 1, if a1.executable then 1 else 0, aliceKey, a1.owner,
      a1.lamports, UInt64.ofNat a1.data.size⟩] c.accts k = _
  unfold commitIxAcctsGo commitIxAcctsGo commitIxAcctsGo
  simp only [show metaIsWritable closeMetas receiptKey = true by decide,
    show metaIsWritable closeMetas aliceKey = true by decide, Bool.not_false, Bool.and_true, ↓reduceIte, hEx]
  rw [hS0, hS1]
private theorem receiptClose_exec_step (ixs : List CompiledIx) :
    runIx (mkTestMsg ixs) initChain ixClose = some midChain := by
  have hSetup := closeSetup_of_chain initChain initReceiptData 1500000 5000000
    (two_fst _ _) (two_snd alice_ne_receipt) (by decide)
  let x := Query.inputs initChain closeMetas [aliceKey] ByteArray.empty closePid (prefixIndex 2 (by decide))
  have hEval : receiptClose.toCloseHandler.eval x 0 = .ok [(0, TOMBSTONE_CLOSED)] := by
    rw [VerifiedCloseHandler.eval, Query.Close.eval_ok]
    refine ⟨by decide, ?_, (), (guardedRead_eval_ok_iff ..).mpr ⟨fun _ hp => ?_, fun _ hp => ?_, rfl⟩,
      (), rfl, rfl⟩
    · have hD : (x.acct receiptClose.toCloseHandler.toClose.dest).lamports = 5000000 := by
        simp [x, Query.inputs, prefixIndex, closeMetas, initChain, mkTwoChain, initReceiptAcct, initAliceAcct,
          Chain.acctOrEmpty, receiptClose, CloseWithTombstone.toCloseHandler, VerifiedCloseHandler.toClose,
          alice_ne_receipt]
      have hT : (x.acct receiptClose.toCloseHandler.toClose.target).lamports = 1500000 := by
        simp [x, Query.inputs, prefixIndex, closeMetas, initChain, mkTwoChain, initReceiptAcct, initAliceAcct,
          Chain.acctOrEmpty, receiptClose, CloseWithTombstone.toCloseHandler, VerifiedCloseHandler.toClose]
      rw [hD, hT]
      have h1 : (5000000 : UInt64).toNat = 5000000 := rfl
      have h2 : (1500000 : UInt64).toNat = 1500000 := rfl
      omega
    · simp only [receiptClose, CloseWithTombstone.toCloseHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact {
          writable := (fun _ => by decide), signer := (fun h => by cases h)
          owner := (by simp [x, Query.inputs, prefixIndex, closeMetas,
            initChain, mkTwoChain, initReceiptAcct, Chain.acctOrEmpty, receiptSpec])
          minSize := (fun _ => by decide)
          magic := (fun _ _ h => by cases h
                                    decide)
          tag := (fun _ _ h => by cases h), lamports := (fun _ => by decide) }
      · exact {
          writable := (fun _ => by decide), signer := (fun _ => by decide), owner := trivial
          minSize := (fun h => absurd h (by decide)), magic := (fun _ _ h => by cases h)
          tag := (fun _ _ h => by cases h), lamports := (fun h => nomatch h) }
    · simp only [receiptClose, CloseWithTombstone.toCloseHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hp ▸ by decide
  obtain ⟨post, hOk, hEnc⟩ := (receiptClose.toCloseHandler.verify_prefix_noClock receiptClose_safe receiptClose_bounded
    (StrictInput.Prefix.ofLocal 2 hSetup) Err.invalidAccountData STACK_MEM_HI (by decide)).valid.success
    ((receiptClose.toCloseHandler.toClose.enabled receiptClose_safe (prefixIndex 2 (by decide)) 0).mpr
      ⟨[(0, TOMBSTONE_CLOSED)], hEval⟩)
  rw [runIx_close_eq, serializeTxWithCpi_default,
    show receiptCloseEntry ACC_MEM_LO (serializeTx initChain closeMetas [aliceKey] ByteArray.empty closePid) =
      .ok () post from hOk]
  dsimp only [commitIx, midChain, mkTwoChain]
  refine congrArg some (by
    congr 1
    funext k
    have hMid := receiptClose.toCloseHandler.midTx_preserved (prefixIndex 2 (by decide)) 0 hEval
    have hMeta := (receiptClose.toCloseHandler.model x 0).metadata initChain.acctOrEmpty receiptKey
    have hApplyR : (receiptClose.toCloseHandler.model x 0).apply initChain.acctOrEmpty receiptKey = midReceiptAcct :=
      chainAcct_ext hMeta.1 hMid.1 hMid.2.1 (hMid.2.2.2.trans (by decide)) hMeta.2.2.1
    have hApplyA : (receiptClose.toCloseHandler.model x 0).apply initChain.acctOrEmpty aliceKey = midAliceAcct := by
      unfold VerifiedCloseHandler.model Query.Close.model Query.Close.contract
      rw [show receiptClose.toCloseHandler.toClose.eval x 0 = .ok [(0, TOMBSTONE_CLOSED)] from hEval]
      simp [Contract.apply, Contract.words, x, Query.inputs, prefixIndex, closeMetas, initChain, mkTwoChain,
        initReceiptAcct, initAliceAcct, midAliceAcct, Chain.acctOrEmpty, receiptClose,
        CloseWithTombstone.toCloseHandler, VerifiedCloseHandler.toClose, alice_ne_receipt]
    have hk := commitIx_two_eq hEnc k
    dsimp only [commitIx] at hk
    rw [hk, hApplyR, hApplyA]
    exact upd2_swap (a := initReceiptAcct) (b := initAliceAcct) (a' := midReceiptAcct) (b' := midAliceAcct)
      rfl rfl alice_ne_receipt k)
private theorem transfer_exec_step (ixs : List CompiledIx) :
    runIx (mkTestMsg ixs) midChain ixTransfer = some revivedChain := by
  have hPid : ixProgramId (mkTestMsg ixs) ixTransfer = Pubkey.zero := rfl
  have hMetas : toTxAccMetas (mkTestMsg ixs) ixTransfer =
      [{ key := aliceKey, isWritable := true }, { key := receiptKey, isWritable := true }] := rfl
  have hSig : msgSigners (mkTestMsg ixs) = [aliceKey] := rfl
  have hData : ixTransfer.data = systemTransferIxData 1100000 := rfl
  unfold execCompiledIx
  rw [hPid, hMetas, hSig, hData]
  dsimp only
  rw [show (Pubkey.zero == closePid) = false by decide, ite_eq_right Bool.false_ne_true]
  unfold systemTransferExtExec
  have hHdr : (Pubkey.zero == systemProgId && decide (12 ≤ (systemTransferIxData 1100000).size) &&
      (byteArrayReadU32 (systemTransferIxData 1100000) 0 == 2)) = true := by decide
  have hAmt : byteArrayReadU64 (systemTransferIxData 1100000) 4 = 1100000 := by decide
  have hA : midChain.acctOrEmpty aliceKey = midAliceAcct := by
    simp [Chain.acctOrEmpty, show midChain.accts aliceKey = some midAliceAcct from two_snd alice_ne_receipt]
  have hR : midChain.acctOrEmpty receiptKey = midReceiptAcct := by
    simp [Chain.acctOrEmpty, show midChain.accts receiptKey = some midReceiptAcct from two_fst _ _]
  simp only [eq_true hHdr, ↓reduceIte, hAmt, hA, hR]
  have hBal : (!decide (midAliceAcct.lamports < 1100000)) = true := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    have h1 : midAliceAcct.lamports.toNat = 6500000 := rfl
    have h2 : (1100000 : UInt64).toNat = 1100000 := rfl
    omega
  have hOv : (!decide (midReceiptAcct.lamports + 1100000 < midReceiptAcct.lamports)) = true := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    have h1 : (midReceiptAcct.lamports + 1100000).toNat = 1100000 := rfl
    have h2 : midReceiptAcct.lamports.toNat = 0 := rfl
    omega
  have hCond : ([aliceKey].contains aliceKey &&
      metaIsWritable [{ key := aliceKey, isWritable := true }, { key := receiptKey, isWritable := true }] aliceKey &&
      metaIsWritable [{ key := aliceKey, isWritable := true }, { key := receiptKey, isWritable := true }] receiptKey &&
      (midAliceAcct.data.size == 0) && (midAliceAcct.owner == systemProgId) &&
      !decide (midAliceAcct.lamports < 1100000) &&
      !decide (midReceiptAcct.lamports + 1100000 < midReceiptAcct.lamports)) = true := by
    simp only [hBal, hOv, Bool.and_true]
    decide
  simp only [eq_true hCond, eq_false (by decide : ¬ (aliceKey == receiptKey) = true), ↓reduceIte]
  dsimp only [revivedChain, mkTwoChain]
  refine congrArg some ?_
  congr 1
  funext k
  exact upd2_swap (a := midReceiptAcct) (b := midAliceAcct) (a' := revivedReceiptAcct) (b' := revivedAliceAcct)
    rfl rfl alice_ne_receipt k
private theorem rentValid_default {pre post : ChainAcct}
    (hB : (128 + post.data.size) * 3480 < 9007199254740992)
    (hE : (128 + post.data.size) * 3480 * 2 ≤ post.lamports.toNat) :
    RentStateTransitionValid initChain.rent pre post := by
  have hMin : rentExemptMinBalance initChain.rent post.data.size ≤ post.lamports.toNat := by
    unfold rentExemptMinBalance
    have h3480 : (3480 : UInt64).toNat = 3480 := rfl
    simp only [initChain, mkTwoChain, h3480]
    have hT : ((4611686018427387904 : UInt64) == 4611686018427387904 &&
        decide ((128 + post.data.size) * 3480 < 9007199254740992)) = true := by
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact hB
    simp only [eq_true hT, ↓reduceIte]
    exact Nat.le_trans (Nat.min_le_left _ _) hE
  simp [RentStateTransitionValid, rentStateTransitionValid, hMin]
private theorem revivedReceipt_rentValid :
    RentStateTransitionValid initChain.rent initReceiptAcct revivedReceiptAcct := by
  have hSz : revivedReceiptAcct.data.size = 16 := by decide
  have hL : revivedReceiptAcct.lamports.toNat = 1100000 := rfl
  exact rentValid_default (by omega) (by omega)
private theorem revivedAlice_rentValid :
    RentStateTransitionValid initChain.rent initAliceAcct revivedAliceAcct := by
  have hSz : revivedAliceAcct.data.size = 0 := rfl
  have hL : revivedAliceAcct.lamports.toNat = 5400000 := rfl
  exact rentValid_default (by omega) (by omega)
/-- **Witness 1 (Mid-Tx 0-Lamport Preservation)** -/
theorem close_midTx_keeps_zero_lamport_account :
    ∃ cMid aMid, runIx (mkTestMsg [ixClose, ixTransfer]) initChain ixClose = some cMid ∧
      cMid.accts receiptKey = some aMid ∧ aMid.owner = closePid ∧ aMid.lamports = 0 ∧
      aMid.data.size = 16 ∧ byteArrayReadU64 aMid.data 0 = TOMBSTONE_CLOSED ∧
      byteArrayReadU64 aMid.data 8 = PAYLOAD_WORD ∧ cMid.accts aliceKey = some midAliceAcct :=
  ⟨midChain, midReceiptAcct, receiptClose_exec_step [ixClose, ixTransfer],
    two_fst _ _, rfl, rfl, by decide, by decide, by decide, two_snd alice_ne_receipt⟩
/-- **Witness 2 (Rent-Valid Same-Tx Revival `[close, SystemProgram::Transfer]`)** -/
theorem close_then_transfer_revives_account :
    let msg := mkTestMsg [ixClose, ixTransfer]
    let cFinal := runTx msg initChain
    SanitizedTx verifySigTest testMsgBytes initChain msg testSigs ∧
    RentStateTransitionValid initChain.rent initReceiptAcct revivedReceiptAcct ∧
    RentStateTransitionValid initChain.rent initAliceAcct revivedAliceAcct ∧
    (∃ cPre, InTxTrace closePid receiptCloseEntry testOffCurve testOffCurve (fun k => k = aliceKey) initChain cPre ∧
      cFinal = reapZeroLamportAccounts cPre) ∧
    (∃ aFinal, cFinal.accts receiptKey = some aFinal ∧ aFinal.owner = closePid ∧ aFinal.lamports = 1100000 ∧
      aFinal.data.size = 16 ∧ byteArrayReadU64 aFinal.data 0 = TOMBSTONE_CLOSED ∧
      byteArrayReadU64 aFinal.data 8 = PAYLOAD_WORD) ∧ cFinal.accts aliceKey = some revivedAliceAcct := by
  intro msg cFinal
  have hSan := mkTestMsg_sanitized [ixClose, ixTransfer] (fun _ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h)
  have hIxs : runIxs msg initChain [ixClose, ixTransfer] = some revivedChain := by
    rw [runIxs_some (receiptClose_exec_step _), runIxs_some (transfer_exec_step _)]
    rfl
  have hFinalEq : cFinal = reapZeroLamportAccounts revivedChain := by
    change (match runIxs msg initChain [ixClose, ixTransfer] with
      | some cf => reapZeroLamportAccounts cf | none => initChain) = _
    rw [hIxs]
  exact ⟨hSan, revivedReceipt_rentValid, revivedAlice_rentValid,
    ⟨revivedChain, execCompiledIxs_refines_inTxTrace (defaultCpiHandler_satisfies_cpiPolicyAgave closePid)
      (sanitizedTx_signers_authorized_and_onCurve hSan testCrypto)
      (fun _ _ _ _ _ _ _ _ hRun => systemTransferExtExec_sound hRun) [ixClose, ixTransfer] initChain revivedChain hIxs,
      hFinalEq⟩,
    ⟨revivedReceiptAcct, hFinalEq ▸ reapZeroLamportAccounts_accts_some.mpr ⟨two_fst _ _, by decide⟩,
      rfl, rfl, by decide, by decide, by decide⟩,
    hFinalEq ▸ reapZeroLamportAccounts_accts_some.mpr ⟨two_snd alice_ne_receipt, by decide⟩⟩
/-- **Witness 3 (End-of-Tx Reclamation `[close]`)**: single-ix close reaps `receiptKey` to `none` at tx end. -/
theorem close_single_ix_reaped_at_tx_end :
    let msg := mkTestMsg [ixClose]
    let cFinal := runTx msg initChain
    SanitizedTx verifySigTest testMsgBytes initChain msg testSigs ∧
    ExtendedChainTrace closePid receiptCloseEntry testOffCurve testOffCurve
      (fun k => k = aliceKey) (fun _ => False) initChain cFinal ∧
    cFinal.accts receiptKey = none ∧ cFinal.accts aliceKey = some midAliceAcct := by
  intro msg cFinal
  have hSan := mkTestMsg_sanitized [ixClose] (fun _ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact Or.inl h)
  have hFinalEq : cFinal = reapZeroLamportAccounts midChain := by
    change (match runIxs msg initChain [ixClose] with
      | some cf => reapZeroLamportAccounts cf | none => initChain) = _
    rw [runIxs_some (receiptClose_exec_step _)]
    rfl
  exact ⟨hSan, singleIxTx_target_refines_extendedChainTrace (cix := ixClose) rfl rfl initChain_live
    hSan testCrypto (defaultCpiHandler_satisfies_cpiPolicyAgave closePid),
    hFinalEq ▸ reapZeroLamportAccounts_accts_none_of_zero (a := midReceiptAcct) (two_fst _ _) rfl,
    hFinalEq ▸ reapZeroLamportAccounts_accts_some.mpr ⟨two_snd alice_ne_receipt, by decide⟩⟩
private theorem tombstone_rejects_second_close (c : Chain) (rLam aLam : UInt64)
    (hR : c.accts receiptKey = some ⟨receiptKey, closePid, rLam, closedReceiptData, false⟩)
    (hA : c.accts aliceKey = some ⟨aliceKey, systemProgId, aLam, ByteArray.empty, false⟩) :
    ∀ post, receiptCloseEntry ACC_MEM_LO
      (serializeTxWithCpi c closeMetas [aliceKey] ByteArray.empty closePid defaultCpiHandler) ≠ .ok () post := by
  intro post hOk
  have hSetup := closeSetup_of_chain c closedReceiptData rLam aLam hR hA (by decide)
  have hMagic : byteArrayReadU64 (c.acctOrEmpty receiptKey).data 0 = RECEIPT_MAGIC :=
    ((receiptClose.toCloseHandler.backward_ok_prefix receiptClose_bounded hSetup.slots
      defaultCpiHandler STACK_MEM_HI Err.invalidAccountData (by decide)
      (fun _ => hSetup.nonDup _) (noClock_exec _) hOk).2.1 (0, receiptSpec)
      (by simp [receiptClose, CloseWithTombstone.toCloseHandler])).magic 0 RECEIPT_MAGIC rfl
  unfold Chain.acctOrEmpty at hMagic
  rw [hR] at hMagic
  exact (by decide : byteArrayReadU64 closedReceiptData 0 ≠ RECEIPT_MAGIC) hMagic
/-- Error code of a run, `none` if it succeeds. -/
private def errorOf : SvmStep Unit → Option UInt64
  | .ok _ _ => none
  | .err code _ => some code
/-- The second close fails for two different reasons. Directly after the first one the receipt has no lamports;
    after a transfer it has lamports again, and the closed marker is in the way. -/
theorem second_close_errors :
    errorOf (receiptCloseEntry ACC_MEM_LO (serializeTxWithCpi midChain closeMetas [aliceKey]
      ByteArray.empty closePid defaultCpiHandler)) = some Err.accountNotRentExempt ∧
    errorOf (receiptCloseEntry ACC_MEM_LO (serializeTxWithCpi revivedChain closeMetas [aliceKey]
      ByteArray.empty closePid defaultCpiHandler)) = some Err.invalidAccountData := by
  decide +kernel
/-- **Witness 4 (Tombstone Safety Contrast)**: `[close, close]` and `[close, transfer, close]` reject and roll back. -/
theorem tombstone_blocks_sameTx_reaccept :
    (∀ post, receiptCloseEntry ACC_MEM_LO (serializeTxWithCpi midChain closeMetas [aliceKey]
      ByteArray.empty closePid defaultCpiHandler) ≠ .ok () post) ∧
    (∀ post, receiptCloseEntry ACC_MEM_LO (serializeTxWithCpi revivedChain closeMetas [aliceKey]
      ByteArray.empty closePid defaultCpiHandler) ≠ .ok () post) ∧
    runTx (mkTestMsg [ixClose, ixClose]) initChain = initChain ∧
    runTx (mkTestMsg [ixClose, ixTransfer, ixClose]) initChain = initChain := by
  have hRejMid := tombstone_rejects_second_close midChain 0 6500000 (two_fst _ _) (two_snd alice_ne_receipt)
  have hRejRev := tombstone_rejects_second_close revivedChain 1100000 5400000 (two_fst _ _) (two_snd alice_ne_receipt)
  have hExecNone : ∀ ixs c, (∀ post, receiptCloseEntry ACC_MEM_LO (serializeTxWithCpi c closeMetas [aliceKey]
      ByteArray.empty closePid defaultCpiHandler) ≠ .ok () post) → runIx (mkTestMsg ixs) c ixClose = none := by
    intro ixs c hRej
    rw [runIx_close_eq]
    cases hRun : receiptCloseEntry ACC_MEM_LO
        (serializeTxWithCpi c closeMetas [aliceKey] ByteArray.empty closePid defaultCpiHandler) with
    | err _ _ => rfl
    | ok u post =>
      cases u
      exact absurd hRun (hRej post)
  exact ⟨hRejMid, hRejRev,
    by unfold execMultiIxTx
       rw [show (mkTestMsg [ixClose, ixClose]).instructions = [ixClose, ixClose] from rfl,
         runIxs_some (receiptClose_exec_step _), runIxs_none (hExecNone _ midChain hRejMid)],
    by unfold execMultiIxTx
       rw [show (mkTestMsg [ixClose, ixTransfer, ixClose]).instructions = [ixClose, ixTransfer, ixClose] from rfl,
         runIxs_some (receiptClose_exec_step _), runIxs_some (transfer_exec_step _),
         runIxs_none (hExecNone _ revivedChain hRejRev)]⟩
end LeanSVM.Svm.CloseRevivalTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.CloseRevivalTest."
