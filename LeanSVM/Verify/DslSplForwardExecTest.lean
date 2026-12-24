import LeanSVM.Verify.DslSplForwardTest
import LeanSVM.Verify.DslSubWordAndSize

/-!
# LeanSVM.Verify.DslSplForwardExecTest

The two promises of `DslSplForwardTest` run on concrete chains: the deposit, the deposit of 0 which is refused, and the
withdraw that the program signs.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForwardExecTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplForwardTest
open LeanSVM.Verify.DslArith LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit

/-! ### 1. Shared Keys, Real Off-Curve PDA (`bump = 254`), and Concrete Fixtures -/

def kPid : Pubkey := ⟨0x1001, 0, 0, 1⟩
private def kVault : Pubkey := ⟨0x2001, 0, 0, 2⟩
private def kPool : Pubkey := ⟨0x2002, 0, 0, 3⟩
private def kSrc : Pubkey := ⟨0x3001, 0, 0, 4⟩
private def kMint : Pubkey := ⟨0x3002, 0, 0, 5⟩
private def kDst : Pubkey := ⟨0x3003, 0, 0, 6⟩
def kAuth : Pubkey := ⟨0x3004, 0, 0, 7⟩
private def kPda : Pubkey :=
  ⟨0xdf07fd93572a8cf3, 0xe7f1f39b6629642b, 0xefc10147cba6829e, 0x07c0fd4022749d0f⟩
private def VAULT_MAGIC : UInt64 := 0x5641554C54000001
private def POOL_MAGIC : UInt64 := 0x504F4F4C00000002
private def PDA_TAG : UInt32 := 0x5641554C
private def PDA_BUMP : UInt8 := 254

private theorem pda_valid :
    pdaDerive (pda3SeedsBytes PDA_TAG kVault PDA_BUMP) (pubkeyToBytes kPid) = pubkeyToBytes kPda ∧
    ConcreteIsOffCurvePda kPda :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private def pdaRel : Pubkey → Pubkey → Prop :=
  fun p k => ∃ b : UInt8, pdaDerive (pda3SeedsBytes PDA_TAG kVault b) (pubkeyToBytes p) = pubkeyToBytes k

private def mkProgAcct (k : Pubkey) (magic bal : UInt64) : ChainAcct :=
  { key := k, owner := kPid, lamports := 1_000_000,
    data := patchFieldList 24 [(0, u64ToLeBytes magic), (8, u64ToLeBytes bal)] }
private def mkMintAcct (own : Pubkey) : ChainAcct :=
  { key := kMint, owner := own, lamports := 1_000_000, data := patchFieldList 82 [(44, [6]), (45, [1])] }
private def mkTok165 (k auth : Pubkey) (bal : UInt64) : ChainAcct :=
  { key := k, owner := splTokenProgId, lamports := 1_000_000,
    data := patchFieldList 165
      [(0, pubkeyToBytes kMint), (32, pubkeyToBytes auth), (64, u64ToLeBytes bal), (108, [1])] }
private def mkTokProg (k : Pubkey) : ChainAcct :=
  { key := k, owner := Pubkey.zero, lamports := 1, data := ByteArray.empty, executable := true }
private def mkSysAcct (k : Pubkey) : ChainAcct :=
  { key := k, owner := Pubkey.zero, lamports := 1_000_000, data := ByteArray.empty }
def u64Ix (v : UInt64) : ByteArray := ByteArray.mk (u64ToLeBytes v).toArray
private def u64PairIx (v1 v2 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes v1 ++ u64ToLeBytes v2).toArray
private theorem size_u64Ix (v : UInt64) : (u64Ix v).size = 8 := by simp [u64Ix, ByteArray.size, u64ToLeBytes]
private theorem size_u64PairIx (v1 v2 : UInt64) : (u64PairIx v1 v2).size = 16 := by
  simp [u64PairIx, ByteArray.size, u64ToLeBytes]
private theorem add50_25_lt : (50 : UInt64).toNat + (25 : UInt64).toNat < 2 ^ 64 := by
  change 50 + 25 < 2 ^ 64
  omega

private def mkMetas (tokProg authKey : Pubkey) : List TxAccMeta :=
  [⟨kVault, true⟩, ⟨kPool, true⟩, ⟨tokProg, false⟩,
   ⟨kSrc, true⟩, ⟨kMint, false⟩, ⟨kDst, true⟩, ⟨authKey, false⟩]
private def mkTestChain (tokProg authKey : Pubkey) (srcA dstA : ChainAcct) : Chain :=
  mkChain
    [(kVault, mkProgAcct kVault VAULT_MAGIC 100), (kPool, mkProgAcct kPool POOL_MAGIC 200),
     (tokProg, mkTokProg tokProg), (kSrc, srcA), (kMint, mkMintAcct tokProg),
     (kDst, dstA), (authKey, mkSysAcct authKey)] 99

def chainV1Dep : Chain :=
  mkTestChain splTokenProgId kAuth (mkTok165 kSrc kAuth 1000) (mkTok165 kDst kVault 50)
private def chainV1Wdr : Chain :=
  mkTestChain splTokenProgId kPda (mkTok165 kSrc kPda 1000) (mkTok165 kDst kAuth 50)
def metasV1Dep : List TxAccMeta := mkMetas splTokenProgId kAuth
private def metasV1Wdr : List TxAccMeta := mkMetas splTokenProgId kPda

/-! ### 2. Shared Execution, Setup, Post-Commit Readback, and TLV Helpers -/

private theorem noClock_exec (st : SvmState) : TxExecState (fun _ => False) noClock st 0 st :=
  ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl⟩
private theorem szMax {ba : ByteArray} (n : Nat) (h : ba.size = n)
    (hn : n ≤ MAX_PERMITTED_DATA_LENGTH := by decide) : ba.size ≤ MAX_PERMITTED_DATA_LENGTH := h ▸ hn

private theorem mkLocalSetup7 {tokProg authKey : Pubkey} {srcA dstA : ChainAcct}
    {sg : List Pubkey} {ix : ByteArray}
    (hSrcSz : srcA.data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hDstSz : dstA.data.size ≤ MAX_PERMITTED_DATA_LENGTH) (hIx : ix.size ≤ PACKET_DATA_SIZE)
    (hNd : ((mkMetas tokProg authKey).map TxAccMeta.key).Nodup)
    (hKeys : (mkTestChain tokProg authKey srcA dstA).accts kSrc = some srcA ∧
      (mkTestChain tokProg authKey srcA dstA).accts kDst = some dstA)
    (hLook : (mkTestChain tokProg authKey srcA dstA).accts kVault = some (mkProgAcct kVault VAULT_MAGIC 100) ∧
      (mkTestChain tokProg authKey srcA dstA).accts kPool = some (mkProgAcct kPool POOL_MAGIC 200) ∧
      (mkTestChain tokProg authKey srcA dstA).accts tokProg = some (mkTokProg tokProg) ∧
      (mkTestChain tokProg authKey srcA dstA).accts kMint = some (mkMintAcct tokProg) ∧
      (mkTestChain tokProg authKey srcA dstA).accts authKey = some (mkSysAcct authKey)) :
    LocalTxSetup (mkTestChain tokProg authKey srcA dstA) (mkMetas tokProg authKey) sg ix kPid := by
  have hLen : (mkMetas tokProg authKey).length ≤ MAX_TX_ACCOUNTS := by
    simp only [mkMetas, List.length_cons, List.length_nil]
    decide
  refine ⟨fun m hm => ?_, hLen, hIx, hNd⟩
  simp only [mkMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Chain.acctOrEmpty, hLook.1]
    exact szMax 24 (size_patchFieldList 24 _)
  · rw [Chain.acctOrEmpty, hLook.2.1]
    exact szMax 24 (size_patchFieldList 24 _)
  · rw [Chain.acctOrEmpty, hLook.2.2.1]
    exact Nat.zero_le _
  · rw [Chain.acctOrEmpty, hKeys.1]
    exact hSrcSz
  · rw [Chain.acctOrEmpty, hLook.2.2.2.1]
    exact szMax 82 (size_patchFieldList 82 _)
  · rw [Chain.acctOrEmpty, hKeys.2]
    exact hDstSz
  · rw [Chain.acctOrEmpty, hLook.2.2.2.2]
    exact Nat.zero_le _

private theorem succeeded_exists_ok {r : SvmStep Unit} (h : Contract.succeeded r = true) :
    ∃ post, r = .ok () post := by
  cases r with
  | ok u post =>
    cases u
    exact ⟨post, rfl⟩
  | err _ _ => exact Bool.noConfusion h

private theorem failed_exists_err {r : SvmStep Unit} (h : Contract.succeeded r = false) :
    ∃ e post, r = .err e post := by
  cases r with
  | ok _ _ => exact Bool.noConfusion h
  | err e post => exact ⟨e, post, rfl⟩

private theorem patch_word8_then_word16 (a : ByteArray) (v8 v16 : UInt64) (hSz : a.size = 24) :
    byteArrayReadU64 (patch (patch a 8 (u64ToLeBytes v8)) 16 (u64ToLeBytes v16)) 8 = v8 := by
  have hDisj : byteArrayReadU64 (patch (patch a 8 (u64ToLeBytes v8)) 16 (u64ToLeBytes v16)) 8 =
      byteArrayReadU64 (patch a 8 (u64ToLeBytes v8)) 8 :=
    DslSubWordAndSize.byteArrayReadU64_congr fun k hk => by
      have hSz1 : (patch a 8 (u64ToLeBytes v8)).size = 24 := by rw [patch_size, hSz]
      rw [patch_byte (by omega)]
      simp only [show ¬ (16 ≤ 8 + k) by omega, ↓reduceIte, byteArrayRead,
        show 8 + k < (patch a 8 (u64ToLeBytes v8)).size by omega, ↓reduceDIte]
  rw [hDisj]
  exact Contract.byteArrayReadU64_patch_u64 (by omega)

/-! ### 3. Factored Account Field Facts, Setups, and `SplChainPre` Certificates -/

theorem tok165_all_facts :
    let sd := mkTok165 kSrc kAuth 1000
    let dd := mkTok165 kDst kVault 50
    let sw := mkTok165 kSrc kPda 1000
    let dw := mkTok165 kDst kAuth 50
    (sd.splAmount = 1000 ∧ byteArrayRead sd.data 108 = 1 ∧ byteArrayReadU32 sd.data 109 = 0 ∧
     byteArrayReadU32 sd.data 72 = 0 ∧ byteArrayReadPubkey sd.data 0 = kMint ∧
     byteArrayReadPubkey sd.data 32 = kAuth) ∧
    (dd.splAmount = 50 ∧ byteArrayRead dd.data 108 = 1 ∧ byteArrayReadU32 dd.data 109 = 0 ∧
     byteArrayReadPubkey dd.data 0 = kMint) ∧
    (sw.splAmount = 1000 ∧ byteArrayRead sw.data 108 = 1 ∧ byteArrayReadU32 sw.data 109 = 0 ∧
     byteArrayReadU32 sw.data 72 = 0 ∧ byteArrayReadPubkey sw.data 0 = kMint ∧
     byteArrayReadPubkey sw.data 32 = kPda) ∧
    (dw.splAmount = 50 ∧ byteArrayRead dw.data 108 = 1 ∧ byteArrayReadU32 dw.data 109 = 0 ∧
     byteArrayReadPubkey dw.data 0 = kMint) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals simp only [mkTok165, ChainAcct.splAmount, byteArrayReadPubkey, byteArrayReadU64,
    byteArrayReadU32, byteArrayRead_patchFieldList]
  all_goals decide

private theorem mint_facts (own : Pubkey) :
    let m := mkMintAcct own
    m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧ byteArrayRead m.data 44 = 6 ∧
    byteArrayReadU32 m.data 0 = 0 ∧ byteArrayReadU32 m.data 46 = 0 := by
  refine ⟨size_patchFieldList 82 _, ?_, ?_, ?_, ?_⟩
  all_goals simp only [mkMintAcct, byteArrayReadU32, byteArrayRead_patchFieldList]
  all_goals decide

theorem mkSetupV1Dep (amt : UInt64) : LocalTxSetup chainV1Dep metasV1Dep [kAuth] (u64Ix amt) kPid :=
  mkLocalSetup7 (szMax 165 (size_patchFieldList 165 _)) (szMax 165 (size_patchFieldList 165 _))
    (by rw [size_u64Ix]
        decide) (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem mkSetupV1Wdr (amt : UInt64) :
    LocalTxSetup chainV1Wdr metasV1Wdr [] (u64PairIx amt PDA_BUMP.toUInt64) kPid :=
  mkLocalSetup7 (szMax 165 (size_patchFieldList 165 _)) (szMax 165 (size_patchFieldList 165 _))
    (by rw [size_u64PairIx]
        decide) (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem preV1_dep (amt : UInt64) (v : UInt64 × UInt64 × UInt64) :
    SplChainPreV1 depositCall
      (Query.inputs chainV1Dep metasV1Dep [kAuth] (u64Ix amt) kPid (prefixIndex 7 (by decide))) v kPid :=
  let mf := mint_facts splTokenProgId
  let sf := tok165_all_facts.1
  let df := tok165_all_facts.2.1
  ⟨rfl, rfl, rfl, rfl, size_patchFieldList 165 _, size_patchFieldList 165 _, mf.1, mf.2.1, mf.2.2.1,
   sf.2.1, df.2.1, sf.2.2.1, df.2.2.1, sf.2.2.2.2.1, df.2.2.2, sf.2.2.2.2.2, sf.2.2.2.1, rfl, rfl,
   by change (mkSysAcct kAuth).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
      decide, trivial⟩

private theorem preV1_wdr (amt : UInt64) (v : UInt64 × UInt64 × UInt64 × UInt8) (hB : v.2.2.2 = PDA_BUMP) :
    SplChainPreV1 withdrawCall
      (Query.inputs chainV1Wdr metasV1Wdr [] (u64PairIx amt PDA_BUMP.toUInt64) kPid (prefixIndex 7 (by decide)))
      v kPid :=
  let mf := mint_facts splTokenProgId
  let sf := tok165_all_facts.2.2.1
  let df := tok165_all_facts.2.2.2
  ⟨rfl, rfl, rfl, rfl, size_patchFieldList 165 _, size_patchFieldList 165 _, mf.1, mf.2.1, mf.2.2.1,
   sf.2.1, df.2.1, sf.2.2.1, df.2.2.1, sf.2.2.2.2.1, df.2.2.2, sf.2.2.2.2.2, sf.2.2.2.1, rfl, rfl,
   by change (mkSysAcct kPda).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
      decide,
   by change pdaDerive (pda3SeedsBytes PDA_TAG kVault v.2.2.2) (pubkeyToBytes kPid) = pubkeyToBytes kPda ∧
        ConcreteIsOffCurvePda kPda
      rw [hB]
      exact pda_valid⟩

/-! ### 4. Shared Commit & Result Helpers -/

theorem mkSplPred25 {α β : Type} {len : UInt64} {h : VerifiedCpiHandler2 (Fin 7) len α β}
    {spl : SplTransferCall (Fin 7) α β} {x : Query.Inputs (Fin 7)} {s : Scope}
    {pda : Pubkey → Pubkey → Prop} {v : α} {res : β} {fs₁ fs₂ : Contract.Words}
    (hEv : h.eval x 0 = .ok (v, res, fs₁, fs₂)) (hAmt : spl.amount v res = 25)
    (hWrS : metaIsWritable s.metas (x.key spl.src) = true)
    (hWrD : metaIsWritable s.metas (x.key spl.dst) = true)
    (hAu : x.key spl.authAcct ∈ s.signers ∨ pda s.program (x.key spl.authAcct))
    (hSB : (x.acct spl.src).splAmount = 1000) (hDB : (x.acct spl.dst).splAmount = 50) :
    SplModelPred h spl x 0 s pda :=
  ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu,
   by
     rw [hAmt, hSB]
     decide,
   by
     rw [hAmt, hDB]
     exact add50_25_lt⟩

private theorem commit_spl_accts {α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 (Fin 7) len α β) (spl : SplTransferCall (Fin 7) α β)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hLen : 7 ≤ ms.length) {v : α} {res : β} {vNew pNew : UInt64}
    {srcA dstA : ChainAcct} {postAccts : Pubkey → Option ChainAcct}
    (hFirst : h.first = 0) (hSecond : h.second = 1)
    (hSrcIdx : spl.src = 3) (hDstIdx : spl.dst = 5) (hAmt : spl.amount v res = 25)
    (hKeys : ms[0]'(by omega) = ⟨kVault, true⟩ ∧ ms[1]'(by omega) = ⟨kPool, true⟩ ∧
      ms[3]'(by omega) = ⟨kSrc, true⟩ ∧ ms[5]'(by omega) = ⟨kDst, true⟩)
    (hWr : metaIsWritable ms kVault = true ∧ metaIsWritable ms kPool = true ∧
      metaIsWritable ms kSrc = true ∧ metaIsWritable ms kDst = true)
    (hAccts : c.accts kVault = some (mkProgAcct kVault VAULT_MAGIC 100) ∧
      c.accts kPool = some (mkProgAcct kPool POOL_MAGIC 200) ∧
      c.accts kSrc = some srcA ∧ c.accts kDst = some dstA)
    (hLam : (srcA.lamports == 0) = false ∧ (dstA.lamports == 0) = false)
    (hSBal : srcA.splAmount = 1000) (hDBal : dstA.splAmount = 50)
    (hEv : h.eval (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)) 0 =
      .ok (v, res, [(8, vNew), (16, 0)], [(8, pNew), (16, 0)]))
    (hCom : postAccts =
      (h.splModel spl (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)) 0 c.acctOrEmpty).commit
        ⟨kPid, ms, sg⟩ c) :
    postAccts kVault = some { mkProgAcct kVault VAULT_MAGIC 100 with
      data := patch (patch (mkProgAcct kVault VAULT_MAGIC 100).data 8 (u64ToLeBytes vNew)) 16 (u64ToLeBytes 0) } ∧
    postAccts kPool = some { mkProgAcct kPool POOL_MAGIC 200 with
      data := patch (patch (mkProgAcct kPool POOL_MAGIC 200).data 8 (u64ToLeBytes pNew)) 16 (u64ToLeBytes 0) } ∧
    postAccts kSrc = some { srcA with data := patch srcA.data 64 (u64ToLeBytes 975) } ∧
    postAccts kDst = some { dstA with data := patch dstA.data 64 (u64ToLeBytes 75) } := by
  have hk0 : (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)).key h.toCpiUpdate2.first = kVault := by
    change (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)).key h.first = kVault
    rw [hFirst]
    change (ms[0]'(by omega)).key = kVault
    rw [hKeys.1]
  have hk1 : (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)).key h.toCpiUpdate2.second = kPool := by
    change (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)).key h.second = kPool
    rw [hSecond]
    change (ms[1]'(by omega)).key = kPool
    rw [hKeys.2.1]
  have hkS : (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)).key spl.src = kSrc := by
    rw [hSrcIdx]
    change (ms[3]'(by omega)).key = kSrc
    rw [hKeys.2.2.1]
  have hkD : (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)).key spl.dst = kDst := by
    rw [hDstIdx]
    change (ms[5]'(by omega)).key = kDst
    rw [hKeys.2.2.2]
  have hEvU : h.toCpiUpdate2.eval (Query.inputs c ms sg ix kPid (prefixIndex 7 hLen)) 0 =
      .ok (v, res, [(8, vNew), (16, 0)], [(8, pNew), (16, 0)]) := hEv
  have hNe : kVault ≠ kPool ∧ kVault ≠ kSrc ∧ kVault ≠ kDst ∧
      kPool ≠ kSrc ∧ kPool ≠ kDst ∧ kSrc ≠ kDst := by decide
  rw [hCom]
  simp only [VerifiedCpiHandler2.splModel, VerifiedCpiHandler2.cpiModel, VerifiedCpiHandler2.localModel,
    VerifiedCpiHandler2.splBody, Query.CpiUpdate2.localModel, Query.CpiUpdate2.localContract,
    Contract.commit, Contract.apply, hEv, hEvU, VerifiedCpiHandler.ofExcept, SplTransferCall.contract,
    guardContract, Contract.splTransfer, Contract.words, hk0, hk1, hkS, hkD, hAmt,
    hWr.1, hWr.2.1, hWr.2.2.1, hWr.2.2.2, Chain.acctOrEmpty,
    hAccts.1, hAccts.2.1, hAccts.2.2.1, hAccts.2.2.2, hLam.1, hLam.2, hSBal, hDBal,
    hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2.1, hNe.2.2.2.2.1, hNe.2.2.2.2.2,
    hNe.1.symm, hNe.2.1.symm, hNe.2.2.1.symm, hNe.2.2.2.1.symm, hNe.2.2.2.2.1.symm, hNe.2.2.2.2.2.symm,
    ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Post-execution assertion for classic 165B SPL v1 handlers (`.ok` + committed balances). -/
abbrev V1Post (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (r : SvmStep Unit)
    (vNew pNew : UInt64) : Prop :=
  let postAccts := (commitStep c ⟨kPid, ms, sg⟩ r).accts
  (∃ post, r = .ok () post) ∧
  (∃ v, postAccts kVault = some v ∧ byteArrayReadU64 v.data 8 = vNew) ∧
  (∃ p, postAccts kPool = some p ∧ byteArrayReadU64 p.data 8 = pNew) ∧
  (∃ s, postAccts kSrc = some s ∧ s.splAmount = 975) ∧
  (∃ d, postAccts kDst = some d ∧ d.splAmount = 75)

private theorem pack_v1_result {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {r : SvmStep Unit}
    {srcA dstA : ChainAcct} {vNew pNew : UInt64} (hOk : Contract.succeeded r = true)
    (hV : (commitStep c ⟨kPid, ms, sg⟩ r).accts kVault = some { mkProgAcct kVault VAULT_MAGIC 100 with
      data := patch (patch (mkProgAcct kVault VAULT_MAGIC 100).data 8 (u64ToLeBytes vNew)) 16 (u64ToLeBytes 0) })
    (hPl : (commitStep c ⟨kPid, ms, sg⟩ r).accts kPool = some { mkProgAcct kPool POOL_MAGIC 200 with
      data := patch (patch (mkProgAcct kPool POOL_MAGIC 200).data 8 (u64ToLeBytes pNew)) 16 (u64ToLeBytes 0) })
    (hS : (commitStep c ⟨kPid, ms, sg⟩ r).accts kSrc = some { srcA with data := patch srcA.data 64 (u64ToLeBytes 975) })
    (hD : (commitStep c ⟨kPid, ms, sg⟩ r).accts kDst = some { dstA with data := patch dstA.data 64 (u64ToLeBytes 75) })
    (hSzS : srcA.data.size = 165) (hSzD : dstA.data.size = 165) : V1Post c ms sg r vNew pNew :=
  ⟨succeeded_exists_ok hOk, ⟨_, hV, patch_word8_then_word16 _ vNew 0 (size_patchFieldList 24 _)⟩,
   ⟨_, hPl, patch_word8_then_word16 _ pNew 0 (size_patchFieldList 24 _)⟩,
   ⟨_, hS, Contract.byteArrayReadU64_patch_u64 (by omega)⟩,
   ⟨_, hD, Contract.byteArrayReadU64_patch_u64 (by omega)⟩⟩

/-! ### 5. All FIVE Concrete Instantiated Execution + Commit + TLV + Rollback Witnesses! -/

/-- (1a) Concrete `depositV1_iff` execution on `serializeTx` (`defaultCpiHandler`). -/
theorem depositV1_exec_ok :
    V1Post chainV1Dep metasV1Dep [kAuth]
      (depositV1Handler.entry noClock Err.invalidAccountData ACC_MEM_LO
        (serializeTx chainV1Dep metasV1Dep [kAuth] (u64Ix 25) kPid)) 125 225 := by
  let S := StrictInput.Prefix.ofLocal 7 (mkSetupV1Dep 25)
  have hPre : S.slots.sPre = serializeTx chainV1Dep metasV1Dep [kAuth] (u64Ix 25) kPid := rfl
  let x := Query.inputs chainV1Dep metasV1Dep [kAuth] (u64Ix 25) kPid (prefixIndex 7 (by decide))
  have hIff := depositV1_iff S rfl Err.invalidAccountData 0 (by decide)
    (noClock_exec S.slots.sPre) (Or.inl rfl) rfl rfl rfl (by decide) rfl (by decide)
    (by decide) (by decide) (fun v _ _ _ _ => preV1_dep 25 v)
  rw [hPre] at hIff
  have hEv : depositV1Handler.eval x 0 =
      .ok ((100, 200, 25), (125, 225), [(8, 125), (16, 0)], [(8, 225), (16, 0)]) := by
    dsimp only [x]
    rfl
  have hP := mkSplPred25 (h := depositV1Handler) (spl := depositCall) (s := ⟨kPid, metasV1Dep, [kAuth]⟩)
    (pda := fun _ _ => False) hEv rfl (by decide) (by decide) (Or.inl (by change kAuth ∈ [kAuth]
                                                                          simp))
    tok165_all_facts.1.1 tok165_all_facts.2.1.1
  obtain ⟨hV, hPl, hS, hD⟩ := commit_spl_accts depositV1Handler depositCall (by decide) rfl rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨by decide, by decide, by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
    tok165_all_facts.1.1 tok165_all_facts.2.1.1 hEv (hIff.2.2.2 hP)
  exact pack_v1_result (hIff.1.mpr hP) hV hPl hS hD (size_patchFieldList 165 _) (size_patchFieldList 165 _)

/-- (1b) Concrete `depositV1_iff` rejection & rollback witness (`amt = 0` -> `.err`, chain unchanged). -/
theorem depositV1_exec_reject_zero :
    let r := depositV1Handler.entry noClock Err.invalidAccountData ACC_MEM_LO
      (serializeTx chainV1Dep metasV1Dep [kAuth] (u64Ix 0) kPid)
    (∃ e post, r = .err e post) ∧
    (commitStep chainV1Dep ⟨kPid, metasV1Dep, [kAuth]⟩ r).accts = chainV1Dep.accts := by
  let S := StrictInput.Prefix.ofLocal 7 (mkSetupV1Dep 0)
  have hPre : S.slots.sPre = serializeTx chainV1Dep metasV1Dep [kAuth] (u64Ix 0) kPid := rfl
  have hIff := depositV1_iff S rfl Err.invalidAccountData 0 (by decide)
    (noClock_exec S.slots.sPre) (Or.inl rfl) rfl rfl rfl (by decide) rfl (by decide)
    (by decide) (by decide) (fun v _ _ _ _ => preV1_dep 0 v)
  rw [hPre] at hIff
  have hNotP : ¬ SplModelPred depositV1Handler depositCall
      (Query.inputs chainV1Dep metasV1Dep [kAuth] (u64Ix 0) kPid (prefixIndex 7 (by decide))) 0
      ⟨kPid, metasV1Dep, [kAuth]⟩ (fun _ _ => False) := by
    rintro ⟨v, res, fs₁, fs₂, hEv, _⟩
    have hErr : depositV1Handler.eval
        (Query.inputs chainV1Dep metasV1Dep [kAuth] (u64Ix 0) kPid (prefixIndex 7 (by decide))) 0 =
        .error 6001 := rfl
    rw [hErr] at hEv
    cases hEv
  exact ⟨failed_exists_err (hIff.2.1.mpr hNotP), hIff.2.2.1 hNotP⟩

/-- (2) Concrete `withdrawV1_iff` PDA-signed execution (`bump = 254`, off-curve `kPda`). -/
theorem withdrawV1_exec_ok :
    V1Post chainV1Wdr metasV1Wdr []
      (withdrawV1Handler.entry noClock Err.invalidAccountData ACC_MEM_LO
        (serializeTx chainV1Wdr metasV1Wdr [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid)) 75 175 := by
  let S := StrictInput.Prefix.ofLocal 7 (mkSetupV1Wdr 25)
  have hPre : S.slots.sPre = serializeTx chainV1Wdr metasV1Wdr [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid := rfl
  let x := Query.inputs chainV1Wdr metasV1Wdr [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid
    (prefixIndex 7 (by decide))
  have hEv : withdrawV1Handler.eval x 0 =
      .ok ((100, 200, 25, PDA_BUMP), (75, 175), [(8, 75), (16, 0)], [(8, 175), (16, 0)]) := by
    dsimp only [x]
    rfl
  have hIff := withdrawV1_iff (pda := pdaRel) S rfl Err.invalidAccountData 0 (by decide)
    (noClock_exec S.slots.sPre) (Or.inl rfl) rfl rfl rfl (by decide) rfl (by decide)
    (by decide) (by decide) (fun a _ hPk => ⟨a.2.2.2, hPk⟩)
    (fun v res fs₁ fs₂ hE => by
      change withdrawV1Handler.eval x 0 = _ at hE
      rw [hEv, Except.ok.injEq] at hE
      rcases hE with ⟨rfl, _, _, _⟩
      exact preV1_wdr 25 _ rfl)
  rw [hPre] at hIff
  have hP := mkSplPred25 (h := withdrawV1Handler) (spl := withdrawCall) (s := ⟨kPid, metasV1Wdr, []⟩)
    (pda := pdaRel) hEv rfl (by decide) (by decide) (Or.inr ⟨PDA_BUMP, pda_valid.1⟩)
    tok165_all_facts.2.2.1.1 tok165_all_facts.2.2.2.1
  obtain ⟨hV, hPl, hS, hD⟩ := commit_spl_accts withdrawV1Handler withdrawCall (by decide) rfl rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨by decide, by decide, by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
    tok165_all_facts.2.2.1.1 tok165_all_facts.2.2.2.1 hEv (hIff.2.2.2 hP)
  exact pack_v1_result (hIff.1.mpr hP) hV hPl hS hD (size_patchFieldList 165 _) (size_patchFieldList 165 _)

end LeanSVM.Verify.DslSplForwardExecTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSplForwardExecTest."
