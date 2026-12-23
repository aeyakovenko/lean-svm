import LeanSVM.Verify.DslSplSelfAuth
import LeanSVM.Verify.DslSubWordAndSize
import LeanSVM.Svm.WitnessKit

/-!
# LeanSVM.Verify.DslSplSelfAuthTest

Concrete end-to-end serialized execution witnesses (`serializeTx` / `serializeTxWithCpi` /
`commitStep`) for `lean-svm#128` Blocker `#34`:
1. **`ι`-generic (non-`Fin n` `PayoutAcc`) self-authority (`auth = src`) SPL Token v1 165B
   PDA-signed payout `iff`** WITH a non-matching third-party delegate (`delOpt = 1`,
   `delegate = kOther ≠ kPda`) on `src` — proving BOTH `auth = src` AND `srcNoDel` removal!
2. **`VerifiedCpiClockHandler` dynamic SPL v1 ∨ Token-2022 170B `ImmutableOwner` ATA self-authority
   (`auth = src`) PDA-signed payout `iff`** on a single handler (`withdrawClockHandler`):
   - Token-2022 170B `ImmutableOwner` ATA (`delOpt = 1`, `delegate = kOther ≠ kPda`): succeeds at
     `slot = 42`, transfers `25` tokens (`1000 -> 975`, `50 -> 75`), and preserves TLV
     `[2, 7, 0, 0, 0]` on BOTH `src` and `dst` of ACTUAL `(commitStep c s r).accts`!
   - Classic SPL Token v1 165B (same handler dynamically!): succeeds at `slot = 42`!
   - Stale clock (`slot = 43 ≠ 42`): rejected with exact rollback `(commitStep c s r).accts = c.accts`!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSelfAuthTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiEffectExt
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.DslArith LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit

/-! ### 1. Keys, Real Off-Curve Self-Owned Vault PDA (`bump = 254`), and Fixtures -/

private def kPid : Pubkey := ⟨0x1001, 0, 0, 1⟩
private def kConfig : Pubkey := ⟨0x2001, 0, 0, 2⟩
private def kLedger : Pubkey := ⟨0x2002, 0, 0, 3⟩
private def kMint : Pubkey := ⟨0x3002, 0, 0, 5⟩
private def kDst : Pubkey := ⟨0x3003, 0, 0, 6⟩
private def kOther : Pubkey := ⟨0x3004, 0, 0, 7⟩
private def kPda : Pubkey :=
  ⟨0xdf07fd93572a8cf3, 0xe7f1f39b6629642b, 0xefc10147cba6829e, 0x07c0fd4022749d0f⟩
private def CONFIG_MAGIC : UInt64 := 0x5641554C54000001
private def LEDGER_MAGIC : UInt64 := 0x504F4F4C00000002
private def PDA_TAG : UInt32 := 0x5641554C
private def PDA_BUMP : UInt8 := 254

private theorem pda_valid :
    pdaDerive (pda3SeedsBytes PDA_TAG kConfig PDA_BUMP) (pubkeyToBytes kPid) = pubkeyToBytes kPda ∧
    ConcreteIsOffCurvePda kPda :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private def pdaRel : Pubkey → Pubkey → Prop :=
  fun p k => ∃ b : UInt8, pdaDerive (pda3SeedsBytes PDA_TAG kConfig b) (pubkeyToBytes p) = pubkeyToBytes k

private def mkConfigAcct (bal lastSlot : UInt64) : ChainAcct :=
  { key := kConfig, owner := kPid, lamports := 1_000_000,
    data := patchFieldList 24 [(0, u64ToLeBytes CONFIG_MAGIC), (8, u64ToLeBytes bal),
      (16, u64ToLeBytes lastSlot)] }
private def mkLedgerAcct (bal : UInt64) : ChainAcct :=
  { key := kLedger, owner := kPid, lamports := 1_000_000,
    data := patchFieldList 24 [(0, u64ToLeBytes LEDGER_MAGIC), (8, u64ToLeBytes bal)] }
private def mkMintAcct (own : Pubkey) : ChainAcct :=
  { key := kMint, owner := own, lamports := 1_000_000, data := patchFieldList 82 [(44, [6]), (45, [1])] }

/-- Self-owned 165B SPL Token v1 vault PDA (`key = owner = kPda`) WITH a third-party delegate
    (`delOpt = 1`, `delegate = kOther ≠ kPda`), exercising BOTH `auth = src` AND `srcNoDel` removal! -/
private def mkSelfAuthTok165 (bal : UInt64) : ChainAcct :=
  { key := kPda, owner := splTokenProgId, lamports := 1_000_000,
    data := patchFieldList 165
      [(0, pubkeyToBytes kMint), (32, pubkeyToBytes kPda), (64, u64ToLeBytes bal),
       (72, u32ToLeBytes 1), (76, pubkeyToBytes kOther), (108, [1])] }

private def mkDstTok165 (bal : UInt64) : ChainAcct :=
  { key := kDst, owner := splTokenProgId, lamports := 1_000_000,
    data := patchFieldList 165
      [(0, pubkeyToBytes kMint), (32, pubkeyToBytes kOther), (64, u64ToLeBytes bal), (108, [1])] }

/-- Self-owned 170B Token-2022 `ImmutableOwner` ATA vault PDA (`key = owner = kPda`) WITH a
    third-party delegate (`delOpt = 1`, `delegate = kOther ≠ kPda`) and TLV `[2, 7, 0, 0, 0]`. -/
private def mkSelfAuthAta170 (bal : UInt64) : ChainAcct :=
  { key := kPda, owner := splToken2022ProgId, lamports := 1_000_000,
    data := patchFieldList 170
      [(0, pubkeyToBytes kMint), (32, pubkeyToBytes kPda), (64, u64ToLeBytes bal),
       (72, u32ToLeBytes 1), (76, pubkeyToBytes kOther), (108, [1]),
       (165, [2]), (166, [7, 0]), (168, [0, 0])] }

private def mkDstAta170 (bal : UInt64) : ChainAcct :=
  { key := kDst, owner := splToken2022ProgId, lamports := 1_000_000,
    data := patchFieldList 170
      [(0, pubkeyToBytes kMint), (32, pubkeyToBytes kOther), (64, u64ToLeBytes bal),
       (108, [1]), (165, [2]), (166, [7, 0]), (168, [0, 0])] }

private def mkTokProg (k : Pubkey) : ChainAcct :=
  { key := k, owner := Pubkey.zero, lamports := 1, data := ByteArray.empty, executable := true }
private def u64PairIx (v1 v2 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes v1 ++ u64ToLeBytes v2).toArray
private theorem size_u64PairIx (v1 v2 : UInt64) : (u64PairIx v1 v2).size = 16 := by
  simp [u64PairIx, ByteArray.size, u64ToLeBytes]

private def mkMetas6 (tokProg : Pubkey) : List TxAccMeta :=
  [⟨kConfig, true⟩, ⟨kLedger, true⟩, ⟨tokProg, false⟩,
   ⟨kPda, true⟩, ⟨kMint, false⟩, ⟨kDst, true⟩]

private def mkChain6 (tokProg : Pubkey) (vaultA dstA : ChainAcct) : Chain :=
  mkChain
    [(kConfig, mkConfigAcct 100 42), (kLedger, mkLedgerAcct 200),
     (tokProg, mkTokProg tokProg), (kPda, vaultA), (kMint, mkMintAcct tokProg),
     (kDst, dstA)] 42

private def chainV1 : Chain := mkChain6 splTokenProgId (mkSelfAuthTok165 1000) (mkDstTok165 50)
private def chain22 : Chain := mkChain6 splToken2022ProgId (mkSelfAuthAta170 1000) (mkDstAta170 50)
private def metasV1 : List TxAccMeta := mkMetas6 splTokenProgId
private def metas22 : List TxAccMeta := mkMetas6 splToken2022ProgId

/-! ### 2. `ι`-Generic Non-`Fin n` Handler (`PayoutAcc`) & Clock-Guarded Dynamic Handler (`Fin 6`) -/

inductive PayoutAcc where
  | config | ledger | tokProg | vault | mint | dst
  deriving DecidableEq

private def payoutIdx : PayoutAcc → Fin metasV1.length
  | .config => ⟨0, by decide⟩
  | .ledger => ⟨1, by decide⟩
  | .tokProg => ⟨2, by decide⟩
  | .vault => ⟨3, by decide⟩
  | .mint => ⟨4, by decide⟩
  | .dst => ⟨5, by decide⟩

private theorem fin_ne {n : Nat} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun he => h (congrArg Fin.val he)

private def payoutSpl : SplTransferCall PayoutAcc (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64) where
  tokProg := .tokProg
  src := .vault
  mint := .mint
  dst := .dst
  auth := .pda .vault PDA_TAG .config (fun v => v.2.2.2)
  decimals := fun _ => 6
  amount := fun v _ => v.2.2.1

private def configSpec {ι : Type} : AccountSpec ι := { writable := true, owner := .program, minSize := 24 }
private def ledgerSpec {ι : Type} : AccountSpec ι := { writable := true, owner := .program, minSize := 24 }

private def mkPayoutRead {ι : Type} (cIdx lIdx : ι) :
    Query ι 16 (UInt64 × UInt64 × UInt64 × UInt8) := do
  let m0 ← Query.word cIdx 0
  let b0 ← Query.word cIdx 8
  let m1 ← Query.word lIdx 0
  let b1 ← Query.word lIdx 8
  let amt ← Query.arg 0
  let bU64 ← Query.arg 8
  Query.check (m0 == CONFIG_MAGIC) (Err.custom 1)
  Query.check (m1 == LEDGER_MAGIC) (Err.custom 2)
  return (b0, b1, amt, bU64.toUInt8)

private def payoutCompute (v : UInt64 × UInt64 × UInt64 × UInt8) (_slot : UInt64) :
    Query.Scalar (UInt64 × UInt64) := do
  requirePos v.2.2.1 (Err.custom 3)
  let nb0 ← checkedSub v.1 v.2.2.1 (Err.custom 4)
  let nb1 ← checkedAdd v.2.1 v.2.2.1 (Err.custom 5)
  return (nb0, nb1)

private def mkPayoutHandler {ι : Type} (cIdx lIdx : ι)
    (eff : CpiEffect ι (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64)) :
    VerifiedCpiEffectHandler ι 16 (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64) := {
  first := cIdx
  second := lIdx
  specs := [(cIdx, configSpec), (lIdx, ledgerSpec)]
  distinct := []
  read := mkPayoutRead cIdx lIdx
  compute := payoutCompute
  fields₁ := fun _ _ res => Writes.put 8 res.1 Writes.nil
  fields₂ := fun _ _ res => Writes.put 8 res.2 Writes.nil
  effect := eff
}

/-- `ι`-generic (`PayoutAcc`, NOT `Fin n`!) self-authority SPL v1 payout handler. -/
def payoutV1GenericHandler :
    VerifiedCpiEffectHandler PayoutAcc 16 (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64) :=
  mkPayoutHandler .config .ledger (.splTransfer payoutSpl)

private def clockSpl : SplTransferCall (Fin 6) (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64) where
  tokProg := 2
  src := 3
  mint := 4
  dst := 5
  auth := .pda 3 PDA_TAG 0 (fun v => v.2.2.2)
  decimals := fun _ => 6
  amount := fun v _ => v.2.2.1

/-- Clock-guarded dynamic SPL v1 / Token-2022 170B ATA self-authority payout handler (`Fin 6`). -/
def withdrawClockHandler :
    VerifiedCpiClockHandler (Fin 6) 16 (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64) :=
  (mkPayoutHandler (0 : Fin 6) 1 (.splTransfer2022 clockSpl false)).withPreReadClock fun curSlot => do
    let lastSlot ← Query.word 0 16
    Query.check (lastSlot == curSlot) (Err.custom 9)

private theorem fits_single_8 {v : UInt64} :
    Contract.Fits 24 (Writes.put 8 v Writes.nil).words := by
  intro o hm
  cases hm with
  | head =>
    change (8 : UInt64).toNat + 8 ≤ 24
    decide
  | tail _ hm => cases hm

private theorem mkPayoutHandler_safeDistinct {ι : Type} (cIdx lIdx : ι)
    (eff : CpiEffect ι (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64)) :
    SafeDistinct (mkPayoutHandler cIdx lIdx eff).toCpiUpdate2 := by
  intro x slot a b fs₁ fs₂ _ hEv
  obtain ⟨_, hFull, _, hF1, hF2⟩ :=
    ((mkPayoutHandler cIdx lIdx eff).toCpiUpdate2.eval_ok x slot a b fs₁ fs₂).mp hEv
  obtain ⟨hSatAll, _, _⟩ := (guardedRead_eval_ok_iff ..).mp hFull
  have h0 := hSatAll (cIdx, configSpec) List.mem_cons_self
  have h1 := hSatAll (lIdx, ledgerSpec) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h0.writable rfl, h0.owner, h0.fitsWords (hF1 ▸ fits_single_8),
    h1.writable rfl, h1.owner, h1.fitsWords (hF2 ▸ fits_single_8)⟩

private theorem fit24_of_sat {ι : Type} {x : Query.Inputs ι} {k : ι}
    (hS : (configSpec (ι := ι)).Sat x k) (off : UInt64) (hOff : off.toNat + 8 ≤ 24) :
    Query.Fits x k off 8 := by
  have h24 := UInt64.le_iff_toNat_le.mp (hS.minSize (show (24 : UInt64) > 0 by decide))
  change 24 ≤ (UInt64.ofNat (x.acct k).data.size).toNat at h24
  change off.toNat + 8 ≤ _
  omega

private theorem mkPayoutRead_bounded {ι : Type} (cIdx lIdx : ι) (x : Query.Inputs ι)
    (h0 : (configSpec (ι := ι)).Sat x cIdx) (h1 : (configSpec (ι := ι)).Sat x lIdx) :
    (mkPayoutRead cIdx lIdx).bounded x :=
  ⟨fit24_of_sat h0 0 (by decide), fun _ _ => ⟨fit24_of_sat h0 8 (by decide),
    fun _ _ => ⟨fit24_of_sat h1 0 (by decide), fun _ _ => ⟨fit24_of_sat h1 8 (by decide),
      fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
        fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem configSpec_wf {ι : Type} : (configSpec (ι := ι)).WellFormed := ⟨trivial, trivial⟩

private theorem mkPayoutHandler_bounded {ι : Type} (cIdx lIdx : ι)
    (eff : CpiEffect ι (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64)) :
    (mkPayoutHandler cIdx lIdx eff).toCpiUpdate2.Bounded := by
  refine VerifiedCpiEffectHandler.bounded (mkPayoutHandler cIdx lIdx eff) (fun p hp => ?_) (fun x _ hSat _ => ?_)
  · change p ∈ [(cIdx, configSpec), (lIdx, ledgerSpec)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact configSpec_wf
    · exact configSpec_wf
  · exact mkPayoutRead_bounded cIdx lIdx x
      (hSat (cIdx, configSpec) List.mem_cons_self)
      (hSat (lIdx, ledgerSpec) (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem payoutV1Generic_safeDistinct : SafeDistinct payoutV1GenericHandler.toCpiUpdate2 :=
  mkPayoutHandler_safeDistinct PayoutAcc.config PayoutAcc.ledger (.splTransfer payoutSpl)

private theorem payoutV1Generic_bounded : payoutV1GenericHandler.toCpiUpdate2.Bounded :=
  mkPayoutHandler_bounded PayoutAcc.config PayoutAcc.ledger (.splTransfer payoutSpl)

private theorem withdrawClock_safeDistinct : SafeDistinct withdrawClockHandler.base.toCpiUpdate2 :=
  mkPayoutHandler_safeDistinct (0 : Fin 6) 1 (.splTransfer2022 clockSpl false)

private theorem withdrawClock_bounded : withdrawClockHandler.Bounded :=
  ⟨mkPayoutHandler_bounded (0 : Fin 6) 1 (.splTransfer2022 clockSpl false), fun x _ _ hSat _ =>
    ⟨fit24_of_sat (hSat (0, configSpec) List.mem_cons_self) 16 (by decide), fun _ _ => trivial⟩⟩

/-! ### 3. Shared Setup, Fixture Facts, and TLV Helpers -/

private theorem constClock_exec (slot : UInt64) (st : SvmState) :
    TxExecState (fun _ => False) (pure slot) st slot st :=
  ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl⟩

private theorem szMax {ba : ByteArray} (n : Nat) (h : ba.size = n)
    (hn : n ≤ MAX_PERMITTED_DATA_LENGTH := by decide) : ba.size ≤ MAX_PERMITTED_DATA_LENGTH := h ▸ hn

private theorem ixPair_le_pkt (a b : UInt64) : (u64PairIx a b).size ≤ PACKET_DATA_SIZE := by
  rw [size_u64PairIx]
  decide

private theorem ixPair_ge_16 (a b : UInt64) : (16 : UInt64).toNat ≤ (u64PairIx a b).size := by
  rw [size_u64PairIx]
  decide

private theorem mkLocalSetup6 {tokProg : Pubkey} {vaultA dstA : ChainAcct} {ix : ByteArray}
    (hVSz : vaultA.data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hDSz : dstA.data.size ≤ MAX_PERMITTED_DATA_LENGTH) (hIx : ix.size ≤ PACKET_DATA_SIZE)
    (hNd : ((mkMetas6 tokProg).map TxAccMeta.key).Nodup)
    (hKeys : (mkChain6 tokProg vaultA dstA).accts kPda = some vaultA ∧
      (mkChain6 tokProg vaultA dstA).accts kDst = some dstA)
    (hLook : (mkChain6 tokProg vaultA dstA).accts kConfig = some (mkConfigAcct 100 42) ∧
      (mkChain6 tokProg vaultA dstA).accts kLedger = some (mkLedgerAcct 200) ∧
      (mkChain6 tokProg vaultA dstA).accts tokProg = some (mkTokProg tokProg) ∧
      (mkChain6 tokProg vaultA dstA).accts kMint = some (mkMintAcct tokProg)) :
    LocalTxSetup (mkChain6 tokProg vaultA dstA) (mkMetas6 tokProg) [] ix kPid := by
  have hLen : (mkMetas6 tokProg).length ≤ MAX_TX_ACCOUNTS := by
    simp only [mkMetas6, List.length_cons, List.length_nil]
    decide
  refine ⟨fun m hm => ?_, hLen, hIx, hNd⟩
  simp only [mkMetas6, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Chain.acctOrEmpty, hLook.1]
    exact szMax 24 (size_patchFieldList 24 _)
  · rw [Chain.acctOrEmpty, hLook.2.1]
    exact szMax 24 (size_patchFieldList 24 _)
  · rw [Chain.acctOrEmpty, hLook.2.2.1]
    exact Nat.zero_le _
  · rw [Chain.acctOrEmpty, hKeys.1]
    exact hVSz
  · rw [Chain.acctOrEmpty, hLook.2.2.2]
    exact szMax 82 (size_patchFieldList 82 _)
  · rw [Chain.acctOrEmpty, hKeys.2]
    exact hDSz

private theorem tok165_selfAuth_facts :
    let v := mkSelfAuthTok165 1000
    let d := mkDstTok165 50
    (v.splAmount = 1000 ∧ byteArrayRead v.data 108 = 1 ∧ byteArrayReadU32 v.data 109 = 0 ∧
     byteArrayReadU32 v.data 72 = 1 ∧ byteArrayReadPubkey v.data 76 = kOther ∧
     byteArrayReadPubkey v.data 0 = kMint ∧ byteArrayReadPubkey v.data 32 = kPda) ∧
    (d.splAmount = 50 ∧ byteArrayRead d.data 108 = 1 ∧ byteArrayReadU32 d.data 109 = 0 ∧
     byteArrayReadPubkey d.data 0 = kMint) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals simp only [mkSelfAuthTok165, mkDstTok165, ChainAcct.splAmount, byteArrayReadPubkey,
    byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
  all_goals decide

private theorem ata170_selfAuth_facts :
    let v := mkSelfAuthAta170 1000
    let d := mkDstAta170 50
    (v.splAmount = 1000 ∧ ChainAcct2022Layout v ∧ byteArrayRead v.data 108 = 1 ∧
     byteArrayReadU32 v.data 109 = 0 ∧ byteArrayReadU32 v.data 72 = 1 ∧
     byteArrayReadPubkey v.data 76 = kOther ∧ byteArrayReadU32 v.data 129 = 0 ∧
     byteArrayReadPubkey v.data 0 = kMint ∧ byteArrayReadPubkey v.data 32 = kPda) ∧
    (d.splAmount = 50 ∧ ChainAcct2022Layout d ∧ byteArrayRead d.data 108 = 1 ∧
     byteArrayReadU32 d.data 109 = 0 ∧ byteArrayReadU32 d.data 72 = 0 ∧
     byteArrayReadU32 d.data 129 = 0 ∧ byteArrayReadPubkey d.data 0 = kMint) := by
  refine ⟨⟨?_, Or.inr ⟨size_patchFieldList 170 _, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, Or.inr ⟨size_patchFieldList 170 _, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp only [mkSelfAuthAta170, mkDstAta170, ChainAcct.splAmount, byteArrayReadPubkey,
    byteArrayReadU64, byteArrayReadU32, byteArrayReadU16, byteArrayRead_patchFieldList]
  all_goals decide

private theorem mint_facts (own : Pubkey) :
    let m := mkMintAcct own
    m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧ byteArrayRead m.data 44 = 6 ∧
    byteArrayReadU32 m.data 0 = 0 ∧ byteArrayReadU32 m.data 46 = 0 := by
  refine ⟨size_patchFieldList 82 _, ?_, ?_, ?_, ?_⟩
  all_goals simp only [mkMintAcct, byteArrayReadU32, byteArrayRead_patchFieldList]
  all_goals decide

private theorem prog_facts :
    let cfg := mkConfigAcct 100 42
    let ldg := mkLedgerAcct 200
    (cfg.data.size = 24 ∧ byteArrayReadU64 cfg.data 0 = CONFIG_MAGIC ∧
     byteArrayReadU64 cfg.data 8 = 100 ∧ byteArrayReadU64 cfg.data 16 = 42) ∧
    (ldg.data.size = 24 ∧ byteArrayReadU64 ldg.data 0 = LEDGER_MAGIC ∧
     byteArrayReadU64 ldg.data 8 = 200) := by
  refine ⟨⟨size_patchFieldList 24 _, ?_, ?_, ?_⟩, ⟨size_patchFieldList 24 _, ?_, ?_⟩⟩
  all_goals simp only [mkConfigAcct, mkLedgerAcct, byteArrayReadU64, byteArrayReadU32,
    byteArrayRead_patchFieldList]
  all_goals decide

private theorem patch64_ata170_of_layout (a : ChainAcct) (v : UInt64)
    (hSz : a.data.size = 170) (hLay : ChainAcct2022Layout a) :
    let d := patch a.data 64 (u64ToLeBytes v)
    byteArrayReadU64 d 64 = v ∧ d.size = 170 ∧
    byteArrayRead d 165 = 2 ∧ byteArrayReadU16 d 166 = 7 ∧ byteArrayReadU16 d 168 = 0 := by
  rcases hLay with h165 | ⟨_, h2, h7, h0⟩
  · omega
  · have hRdOut : ∀ j, 165 ≤ j → j < 170 →
        byteArrayRead (patch a.data 64 (u64ToLeBytes v)) j = byteArrayRead a.data j := fun j hLo hHi => by
      rw [patch_byte (by omega)]
      have hNone : (u64ToLeBytes v)[j - 64]? = none := List.getElem?_eq_none (by
        simp only [u64ToLeBytes, List.length_cons, List.length_nil]
        omega)
      simp only [show 64 ≤ j by omega, ↓reduceIte, hNone, Option.getD_none, byteArrayRead,
        show j < a.data.size by omega, ↓reduceDIte]
    refine ⟨Contract.byteArrayReadU64_patch_u64 (by omega), by rw [patch_size, hSz],
      by rw [hRdOut 165 (by omega) (by omega), h2], ?_, ?_⟩
    · simp only [byteArrayReadU16, hRdOut 166 (by omega) (by omega), hRdOut 167 (by omega) (by omega)]
      exact h7
    · simp only [byteArrayReadU16, hRdOut 168 (by omega) (by omega), hRdOut 169 (by omega) (by omega)]
      exact h0

private theorem pair_ix_args :
    byteArrayReadU64 (u64PairIx 25 PDA_BUMP.toUInt64) 0 = 25 ∧
    byteArrayReadU64 (u64PairIx 25 PDA_BUMP.toUInt64) 8 = PDA_BUMP.toUInt64 := by
  refine ⟨?_, ?_⟩
  all_goals simp only [u64PairIx, byteArrayReadU64, byteArrayReadU32, byteArrayRead]
  all_goals decide

private theorem payoutRead_eval_ok {ι : Type} (cIdx lIdx : ι) (x : Query.Inputs ι)
    (hCfg : x.acct cIdx = mkConfigAcct 100 42) (hLdg : x.acct lIdx = mkLedgerAcct 200)
    (hIx : x.ix = u64PairIx 25 PDA_BUMP.toUInt64) :
    (mkPayoutRead cIdx lIdx).eval x = .ok (100, 200, 25, PDA_BUMP) := by
  have hPf := prog_facts
  have h0 : byteArrayReadU64 (x.acct cIdx).data 0 = CONFIG_MAGIC := hCfg ▸ hPf.1.2.1
  have h1 : byteArrayReadU64 (x.acct cIdx).data 8 = 100 := hCfg ▸ hPf.1.2.2.1
  have h2 : byteArrayReadU64 (x.acct lIdx).data 0 = LEDGER_MAGIC := hLdg ▸ hPf.2.2.1
  have h3 : byteArrayReadU64 (x.acct lIdx).data 8 = 200 := hLdg ▸ hPf.2.2.2
  have h4 : byteArrayReadU64 x.ix 0 = 25 := hIx ▸ pair_ix_args.1
  have h5 : byteArrayReadU64 x.ix 8 = PDA_BUMP.toUInt64 := hIx ▸ pair_ix_args.2
  unfold mkPayoutRead
  dsimp only [Bind.bind, Query.bind, Query.word, Query.arg, Query.check, Pure.pure, Query.pure]
  simp only [Except.bind, show (0 : UInt64).toNat = 0 from rfl, show (8 : UInt64).toNat = 8 from rfl,
    h0, h1, h2, h3, h4, h5]
  rfl

private theorem payoutCompute_eval_ok (slot : UInt64) :
    (payoutCompute (100, 200, 25, PDA_BUMP) slot).eval = .ok (75, 225) := rfl

private theorem guard42_eval_ok {ι : Type} (cIdx : ι) (x : Query.Inputs ι)
    (hCfg : x.acct cIdx = mkConfigAcct 100 42) (slot : UInt64) :
    (do
      let lastSlot ← Query.word (l := 16) cIdx 16
      Query.check (lastSlot == slot) (Err.custom 9) : Query ι 16 Unit).eval x =
    if (42 : UInt64) == slot then .ok () else .error (Err.custom 9) := by
  change (if (byteArrayReadU64 (x.acct cIdx).data 16 == slot) = true then
      Except.ok () else Except.error (Err.custom 9)) = _
  rw [hCfg, prog_facts.1.2.2.2]

private theorem v1SelfAuth_pre_of {ι : Type}
    (spl : SplTransferCall ι (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64))
    (x : Query.Inputs ι) {cfg : ι} (hAuth : spl.auth = .pda spl.src PDA_TAG cfg (fun v => v.2.2.2))
    (hDec : spl.decimals (100, 200, 25, PDA_BUMP) = 6)
    (hTok : x.key spl.tokProg = splTokenProgId) (hSrcK : x.key spl.src = kPda)
    (hMintK : x.key spl.mint = kMint) (hCfgK : x.key cfg = kConfig)
    (hSrcA : x.acct spl.src = mkSelfAuthTok165 1000)
    (hDstA : x.acct spl.dst = mkDstTok165 50)
    (hMintA : x.acct spl.mint = mkMintAcct splTokenProgId) :
    SplChainPreV1SelfAuth spl x (100, 200, 25, PDA_BUMP) kPid := by
  have mf := mint_facts splTokenProgId
  have sf := tok165_selfAuth_facts.1
  have df := tok165_selfAuth_facts.2
  refine ⟨hTok, hSrcA ▸ rfl, hDstA ▸ rfl, hMintA ▸ rfl,
    hSrcA ▸ size_patchFieldList 165 _, hDstA ▸ size_patchFieldList 165 _,
    hMintA ▸ mf.1, hMintA ▸ mf.2.1, hDec ▸ hMintA ▸ mf.2.2.1,
    hSrcA ▸ sf.2.1, hDstA ▸ df.2.1, hSrcA ▸ sf.2.2.1, hDstA ▸ df.2.2.1,
    hMintK ▸ hSrcA ▸ sf.2.2.2.2.2.1, hMintK ▸ hDstA ▸ df.2.2.2,
    hSrcK ▸ hSrcA ▸ sf.2.2.2.2.2.2, ?_, hSrcA ▸ rfl, hDstA ▸ rfl, ?_⟩
  · intro _
    rw [hSrcA, hSrcK, sf.2.2.2.2.1]
    decide
  · rw [hAuth]
    dsimp only
    rw [hCfgK, hSrcK]
    exact pda_valid

private theorem sat_prog24 {ι : Type} {x : Query.Inputs ι} {k : ι} {a : ChainAcct}
    (hWr : x.writable k = true) (hEq : x.acct k = a) (hOwn : a.owner = x.pid) (hSz : a.data.size = 24)
    (hLam : a.lamports ≠ 0) :
    (configSpec (ι := ι)).Sat x k :=
  AccountSpec.Sat.mk (fun _ => hWr) (fun h => Bool.noConfusion h) (by
      change (x.acct k).owner = x.pid
      rw [hEq]
      exact hOwn)
    (fun _ => by
      change (24 : UInt64) ≤ UInt64.ofNat (x.acct k).data.size
      rw [hEq, hSz]
      decide)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ => hEq ▸ hLam)

private theorem ok_of_succeeded {r : SvmStep Unit} (h : Contract.succeeded r = true) :
    ∃ post, r = .ok () post := by
  cases r with
  | ok u post =>
    cases u
    exact ⟨post, rfl⟩
  | err _ _ => exact Bool.noConfusion h

private def expectedContract (db : AccountDb) : Contract :=
  let loc := Query.CpiUpdate2.localContract kConfig kLedger
    (.ok ((100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)]))
  Contract.seq loc (Contract.splTransfer (loc.apply db) kPda kDst 25)

private theorem payoutV1_commit_eq (x : Query.Inputs PayoutAcc) (c : Chain) (s : Scope)
    (hK0 : x.key .config = kConfig) (hK1 : x.key .ledger = kLedger)
    (hKS : x.key .vault = kPda) (hKD : x.key .dst = kDst)
    (hEv : payoutV1GenericHandler.eval x 42 = .ok ((100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)])) :
    (payoutV1GenericHandler.model x 42 c.acctOrEmpty).commit s c =
    (expectedContract c.acctOrEmpty).commit s c := by
  unfold VerifiedCpiEffectHandler.model VerifiedCpiHandler2.splModel VerifiedCpiHandler2.cpiModel
    VerifiedCpiHandler2.splBody VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
    VerifiedCpiHandler.ofExcept VerifiedCpiHandler2.eval expectedContract
  have hEv2 : payoutV1GenericHandler.toCpiUpdate2.eval x 42 =
      .ok ((100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)]) := hEv
  simp only [VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiEffectHandler.toCpiHandler,
    VerifiedCpiHandler2.toCpiUpdate2, payoutV1GenericHandler, mkPayoutHandler,
    SplTransferCall.contract, payoutSpl] at hEv2 ⊢
  rw [hEv2, hK0, hK1, hKS, hKD]
  funext k
  rfl

private theorem clock22_commit_eq (x : Query.Inputs (Fin 6)) (c : Chain) (s : Scope)
    (hK0 : x.key 0 = kConfig) (hK1 : x.key 1 = kLedger)
    (hKS : x.key 3 = kPda) (hKD : x.key 5 = kDst)
    (hG : (withdrawClockHandler.guard 42).eval x = .ok ())
    (hEv : withdrawClockHandler.base.eval x 42 =
      .ok ((100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)])) :
    (withdrawClockHandler.model x 42 c.acctOrEmpty).commit s c =
    (expectedContract c.acctOrEmpty).commit s c := by
  unfold VerifiedCpiClockHandler.model guardContract VerifiedCpiEffectHandler.model
    VerifiedCpiHandler2.cpiModel VerifiedCpiHandler.ofExcept VerifiedCpiEffectHandler.localModel
    VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel expectedContract
  rw [hG]
  have hEv2 : withdrawClockHandler.base.toCpiUpdate2.eval x 42 =
      .ok ((100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)]) := hEv
  simp only [Except.isOk, Except.toBool, VerifiedCpiEffectHandler.eval, VerifiedCpiHandler2.eval,
    VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiEffectHandler.toCpiHandler,
    VerifiedCpiHandler2.toCpiUpdate2, withdrawClockHandler, mkPayoutHandler,
    VerifiedCpiEffectHandler.withPreReadClock, SplTransferCall.contract, clockSpl] at hEv2 ⊢
  rw [hEv2, hK0, hK1, hKS, hKD]
  funext k
  rfl

private theorem expected_apply_at (db : AccountDb) :
    ((expectedContract db).apply db kPda =
      { db kPda with data := patch (db kPda).data 64 (u64ToLeBytes ((db kPda).splAmount - 25)) }) ∧
    ((expectedContract db).apply db kDst =
      { db kDst with data := patch (db kDst).data 64 (u64ToLeBytes ((db kDst).splAmount + 25)) }) ∧
    ((expectedContract db).apply db kConfig =
      { db kConfig with data := patch (db kConfig).data 8 (u64ToLeBytes 75) }) ∧
    ((expectedContract db).apply db kLedger =
      { db kLedger with data := patch (db kLedger).data 8 (u64ToLeBytes 225) }) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [expectedContract, Query.CpiUpdate2.localContract, Contract.apply,
      Contract.words, Contract.splTransfer, ↓reduceIte]
    rfl

/-! ### 4. Witness 1: `ι`-Generic (`PayoutAcc`) Self-Authority SPL v1 165B + Non-Matching Delegate -/

private theorem setupV1_ok :
    LocalTxSetup chainV1 metasV1 [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid :=
  mkLocalSetup6 (szMax 165 (size_patchFieldList 165 _)) (szMax 165 (size_patchFieldList 165 _))
    (ixPair_le_pkt 25 PDA_BUMP.toUInt64) (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

private theorem mkPayoutHandler_eval_ok {ι : Type} (cIdx lIdx : ι)
    (eff : CpiEffect ι (UInt64 × UInt64 × UInt64 × UInt8) (UInt64 × UInt64))
    (x : Query.Inputs ι) (slot : UInt64)
    (hPid : x.pid = kPid) (hIx : x.ix = u64PairIx 25 PDA_BUMP.toUInt64)
    (hCfg : x.acct cIdx = mkConfigAcct 100 42) (hLdg : x.acct lIdx = mkLedgerAcct 200)
    (hWr0 : x.writable cIdx = true) (hWr1 : x.writable lIdx = true) :
    (mkPayoutHandler cIdx lIdx eff).eval x slot =
    .ok ((100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)]) := by
  have hPf := prog_facts
  refine ((mkPayoutHandler cIdx lIdx eff).toCpiUpdate2.eval_ok x slot _ _ _ _).mpr
    ⟨hIx ▸ ixPair_ge_16 25 PDA_BUMP.toUInt64, ?_, payoutCompute_eval_ok slot, rfl, rfl⟩
  dsimp only [mkPayoutHandler, VerifiedCpiEffectHandler.toCpiUpdate2,
    VerifiedCpiEffectHandler.toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2]
  refine (guardedRead_eval_ok_iff ..).mpr ⟨?_, (fun _ hp => nomatch hp),
    payoutRead_eval_ok cIdx lIdx x hCfg hLdg hIx⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact sat_prog24 hWr0 hCfg hPid.symm hPf.1.1 (by decide)
  · exact sat_prog24 hWr1 hLdg hPid.symm hPf.2.1 (by decide)

private theorem payoutV1_eval_ok (c : Chain) (ms : List TxAccMeta)
    (idx : PayoutAcc → Fin ms.length)
    (hCfg : (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid idx).acct .config = mkConfigAcct 100 42)
    (hLdg : (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid idx).acct .ledger = mkLedgerAcct 200)
    (hWr0 : metaIsWritable ms ((Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid idx).key .config) = true)
    (hWr1 : metaIsWritable ms ((Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid idx).key .ledger) = true) :
    payoutV1GenericHandler.eval
      (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid idx) 42 =
    .ok ((100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)]) :=
  mkPayoutHandler_eval_ok PayoutAcc.config PayoutAcc.ledger (.splTransfer payoutSpl) _ 42 rfl rfl hCfg hLdg hWr0 hWr1

/-- Concrete serialized execution witness for `verifiedCpiEffect_spl_selfAuth_iff` over custom
    non-`Fin n` index type `PayoutAcc`, self-authority `auth = src = kPda`, AND third-party
    delegate `delOpt = 1, delegate = kOther ≠ kPda` (proving `srcNoDel` is genuinely gone!). -/
theorem exec_selfAuth_v1_generic_ok :
    let ix := u64PairIx 25 PDA_BUMP.toUInt64
    let st := serializeTx chainV1 metasV1 [] ix kPid
    let b := setupV1_ok.slots
    let r := payoutV1GenericHandler.toCpiUpdate2.run (pure 42) (Query.slotCursor b payoutIdx) st
    let cPost := commitStep chainV1 ⟨kPid, metasV1, []⟩ r
    (∃ post, r = .ok () post) ∧
    (cPost.acctOrEmpty kPda).splAmount = 975 ∧
    (cPost.acctOrEmpty kDst).splAmount = 75 ∧
    byteArrayReadU64 (cPost.acctOrEmpty kConfig).data 8 = 75 ∧
    byteArrayReadU64 (cPost.acctOrEmpty kLedger).data 8 = 225 := by
  let ix := u64PairIx 25 PDA_BUMP.toUInt64
  let b := setupV1_ok.slots
  let st := serializeTx chainV1 metasV1 [] ix kPid
  have hNd : ∀ j : PayoutAcc, b.nonDup (payoutIdx j) = true := fun j =>
    setupV1_ok.nonDup (payoutIdx j)
  have hEv := payoutV1_eval_ok chainV1 metasV1 payoutIdx rfl rfl rfl rfl
  have hChain : ∀ v res fs₁ fs₂,
      payoutV1GenericHandler.eval (Query.inputs chainV1 metasV1 [] ix kPid payoutIdx) 42 = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1SelfAuth payoutSpl (Query.inputs chainV1 metasV1 [] ix kPid payoutIdx) v kPid := by
    intro v res fs₁ fs₂ hEq
    change payoutV1GenericHandler.eval
      (Query.inputs chainV1 metasV1 [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid payoutIdx) 42 = _ at hEq
    rw [hEv] at hEq
    cases hEq
    exact v1SelfAuth_pre_of payoutSpl _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hIff := verifiedCpiEffect_spl_selfAuth_iff (pda := pdaRel) payoutV1GenericHandler payoutSpl
    rfl rfl payoutV1Generic_safeDistinct payoutV1Generic_bounded b payoutIdx (st := st) rfl 42
    (constClock_exec 42 st) rfl (Or.inl rfl) rfl rfl rfl (by decide) rfl
    (fun hm => nomatch hm)
    (show payoutSpl.auth.minStack + 1 ≤ STACK_MEM_HI.toNat by decide)
    (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide)
    hNd (fin_ne (by decide))
    (by
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact fin_ne (by decide)
        · exact fin_ne (by decide)
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl
        exact fin_ne (by decide))
    (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
    (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
    (fun v _ hD => ⟨v.2.2.2, hD⟩) trivial hChain
  have hP : SplModelPred payoutV1GenericHandler.toCpiHandler payoutSpl
      (Query.inputs chainV1 metasV1 [] ix kPid payoutIdx) 42 ⟨kPid, metasV1, []⟩ pdaRel :=
    ⟨(100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)], hEv, rfl, rfl,
      Or.inr ⟨PDA_BUMP, pda_valid.1⟩,
      by
        change (25 : UInt64) ≤ (mkSelfAuthTok165 1000).splAmount
        rw [tok165_selfAuth_facts.1.1]
        decide,
      by
        change (mkDstTok165 50).splAmount.toNat + (25 : UInt64).toNat < 2 ^ 64
        rw [tok165_selfAuth_facts.2.1]
        decide⟩
  have hOk := ok_of_succeeded (hIff.1.mpr hP)
  have hCom := (hIff.2.2.2 hP).trans
    (payoutV1_commit_eq _ chainV1 ⟨kPid, metasV1, []⟩ rfl rfl rfl rfl hEv)
  have hApp := expected_apply_at chainV1.acctOrEmpty
  refine ⟨hOk, ?_, ?_, ?_, ?_⟩
  · unfold Chain.acctOrEmpty
    rw [congrFun hCom kPda, Contract.commit, hApp.1]
    simp only [show metaIsWritable metasV1 kPda = true from rfl, ↓reduceIte,
      show (chainV1.acctOrEmpty kPda) = mkSelfAuthTok165 1000 from rfl,
      show ((mkSelfAuthTok165 1000).lamports == 0) = false by decide]
    change byteArrayReadU64 (patch (mkSelfAuthTok165 1000).data 64
      (u64ToLeBytes ((mkSelfAuthTok165 1000).splAmount - 25))) 64 = 975
    rw [tok165_selfAuth_facts.1.1]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [mkSelfAuthTok165, size_patchFieldList 165 _]
      decide)
  · unfold Chain.acctOrEmpty
    rw [congrFun hCom kDst, Contract.commit, hApp.2.1]
    simp only [show metaIsWritable metasV1 kDst = true from rfl, ↓reduceIte,
      show (chainV1.acctOrEmpty kDst) = mkDstTok165 50 from rfl,
      show ((mkDstTok165 50).lamports == 0) = false by decide]
    change byteArrayReadU64 (patch (mkDstTok165 50).data 64
      (u64ToLeBytes ((mkDstTok165 50).splAmount + 25))) 64 = 75
    rw [tok165_selfAuth_facts.2.1]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [mkDstTok165, size_patchFieldList 165 _]
      decide)
  · unfold Chain.acctOrEmpty
    rw [congrFun hCom kConfig, Contract.commit, hApp.2.2.1]
    simp only [show metaIsWritable metasV1 kConfig = true from rfl, ↓reduceIte,
      show (chainV1.acctOrEmpty kConfig) = mkConfigAcct 100 42 from rfl,
      show ((mkConfigAcct 100 42).lamports == 0) = false by decide]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [mkConfigAcct, size_patchFieldList 24 _]
      decide)
  · unfold Chain.acctOrEmpty
    rw [congrFun hCom kLedger, Contract.commit, hApp.2.2.2]
    simp only [show metaIsWritable metasV1 kLedger = true from rfl, ↓reduceIte,
      show (chainV1.acctOrEmpty kLedger) = mkLedgerAcct 200 from rfl,
      show ((mkLedgerAcct 200).lamports == 0) = false by decide]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [mkLedgerAcct, size_patchFieldList 24 _]
      decide)

/-! ### 5. Witness 2 & 3: `VerifiedCpiClockHandler` Dynamic SPL v1 ∨ Token-2022 170B ATA `iff` -/

private theorem clock_eval_ok (c : Chain) (ms : List TxAccMeta) (hLen : 6 ≤ ms.length)
    (slot : UInt64) (hCfg : (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid
      (prefixIndex 6 hLen)).acct 0 = mkConfigAcct 100 42)
    (hLdg : (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid
      (prefixIndex 6 hLen)).acct 1 = mkLedgerAcct 200)
    (hWr0 : metaIsWritable ms (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid
      (prefixIndex 6 hLen) |>.key 0) = true)
    (hWr1 : metaIsWritable ms (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid
      (prefixIndex 6 hLen) |>.key 1) = true) :
    withdrawClockHandler.base.eval (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid
      (prefixIndex 6 hLen)) slot = .ok ((100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)]) :=
  mkPayoutHandler_eval_ok (0 : Fin 6) 1 (.splTransfer2022 clockSpl false) _ slot rfl rfl hCfg hLdg hWr0 hWr1

private theorem clock_spl_idx_nodup4 :
    ([clockSpl.tokProg, clockSpl.src, clockSpl.mint, clockSpl.dst] : List (Fin 6)).Nodup := by
  dsimp only [clockSpl]
  decide

private theorem clock_spl_iff_prefix {c : Chain} {ms : List TxAccMeta}
    (S : StrictInput.Prefix 6 c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid) (slot : UInt64)
    (hLen : 6 ≤ ms.length)
    (hKey0 : (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid (prefixIndex 6 hLen)).key 0 = kConfig)
    (hChain : ∀ v res fs₁ fs₂,
      withdrawClockHandler.base.eval
        (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid (prefixIndex 6 hLen)) slot =
          .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth clockSpl false
        (Query.inputs c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid (prefixIndex 6 hLen)) v kPid) :
    let ix := u64PairIx 25 PDA_BUMP.toUInt64
    let st := serializeTxWithCpi c ms [] ix kPid token2022CpiHandler
    let idx := prefixIndex 6 hLen
    let x := Query.inputs c ms [] ix kPid idx
    let s : Scope := ⟨kPid, ms, []⟩
    let r := withdrawClockHandler.entry (pure slot) Err.invalidAccountData ACC_MEM_LO st
    let P := SplClockModelPred withdrawClockHandler clockSpl x slot s pdaRel
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (withdrawClockHandler.model x slot c.acctOrEmpty).commit s c) := by
  exact verifiedCpiClock_splDyn_selfAuth_prefix_iff (pda := pdaRel) withdrawClockHandler clockSpl
    false rfl rfl withdrawClock_safeDistinct withdrawClock_bounded S
    (st := serializeTxWithCpi c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid token2022CpiHandler)
    rfl Err.invalidAccountData slot hLen
    (constClock_exec slot (serializeTxWithCpi c ms [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid token2022CpiHandler))
    rfl rfl rfl rfl (Nat.zero_le _) rfl (fun hm => nomatch hm) (fun hm => nomatch hm)
    (show clockSpl.auth.minStack + 1 ≤ STACK_MEM_HI.toNat by decide)
    (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide)
    (show (0 : Fin 6) ≠ 1 by decide) clock_spl_idx_nodup4
    (show (3 : Fin 6) ≠ 0 by decide) (show (3 : Fin 6) ≠ 1 by decide)
    (show (5 : Fin 6) ≠ 0 by decide) (show (5 : Fin 6) ≠ 1 by decide)
    (show (4 : Fin 6) ≠ 0 by decide) (show (4 : Fin 6) ≠ 1 by decide)
    (fun v _ hD => ⟨v.2.2.2, hKey0 ▸ hD⟩) trivial hChain

/-- Concrete serialized execution witness for `verifiedCpiClock_splDyn_selfAuth_prefix_iff` on
    **Token-2022 170B `ImmutableOwner` ATA** (`auth = src = kPda`, third-party delegate `kOther`),
    proving exact balance updates AND preservation of ALL 5 TLV bytes `[2, 7, 0, 0, 0]` on BOTH
    `vault` and `dst` of ACTUAL `(commitStep c s r).accts`! -/
theorem exec_clock_selfAuth_t22_ata170_ok :
    let ix := u64PairIx 25 PDA_BUMP.toUInt64
    let st := serializeTxWithCpi chain22 metas22 [] ix kPid token2022CpiHandler
    let r := withdrawClockHandler.entry (pure 42) Err.invalidAccountData ACC_MEM_LO st
    let cPost := commitStep chain22 ⟨kPid, metas22, []⟩ r
    (∃ post, r = .ok () post) ∧
    (cPost.acctOrEmpty kPda).splAmount = 975 ∧ (cPost.acctOrEmpty kPda).data.size = 170 ∧
    byteArrayRead (cPost.acctOrEmpty kPda).data 165 = 2 ∧
    byteArrayReadU16 (cPost.acctOrEmpty kPda).data 166 = 7 ∧
    byteArrayReadU16 (cPost.acctOrEmpty kPda).data 168 = 0 ∧
    (cPost.acctOrEmpty kDst).splAmount = 75 ∧ (cPost.acctOrEmpty kDst).data.size = 170 ∧
    byteArrayRead (cPost.acctOrEmpty kDst).data 165 = 2 ∧
    byteArrayReadU16 (cPost.acctOrEmpty kDst).data 166 = 7 ∧
    byteArrayReadU16 (cPost.acctOrEmpty kDst).data 168 = 0 := by
  let ix := u64PairIx 25 PDA_BUMP.toUInt64
  let hSetup : LocalTxSetup chain22 metas22 [] ix kPid :=
    mkLocalSetup6 (szMax 170 (size_patchFieldList 170 _)) (szMax 170 (size_patchFieldList 170 _))
      (ixPair_le_pkt 25 PDA_BUMP.toUInt64) (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
  let S : StrictInput.Prefix 6 chain22 metas22 [] ix kPid := StrictInput.Prefix.ofLocal 6 hSetup
  let st := serializeTxWithCpi chain22 metas22 [] ix kPid token2022CpiHandler
  have hEv := clock_eval_ok chain22 metas22 (by decide) 42 rfl rfl rfl rfl
  have hGuard : (withdrawClockHandler.guard 42).eval
      (Query.inputs chain22 metas22 [] ix kPid (prefixIndex 6 (by decide))) = .ok () :=
    guard42_eval_ok 0 _ rfl 42
  have hChain : ∀ v res fs₁ fs₂,
      withdrawClockHandler.base.eval (Query.inputs chain22 metas22 [] ix kPid (prefixIndex 6 (by decide))) 42 =
        .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth clockSpl false
        (Query.inputs chain22 metas22 [] ix kPid (prefixIndex 6 (by decide))) v kPid := by
    intro v res fs₁ fs₂ hEq
    change withdrawClockHandler.base.eval
      (Query.inputs chain22 metas22 [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid (prefixIndex 6 (by decide))) 42 = _ at hEq
    rw [hEv] at hEq
    cases hEq
    have mf := mint_facts splToken2022ProgId
    have sf := ata170_selfAuth_facts.1
    have df := ata170_selfAuth_facts.2
    exact Or.inr ⟨rfl, rfl, rfl, rfl, sf.2.1, df.2.1, mf.1, mf.2.1, mf.2.2.1, Or.inl mf.2.2.2.1,
      Or.inl mf.2.2.2.2, sf.2.2.1, df.2.2.1, sf.2.2.2.1, df.2.2.2.1, Or.inr sf.2.2.2.2.1,
      fun _ => by
        change byteArrayReadPubkey (mkSelfAuthAta170 1000).data 76 ≠ kPda
        rw [sf.2.2.2.2.2.1]
        decide, Or.inl df.2.2.2.2.1, Or.inl sf.2.2.2.2.2.2.1,
      Or.inl df.2.2.2.2.2.1, sf.2.2.2.2.2.2.2.1, df.2.2.2.2.2.2, sf.2.2.2.2.2.2.2.2, rfl, rfl, pda_valid⟩
  have hIff := clock_spl_iff_prefix S 42 (by decide) rfl hChain
  have hP : SplClockModelPred withdrawClockHandler clockSpl
      (Query.inputs chain22 metas22 [] ix kPid (prefixIndex 6 (by decide))) 42 ⟨kPid, metas22, []⟩ pdaRel :=
    ⟨hGuard, (100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)], hEv, rfl, rfl,
      Or.inr ⟨PDA_BUMP, pda_valid.1⟩,
      by
        change (25 : UInt64) ≤ (mkSelfAuthAta170 1000).splAmount
        rw [ata170_selfAuth_facts.1.1]
        decide,
      by
        change (mkDstAta170 50).splAmount.toNat + (25 : UInt64).toNat < 2 ^ 64
        rw [ata170_selfAuth_facts.2.1]
        decide⟩
  have hOk := ok_of_succeeded (hIff.1.mpr hP)
  have hCom := (hIff.2.2.2 hP).trans
    (clock22_commit_eq _ chain22 ⟨kPid, metas22, []⟩ rfl rfl rfl rfl hGuard hEv)
  have hApp := expected_apply_at chain22.acctOrEmpty
  have hSrcTlv := patch64_ata170_of_layout (mkSelfAuthAta170 1000) 975
    (size_patchFieldList 170 _) ata170_selfAuth_facts.1.2.1
  have hDstTlv := patch64_ata170_of_layout (mkDstAta170 50) 75
    (size_patchFieldList 170 _) ata170_selfAuth_facts.2.2.1
  have hPostSrc : (commitStep chain22 ⟨kPid, metas22, []⟩
      (withdrawClockHandler.entry (pure 42) Err.invalidAccountData ACC_MEM_LO st)).acctOrEmpty kPda =
      { mkSelfAuthAta170 1000 with data := patch (mkSelfAuthAta170 1000).data 64 (u64ToLeBytes 975) } := by
    unfold Chain.acctOrEmpty
    rw [congrFun hCom kPda, Contract.commit, hApp.1]
    simp only [show metaIsWritable metas22 kPda = true from rfl, ↓reduceIte,
      show (chain22.acctOrEmpty kPda) = mkSelfAuthAta170 1000 from rfl,
      show ((mkSelfAuthAta170 1000).lamports == 0) = false by decide,
      show (mkSelfAuthAta170 1000).splAmount - 25 = 975 by
        rw [ata170_selfAuth_facts.1.1]
        decide]
    rfl
  have hPostDst : (commitStep chain22 ⟨kPid, metas22, []⟩
      (withdrawClockHandler.entry (pure 42) Err.invalidAccountData ACC_MEM_LO st)).acctOrEmpty kDst =
      { mkDstAta170 50 with data := patch (mkDstAta170 50).data 64 (u64ToLeBytes 75) } := by
    unfold Chain.acctOrEmpty
    rw [congrFun hCom kDst, Contract.commit, hApp.2.1]
    simp only [show metaIsWritable metas22 kDst = true from rfl, ↓reduceIte,
      show (chain22.acctOrEmpty kDst) = mkDstAta170 50 from rfl,
      show ((mkDstAta170 50).lamports == 0) = false by decide,
      show (mkDstAta170 50).splAmount + 25 = 75 by
        rw [ata170_selfAuth_facts.2.1]
        decide]
    rfl
  exact ⟨hOk, hPostSrc ▸ hSrcTlv.1, hPostSrc ▸ hSrcTlv.2.1, hPostSrc ▸ hSrcTlv.2.2.1,
    hPostSrc ▸ hSrcTlv.2.2.2.1, hPostSrc ▸ hSrcTlv.2.2.2.2,
    hPostDst ▸ hDstTlv.1, hPostDst ▸ hDstTlv.2.1, hPostDst ▸ hDstTlv.2.2.1,
    hPostDst ▸ hDstTlv.2.2.2.1, hPostDst ▸ hDstTlv.2.2.2.2⟩

/-- Concrete serialized execution witness for the EXACT SAME `withdrawClockHandler` dynamically
    dispatched to **classic SPL Token v1 165B** (`tokProg = splTokenProgId`, `auth = src = kPda`,
    third-party delegate `kOther`), PLUS stale clock (`slot = 43 ≠ 42`) rollback! -/
theorem exec_clock_selfAuth_v1_and_stale_clock :
    let ix := u64PairIx 25 PDA_BUMP.toUInt64
    let st := serializeTxWithCpi chainV1 metasV1 [] ix kPid token2022CpiHandler
    let rOk := withdrawClockHandler.entry (pure 42) Err.invalidAccountData ACC_MEM_LO st
    let rStale := withdrawClockHandler.entry (pure 43) Err.invalidAccountData ACC_MEM_LO st
    (Contract.succeeded rOk = true) ∧
    (Contract.succeeded rStale = false) ∧
    (commitStep chainV1 ⟨kPid, metasV1, []⟩ rStale).accts = chainV1.accts := by
  let ix := u64PairIx 25 PDA_BUMP.toUInt64
  let hSetup : LocalTxSetup chainV1 metasV1 [] ix kPid :=
    mkLocalSetup6 (szMax 165 (size_patchFieldList 165 _)) (szMax 165 (size_patchFieldList 165 _))
      (ixPair_le_pkt 25 PDA_BUMP.toUInt64) (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
  let S : StrictInput.Prefix 6 chainV1 metasV1 [] ix kPid := StrictInput.Prefix.ofLocal 6 hSetup
  let st := serializeTxWithCpi chainV1 metasV1 [] ix kPid token2022CpiHandler
  have hEv42 := clock_eval_ok chainV1 metasV1 (by decide) 42 rfl rfl rfl rfl
  have hChainOf : ∀ slot, ∀ v res fs₁ fs₂,
      withdrawClockHandler.base.eval (Query.inputs chainV1 metasV1 [] ix kPid (prefixIndex 6 (by decide))) slot =
        .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth clockSpl false
        (Query.inputs chainV1 metasV1 [] ix kPid (prefixIndex 6 (by decide))) v kPid := fun slot v res fs₁ fs₂ hEq => by
    change withdrawClockHandler.base.eval
      (Query.inputs chainV1 metasV1 [] (u64PairIx 25 PDA_BUMP.toUInt64) kPid
        (prefixIndex 6 (by decide))) slot = _ at hEq
    rw [clock_eval_ok chainV1 metasV1 (by decide) slot rfl rfl rfl rfl] at hEq
    cases hEq
    exact Or.inl ⟨v1SelfAuth_pre_of clockSpl _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      Or.inr (mint_facts splTokenProgId).2.2.2.2⟩
  have hIff42 := clock_spl_iff_prefix S 42 (by decide) rfl (hChainOf 42)
  have hIff43 := clock_spl_iff_prefix S 43 (by decide) rfl (hChainOf 43)
  have hGuard42 : (withdrawClockHandler.guard 42).eval
      (Query.inputs chainV1 metasV1 [] ix kPid (prefixIndex 6 (by decide))) = .ok () :=
    guard42_eval_ok 0 _ rfl 42
  have hGuard43 : (withdrawClockHandler.guard 43).eval
      (Query.inputs chainV1 metasV1 [] ix kPid (prefixIndex 6 (by decide))) = .error (Err.custom 9) :=
    guard42_eval_ok 0 _ rfl 43
  have hP42 : SplClockModelPred withdrawClockHandler clockSpl
      (Query.inputs chainV1 metasV1 [] ix kPid (prefixIndex 6 (by decide))) 42 ⟨kPid, metasV1, []⟩ pdaRel :=
    ⟨hGuard42, (100, 200, 25, PDA_BUMP), (75, 225), [(8, 75)], [(8, 225)], hEv42, rfl, rfl,
      Or.inr ⟨PDA_BUMP, pda_valid.1⟩,
      by
        change (25 : UInt64) ≤ (mkSelfAuthTok165 1000).splAmount
        rw [tok165_selfAuth_facts.1.1]
        decide,
      by
        change (mkDstTok165 50).splAmount.toNat + (25 : UInt64).toNat < 2 ^ 64
        rw [tok165_selfAuth_facts.2.1]
        decide⟩
  have hNotP43 : ¬ SplClockModelPred withdrawClockHandler clockSpl
      (Query.inputs chainV1 metasV1 [] ix kPid (prefixIndex 6 (by decide))) 43 ⟨kPid, metasV1, []⟩ pdaRel :=
    fun h => by
      have h1 := h.1
      rw [hGuard43] at h1
      cases h1
  exact ⟨hIff42.1.mpr hP42, hIff43.2.1.mpr hNotP43, hIff43.2.2.1 hNotP43⟩

end LeanSVM.Verify.DslSplSelfAuthTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSplSelfAuthTest."
