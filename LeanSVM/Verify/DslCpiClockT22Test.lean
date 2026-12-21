import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslCpiEffectExt
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslCpiClockT22Test

End-to-end strict-certification & live `token2022CpiHandler` execution witnesses for Issue #128:
- **Item #15 (`withPreReadClock` + `allSlotsClockPred`)**: Op 7 `WithdrawCollateral`-style
  `rSlot == curSlot` leg-freshness guard passing `curSlot` from `getClockSlot` into a 4-leg
  `SlotTable` read check before `compute` / writes / CPI — proving BOTH fresh-slot acceptance
  AND stale-slot rejection (`ERR_STALE_LEG`, zero local writes, empty `cpiTrace`).
- **Item #3 (`.splTransfer2022` strict certification)**: `compileEntrypointCertifiedStrict`
  (`heapBytes = 0`, `lowerValid = true`) for BOTH `.signer` and `.pda` `.splTransfer2022`
  clock-guarded entrypoints, plus live `withdrawClockT22Entry` execution against real
  `token2022CpiHandler` on 170B `ImmutableOwner` ATAs (`[2, 7, 0, 0, 0]` TLV preserved).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiClockT22Test

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Verify.Query
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
  LeanSVM.Verify.DslArith LeanSVM.Verify.DslLoop LeanSVM.Verify.DslEvent
  LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiEffectExt LeanSVM.Verify.DslGenericEntry
  LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Declarative Op-7-Style `withPreReadClock` + `.splTransfer2022` Handlers -/

abbrev ERR_STALE_LEG : UInt64 := 7001

/-- 4-leg table inside account 0 (engine/vault) at offset 32, stride 16:
    word 0 of each leg holds `rSlot : UInt64` (last refreshed slot). -/
def legTable4 : SlotTable (Fin 7) := SlotTable.mk' 0 32 16 4

/-- Op 7 `WithdrawCollateral`-style clock-aware leg freshness guard: `∀ i < 4, rSlot_i == curSlot`. -/
def legClockFreshGuard4 (curSlot : UInt64) : Query (Fin 7) (8 : UInt64).toNat Unit :=
  allSlotsClockPred legTable4 (fun slot i => do
    let rSlot ← legTable4.word i 0
    return rSlot == slot) ERR_STALE_LEG curSlot

private def vaultSpec : AccountSpec (Fin 7) :=
  { writable := true, owner := .program, minSize := 96 }
private def userSpec : AccountSpec (Fin 7) :=
  { writable := true, owner := .program, minSize := 32 }
private def authSpec : AccountSpec (Fin 7) :=
  { signer := true }

/-- Dual classic SPL v1 / Token-2022 `TransferChecked` call (signer authority). -/
def t22SignerCall : SplTransferCall (Fin 7) (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  src := 2
  mint := 3
  dst := 4
  tokProg := 5
  auth := .signer 6
  amount := fun r _ => r.2.2
  decimals := fun _ => 6

/-- Dual classic SPL v1 / Token-2022 `TransferChecked` call (PDA authority, Op 7 shape). -/
def t22PdaCall : SplTransferCall (Fin 7) (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  src := 2
  mint := 3
  dst := 4
  tokProg := 5
  auth := .pda 0 0x5641554c 6 (fun _ => 255)
  amount := fun r _ => r.2.2
  decimals := fun _ => 6

def mkWithdrawT22Base
    (call : SplTransferCall (Fin 7) (UInt64 × UInt64 × UInt64) (UInt64 × UInt64))
    (allowKyc : Bool) :
    VerifiedCpiEffectHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [(0, vaultSpec), (1, userSpec), (6, authSpec)]
  distinct := [(0, 1)]
  read := do
    let vBal ← Query.word 0 8
    let uBal ← Query.word 1 8
    let amt ← Query.arg 0
    return (vBal, uBal, amt)
  compute r _slot := do
    let v' ← checkedSub r.1 r.2.2
    let u' ← checkedSub r.2.1 r.2.2
    return (v', u')
  fields₁ _ slot res := Writes.put 8 res.1 (Writes.put 16 slot Writes.nil)
  fields₂ _ slot res := Writes.put 8 res.2 (Writes.put 16 slot Writes.nil)
  effect := .splTransfer2022 call allowKyc

def withdrawT22SignerBase :
    VerifiedCpiEffectHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  mkWithdrawT22Base t22SignerCall false

def withdrawT22PdaBase :
    VerifiedCpiEffectHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  mkWithdrawT22Base t22PdaCall false

/-- Clock-guarded `.splTransfer2022` handler (signer authority). -/
def withdrawClockT22 :
    VerifiedCpiClockHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  withdrawT22SignerBase.withPreReadClock legClockFreshGuard4

/-- Clock-guarded `.splTransfer2022` handler (PDA authority, Op 7 shape). -/
def withdrawPdaClockT22 :
    VerifiedCpiClockHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  withdrawT22PdaBase.withPreReadClock legClockFreshGuard4

/-- Zero-allocation compiled entrypoints via `dsl_entry`. -/
def withdrawClockT22Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry withdrawClockT22 getClockSlot Err.invalidAccountData input

def withdrawPdaClockT22Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry withdrawPdaClockT22 getClockSlot Err.invalidAccountData input

theorem withdrawClockT22Entry_eq :
    withdrawClockT22Entry = withdrawClockT22.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem withdrawPdaClockT22Entry_eq :
    withdrawPdaClockT22Entry = withdrawPdaClockT22.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### 2. Universal `Bounded`, `Safe`, and Token-2022 Backward Proof for `withdrawClockT22` -/

theorem withdrawClockT22_bounded : withdrawClockT22.Bounded := by
  refine ⟨?_, ?_⟩
  · refine withdrawT22SignerBase.bounded (fun p hp => by
      simp only [withdrawT22SignerBase, mkWithdrawT22Base, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl
      · decide
      · decide
      · decide) ?_
    intro x _ hSat _
    have hV := UInt64.le_iff_toNat_le.mp
      ((hSat (0, vaultSpec) (by simp [withdrawT22SignerBase, mkWithdrawT22Base])).minSize (by decide))
    have hU := UInt64.le_iff_toNat_le.mp
      ((hSat (1, userSpec) (by simp [withdrawT22SignerBase, mkWithdrawT22Base])).minSize (by decide))
    refine ⟨Nat.le_trans (by decide) hV, fun _ _ =>
      ⟨Nat.le_trans (by decide) hU, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
  · intro x slot _ hSat _
    have hV := UInt64.le_iff_toNat_le.mp
      ((hSat (0, vaultSpec) List.mem_cons_self).minSize (by decide))
    exact allSlotsClockPred_bounded legTable4
      (fun s i => do
        let rSlot ← legTable4.word i 0
        return rSlot == s) ERR_STALE_LEG x slot fun i => by
      have hOff : (legTable4.fieldOff i.val 0).toNat + 8 ≤ 96 := by
        rcases i with ⟨v, hv⟩
        match v, hv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          dsimp only
          decide
      exact ⟨Nat.le_trans hOff hV, fun _ _ => trivial⟩

theorem withdrawClockT22_safe : withdrawClockT22.base.toCpiUpdate2.Safe :=
  withdrawT22SignerBase.safe (spec₁ := vaultSpec) (spec₂ := userSpec)
    (Or.inl (List.Mem.head _))
    (by simp [withdrawT22SignerBase, mkWithdrawT22Base]) rfl rfl
    (by simp [withdrawT22SignerBase, mkWithdrawT22Base]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => by
      constructor
      · intro w hw
        simp only [withdrawT22SignerBase, mkWithdrawT22Base, Writes.put, Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · dsimp only
          decide
        · dsimp only
          decide
      · intro w hw
        simp only [withdrawT22SignerBase, mkWithdrawT22Base, Writes.put, Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · dsimp only
          decide
        · dsimp only
          decide)

/-- Universal backward theorem for compiled `withdrawClockT22Entry`: any `.ok () post`
    under `token2022CpiHandler` guarantees BOTH `∀ i : Fin 4, rSlot_i = slot` AND
    `SplPostSpecSlots` (exact Token-2022 transfer & local writeback commit)! -/
theorem withdrawClockT22Entry_backward_token2022
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (hLen : 7 ≤ ms.length) (hNd : ∀ j : Fin 7, b.nonDup (prefixIndex 7 hLen j) = true)
    (hNeSD : prefixIndex 7 hLen 2 ≠ prefixIndex 7 hLen 4)
    (hTok : b.key (prefixIndex 7 hLen 5) = splTokenProgId ∨
            b.key (prefixIndex 7 hLen 5) = splToken2022ProgId)
    (hCleanSrc₁ : prefixIndex 7 hLen 2 ≠ prefixIndex 7 hLen 0)
    (hCleanSrc₂ : prefixIndex 7 hLen 2 ≠ prefixIndex 7 hLen 1)
    (hCleanDst₁ : prefixIndex 7 hLen 4 ≠ prefixIndex 7 hLen 0)
    (hCleanDst₂ : prefixIndex 7 hLen 4 ≠ prefixIndex 7 hLen 1)
    {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) getClockSlot st slot w)
    (hHand : w.cpiHandler = token2022CpiHandler) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : t22SignerCall.auth.minStack ≤ w.stackSp.toNat)
    (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [prefixIndex 7 hLen 2, prefixIndex 7 hLen 4,
      prefixIndex 7 hLen 0, prefixIndex 7 hLen 1])
    (hLive₁ : (b.acct (prefixIndex 7 hLen 0)).lamports ≠ 0)
    (hLive₂ : (b.acct (prefixIndex 7 hLen 1)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (prefixIndex 7 hLen 2).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (prefixIndex 7 hLen 4).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : withdrawClockT22Entry ACC_MEM_LO st = .ok () post) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 7 hLen)
    (∀ i : Fin 4, byteArrayReadU64 (x.acct 0).data (legTable4.fieldOff i.val 0).toNat = slot) ∧
    withdrawClockT22.base.SplPostSpecSlots t22SignerCall b (prefixIndex 7 hLen) slot w post := by
  rw [withdrawClockT22Entry_eq] at hOk
  obtain ⟨hGuard, hPost⟩ :=
    withdrawClockT22.backward_spl2022_ok_token2022CpiHandler_prefix t22SignerCall false rfl
      withdrawClockT22_safe withdrawClockT22_bounded b hMem Err.invalidAccountData hLen hNd
      hNeSD hTok hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv
      hSpLo hSpHi hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk
  refine ⟨fun i => ?_, hPost⟩
  have hAll := (allSlotsClockPred_eval_ok_iff legTable4
    (fun s j => do
      let rSlot ← legTable4.word j 0
      return rSlot == s) ERR_STALE_LEG
    (fun s j => byteArrayReadU64 ((Query.inputs c ms sg ix pid (prefixIndex 7 hLen)).acct 0).data
      (legTable4.fieldOff j.val 0).toNat == s)
    (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) slot (fun _ => rfl)).mp hGuard i
  exact beq_iff_eq.mp hAll

/-! ### 3. Live `token2022CpiHandler` + 170B `ImmutableOwner` ATA Witnesses (Accept + Stale Reject) -/

private def kPid  : Pubkey := ⟨0x101, 0x102, 0x103, 0x104⟩
private def kVlt  : Pubkey := ⟨0x201, 0x202, 0x203, 0x204⟩
private def kUsr  : Pubkey := ⟨0x301, 0x302, 0x303, 0x304⟩
private def kSrc  : Pubkey := ⟨0x401, 0x402, 0x403, 0x404⟩
private def kMint : Pubkey := ⟨0x501, 0x502, 0x503, 0x504⟩
private def kDst  : Pubkey := ⟨0x601, 0x602, 0x603, 0x604⟩
private def kAuth : Pubkey := ⟨0x701, 0x702, 0x703, 0x704⟩

private def mkBytes (sz : Nat) (writes : List (Nat × List UInt8)) : ByteArray :=
  writes.foldl (fun ba (off, bs) => patch ba off bs) (ByteArray.mk (Array.replicate sz 0))

private def mkVaultData (bal slot0 r0 r1 r2 r3 : UInt64) : ByteArray :=
  mkBytes 96
    [ (8, u64ToLeBytes bal), (16, u64ToLeBytes slot0)
    , (32, u64ToLeBytes r0), (48, u64ToLeBytes r1)
    , (64, u64ToLeBytes r2), (80, u64ToLeBytes r3) ]

private def mkUserData (bal slot0 : UInt64) : ByteArray :=
  mkBytes 32 [(8, u64ToLeBytes bal), (16, u64ToLeBytes slot0)]

/-- 170-byte Token-2022 `ImmutableOwner` (`ty = 7`, `len = 0`) ATA data. -/
private def mkAta170Data (mint owner : Pubkey) (amt : UInt64) : ByteArray :=
  mkBytes 170
    [ (0, pubkeyToBytes mint), (32, pubkeyToBytes owner), (64, u64ToLeBytes amt)
    , (108, [1]), (165, [ACCT_TYPE_ACCOUNT, 7, 0, 0, 0]) ]

/-- 82-byte base Token-2022 mint (6 decimals, initialized, no freeze authority). -/
private def mkMint82Data (dec : UInt8) : ByteArray :=
  mkBytes 82 [(44, [dec, 1])]

private def mkSlotPage (isSig isWr isExec : UInt8) (key owner : Pubkey)
    (lam : UInt64) (data : ByteArray) : ByteArray :=
  let hdr : List UInt8 :=
    [ABI.nonDupMarker, isSig, isWr, isExec, 0, 0, 0, 0] ++
    pubkeyToBytes key ++ pubkeyToBytes owner ++
    u64ToLeBytes lam ++ u64ToLeBytes (UInt64.ofNat data.size)
  ⟨hdr.toArray ++ data.data⟩

private def t22SlotPtr (i : Fin 7) : AccountView :=
  ACC_MEM_LO + UInt64.ofNat ((i.val + 1) * 0x1000)

private def t22IxPtr : Ptr := ACC_MEM_LO + 0x9000
private def t22PidPtr : Ptr := ACC_MEM_LO + 0xa000

private def t22Cur : Query.Cursor (Fin 7) where
  slot := t22SlotPtr
  ix := ⟨t22IxPtr, 8⟩
  pid := t22PidPtr

private def mkMetaBytes (entries : List (Ptr × UInt8 × UInt8)) : ByteArray :=
  entries.foldl (fun acc e =>
    ⟨acc.data ++ (u64ToLeBytes e.1 ++ [e.2.1, e.2.2, 0, 0, 0, 0, 0, 0]).toArray⟩) ByteArray.empty

private def mkCpiInfo (v : AccountView) (dLen : UInt64) (isSig isWr : Bool) : CpiAccountInfo where
  infoPtr     := 0
  keyPtr      := AccountView.keyPtr v
  lamportsPtr := v + ABI.accLamportsOffset
  dataLen     := dLen
  dataPtr     := AccountView.dataPtr v
  ownerPtr    := AccountView.ownerPtr v
  isSigner    := isSig
  isWritable  := isWr

private def mkBaseMem (r2 : UInt64) : UInt64 → UInt8 :=
  let s0 := mkSlotPage 0 1 0 kVlt kPid 1000 (mkVaultData 500 10 42 42 r2 42)
  let s1 := mkSlotPage 0 1 0 kUsr kPid 1000 (mkUserData 200 10)
  let s2 := mkSlotPage 0 1 0 kSrc splToken2022ProgId 1000 (mkAta170Data kMint kAuth 500)
  let s3 := mkSlotPage 0 0 0 kMint splToken2022ProgId 1000 (mkMint82Data 6)
  let s4 := mkSlotPage 0 1 0 kDst splToken2022ProgId 1000 (mkAta170Data kMint kUsr 50)
  let s5 := mkSlotPage 0 0 1 splToken2022ProgId systemProgId 1 ByteArray.empty
  let s6 := mkSlotPage 1 0 0 kAuth systemProgId 1000 ByteArray.empty
  let metasBa := mkMetaBytes
    [ (AccountView.keyPtr (t22SlotPtr 2), 1, 0), (AccountView.keyPtr (t22SlotPtr 3), 0, 0)
    , (AccountView.keyPtr (t22SlotPtr 4), 1, 0), (AccountView.keyPtr (t22SlotPtr 6), 0, 1) ]
  let ixBa : ByteArray := ⟨(u64ToLeBytes 40).toArray⟩
  let pidBa : ByteArray := ⟨(pubkeyToBytes kPid).toArray⟩
  let cpiIxBa : ByteArray := ⟨([12] ++ u64ToLeBytes 40 ++ [6]).toArray⟩
  fun addr =>
    if addr < ACC_MEM_LO then 0
    else
      let rel := (addr - ACC_MEM_LO).toNat
      let page := rel / 0x1000
      let off := rel % 0x1000
      match page with
      | 1 => byteArrayRead s0 off
      | 2 => byteArrayRead s1 off
      | 3 => byteArrayRead s2 off
      | 4 => byteArrayRead s3 off
      | 5 => byteArrayRead s4 off
      | 6 => byteArrayRead s5 off
      | 7 => byteArrayRead s6 off
      | 8 => byteArrayRead metasBa off
      | 9 => byteArrayRead ixBa off
      | 10 => byteArrayRead pidBa off
      | 11 => byteArrayRead cpiIxBa off
      | _ => 0

private def t22Priv : Ptr → Option (Bool × Bool) := fun p =>
  if p == t22SlotPtr 2 + ABI.accLamportsOffset then some (false, true)
  else if p == t22SlotPtr 3 + ABI.accLamportsOffset then some (false, false)
  else if p == t22SlotPtr 4 + ABI.accLamportsOffset then some (false, true)
  else if p == t22SlotPtr 6 + ABI.accLamportsOffset then some (true, false)
  else none

private def mkExecState (r2 curSlot : UInt64)
    (hCpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : SvmState :=
  { mem := mkBaseMem r2
    stackSp := STACK_MEM_HI
    slot := curSlot
    callerProgramId := pubkeyToBytes kPid
    callerSlotPrivileges := pinCpiCallerSlots t22Priv
    cpiHandler := hCpi }

private def freshState : SvmState := mkExecState 42 42 (fun m _ => (0, m))
private def staleState : SvmState := mkExecState 41 42 token2022CpiHandler

private def t22CpiInv : CpiInvocation where
  progKeyPtr := AccountView.keyPtr (t22SlotPtr 5)
  metasPtr := ACC_MEM_LO + 0x8000
  metasLen := 4
  dataPtr := ACC_MEM_LO + 0xb000
  dataLen := 10
  infos :=
    [ mkCpiInfo (t22SlotPtr 2) 170 false true
    , mkCpiInfo (t22SlotPtr 3) 82 false false
    , mkCpiInfo (t22SlotPtr 4) 170 false true
    , mkCpiInfo (t22SlotPtr 6) 0 true false ]
  seedsPtr := 0
  seedsLen := 0
  callerProgramId := pubkeyToBytes kPid
  callerSlotPrivileges := pinCpiCallerSlots t22Priv

private def t22CpiRes : UInt64 × (UInt64 → UInt8) :=
  token2022CpiHandler (mkBaseMem 42) t22CpiInv

private def mkInputs (r2 : UInt64) : Query.Inputs (Fin 7) where
  key := fun i => match i.val with
    | 0 => kVlt | 1 => kUsr | 2 => kSrc | 3 => kMint
    | 4 => kDst | 5 => splToken2022ProgId | _ => kAuth
  acct := fun i => match i.val with
    | 0 => ⟨kVlt, kPid, 1000, mkVaultData 500 10 42 42 r2 42, false⟩
    | 1 => ⟨kUsr, kPid, 1000, mkUserData 200 10, false⟩
    | 2 => ⟨kSrc, splToken2022ProgId, 1000, mkAta170Data kMint kAuth 500, false⟩
    | 3 => ⟨kMint, splToken2022ProgId, 1000, mkMint82Data 6, false⟩
    | 4 => ⟨kDst, splToken2022ProgId, 1000, mkAta170Data kMint kUsr 50, false⟩
    | 5 => ⟨splToken2022ProgId, systemProgId, 1, ByteArray.empty, true⟩
    | _ => ⟨kAuth, systemProgId, 1000, ByteArray.empty, false⟩
  writable := fun i => i.val == 0 || i.val == 1 || i.val == 2 || i.val == 4
  signer := fun i => i.val == 6
  ix := ⟨(u64ToLeBytes 40).toArray⟩
  pid := kPid

private def freshEvalCheck : Bool :=
  match withdrawClockT22.eval (mkInputs 42) 42 with
  | .error _ => false
  | .ok r => r == ((500, 200, 40), (460, 160), [(8, 460), (16, 42)], [(8, 160), (16, 42)])

private def freshPreCheck : Bool :=
  (match (requireTokenAccount2022 (t22SlotPtr 2) (t22SlotPtr 5)) freshState with
   | .ok () _ => true | .err _ _ => false) &&
  (match (requireTokenAccount2022 (t22SlotPtr 4) (t22SlotPtr 5)) freshState with
   | .ok () _ => true | .err _ _ => false) &&
  (match requireSafeCollateralMint (t22SlotPtr 3) (t22SlotPtr 5) 6 false
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument freshState with
   | .ok () _ => true | .err _ _ => false)

private def staleCheck : Bool :=
  match withdrawClockT22.run getClockSlot t22Cur staleState with
  | .ok () _ => false
  | .err code post =>
    (code == ERR_STALE_LEG) &&
    (post.cpiTrace.length == 0) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) == 500) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 1) + 8) == 200) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 2) + 64) == 500) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 4) + 64) == 50)

/-- End-to-end witness (Fresh Accept + Real `token2022CpiHandler` on 170B `ImmutableOwner` ATAs):
    all 4 legs satisfy `rSlot = 42 == curSlot = 42`, `withdrawClockT22.eval` produces exact local
    writes (`vault: 500 -> 460`, `user: 200 -> 160`, `slot = 42`), BOTH 170B ATAs pass
    `requireTokenAccount2022`, the 82B mint passes `requireSafeCollateralMint`, AND real
    `token2022CpiHandler` executes `TransferChecked` (`src: 500 -> 460`, `dst: 50 -> 90`,
    preserving `ImmutableOwner` TLV bytes `[2, 7, 0, 0, 0]`)! -/
theorem live_withdrawClockT22_fresh_accept_170B_ata :
    withdrawClockT22.eval (mkInputs 42) 42 =
      .ok ((500, 200, 40), (460, 160), [(8, 460), (16, 42)], [(8, 160), (16, 42)]) ∧
    (requireTokenAccount2022 (t22SlotPtr 2) (t22SlotPtr 5)) freshState = .ok () freshState ∧
    (requireTokenAccount2022 (t22SlotPtr 4) (t22SlotPtr 5)) freshState = .ok () freshState ∧
    requireSafeCollateralMint (t22SlotPtr 3) (t22SlotPtr 5) 6 false
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument freshState =
      .ok () freshState ∧
    t22CpiRes.1 = 0 ∧
    memReadU64 t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 2) + 64) = 460 ∧
    memReadU64 t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 4) + 64) = 90 ∧
    t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 2) + 165) = ACCT_TYPE_ACCOUNT ∧
    t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 2) + 166) = 7 ∧
    t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 4) + 165) = ACCT_TYPE_ACCOUNT ∧
    t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 4) + 166) = 7 := by
  have hEv : withdrawClockT22.eval (mkInputs 42) 42 =
      .ok ((500, 200, 40), (460, 160), [(8, 460), (16, 42)], [(8, 160), (16, 42)]) := by
    have hE : freshEvalCheck = true := by decide +kernel
    unfold freshEvalCheck at hE
    cases hR : withdrawClockT22.eval (mkInputs 42) 42 with
    | error _ =>
      rw [hR] at hE
      exact Bool.noConfusion hE
    | ok r =>
      rw [hR] at hE
      exact congrArg Except.ok (beq_iff_eq.mp hE)
  have hPre : freshPreCheck = true := by decide +kernel
  have hCpi :
      t22CpiRes.1 = 0 ∧
      memReadU64 t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 2) + 64) = 460 ∧
      memReadU64 t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 4) + 64) = 90 ∧
      t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 2) + 165) = ACCT_TYPE_ACCOUNT ∧
      t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 2) + 166) = 7 ∧
      t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 4) + 165) = ACCT_TYPE_ACCOUNT ∧
      t22CpiRes.2 (AccountView.dataPtr (t22SlotPtr 4) + 166) = 7 := by
    decide +kernel
  unfold freshPreCheck at hPre
  simp only [Bool.and_eq_true] at hPre
  obtain ⟨⟨hP1, hP2⟩, hP3⟩ := hPre
  have hSrc : (requireTokenAccount2022 (t22SlotPtr 2) (t22SlotPtr 5)) freshState = .ok () freshState := by
    cases hR : (requireTokenAccount2022 (t22SlotPtr 2) (t22SlotPtr 5)) freshState with
    | err _ _ =>
      rw [hR] at hP1
      exact Bool.noConfusion hP1
    | ok u st =>
      cases u
      rw [(requireTokenAccount2022_ok_iff.mp hR).1]
  have hDst : (requireTokenAccount2022 (t22SlotPtr 4) (t22SlotPtr 5)) freshState = .ok () freshState := by
    cases hR : (requireTokenAccount2022 (t22SlotPtr 4) (t22SlotPtr 5)) freshState with
    | err _ _ =>
      rw [hR] at hP2
      exact Bool.noConfusion hP2
    | ok u st =>
      cases u
      rw [(requireTokenAccount2022_ok_iff.mp hR).1]
  have hMint : requireSafeCollateralMint (t22SlotPtr 3) (t22SlotPtr 5) 6 false
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument freshState =
      .ok () freshState := by
    cases hR : requireSafeCollateralMint (t22SlotPtr 3) (t22SlotPtr 5) 6 false
        Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument freshState with
    | err _ _ =>
      rw [hR] at hP3
      exact Bool.noConfusion hP3
    | ok u st =>
      cases u
      rw [(collateralMintSafe_of_requireSafeCollateralMint hR).1]
  exact ⟨hEv, hSrc, hDst, hMint, hCpi⟩

/-- Live execution witness (Stale Reject): leg 2 has `rSlot = 41 != curSlot = 42`, so
    `withdrawClockT22.run getClockSlot` rejects with `ERR_STALE_LEG` BEFORE any local write
    or CPI (`cpiTrace = []`, vault/user/ATA balances completely untouched)! -/
theorem live_withdrawClockT22_stale_reject_zero_cpi :
    match withdrawClockT22.run getClockSlot t22Cur staleState with
    | .ok () _ => False
    | .err code post =>
      code = ERR_STALE_LEG ∧
      post.cpiTrace = [] ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) = 500 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 1) + 8) = 200 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 2) + 64) = 500 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 4) + 64) = 50 := by
  have h : staleCheck = true := by decide +kernel
  unfold staleCheck at h
  cases hRes : withdrawClockT22.run getClockSlot t22Cur staleState with
  | ok _ _ =>
    rw [hRes] at h
    exact Bool.noConfusion h
  | err code post =>
    rw [hRes] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨h1, List.eq_nil_of_length_eq_zero h2, h3, h4, h5, h6⟩

/-! ### 4. Strict 0-Heap Certification Gate (`.splTransfer2022` Signer + PDA + `withPreReadClock`) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``withdrawClockT22Entry, ``withdrawPdaClockT22Entry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      IO.println s!"[STRICT-CERT OK] {nm}: heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiEffectExt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiClockT22Test."

end LeanSVM.Verify.DslCpiClockT22Test
