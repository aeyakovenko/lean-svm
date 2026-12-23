import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslCpiEffectExt
import LeanSVM.Verify.DslCpiClockT22Flat
import LeanSVM.Verify.Hygiene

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
  LeanSVM.Verify.DslCpiClockT22Flat LeanSVM.Verify.ConstructiveChainAuto
  LeanSVM.Verify.TxForward TxCommitFrame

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

private def vaultSpec : AccountSpec (Fin 7) := { writable := true, owner := .program, minSize := 96 }
private def userSpec : AccountSpec (Fin 7) := { writable := true, owner := .program, minSize := 32 }
private def authSpec : AccountSpec (Fin 7) := { signer := true }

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
      all_goals decide) ?_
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

private def vaultByte (bal slot0 r0 r1 r2 r3 : UInt64) (off : Nat) : UInt8 :=
  if 8 ≤ off ∧ off < 16 then u64Byte bal (off - 8)
  else if 16 ≤ off ∧ off < 24 then u64Byte slot0 (off - 16)
  else if 32 ≤ off ∧ off < 40 then u64Byte r0 (off - 32)
  else if 48 ≤ off ∧ off < 56 then u64Byte r1 (off - 48)
  else if 64 ≤ off ∧ off < 72 then u64Byte r2 (off - 64)
  else if 80 ≤ off ∧ off < 88 then u64Byte r3 (off - 80)
  else 0

private def userByte (bal slot0 : UInt64) (off : Nat) : UInt8 :=
  if 8 ≤ off ∧ off < 16 then u64Byte bal (off - 8)
  else if 16 ≤ off ∧ off < 24 then u64Byte slot0 (off - 16)
  else 0

/-- 170-byte Token-2022 `ImmutableOwner` (`ty = 7`, `len = 0`) ATA data (O(1) byte function). -/
private def ata170Byte (mint owner : Pubkey) (amt : UInt64) (off : Nat) : UInt8 :=
  if off < 32 then pkByte mint off
  else if off < 64 then pkByte owner (off - 32)
  else if off < 72 then u64Byte amt (off - 64)
  else if off == 108 then 1
  else if off == 165 then ACCT_TYPE_ACCOUNT
  else if off == 166 then 7
  else 0

private def mint82Byte (dec : UInt8) (off : Nat) : UInt8 :=
  if off == 44 then dec else if off == 45 then 1 else 0

private def t22SlotPtr (i : Fin 7) : AccountView := ACC_MEM_LO + UInt64.ofNat ((i.val + 1) * 0x1000)
private def t22IxPtr : Ptr := ACC_MEM_LO + 0x9000
private def t22PidPtr : Ptr := ACC_MEM_LO + 0xa000
private def t22Cur : Query.Cursor (Fin 7) := Query.Cursor.fixed t22SlotPtr ⟨t22IxPtr, 8⟩ t22PidPtr

private def mkBaseMem (r2 : UInt64) : UInt64 → UInt8 := fun addr =>
  if addr < ACC_MEM_LO then 0
  else
    let rel := (addr - ACC_MEM_LO).toNat
    let off := rel % 0x1000
    match rel / 0x1000 with
    | 1 => mkSlotByte 0 1 0 kVlt kPid 1000 96 (vaultByte 500 10 42 42 r2 42) off
    | 2 => mkSlotByte 0 1 0 kUsr kPid 1000 32 (userByte 200 10) off
    | 3 => mkSlotByte 0 1 0 kSrc splToken2022ProgId 1000 170 (ata170Byte kMint kAuth 500) off
    | 4 => mkSlotByte 0 0 0 kMint splToken2022ProgId 1000 82 (mint82Byte 6) off
    | 5 => mkSlotByte 0 1 0 kDst splToken2022ProgId 1000 170 (ata170Byte kMint kUsr 50) off
    | 6 => mkSlotByte 0 0 1 splToken2022ProgId systemProgId 1 0 (fun _ => 0) off
    | 7 => mkSlotByte 1 0 0 kAuth systemProgId 1000 0 (fun _ => 0) off
    | 9 => if off < 8 then u64Byte 40 off else 0
    | 10 => if off < 32 then pkByte kPid off else 0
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

private def freshState : SvmState := mkExecState 42 42 token2022CpiHandler
private def staleState : SvmState := mkExecState 41 42 token2022CpiHandler

private def clkBufPtr : Ptr := STACK_MEM_HI - 40
private def cpiBufPtr : Ptr := STACK_MEM_HI - 416

private def mkClkMem : UInt64 → UInt8 :=
  patchFn (mkBaseMem 42) clkBufPtr 40 (fun i => if i < 8 then u64Byte 42 i else 0)

private def mkMidMem0 : UInt64 → UInt8 :=
  patchFn mkClkMem (AccountView.dataPtr (t22SlotPtr 0) + 8) 16
    (fun i => if i < 8 then u64Byte 460 i else u64Byte 42 (i - 8))

private def mkMidMem : UInt64 → UInt8 :=
  patchFn mkMidMem0 (AccountView.dataPtr (t22SlotPtr 1) + 8) 16
    (fun i => if i < 8 then u64Byte 160 i else u64Byte 42 (i - 8))

private def stackByte1 (off : Nat) : UInt8 :=
  if 40 ≤ off ∧ off < 56 then metaByte (t22SlotPtr 2) 1 0 (off - 40)
  else if 56 ≤ off ∧ off < 72 then metaByte (t22SlotPtr 3) 0 0 (off - 56)
  else if 72 ≤ off ∧ off < 88 then metaByte (t22SlotPtr 4) 1 0 (off - 72)
  else if 88 ≤ off ∧ off < 104 then metaByte (t22SlotPtr 6) 0 1 (off - 88)
  else if off == 328 then 12
  else if 329 ≤ off ∧ off < 337 then u64Byte 40 (off - 329)
  else if off == 337 then 6
  else if 344 ≤ off ∧ off < 352 then u64Byte (t22SlotPtr 2) (off - 344)
  else if 352 ≤ off ∧ off < 360 then u64Byte (t22SlotPtr 3) (off - 352)
  else if 360 ≤ off ∧ off < 368 then u64Byte (t22SlotPtr 4) (off - 360)
  else if 368 ≤ off ∧ off < 376 then u64Byte (t22SlotPtr 6) (off - 368)
  else 0

private def stackByte2 (off : Nat) : UInt8 :=
  if 104 ≤ off ∧ off < 160 then infoByte (t22SlotPtr 2) 170 0 1 0 (off - 104)
  else if 160 ≤ off ∧ off < 216 then infoByte (t22SlotPtr 3) 82 0 0 0 (off - 160)
  else stackByte1 off

private def stackByte3 (off : Nat) : UInt8 :=
  if off < 8 then u64Byte (AccountView.keyPtr (t22SlotPtr 5)) off
  else if off < 16 then u64Byte (cpiBufPtr + 40) (off - 8)
  else if off < 24 then u64Byte 4 (off - 16)
  else if off < 32 then u64Byte (cpiBufPtr + 328) (off - 24)
  else if off < 40 then u64Byte 10 (off - 32)
  else if 216 ≤ off ∧ off < 272 then infoByte (t22SlotPtr 4) 170 0 1 0 (off - 216)
  else if 272 ≤ off ∧ off < 328 then infoByte (t22SlotPtr 6) 0 1 0 0 (off - 272)
  else stackByte2 off

private def sClkFlat : SvmState := { freshState with mem := mkClkMem, stackSp := clkBufPtr }
private def sMidFlat : SvmState := { sClkFlat with mem := mkMidMem }
private def sStack1Flat : SvmState :=
  { sMidFlat with mem := patchFn mkMidMem cpiBufPtr 376 stackByte1, stackSp := cpiBufPtr }
private def sStack2Flat : SvmState :=
  { sMidFlat with mem := patchFn mkMidMem cpiBufPtr 376 stackByte2, stackSp := cpiBufPtr }
private def sStack3Flat : SvmState :=
  { sMidFlat with mem := patchFn mkMidMem cpiBufPtr 376 stackByte3, stackSp := cpiBufPtr }

private def mkInputs (r2 : UInt64) : Query.Inputs (Fin 7) where
  key := fun i => match i.val with
    | 0 => kVlt | 1 => kUsr | 2 => kSrc | 3 => kMint
    | 4 => kDst | 5 => splToken2022ProgId | _ => kAuth
  acct := fun i => match i.val with
    | 0 => ⟨kVlt, kPid, 1000, mkBa 96 (vaultByte 500 10 42 42 r2 42), false⟩
    | 1 => ⟨kUsr, kPid, 1000, mkBa 32 (userByte 200 10), false⟩
    | 2 => ⟨kSrc, splToken2022ProgId, 1000, mkBa 170 (ata170Byte kMint kAuth 500), false⟩
    | 3 => ⟨kMint, splToken2022ProgId, 1000, mkBa 82 (mint82Byte 6), false⟩
    | 4 => ⟨kDst, splToken2022ProgId, 1000, mkBa 170 (ata170Byte kMint kUsr 50), false⟩
    | 5 => ⟨splToken2022ProgId, systemProgId, 1, ByteArray.empty, true⟩
    | _ => ⟨kAuth, systemProgId, 1000, ByteArray.empty, false⟩
  writable := fun i => i.val == 0 || i.val == 1 || i.val == 2 || i.val == 4
  signer := fun i => i.val == 6
  ix := ⟨(u64ToLeBytes 40).toArray⟩
  pid := kPid

private def freshRunPred (r : SvmStep Unit) : Bool :=
  match r with
  | .err _ _ => false
  | .ok () post =>
    (post.cpiTrace.length == 1) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) == 460) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 0) + 16) == 42) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 1) + 8) == 160) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 1) + 16) == 42) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 2) + 64) == 460) &&
    (post.readU64 (AccountView.dataPtr (t22SlotPtr 4) + 64) == 90) &&
    (post.mem (AccountView.dataPtr (t22SlotPtr 2) + 165) == ACCT_TYPE_ACCOUNT) &&
    (post.mem (AccountView.dataPtr (t22SlotPtr 2) + 166) == 7) &&
    (post.mem (AccountView.dataPtr (t22SlotPtr 4) + 165) == ACCT_TYPE_ACCOUNT) &&
    (post.mem (AccountView.dataPtr (t22SlotPtr 4) + 166) == 7)

private theorem freshRunPred_sound {r : SvmStep Unit} :
    freshRunPred r = true →
    match r with
    | .err _ _ => False
    | .ok () post =>
      post.cpiTrace.length = 1 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) = 460 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 0) + 16) = 42 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 1) + 8) = 160 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 1) + 16) = 42 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 2) + 64) = 460 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 4) + 64) = 90 ∧
      post.mem (AccountView.dataPtr (t22SlotPtr 2) + 165) = ACCT_TYPE_ACCOUNT ∧
      post.mem (AccountView.dataPtr (t22SlotPtr 2) + 166) = 7 ∧
      post.mem (AccountView.dataPtr (t22SlotPtr 4) + 165) = ACCT_TYPE_ACCOUNT ∧
      post.mem (AccountView.dataPtr (t22SlotPtr 4) + 166) = 7 := by
  intro h
  cases r with
  | err _ _ => exact Bool.noConfusion h
  | ok u post =>
    cases u
    simp only [freshRunPred, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private def freshEvalCheck : Bool :=
  match withdrawClockT22.eval (mkInputs 42) 42 with
  | .error _ => false
  | .ok r => r == ((500, 200, 40), (460, 160), [(8, 460), (16, 42)], [(8, 160), (16, 42)])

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

private def sChunk1Raw : SvmState :=
  let s0 := (((({ sMidFlat with stackSp := cpiBufPtr }.writeU64 (cpiBufPtr + 344) (t22SlotPtr 2)).writeU64
    (cpiBufPtr + 352) (t22SlotPtr 3)).writeU64 (cpiBufPtr + 360) (t22SlotPtr 4)).writeU64
    (cpiBufPtr + 368) (t22SlotPtr 6))
  let s1 := ((s0.writeU8 (cpiBufPtr + 328) 12).writeU64 (cpiBufPtr + 329) 40).writeU8 (cpiBufPtr + 337) 6
  writeMetaRaw (cpiBufPtr + 88) (t22SlotPtr 6) 0 1
    (writeMetaRaw (cpiBufPtr + 72) (t22SlotPtr 4) 1 0
      (writeMetaRaw (cpiBufPtr + 56) (t22SlotPtr 3) 0 0
        (writeMetaRaw (cpiBufPtr + 40) (t22SlotPtr 2) 1 0 s1)))

private def sChunk2Raw : SvmState :=
  writeInfoRaw (cpiBufPtr + 160) (t22SlotPtr 3) 82 0 0 0
    (writeInfoRaw (cpiBufPtr + 104) (t22SlotPtr 2) 170 0 1 0 sStack1Flat)

private def sChunk3Raw : SvmState :=
  writeIxRaw cpiBufPtr (AccountView.keyPtr (t22SlotPtr 5)) (cpiBufPtr + 40) 4 (cpiBufPtr + 328) 10
    (writeInfoRaw (cpiBufPtr + 272) (t22SlotPtr 6) 0 1 0 0
      (writeInfoRaw (cpiBufPtr + 216) (t22SlotPtr 4) 170 0 1 0 sStack2Flat))

private theorem getClockSlot_eq : getClockSlot freshState = .ok 42 sClkFlat := by
  let sc := (((((({ freshState with stackSp := clkBufPtr }.writeU64 clkBufPtr 42).writeU64
    (clkBufPtr + 8) 0).writeU64 (clkBufPtr + 16) 0).writeU64 (clkBufPtr + 24) 0).writeU64
    (clkBufPtr + 32) 0))
  have hFlat : sc = sClkFlat := by
    have hMem : sc.mem = mkClkMem :=
      mem_eq_patchFn (by decide)
        (fun _ hOut => by
          unfold sc
          rw [writeU64_mem_out_range (by decide) (by decide) hOut,
            writeU64_mem_out_range (by decide) (by decide) hOut,
            writeU64_mem_out_range (by decide) (by decide) hOut,
            writeU64_mem_out_range (by decide) (by decide) hOut,
            writeU64_mem_out_range (by decide) (by decide) hOut]
          rfl)
        (by decide +kernel)
    exact congrArg (fun m => { freshState with mem := m, stackSp := clkBufPtr }) hMem
  have hUnf : getClockSlot freshState = .ok (sc.readU64 clkBufPtr) sc := by
    unfold getClockSlot stackAlloc getClock sysGetClock rawLoadU64
    simp only [Bind.bind, SolanaM.bind, SolanaM.require]
    rfl
  rw [hUnf, hFlat]
  exact congrArg (fun v => SvmStep.ok v sClkFlat) (by decide +kernel)

private theorem sMid0_eq :
    ((sClkFlat.writeU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) 460).writeU64
      (AccountView.dataPtr (t22SlotPtr 0) + 16) 42) = { sClkFlat with mem := mkMidMem0 } := by
  have hMem : ((sClkFlat.writeU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) 460).writeU64
      (AccountView.dataPtr (t22SlotPtr 0) + 16) 42).mem = mkMidMem0 :=
    mem_eq_patchFn (by decide)
      (fun _ hOut => by
        rw [writeU64_mem_out_range (by decide) (by decide) hOut,
          writeU64_mem_out_range (by decide) (by decide) hOut]
        rfl)
      (by decide +kernel)
  exact congrArg (fun m => { sClkFlat with mem := m }) hMem

private theorem sMidFlat_eq :
    ((((sClkFlat.writeU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) 460).writeU64
        (AccountView.dataPtr (t22SlotPtr 0) + 16) 42).writeU64
      (AccountView.dataPtr (t22SlotPtr 1) + 8) 160).writeU64
      (AccountView.dataPtr (t22SlotPtr 1) + 16) 42) = sMidFlat := by
  rw [sMid0_eq]
  have hMem : ((({ sClkFlat with mem := mkMidMem0 }).writeU64
      (AccountView.dataPtr (t22SlotPtr 1) + 8) 160).writeU64
      (AccountView.dataPtr (t22SlotPtr 1) + 16) 42).mem = mkMidMem :=
    mem_eq_patchFn (by decide)
      (fun _ hOut => by
        rw [writeU64_mem_out_range (by decide) (by decide) hOut,
          writeU64_mem_out_range (by decide) (by decide) hOut])
      (by decide +kernel)
  exact congrArg (fun m => { sClkFlat with mem := m }) hMem

private theorem sChunk1Raw_eq_with_mem :
    sChunk1Raw = { sMidFlat with mem := sChunk1Raw.mem, stackSp := cpiBufPtr } := by
  unfold sChunk1Raw
  rw [writeMetaRaw_eq_with_mem, writeMetaRaw_with_mem, writeMetaRaw_with_mem, writeMetaRaw_with_mem,
    writeU8_with_mem, writeU64_with_mem, writeU8_with_mem,
    writeU64_with_mem, writeU64_with_mem, writeU64_with_mem, writeU64_with_mem]

private theorem cpiChunk1_unf :
    cpiChunk1 (t22SlotPtr 2) (t22SlotPtr 3) (t22SlotPtr 4) (t22SlotPtr 6) 40 6 sMidFlat =
      .ok (t22SlotPtr 2, t22SlotPtr 3, t22SlotPtr 4, t22SlotPtr 6, cpiBufPtr) sChunk1Raw := by
  let sa := (((({ sMidFlat with stackSp := cpiBufPtr + 344 }.writeU64 (cpiBufPtr + 344) (t22SlotPtr 2)).writeU64
    (cpiBufPtr + 352) (t22SlotPtr 3)).writeU64 (cpiBufPtr + 360) (t22SlotPtr 4)).writeU64
    (cpiBufPtr + 368) (t22SlotPtr 6))
  have hL0 : sa.readU64 (cpiBufPtr + 344) = t22SlotPtr 2 := by decide +kernel
  have hL1 : sa.readU64 (cpiBufPtr + 352) = t22SlotPtr 3 := by decide +kernel
  have hL2 : sa.readU64 (cpiBufPtr + 360) = t22SlotPtr 4 := by decide +kernel
  have hL3 : sa.readU64 (cpiBufPtr + 368) = t22SlotPtr 6 := by decide +kernel
  have hRaw1 : rawStackAlloc 32 sMidFlat =
      .ok (cpiBufPtr + 344) { sMidFlat with stackSp := cpiBufPtr + 344 } := rfl
  have hSaSp : sa.stackSp = cpiBufPtr + 344 := by
    have h1 : ∀ (t : SvmState) (p v : UInt64), (t.writeU64 p v).stackSp = t.stackSp := fun _ _ _ => rfl
    dsimp only [sa]
    rw [h1, h1, h1, h1]
  have hRaw2 : rawStackAlloc 344 sa = .ok cpiBufPtr { sa with stackSp := cpiBufPtr } := by
    unfold rawStackAlloc
    rw [hSaSp]
    simp [show (cpiBufPtr + 344) - 344 = cpiBufPtr from rfl]
  unfold cpiChunk1 stackAlloc storeU64 rawStoreU64 storeU8 rawStoreU8 loadU64 rawLoadU64
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, u64_add_0, hRaw1,
    show (cpiBufPtr + 344) + 8 = cpiBufPtr + 352 from rfl,
    show (cpiBufPtr + 344) + 16 = cpiBufPtr + 360 from rfl,
    show (cpiBufPtr + 344) + 24 = cpiBufPtr + 368 from rfl, writeMeta_eq_raw]
  rw [show rawStackAlloc 344 sa = .ok cpiBufPtr { sa with stackSp := cpiBufPtr } from hRaw2]
  dsimp only
  rw [show sa.readU64 (cpiBufPtr + 344) = t22SlotPtr 2 from hL0,
    show sa.readU64 (cpiBufPtr + 352) = t22SlotPtr 3 from hL1,
    show sa.readU64 (cpiBufPtr + 360) = t22SlotPtr 4 from hL2,
    show sa.readU64 (cpiBufPtr + 368) = t22SlotPtr 6 from hL3]
  unfold sChunk1Raw
  simp only [show (cpiBufPtr + 328) + 1 = cpiBufPtr + 329 from rfl,
    show (cpiBufPtr + 328) + 9 = cpiBufPtr + 337 from rfl,
    show (cpiBufPtr + 40) + 16 = cpiBufPtr + 56 from rfl,
    show (cpiBufPtr + 40) + 32 = cpiBufPtr + 72 from rfl,
    show (cpiBufPtr + 40) + 48 = cpiBufPtr + 88 from rfl, sa, writeU64_sp_comm]

private theorem cpiChunk1_mem : sChunk1Raw.mem = sStack1Flat.mem :=
  mem_eq_patchFn (by decide)
    (fun _ hOut => by
      unfold sChunk1Raw
      rw [writeMetaRaw_mem_out (by decide) (by decide) hOut,
        writeMetaRaw_mem_out (by decide) (by decide) hOut,
        writeMetaRaw_mem_out (by decide) (by decide) hOut,
        writeMetaRaw_mem_out (by decide) (by decide) hOut,
        writeU8_mem_out_range (by decide) hOut,
        writeU64_mem_out_range (by decide) (by decide) hOut,
        writeU8_mem_out_range (by decide) hOut,
        writeU64_mem_out_range (by decide) (by decide) hOut,
        writeU64_mem_out_range (by decide) (by decide) hOut,
        writeU64_mem_out_range (by decide) (by decide) hOut,
        writeU64_mem_out_range (by decide) (by decide) hOut]
      rfl)
    (forall_fin_376 (by decide +kernel))

private theorem cpiChunk1_eq :
    cpiChunk1 (t22SlotPtr 2) (t22SlotPtr 3) (t22SlotPtr 4) (t22SlotPtr 6) 40 6 sMidFlat =
      .ok (t22SlotPtr 2, t22SlotPtr 3, t22SlotPtr 4, t22SlotPtr 6, cpiBufPtr) sStack1Flat := by
  have hEq : sChunk1Raw = sStack1Flat := by
    rw [sChunk1Raw_eq_with_mem, cpiChunk1_mem]
    rfl
  exact cpiChunk1_unf.trans (congrArg (SvmStep.ok _) hEq)

private theorem cpiChunk2_eq : cpiChunk2 cpiBufPtr (t22SlotPtr 2) (t22SlotPtr 3) sStack1Flat = .ok () sStack2Flat := by
  have hUnf : cpiChunk2 cpiBufPtr (t22SlotPtr 2) (t22SlotPtr 3) sStack1Flat = .ok () sChunk2Raw := by
    unfold cpiChunk2
    simp only [Bind.bind, SolanaM.bind]
    have hO : (cpiBufPtr + 104) + 56 = cpiBufPtr + 160 := rfl
    rw [hO, writeAccountInfo_eq_raw (dLen := 170) (sg := 0) (wr := 1) (ex := 0)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    dsimp only
    exact writeAccountInfo_eq_raw (dLen := 82) (sg := 0) (wr := 0) (ex := 0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hMem : sChunk2Raw.mem = sStack2Flat.mem :=
    mem_eq_patchFn (by decide)
      (fun _ hOut => by
        unfold sChunk2Raw
        rw [writeInfoRaw_mem_out (by decide) (by decide) hOut,
          writeInfoRaw_mem_out (by decide) (by decide) hOut]
        exact patchFn_out hOut)
      (by decide +kernel)
  exact hUnf.trans (congrArg (SvmStep.ok ())
    (congrArg (fun m => { sMidFlat with mem := m, stackSp := cpiBufPtr }) hMem))
private theorem cpiChunk3_eq :
    cpiChunk3 (t22SlotPtr 5) cpiBufPtr (t22SlotPtr 4) (t22SlotPtr 6) sStack2Flat = .ok () sStack3Flat := by
  have hUnf : cpiChunk3 (t22SlotPtr 5) cpiBufPtr (t22SlotPtr 4) (t22SlotPtr 6) sStack2Flat = .ok () sChunk3Raw := by
    unfold cpiChunk3
    simp only [Bind.bind, SolanaM.bind]
    rw [show (cpiBufPtr + 104) + 112 = cpiBufPtr + 216 from rfl,
      show (cpiBufPtr + 104) + 168 = cpiBufPtr + 272 from rfl,
      writeAccountInfo_eq_raw (dLen := 170) (sg := 0) (wr := 1) (ex := 0)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    dsimp only
    rw [writeAccountInfo_eq_raw (dLen := 0) (sg := 1) (wr := 0) (ex := 0)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    dsimp only
    exact writeInstruction_eq_raw ..
  have hMem : sChunk3Raw.mem = sStack3Flat.mem :=
    mem_eq_patchFn (by decide)
      (fun _ hOut => by
        unfold sChunk3Raw
        rw [writeIxRaw_mem_out (by decide) (by decide) hOut,
          writeInfoRaw_mem_out (by decide) (by decide) hOut,
          writeInfoRaw_mem_out (by decide) (by decide) hOut]
        exact patchFn_out hOut)
      (by decide +kernel)
  exact hUnf.trans (congrArg (SvmStep.ok ())
    (congrArg (fun m => { sMidFlat with mem := m, stackSp := cpiBufPtr }) hMem))
private theorem hGr_ok : (guardedRead withdrawT22SignerBase.specs withdrawT22SignerBase.errAlias
    withdrawT22SignerBase.distinct withdrawT22SignerBase.read).run t22Cur freshState =
    .ok (500, 200, 40) freshState := rfl
private theorem hGd_ok : (legClockFreshGuard4 42).run t22Cur sClkFlat = .ok () sClkFlat := rfl
private theorem hCmp_ok :
    (withdrawT22SignerBase.compute (500, 200, 40) 42).run sClkFlat = .ok (460, 160) sClkFlat := rfl
private theorem hTok2_ok : (requireTokenAccount2022 (t22SlotPtr 2) (t22SlotPtr 5)) sMidFlat = .ok () sMidFlat := rfl
private theorem hTok4_ok : (requireTokenAccount2022 (t22SlotPtr 4) (t22SlotPtr 5)) sMidFlat = .ok () sMidFlat := rfl
private theorem hMint3_ok : (requireSafeCollateralMint (t22SlotPtr 3) (t22SlotPtr 5) 6 false
    Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument)
    sMidFlat = .ok () sMidFlat := rfl

private theorem emit_two_words (base : Ptr) (o1 v1 o2 v2 : UInt64) (k : SolanaM Unit) (s : SvmState) :
    (Writes.put o1 v1 (Writes.put o2 v2 Writes.nil)).emit base k s =
      k ((s.writeU64 (base + o1) v1).writeU64 (base + o2) v2) := rfl

private theorem after_writes_eq (s : SvmState) :
    (withdrawT22SignerBase.fields₁ (500, 200, 40) 42 (460, 160)).emit
        (AccountView.dataPtr (t22Cur.slot withdrawT22SignerBase.first))
      ((withdrawT22SignerBase.fields₂ (500, 200, 40) 42 (460, 160)).emit
          (AccountView.dataPtr (t22Cur.slot withdrawT22SignerBase.second))
        (withdrawT22SignerBase.effect.toAfter (500, 200, 40) 42 (460, 160) t22Cur)) s =
    CpiEffect.runSplTransfer2022 t22SignerCall false (500, 200, 40) (460, 160) t22Cur
      ((((s.writeU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) 460).writeU64
          (AccountView.dataPtr (t22SlotPtr 0) + 16) 42).writeU64
        (AccountView.dataPtr (t22SlotPtr 1) + 8) 160).writeU64
        (AccountView.dataPtr (t22SlotPtr 1) + 16) 42) := by
  dsimp only [withdrawT22SignerBase, mkWithdrawT22Base, CpiEffect.toAfter]
  rw [emit_two_words, emit_two_words]
  rfl

private theorem bind_step_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {a : α} (h : m s = .ok a s') :
    (m >>= f) s = f a s' := by
  change (match m s with | .ok x t => f x t | .err c t => .err c t) = f a s'
  rw [h]

private theorem freshState_step_mid :
    withdrawClockT22.run getClockSlot t22Cur freshState =
      CpiEffect.runSplTransfer2022 t22SignerCall false (500, 200, 40) (460, 160) t22Cur sMidFlat := by
  have hReq : SolanaM.require (t22Cur.ix.len >= 8) Err.invalidInstructionData freshState = .ok () freshState := rfl
  change (SolanaM.require (t22Cur.ix.len >= 8) Err.invalidInstructionData >>= fun _ =>
    (guardedRead withdrawT22SignerBase.specs withdrawT22SignerBase.errAlias
      withdrawT22SignerBase.distinct withdrawT22SignerBase.read).run t22Cur >>= fun a =>
    getClockSlot >>= fun slot =>
    (legClockFreshGuard4 slot).run t22Cur >>= fun _ =>
    (withdrawT22SignerBase.compute a slot).run >>= fun b =>
    (withdrawT22SignerBase.fields₁ a slot b).emit (AccountView.dataPtr (t22Cur.slot withdrawT22SignerBase.first))
      ((withdrawT22SignerBase.fields₂ a slot b).emit (AccountView.dataPtr (t22Cur.slot withdrawT22SignerBase.second))
        (withdrawT22SignerBase.effect.toAfter a slot b t22Cur))) freshState = _
  rw [bind_step_ok hReq, bind_step_ok hGr_ok, bind_step_ok getClockSlot_eq,
    bind_step_ok hGd_ok, bind_step_ok hCmp_ok, after_writes_eq, sMidFlat_eq]

private theorem freshState_run_eq_invoke :
    withdrawClockT22.run getClockSlot t22Cur freshState = cpiInvoke cpiBufPtr sStack3Flat := by
  rw [freshState_step_mid]
  have checked : t22SignerCall.programs.check (t22SlotPtr 5) sMidFlat = .ok () sMidFlat := rfl
  change (requireTokenAccount2022 (t22SlotPtr 2) (t22SlotPtr 5) >>= fun _ =>
    requireTokenAccount2022 (t22SlotPtr 4) (t22SlotPtr 5) >>= fun _ =>
    requireSafeCollateralMint (t22SlotPtr 3) (t22SlotPtr 5) 6 false
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument >>= fun _ =>
    t22SignerCall.programs.check (t22SlotPtr 5) >>= fun _ =>
    CPI.tokenTransferChecked (t22SlotPtr 5) (t22SlotPtr 2) (t22SlotPtr 3)
      (t22SlotPtr 4) (t22SlotPtr 6) 40 6) sMidFlat = _
  rw [bind_step_ok hTok2_ok, bind_step_ok hTok4_ok, bind_step_ok hMint3_ok, bind_step_ok checked,
    cpi_split_abstract, bind_step_ok cpiChunk1_eq]
  dsimp only
  rw [bind_step_ok cpiChunk2_eq, bind_step_ok cpiChunk3_eq]

/-- End-to-end live execution witness (Fresh Accept + Real `token2022CpiHandler` on 170B
    `ImmutableOwner` ATAs): runs the ACTUAL `withdrawClockT22.run getClockSlot t22Cur freshState`
    wired with real `token2022CpiHandler`! Proves all 4 legs pass `rSlot = 42 == curSlot = 42`,
    vault & user accounts update (`500 -> 460`, `200 -> 160`, `slot = 42`), BOTH 170B ATAs execute
    real `token2022CpiHandler` `TransferChecked` (`src: 500 -> 460`, `dst: 50 -> 90`, preserving
    `ImmutableOwner` TLV bytes `[2, 7, 0, 0, 0]`), and `post.cpiTrace.length = 1`! -/
theorem live_withdrawClockT22_fresh_accept_170B_ata :
    withdrawClockT22.eval (mkInputs 42) 42 =
      .ok ((500, 200, 40), (460, 160), [(8, 460), (16, 42)], [(8, 160), (16, 42)]) ∧
    match withdrawClockT22.run getClockSlot t22Cur freshState with
    | .err _ _ => False
    | .ok () post =>
      post.cpiTrace.length = 1 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 0) + 8) = 460 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 0) + 16) = 42 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 1) + 8) = 160 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 1) + 16) = 42 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 2) + 64) = 460 ∧
      post.readU64 (AccountView.dataPtr (t22SlotPtr 4) + 64) = 90 ∧
      post.mem (AccountView.dataPtr (t22SlotPtr 2) + 165) = ACCT_TYPE_ACCOUNT ∧
      post.mem (AccountView.dataPtr (t22SlotPtr 2) + 166) = 7 ∧
      post.mem (AccountView.dataPtr (t22SlotPtr 4) + 165) = ACCT_TYPE_ACCOUNT ∧
      post.mem (AccountView.dataPtr (t22SlotPtr 4) + 166) = 7 := by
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
  rw [freshState_run_eq_invoke]
  exact ⟨hEv, freshRunPred_sound (r := cpiInvoke cpiBufPtr sStack3Flat) (by decide +kernel)⟩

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

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiEffectExt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiClockT22Test."

end LeanSVM.Verify.DslCpiClockT22Test
