import LeanSVM.Verify.ConstructiveChainAutoCore
import LeanSVM.Verify.TypedCpiExt
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.ConstructiveChainAuto

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame FrameAuto
open LeanSVM.Verify.WireAuto (CleanView lift_data_open)
open LeanSVM.Verify.AccountFrameAuto (StepFrame)
open LeanSVM.Verify.SymExec (WSpan)

namespace LocalTxSetup

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- A signer slot holds caller signer privilege in the serialized state. -/
theorem accCallerSigner (S : LocalTxSetup c metas signers ix progId) {i : Fin metas.length}
    (hs : S.slots.key i ∈ signers) :
    SplTokenSpecs.accCallerSigner S.slots.sPre (S.slots.slotPtr i.val) = true :=
  (SplTokenSpecs.accCallerSigner_iff_mem_signers c metas signers ix progId S.bounds rfl i.isLt
    (S.slots.hNonDup i (S.nonDup i))).mpr hs

/-- A writable slot holds caller writable privilege in the serialized state. -/
theorem accCallerWritable (S : LocalTxSetup c metas signers ix progId) {i : Fin metas.length}
    (hw : metaIsWritable metas (S.slots.key i) = true) :
    SplTokenSpecs.accCallerWritable S.slots.sPre (S.slots.slotPtr i.val) = true :=
  (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId S.bounds rfl i.isLt
    (S.slots.hNonDup i (S.nonDup i))).mpr hw


end LocalTxSetup

/-! ### 9. SPL Token transfer inputs from chain facts -/

/-- Chain-level facts of a classic SPL Token `TransferChecked` from `src` to `dst`. -/
structure SplTransferFacts (src mint dst : ChainAcct) (mintKey authKey : Pubkey) (amount : UInt64)
    (decimals : UInt8) : Prop where
  srcOwner : src.owner = splTokenProgId
  mintOwner : mint.owner = splTokenProgId
  dstOwner : dst.owner = splTokenProgId
  srcSize : src.data.size = 165
  mintSize : mint.data.size = 82
  dstSize : dst.data.size = 165
  mintInit : byteArrayRead mint.data 45 = 1
  mintDecimals : byteArrayRead mint.data 44 = decimals
  srcInit : src.splState = 1
  dstInit : dst.splState = 1
  srcMint : src.splMint = mintKey
  dstMint : dst.splMint = mintKey
  srcNative : src.splIsNative = 0
  dstNative : dst.splIsNative = 0
  srcAuthority : src.splOwner = authKey
  noMatchingDelegate : src.splDelegateOpt ≠ 1 ∨ src.splDelegate ≠ authKey
  debit : amount.toNat ≤ src.splAmount.toNat
  credit : dst.splAmount.toNat + amount.toNat < 2 ^ 64
  srcNonExec : src.executable = false
  dstNonExec : dst.executable = false

namespace LocalTxSetup

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

private theorem fit64 {n : Nat} (h : 72 ≤ n) :
    (64 : UInt64).toNat + (8 : UInt64).toNat ≤ n + ABI.maxPermittedDataIncrease.toNat := by
  have e₁ : (64 : UInt64).toNat = 64 := rfl
  have e₂ : (8 : UInt64).toNat = 8 := rfl
  omega

private theorem span_of {S : LocalTxSetup c metas signers ix progId} {i : Fin metas.length} {w : Nat}
    (h : w ≤ 88 + (S.slots.acct i).data.size) : WireAuto.CpiBufAuto.inAccMem (S.slots.slotPtr i) w := by
  have f := S.facts i.val i.isLt
  have hf := f.fits
  simp only [Fin.eta] at hf
  exact ⟨f.above, by omega⟩

/-- A canonical serialized transaction gives each account a pinned caller slot. -/
theorem callerAccount (S : LocalTxSetup c metas signers ix progId) (i : Fin metas.length) :
    CallerAccount S.slots.sPre (S.slots.slotPtr i.val) := by
  have hI := S.slots.slot_info (S.nonDup i)
  refine ⟨hI.1, by
    have bound := hI.2.1
    omega, ?_⟩
  have known := S.slots.bundle_callerSlotPrivileges_at (S.nonDup i)
  rw [known]
  simp

/-- The serialized `TransferInputs` of a classic SPL Token transfer whose source and destination slots
    differ. Key injectivity makes the four views canonical for any authority slot, so the authority may
    alias the source (`authority = source`) or be a separate slot (`authority = pda`). -/
theorem transferInputsOf (S : LocalTxSetup c metas signers ix progId) {tok src mint dst auth : Fin metas.length}
    {amount : UInt64} {decimals : UInt8} (sd : src ≠ dst) (wSrc : metaIsWritable metas (S.slots.key src) = true)
    (wDst : metaIsWritable metas (S.slots.key dst) = true)
    (facts : SplTransferFacts (S.slots.acct src) (S.slots.acct mint) (S.slots.acct dst) (S.slots.key mint)
      (S.slots.key auth) amount decimals) (tokenId : S.slots.key tok = splTokenProgId := by rfl) :
    ConstructiveAuto.TransferInputs S.slots.sPre (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount decimals := by
  have fs := S.facts src.val src.isLt
  have fm := S.facts mint.val mint.isLt
  have fd := S.facts dst.val dst.isLt
  have srcSz : (S.slots.acct src).data.size = 165 := facts.srcSize
  have dstSz : (S.slots.acct dst).data.size = 165 := facts.dstSize
  have mintSz : (S.slots.acct mint).data.size = 82 := facts.mintSize
  have srcSz' : (S.slots.acct src).data.size = 165 := facts.srcSize
  have dstSz' : (S.slots.acct dst).data.size = 165 := facts.dstSize
  have srcE : (S.slots.acct ⟨src.val, src.isLt⟩).data.size = 165 := facts.srcSize
  have dstE : (S.slots.acct ⟨dst.val, dst.isLt⟩).data.size = 165 := facts.dstSize
  have mintE : (S.slots.acct ⟨mint.val, mint.isLt⟩).data.size = 82 := facts.mintSize
  have keyEq (i j : Fin metas.length)
      (h : accKey S.slots.sPre (S.slots.slotPtr i) = accKey S.slots.sPre (S.slots.slotPtr j)) :
      S.slots.slotPtr i = S.slots.slotPtr j := by
    by_cases e : i = j
    · rw [e]
    · exact absurd (((S.facts i.val i.isLt).key.symm.trans h).trans (S.facts j.val j.isLt).key) (S.key_ne e)
  have alloc : (0 : UInt64) ≤ MAX_TX_DATA_ALLOC := by decide
  refine ⟨rfl, alloc, span_of (by omega), span_of (by omega),
    span_of (by omega), span_of (by omega), span_of (by omega), (S.facts tok.val tok.isLt).key.trans tokenId,
    fs.owner.trans facts.srcOwner,
    fm.owner.trans facts.mintOwner, fd.owner.trans facts.dstOwner, fs.dataLen.trans (congrArg UInt64.ofNat srcE),
    fm.dataLen.trans (congrArg UInt64.ofNat mintE), fd.dataLen.trans (congrArg UInt64.ofNat dstE),
    S.accCallerWritable wSrc, S.accCallerWritable wDst, (fm.readU8 45 (by
        rw [mintE]
        decide)).trans facts.mintInit,
    (fm.readU8 44 (by
        rw [mintE]
        decide)).trans facts.mintDecimals, (fs.splState (by omega)).trans facts.srcInit,
    (fd.splState (by omega)).trans facts.dstInit, ?_, ?_,
    (fs.readU32 109 (by
        rw [srcE]
        decide)).trans facts.srcNative,
    (fd.readU32 109 (by
        rw [dstE]
        decide)).trans facts.dstNative,
    ((fs.readPubkey 32 (by
        rw [srcE]
        decide)).trans facts.srcAuthority).trans (S.facts auth.val auth.isLt).key.symm,
    ?_, ?_, ?_,
    S.dataDisjoint sd (fit64 (by omega)) (fit64 (by omega)),
    S.slotSpanDisjoint sd (by simp [slotSize, srcSz]) (by simp [slotSize, dstSz]),
    (fs.splAmount (by omega)).symm ▸ facts.debit,
    (fd.splAmount (by omega)).symm ▸ facts.credit,
    (fun h => by
      change (none : Option (UInt64 → UInt8)).isSome = true at h
      cases h),
    (by
      change ¬ ([] : List (List UInt8)).contains (pubkeyToBytes splTokenProgId)
      intro hc
      cases hc), (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact S.callerAccount src
      · exact S.callerAccount mint
      · exact S.callerAccount dst
      · exact S.callerAccount auth),
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots src (S.nonDup src)
      (by simp [facts.srcNonExec]),
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots mint (S.nonDup mint) rfl,
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots dst (S.nonDup dst)
      (by simp [facts.dstNonExec]),
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots auth (S.nonDup auth) rfl⟩
  · have r := fs.splMint (by omega)
    simp only [Verify.splMint, SPL_TOKEN_MINT_OFF, u64_add_0] at r
    exact (r.trans facts.srcMint).trans fm.key.symm
  · have r := fd.splMint (by omega)
    simp only [Verify.splMint, SPL_TOKEN_MINT_OFF, u64_add_0] at r
    exact (r.trans facts.dstMint).trans fm.key.symm
  · rcases facts.noMatchingDelegate with tag | key
    · left
      rw [fs.readU32 72 (by
        rw [srcE]
        decide)]
      exact tag
    · right
      rw [fs.readPubkey 76 (by
        rw [srcE]
        decide), (S.facts auth.val auth.isLt).key]
      exact key
  · exact fun h => S.key_ne sd ((fs.key.symm.trans h).trans fd.key)
  · intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl
    all_goals rcases hb with rfl | rfl | rfl | rfl
    all_goals exact keyEq _ _ hab

/-- `transferInputsOf` for four distinct slots. The accounts and keys are named through equations (keys
    default to `rfl`), so callers never rewrite inside the bundle. -/
theorem transferInputs (S : LocalTxSetup c metas signers ix progId) {tok src mint dst auth : Fin metas.length}
    {srcA mintA dstA : ChainAcct} {mintKey authKey : Pubkey} {amount : UInt64} {decimals : UInt8}
    (distinct : [src, mint, dst, auth].Nodup) (wSrc : metaIsWritable metas (S.slots.key src) = true)
    (wDst : metaIsWritable metas (S.slots.key dst) = true) (hSrc : S.slots.acct src = srcA)
    (hMint : S.slots.acct mint = mintA) (hDst : S.slots.acct dst = dstA)
    (facts : SplTransferFacts srcA mintA dstA mintKey authKey amount decimals)
    (tokenId : S.slots.key tok = splTokenProgId := by rfl) (hMintKey : S.slots.key mint = mintKey := by rfl)
    (hAuthKey : S.slots.key auth = authKey := by rfl) :
    ConstructiveAuto.TransferInputs S.slots.sPre (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount decimals := by
  subst hSrc hMint hDst hMintKey hAuthKey
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  exact S.transferInputsOf distinct.1.2.1 wSrc wDst facts tokenId

/-- The two balance words of a transfer lie in the data of the dirty source and destination slots. -/
theorem transferWrites_dirty (S : LocalTxSetup c metas signers ix progId) {src dst : Fin metas.length}
    {dirty : List (Fin metas.length)} (hs : src ∈ dirty) (hd : dst ∈ dirty)
    (fs : 72 ≤ (S.slots.acct src).data.size)
    (fd : 72 ≤ (S.slots.acct dst).data.size) :
    ∀ x, ConstructiveAuto.transferBalanceWrites (S.slots.slotPtr src) (S.slots.slotPtr dst) x →
      dirtyData S.slots dirty x := by
  intro x hx
  rcases hx with hx | hx
  · exact WireAuto.in_dirtyData_padded (b := S.slots) hs rfl (off := 64) (w := 8) (fit64 fs) hx
  · exact WireAuto.in_dirtyData_padded (b := S.slots) hd rfl (off := 64) (w := 8) (fit64 fd) hx

end LocalTxSetup

namespace ChainTxSetup

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- The serialized `TransferInputs` of a classic SPL Token transfer between four distinct slots. The
    accounts and keys are named through equations (keys default to `rfl`), so callers never rewrite
    inside the bundle. -/
theorem transferInputs (S : ChainTxSetup c metas signers ix progId) {tok src mint dst auth : Fin metas.length}
    {srcA mintA dstA : ChainAcct} {mintKey authKey : Pubkey} {amount : UInt64} {decimals : UInt8}
    (distinct : [src, mint, dst, auth].Nodup) (wSrc : metaIsWritable metas (S.slots.key src) = true)
    (wDst : metaIsWritable metas (S.slots.key dst) = true) (hSrc : S.slots.acct src = srcA)
    (hMint : S.slots.acct mint = mintA) (hDst : S.slots.acct dst = dstA)
    (facts : SplTransferFacts srcA mintA dstA mintKey authKey amount decimals)
    (tokenId : S.slots.key tok = splTokenProgId := by rfl) (hMintKey : S.slots.key mint = mintKey := by rfl)
    (hAuthKey : S.slots.key auth = authKey := by rfl) :
    ConstructiveAuto.TransferInputs S.slots.sPre (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount decimals :=
  S.toLocal.transferInputs distinct wSrc wDst hSrc hMint hDst facts tokenId hMintKey hAuthKey

/-- The two balance words of a transfer lie in the data of the dirty source and destination slots. -/
theorem transferWrites_dirty (S : ChainTxSetup c metas signers ix progId) {src dst : Fin metas.length}
    {dirty : List (Fin metas.length)} (hs : src ∈ dirty) (hd : dst ∈ dirty)
    (fs : 72 ≤ (S.slots.acct src).data.size)
    (fd : 72 ≤ (S.slots.acct dst).data.size) :
    ∀ x, ConstructiveAuto.transferBalanceWrites (S.slots.slotPtr src) (S.slots.slotPtr dst) x →
      dirtyData S.slots dirty x :=
  S.toLocal.transferWrites_dirty hs hd fs fd

end ChainTxSetup


/-! ### 10. Self-tests and benchmarks -/

namespace SelfTest

open LeanSVM.Verify.AccountFrameAuto (DisjointSpans WallOf)

open Lean Elab Tactic in
local elab "check_chain_budget " label:str limit:num proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ limit.getNat * 1000 then
    throwError "{label.getString} used {used / 1000} heartbeats (limit {limit.getNat})"
  logInfo m!"{label.getString}: {used / 1000} heartbeats"

private abbrev LEDGER_MAGIC : UInt64 := 0x4c454447

/-- `0` initializes a state account, `1` bumps its counter after checking the magic written by `0`,
    and `2` transfers SPL tokens from `src` to `dst`, authorized by the signing user. -/
private def ledgerProg (input : Ptr) : SolanaM Unit := do
  let (state, user, src, mint, dst, tok, ix, _pid) ← Input.parse6 input
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    storeU64 (AccountView.dataPtr state) 0 LEDGER_MAGIC
  else if op == 1 then
    let m ← loadU64 (AccountView.dataPtr state) 0
    SolanaM.require (m == LEDGER_MAGIC) Err.invalidAccountData
    let n ← loadU64 (AccountView.dataPtr state) 8
    let n' ← checkedAdd64 n 1
    storeU64 (AccountView.dataPtr state) 8 n'
  else
    let amount ← loadU64 ix.ptr 1
    CPI.tokenTransferChecked tok src mint dst user amount 6

private def ledgerMetas (state user src mint dst : Pubkey) : List TxAccMeta :=
  [⟨state, true⟩, ⟨user, false⟩, ⟨src, true⟩, ⟨mint, false⟩, ⟨dst, true⟩,
    ⟨splTokenProgId, false⟩]

section Ledger

variable {c : Chain} {state user src mint dst pid : Pubkey} {ix : ByteArray}

local notation "L" => ledgerMetas state user src mint dst
local macro "slot!" : term => `(by simp [ledgerMetas])
local notation "dp" S => AccountView.dataPtr (TxSlotBundle.slotPtr (ChainTxSetup.slots S) 0)

private theorem ledger_init (S : ChainTxSetup c L [user] ix pid) (tag : byteArrayRead ix 0 = 0)
    (packet : 1 ≤ ix.size) (size : 16 ≤ (S.slots.acct ⟨0, slot!⟩).data.size) :
    ExecAuto.ExecFramed (ledgerProg ACC_MEM_LO) S.slots.sPre (dirtyData S.slots [⟨0, slot!⟩])
      (fun _ t => t = S.slots.sPre.writeU64 ((dp S) + 0) LEDGER_MAGIC) := by
  have f := S.facts 0 slot!
  have g₀ := f.field (off := 0) (w := 8) (by
      change 0 + 8 ≤ _
      omega)
  have op := S.ixTag 0 packet tag
  have hp := TxForward.fwd_parse6 S.slots slot!
  unfold ledgerProg
  svm_chain_fwd S using [hp]

private theorem ledger_bump (S : ChainTxSetup c L [user] ix pid) (tag : byteArrayRead ix 0 = 1)
    (packet : 1 ≤ ix.size) (size : 16 ≤ (S.slots.acct ⟨0, slot!⟩).data.size)
    (magic : S.slots.sPre.readU64 ((dp S) + 0) = LEDGER_MAGIC)
    (fits : (S.slots.sPre.readU64 ((dp S) + 8)).toNat + (1 : UInt64).toNat < 2 ^ 64) :
    ExecAuto.ExecFramed (ledgerProg ACC_MEM_LO) S.slots.sPre (dirtyData S.slots [⟨0, slot!⟩])
      (fun _ t => t = S.slots.sPre.writeU64 ((dp S) + 8) (S.slots.sPre.readU64 ((dp S) + 8) + 1)) := by
  have f := S.facts 0 slot!
  have g₈ := f.field (off := 8) (w := 8) (by
      change 8 + 8 ≤ _
      omega)
  have op₀ := S.ixTag_ne 0 packet tag (w := 0) (by decide)
  have op₁ := S.ixTag 0 packet tag
  have mg : (S.slots.sPre.readU64 ((dp S) + 0) == LEDGER_MAGIC) = true := beq_iff_eq.mpr magic
  have hp := TxForward.fwd_parse6 S.slots slot!
  unfold ledgerProg
  svm_chain_fwd S using [hp]

private theorem ledger_exit (S : ChainTxSetup c L [user] ix pid) (tag : byteArrayRead ix 0 = 2)
    (packet : 9 ≤ ix.size) {amount : UInt64} (amt : byteArrayReadU64 ix 1 = amount) {srcA mintA dstA : ChainAcct}
    (hSrc : S.slots.acct ⟨2, slot!⟩ = srcA) (hMint : S.slots.acct ⟨3, slot!⟩ = mintA)
    (hDst : S.slots.acct ⟨4, slot!⟩ = dstA) (spl : SplTransferFacts srcA mintA dstA mint user amount 6) :
    TxForward.TxExecution (ConstructiveAuto.transferBalanceWrites (S.slots.slotPtr 2) (S.slots.slotPtr 4))
      (ledgerProg ACC_MEM_LO) S.slots.sPre
      (fun _ t => splBalance t (S.slots.slotPtr 2) = splBalance S.slots.sPre (S.slots.slotPtr 2) - amount ∧
        splBalance t (S.slots.slotPtr 4) = splBalance S.slots.sPre (S.slots.slotPtr 4) + amount) := by
  have input := S.transferInputs (tok := ⟨5, slot!⟩) (src := ⟨2, slot!⟩) (mint := ⟨3, slot!⟩)
    (dst := ⟨4, slot!⟩)
    (auth := ⟨1, slot!⟩) (by simp)
    (S.metaWritable ⟨2, slot!⟩ rfl) (S.metaWritable ⟨4, slot!⟩ rfl) hSrc hMint hDst spl
  have room : StackRoom S.slots.sPre 377 := S.room (by decide)
  have signer : SplTokenSpecs.accCallerSigner S.slots.sPre (S.slots.slotPtr 1) = true :=
    S.toLocal.accCallerSigner (i := ⟨1, slot!⟩) (List.mem_singleton_self _)
  have op₀ := S.ixTag_ne 0 (by
      change 0 < _
      omega) tag (w := 0) (by decide)
  have op₁ := S.ixTag_ne 0 (by
      change 0 < _
      omega) tag (w := 1) (by decide)
  have word : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = amount :=
    (S.ixWord 1 (by
        change 1 + 8 ≤ _
        omega)).trans amt
  have hp := TxForward.fwd_parse6 S.slots slot!
  unfold ledgerProg
  generalize TxSlotBundle.slotPtr (ChainTxSetup.slots S) 0 = a₀ at *
  generalize TxSlotBundle.slotPtr (ChainTxSetup.slots S) 1 = a₁ at *
  generalize TxSlotBundle.slotPtr (ChainTxSetup.slots S) 2 = a₂ at *
  generalize TxSlotBundle.slotPtr (ChainTxSetup.slots S) 3 = a₃ at *
  generalize TxSlotBundle.slotPtr (ChainTxSetup.slots S) 4 = a₄ at *
  generalize TxSlotBundle.slotPtr (ChainTxSetup.slots S) 5 = a₅ at *
  svm_chain_fwd S using [hp]
  all_goals
    rw [← word]
    assumption

private theorem ledger_keys (keys : ((ledgerMetas state user src mint dst).map TxAccMeta.key).Nodup) :
    src ∉ [state, state] ∧ mint ∉ [state, state] ∧ dst ∉ [state, state] ∧ state ∉ [src, dst] := by
  simp only [ledgerMetas, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at keys ⊢
  exact ⟨⟨Ne.symm keys.1.2.1, Ne.symm keys.1.2.1⟩, ⟨Ne.symm keys.1.2.2.1, Ne.symm keys.1.2.2.1⟩,
    ⟨Ne.symm keys.1.2.2.2.1, Ne.symm keys.1.2.2.2.1⟩, keys.1.2.1, keys.1.2.2.2.1⟩

/-- **Benchmark**: three constructive Agave transactions (init, guarded counter update, SPL
    transfer), each consuming the committed state of the previous one. The composed trace keeps a
    foreign account bit-for-bit, `ChainDataBounded` holds at every step without re-proof, and the
    final balances and counter are exact. -/
private theorem ledger_three_tx {P : AgavePolicy} {c₀ : Chain} {foreign : Pubkey} {ix₀ ix₁ ix₂ : ByteArray}
    {amount : UInt64} {st srcA mintA dstA fa : ChainAcct}
    (hc : ChainDataBounded c₀) (keys : ((ledgerMetas state user src mint dst).map TxAccMeta.key).Nodup)
    (signed : P.Signed [user]) (hState : c₀.accts state = some st) (stLam : st.lamports ≠ 0)
    (stSize : st.data.size = 16) (counter : (byteArrayReadU64 st.data 8).toNat + 1 < 2 ^ 64)
    (hSrc : c₀.accts src = some srcA) (srcLam : srcA.lamports ≠ 0) (hMint : c₀.accts mint = some mintA)
    (hDst : c₀.accts dst = some dstA) (dstLam : dstA.lamports ≠ 0)
    (spl : SplTransferFacts srcA mintA dstA mint user amount 6)
    (hForeign : c₀.accts foreign = some fa) (faLam : fa.lamports ≠ 0) (out : foreign ∉ [state, state, src, dst])
    (tag₀ : byteArrayRead ix₀ 0 = 0) (tag₁ : byteArrayRead ix₁ 0 = 1) (tag₂ : byteArrayRead ix₂ 0 = 2)
    (amt : byteArrayReadU64 ix₂ 1 = amount) (len₀ : 1 ≤ ix₀.size ∧ ix₀.size ≤ PACKET_DATA_SIZE)
    (len₁ : 1 ≤ ix₁.size ∧ ix₁.size ≤ PACKET_DATA_SIZE)
    (len₂ : 9 ≤ ix₂.size ∧ ix₂.size ≤ PACKET_DATA_SIZE) :
    ∃ c₃, ConstructiveChainTrace P pid ledgerProg [state, state, src, dst] c₀ c₃ ∧
      c₃.accts foreign = some fa ∧
      byteArrayReadU64 (c₃.acctOrEmpty state).data 8 = byteArrayReadU64 st.data 8 + 1 ∧
      (c₃.acctOrEmpty src).splAmount = srcA.splAmount - amount ∧
      (c₃.acctOrEmpty dst).splAmount = dstA.splAmount + amount := by
  have ⟨srcOut, mintOut, dstOut, stateOut⟩ := ledger_keys keys
  check_chain_budget "3-tx constructive Agave trace (init, update, SPL transfer)" 5000
    have count : (ledgerMetas state user src mint dst).length ≤ MAX_TX_ACCOUNTS := by
        change 6 ≤ 255
        decide
    have liveOf : ∀ {c' : Chain}, (∀ k, (c'.acctOrEmpty k).lamports = (c₀.acctOrEmpty k).lamports) →
        ∀ key, metaIsWritable (ledgerMetas state user src mint dst) key = true →
        ∀ a, c'.accts key = some a → a.lamports ≠ 0 := by
      intro c' hLam key hw a ha
      rw [← acctOrEmpty_of_lookup ha, hLam key]
      simp [ledgerMetas, metaIsWritable] at hw
      rcases hw with rfl | rfl | rfl
      · exact acctOrEmpty_of_lookup hState ▸ stLam
      · exact acctOrEmpty_of_lookup hSrc ▸ srcLam
      · exact acctOrEmpty_of_lookup hDst ▸ dstLam
    have e₀' : (0 : UInt64).toNat = 0 := rfl
    have e₈ : (8 : UInt64).toNat = 8 := rfl
    -- tx 1: init
    let S₀ : ChainTxSetup c₀ (ledgerMetas state user src mint dst) [user] ix₀ pid :=
      ⟨hc, count, len₀.2, keys⟩
    have f₀ := S₀.facts 0 slot!
    have a₀ : S₀.slots.acct ⟨0, slot!⟩ = st :=
      (S₀.acct_eq ⟨0, slot!⟩ state).trans (acctOrEmpty_of_lookup hState)
    have size₀ : (S₀.slots.acct ⟨0, slot!⟩).data.size = 16 := by rw [a₀, stSize]
    obtain ⟨_, p₁, rfl⟩ := constructive_agave_step_of_execFramed (P := P) S₀ signed
      (ledger_init S₀ tag₀ len₀.1 (by
          rw [size₀]
          decide)) (by svm_slots_writable)
      (fun i hi => by
        rcases List.mem_singleton.mp hi with rfl
        exact a₀ ▸ stLam)
      (liveOf fun _ => rfl)
    -- tx 2: the guarded update reads the magic written by tx 1 and the counter carried through it
    let S₁ : ChainTxSetup _ (ledgerMetas state user src mint dst) [user] ix₁ pid :=
      ⟨p₁.bounded, count, len₁.2, keys⟩
    have f₁ := S₁.facts 0 slot!
    have g₀ := f₀.field (off := 0) (w := 8) (by
        rw [size₀]
        decide)
    have g₈ := f₀.field (off := 8) (w := 8) (by
        rw [size₀]
        decide)
    have disj : spansDisjoint (AccountView.dataPtr (S₀.slots.slotPtr 0) + 0) 8
        (AccountView.dataPtr (S₀.slots.slotPtr 0) + 8) 8 := Or.inl (by omega)
    have a₁ := S₁.acct_eq ⟨0, slot!⟩ state
    have size₁ : (S₁.slots.acct ⟨0, slot!⟩).data.size = 16 := by
      rw [a₁, (p₁.shape state).size, acctOrEmpty_of_lookup hState, stSize]
    have m₁ := f₁.readU64 0 (by
        rw [size₁]
        decide)
    have n₁ := f₁.readU64 8 (by
        rw [size₁]
        decide)
    rw [a₁] at m₁ n₁
    have magic := m₁.trans ((p₁.readU64 (List.mem_singleton_self _) state 0 (by
        rw [size₀]
        decide)).trans
      (readU64_writeU64_same' _ _ _))
    have carried := n₁.trans ((p₁.readU64 (List.mem_singleton_self _) state 8 (by
        rw [size₀]
        decide)).trans
      ((readU64_writeU64_disjoint_span _ _ _ _ g₀.2.1 g₈.2.1 disj).trans
        (f₀.readU64 8 (by
            rw [size₀]
            decide))))
    rw [a₀] at carried
    obtain ⟨_, p₂, rfl⟩ := constructive_agave_step_of_execFramed (P := P) S₁ signed
      (ledger_bump S₁ tag₁ len₁.1 (by
          rw [size₁]
          decide) magic (by
          rw [carried]
          exact counter))
      (by svm_slots_writable)
      (fun i hi => by
        rcases List.mem_singleton.mp hi with rfl
        exact (congrArg ChainAcct.lamports a₁).trans (p₁.lamports_all state) ▸
          acctOrEmpty_of_lookup hState ▸ stLam)
      (liveOf p₁.lamports_all)
    -- tx 3: SPL transfer of `amount` from `src` to `dst`, authorized by `user`
    let S₂ : ChainTxSetup _ (ledgerMetas state user src mint dst) [user] ix₂ pid :=
      ⟨p₂.bounded, count, len₂.2, keys⟩
    have tr₂ := p₁.chain.trans p₂.chain
    have eSrc : S₂.slots.acct ⟨2, slot!⟩ = srcA :=
      (S₂.acct_eq ⟨2, slot!⟩ src).trans ((tr₂.view src srcOut).trans (acctOrEmpty_of_lookup hSrc))
    have eMint : S₂.slots.acct ⟨3, slot!⟩ = mintA :=
      (S₂.acct_eq ⟨3, slot!⟩ mint).trans ((tr₂.view mint mintOut).trans (acctOrEmpty_of_lookup hMint))
    have eDst : S₂.slots.acct ⟨4, slot!⟩ = dstA :=
      (S₂.acct_eq ⟨4, slot!⟩ dst).trans ((tr₂.view dst dstOut).trans (acctOrEmpty_of_lookup hDst))
    have fit₂ : 72 ≤ (S₂.slots.acct ⟨2, slot!⟩).data.size := by
        rw [eSrc, spl.srcSize]
        decide
    have fit₄ : 72 ≤ (S₂.slots.acct ⟨4, slot!⟩).data.size := by
        rw [eDst, spl.dstSize]
        decide
    have exit := ledger_exit S₂ tag₂ len₂.1 amt eSrc eMint eDst spl
    have writes := S₂.transferWrites_dirty (dirty := [⟨2, slot!⟩, ⟨4, slot!⟩]) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) fit₂ fit₄
    have wr : ∀ i ∈ ([⟨2, slot!⟩, ⟨4, slot!⟩] : List (Fin 6)),
        metaIsWritable (ledgerMetas state user src mint dst) (S₂.slots.key i) = true := by svm_slots_writable
    obtain ⟨t₃, p₃, b₃⟩ := constructive_agave_step_of_txExecution (P := P) S₂ signed exit writes wr
      (fun i hi => by
        rcases List.mem_cons.mp hi with rfl | hi
        · exact eSrc ▸ srcLam
        · rcases List.mem_singleton.mp hi with rfl
          exact eDst ▸ dstLam)
      (liveOf fun k => (p₂.lamports_all k).trans (p₁.lamports_all k))
    have counted := (p₂.readU64 (List.mem_singleton_self _) state 8 (by
        rw [size₁]
        decide)).trans
      ((readU64_writeU64_same' _ _ _).trans (congrArg (· + 1) carried))
    have srcAmt := (p₃.splAmount List.mem_cons_self src fit₂).trans b₃.1
    have dstAmt := (p₃.splAmount (List.mem_cons_of_mem _ List.mem_cons_self) dst fit₄).trans b₃.2
    rw [(S₂.facts 2 slot!).splAmount fit₂, eSrc] at srcAmt
    rw [(S₂.facts 4 slot!).splAmount fit₄, eDst] at dstAmt
    refine ⟨_, ?_, ((tr₂.trans p₃.chain).lookup out hForeign faLam), ?_, srcAmt, dstAmt⟩
    · svm_agave_chain [p₁, p₂, p₃]
    · rw [p₃.view state stateOut]
      exact counted

/-! #### Local six-account dispatch and composition -/

svm_struct Counter where
  | magic : u32 @ 0
  | value : u64 @ 8

private def counterDispatch (input : Ptr) : SolanaM Unit := do
  let (st, auth, _, _, _, _, ins, pid) ← Input.parseStrict6 input Err.invalidAccountData
  let tag ← loadU8 ins.ptr 0
  if tag == 1 then
    checkHeader st auth pid Counter.size 7
    let n ← Counter.get_value (AccountView.dataPtr st)
    Counter.set_value (AccountView.dataPtr st) (n + 1)
  else SolanaM.fail Err.invalidInstructionData

local macro "sidx" : term => `(⟨0, slot!⟩)
local notation "baseOf" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)

private theorem counter_run (S : LocalTxSetup c L [user] ix pid) (owner : (S.slots.acct sidx).owner = pid)
    (size : (S.slots.acct sidx).data.size = Counter.size.toNat)
    (magic : byteArrayReadU32 (S.slots.acct sidx).data 0 = 7)
    (packet : 0 < ix.size) (tag : byteArrayRead ix 0 = 1) :
    ExecAuto.ExecFramed (counterDispatch ACC_MEM_LO) S.slots.sPre (dirtyData S.slots [sidx])
      (fun _ t => Counter.read t (baseOf S) =
        { Counter.read S.slots.sPre (baseOf S) with value := (Counter.read S.slots.sPre (baseOf S)).value + 1 }) := by
  check_chain_budget "6-account local dispatch (parse, tag, header, typed update)" 1500
    have f := S.facts 0 slot!
    have header := fwd_checkHeader (len := Counter.size) f (S.facts 1 slot!) owner size (by decide) magic
      (S.metaWritable sidx rfl) (List.mem_singleton_self _)
    have span := f.spanValid (w := Counter.size) (Nat.le_of_eq size.symm)
    have get := (Counter.get_value_ok_iff (baseOf S) _ S.slots.sPre _).mpr ⟨rfl, rfl⟩
    unfold counterDispatch
    apply fwd_read_bind (fwd_parseAccounts_N 6 S slot! strict Err.invalidAccountData)
    apply fwd_read_bind (TxForward.fwd_loadU8 _ _ _)
    rw [ite_eq_left (S.ixTag 0 packet tag)]
    apply fwd_read_bind header
    apply ExecAuto.ExecFramed.weaken (fwd_struct_load_store
      (set := fun v => Counter.set_value (baseOf S) (v + 1)) get (Counter.set_value_succeeds _ _ _ span))
    exact S.dataFootprint (i := sidx) List.mem_cons_self (Nat.le_of_eq size.symm)

private theorem counter_commit {P : AgavePolicy} (S : LocalTxSetup c L [user] ix pid)
    (signed : P.Signed [user]) (owner : (c.acctOrEmpty state).owner = pid)
    (size : (c.acctOrEmpty state).data.size = Counter.size.toNat)
    (magic : (Counter.readBytes (c.acctOrEmpty state).data).magic = 7)
    (packet : 0 < ix.size) (tag : byteArrayRead ix 0 = 1)
    (live : ∀ i : Fin 6, metaIsWritable L (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    ∃ t, LocalStepPost P pid counterDispatch S [sidx] t ∧
      Counter.readBytes ((commitTx c L [user] t).acctOrEmpty state).data =
        { Counter.readBytes (c.acctOrEmpty state).data with
          value := (Counter.readBytes (c.acctOrEmpty state).data).value + 1 } := by
  check_chain_budget "6-account local commit and exact struct readback" 1500
    have acct := S.acct_eq sidx state
    have len := (congrArg (fun a : ChainAcct => a.data.size) acct).trans size
    have fit := Nat.le_of_eq len.symm
    have start := (S.facts 0 slot!).readStruct (svm_codec Counter) fit
    have pre := start.trans (congrArg (fun a : ChainAcct => Counter.readBytes a.data) acct)
    obtain ⟨t, p, post⟩ := constructive_local_step_of_execFramed S signed
      (counter_run S (acct ▸ owner) len (acct ▸ magic) packet tag) (by svm_slots_writable) live
    have read := (p.readback (S.metaWritable sidx rfl)).readStruct (svm_codec Counter) fit
    exact ⟨t, p, read.trans (post.trans (congrArg (fun a : Counter => { a with value := a.value + 1 }) pre))⟩

/-- Both invocations parse and execute the entrypoint. The second guard consumes committed bytes. -/
private theorem local_two_tx {P : AgavePolicy} {foreign : Pubkey}
    (sizes : ∀ m ∈ L, ∀ a, c.accts m.key = some a → a.data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (keys : ((L).map TxAccMeta.key).Nodup) (signed : P.Signed [user])
    (live : ∀ k, metaIsWritable L k = true → (c.acctOrEmpty k).lamports ≠ 0)
    (owner : (c.acctOrEmpty state).owner = pid) (size : (c.acctOrEmpty state).data.size = Counter.size.toNat)
    (magic : (Counter.readBytes (c.acctOrEmpty state).data).magic = 7) (tag : byteArrayRead ix 0 = 1)
    (packet : 0 < ix.size ∧ ix.size ≤ PACKET_DATA_SIZE) (out : foreign ∉ (L).map TxAccMeta.key) :
    ∃ c', ConstructiveLocalTrace P pid counterDispatch ((L).map TxAccMeta.key ++ (L).map TxAccMeta.key) c c' ∧
      c'.accts foreign = c.accts foreign ∧ (Counter.readBytes (c'.acctOrEmpty state).data).value =
        (Counter.readBytes (c.acctOrEmpty state).data).value + 1 + 1 := by
  check_chain_budget "6-account local setup and two committed counter transactions" 1500
    let S : LocalTxSetup c L [user] ix pid := .ofLookups sizes (show 6 ≤ 255 by decide) packet.2 keys
    have lam₁ : ∀ i : Fin 6, metaIsWritable L (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0 := by
      intro i hw
      rw [S.acct_eq i (S.slots.key i) rfl]
      exact live _ hw
    obtain ⟨_, p, first⟩ := counter_commit S signed owner size magic packet.1 tag lam₁
    have shape := p.shape state
    let S' := p.chain.setup S
    have lam₂ : ∀ i : Fin 6, metaIsWritable L (S'.slots.key i) = true → (S'.slots.acct i).lamports ≠ 0 := by
      intro i hw
      have hK : S'.slots.key i = S.slots.key i := by dsimp only [TxSlotBundle.key, TxSlotBundle.accMeta]
      have hw' : metaIsWritable L (S.slots.key i) = true := hK ▸ hw
      rw [S'.acct_eq i (S'.slots.key i) rfl, hK, p.lamports_eq hw']
      exact lam₁ i hw'
    obtain ⟨_, q, second⟩ := counter_commit S' signed (shape.owner.trans owner) (shape.size.trans size)
      ((congrArg Counter.magic first).trans magic) packet.1 tag lam₂
    have tr := p.chain.snoc q
    have foreignEq := (q.lookup (key := foreign) out).trans (p.lookup out)
    refine ⟨_, tr, foreignEq, ?_⟩
    rw [second, first]

end Ledger


/-! #### One-step setup facts -/

private def eightMetas (k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇ : Pubkey) : List TxAccMeta :=
  [⟨k₀, false⟩, ⟨k₁, true⟩, ⟨k₂, true⟩, ⟨k₃, false⟩,
    ⟨k₄, true⟩, ⟨k₅, true⟩, ⟨k₆, false⟩, ⟨k₇, false⟩]

/-- **Benchmark**: every derived fact of an eight-account transaction from one `ChainTxSetup`. -/
private theorem eight_slot_facts {c : Chain} {k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇ pid : Pubkey} {ix : ByteArray}
    (S : ChainTxSetup c (eightMetas k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇) [k₀] ix pid)
    (tok : 165 ≤ (S.slots.acct ⟨5, by simp [eightMetas]⟩).data.size) :
    ValidSerializedInput (serializeTx c (eightMetas k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇) [k₀] ix pid) ACC_MEM_LO
        (txAccSpecs c (eightMetas k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇) [k₀]) (UInt64.ofNat ix.size) ∧
      AgaveTxEnv c (eightMetas k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇) [k₀] ix pid
        (serializeTx c (eightMetas k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇) [k₀] ix pid) 4096 ∧
      (∀ k (hk : k < 8), SlotFacts S.slots k hk) ∧
      DisjointSpans ((List.finRange 8).map fun (i : Fin 8) =>
        (AccountView.dataPtr (S.slots.slotPtr i), UInt64.ofNat (S.slots.acct i).data.size)) ∧
      S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsSignerOffset) ≠ 0 ∧
      S.slots.sPre.readU8 (S.slots.slotPtr 4 + ABI.accIsWritableOffset) ≠ 0 ∧
      splBalance S.slots.sPre (S.slots.slotPtr 5) = (S.slots.acct ⟨5, by simp [eightMetas]⟩).splAmount ∧
      splMint S.slots.sPre (S.slots.slotPtr 5) = (S.slots.acct ⟨5, by simp [eightMetas]⟩).splMint ∧
      splOwner S.slots.sPre (S.slots.slotPtr 5) = (S.slots.acct ⟨5, by simp [eightMetas]⟩).splOwner := by
  check_chain_budget "8-account setup: validity, env, slot facts, pairwise disjointness, SPL reads" 2500
    have f₅ := S.facts 5 (by simp [eightMetas])
    exact ⟨S.valid, S.env (by decide), S.facts,
      S.regions_disjoint (List.finRange _) (List.nodup_finRange _) _
        (fun _ _ => Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _)),
      (S.facts 0 (by simp [eightMetas])).signer_ne (List.mem_singleton_self _),
      (S.facts 4 (by simp [eightMetas])).writable_ne (S.metaWritable ⟨4, by simp [eightMetas]⟩ rfl),
      f₅.splAmount (by omega), f₅.splMint (by omega), f₅.splOwner (by omega)⟩

/-! #### Composition and raw-write tactics -/

/-- `svm_agave_chain` composes pieces, inserting a slot advance, and widens the touched set. -/
private theorem chain_compose {P : AgavePolicy} {progId : Pubkey} {prog : SvmProgram} {c₀ c₁ c₂ c₃ : Chain}
    {a b : Pubkey} {slot : UInt64}
    (h₁ : ConstructiveChainTrace P progId prog [a] c₀ c₁)
    (h₂ : ConstructiveChainTrace P progId prog [b] c₁ c₂)
    (h₃ : ConstructiveChainTrace P progId prog [a] c₂ c₃) (hs : c₃.slot.toNat ≤ slot.toNat) :
    ConstructiveChainTrace P progId prog [b, a] c₀ (advanceSlot c₃ slot) := by
  have tick := ConstructiveChainTrace.tick (P := P) (progId := progId) (prog := prog) h₃.bounded hs
  svm_agave_chain [h₁, h₂, h₃, tick]

/-- The same pieces as a plain `ProgramAgaveTrace`. -/
private theorem chain_trace {P : AgavePolicy} {progId : Pubkey} {prog : SvmProgram} {c₀ c₁ c₂ : Chain}
    {a b : Pubkey} (h₁ : ConstructiveChainTrace P progId prog [a] c₀ c₁)
    (h₂ : ConstructiveChainTrace P progId prog [b] c₁ c₂) : P.Trace progId prog c₀ c₂ := by
  svm_agave_chain [h₁, h₂]

/-- A raw-write chain inside dirty account data keeps the dirty-data frame. -/
private theorem raw_dirty_frame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 2) (nd : ∀ i, b.nonDup i = true)
    (size₀ : 16 ≤ (b.acct 0).data.size) (size₁ : 40 ≤ (b.acct 1).data.size) (v : UInt64) (w : UInt8)
    (k : Pubkey) :
    MemStackOr b.sPre (writePubkey ((b.sPre.writeU64 (b.dataPtr 0 + 8) v).writeU8 (b.dataPtr 1) w)
      (b.dataPtr 1 + 8) k) (dirtyData b [0, 1]) := by
  have nd₀ := nd 0
  have nd₁ := nd 1
  svm_dirty_frame

/-- `svm_raw_close` reads through an inline raw-write chain. -/
private theorem raw_close {s : SvmState} {p : Ptr} {v : UInt64} {w : UInt8} (hv : SpanValid p 16) :
    ((s.writeU64 p v).writeU8 (p + 8) w).readU64 p = v := by
  have g := hv.field_noWrap (off := 8) (w := 1) (by decide)
  have g₀ := hv.field_noWrap (off := 0) (w := 8) (by decide)
  simp only [u64_add_0] at g₀
  svm_raw_close

/-- Raw writes compose into one `StepFrame` with `svm_step_compose`. -/
private theorem raw_step_frame {s : SvmState} {p q : Ptr} {v : UInt64} {w : UInt8} :
    StepFrame (fun x => WSpan p 8 x ∨ WSpan q 1 x) 0 s ((s.writeU64 p v).writeU8 q w) := by
  have h₁ := StepFrame.writeU64 s p v
  have h₂ := StepFrame.writeU8 (s.writeU64 p v) q w
  svm_step_compose
end SelfTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.ConstructiveChainAuto.")

end LeanSVM.Verify.ConstructiveChainAuto
