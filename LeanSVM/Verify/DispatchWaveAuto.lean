/- LeanSVM.Verify.DispatchWaveAuto: dispatch-wide frame, invariant and backward-guard automation. `DispatchTable`
   (over `HandlerAuto.opDispatch`), `dispatch_preserves`, `FieldFrameAcrossOps`, `commitTx` readbacks, three tactics. -/
import LeanSVM.Verify.ChainInvTactic
import LeanSVM.Verify.ChainLegSum
import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.MetaTacticCore
set_option autoImplicit false
namespace LeanSVM.Verify.DispatchWaveAuto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.ChainLegSum LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.MultiAccountFrameAuto LeanSVM.Verify.DispatchFrameTactic LeanSVM.Verify.OwnerNiAuto
open LeanSVM.Verify.AccountFrameAuto (StepFrame)
open LeanSVM.Verify.SymExec (WSpan)
/-! ### 1. `DispatchTable`, `dispatchEntry` & `dispatch_preserves` -/
/-- An opcode dispatch table, tried in order: opcode bytes with their handlers over the shared argument `ι`. -/
abbrev DispatchTable (ι : Type) := List (UInt8 × (ι → SolanaM Unit))
variable {ι : Type} {tbl : DispatchTable ι} {dflt : ι → SolanaM Unit} {progId k : Pubkey} {prog : SvmProgram}
variable {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {n : Nat}
variable {guard G : ByteArray → Prop} {P : List Pubkey → Chain → Chain → Prop} {c c' c0 cN c1 c2 c3 : Chain}
variable {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
variable {sPost : SvmState} {f : FieldSpan} {writers : List UInt8} {W : Ptr → Prop} {keys : List Pubkey}
/-- `if op == k₀ then h₀ x else if op == k₁ then h₁ x else ... else dflt x`, as a `HandlerAuto.opDispatch`. -/
abbrev DispatchTable.run (tbl : DispatchTable ι) (dflt : ι → SolanaM Unit) (op : UInt8) (x : ι) : SolanaM Unit :=
  HandlerAuto.opDispatch op (tbl.map fun b => (b.1, b.2 x)) (dflt x)
/-- The default branch never succeeds (for a `SolanaM.fail` default this is `DoStep.do_fail_ne_ok`). -/
def Rejects (dflt : ι → SolanaM Unit) : Prop := ∀ x s t, dflt x s ≠ .ok () t
/-- Canonical entrypoint: parse, require one instruction byte, dispatch on `ix[0]`. -/
def dispatchEntry (tbl : DispatchTable ι) (dflt : ι → SolanaM Unit) (err : UInt64)
    (arg : UInt64 → AccountView → ByteSlice → Ptr → ι) : SvmProgram := fun input => do
  let (n, acc0, ix, pid) ← Input.parseIxOnly input
  SolanaM.require (ix.len ≥ 1) err
  let op ← loadU8 ix.ptr 0
  tbl.run dflt op (arg n acc0 ix pid)
abbrev ixOpcode (ix : ByteArray) : UInt8 := byteArrayRead ix 0
/-- Every successful transaction of `m` whose instruction satisfies `G` gives `P signers pre post`. -/
def TxPreserves (progId : Pubkey) (m : SolanaM Unit) (G : ByteArray → Prop) (P : List Pubkey → Chain → Chain → Prop) :=
  ∀ c metas signers ix hCpi sPost, G ix → AgaveTxBounds c metas signers ix → CpiPolicyAgave progId hCpi →
    m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost → P signers c (commitTx c metas signers sPost)
/-- The handler argument of a transaction, as a function of the pre-chain and the transaction. -/
abbrev TxArg (ι : Type) := Chain → List TxAccMeta → List Pubkey → ByteArray → ι
/-- Per-opcode obligation: a successful opcode-`op` transaction of `h` on its routed argument gives `P`. -/
def BranchPreserves (progId : Pubkey) (argOf : TxArg ι) (op : UInt8) (h : ι → SolanaM Unit)
    (P : List Pubkey → Chain → Chain → Prop) : Prop :=
  ∀ c metas signers ix hCpi sPost, ixOpcode ix = op → AgaveTxBounds c metas signers ix → CpiPolicyAgave progId hCpi →
    h (argOf c metas signers ix) (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
    P signers c (commitTx c metas signers sPost)
/-- `prog` routes every successful transaction through `tbl` on opcode `ix[0]` at argument `argOf`. -/
def Routes (progId : Pubkey) (prog : SvmProgram) (tbl : DispatchTable ι) (dflt : ι → SolanaM Unit)
    (argOf : TxArg ι) : Prop :=
  ∀ c metas signers ix hCpi sPost, AgaveTxBounds c metas signers ix →
    prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost → tbl.run dflt (ixOpcode ix)
      (argOf c metas signers ix) (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost
/-- The argument `dispatchEntry` hands its handlers: count, first account, instruction slice, program id. -/
abbrev entryArg (arg : UInt64 → AccountView → ByteSlice → Ptr → ι) : TxArg ι := fun c metas signers ix =>
  let specs := txAccSpecs c metas signers
  arg (UInt64.ofNat specs.length) (accPtr ACC_MEM_LO specs 0)
    ⟨afterAccsPtr ACC_MEM_LO specs + 8, UInt64.ofNat ix.size⟩ (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
theorem dispatchEntry_routes (progId : Pubkey) (tbl : DispatchTable ι) (dflt : ι → SolanaM Unit) (err : UInt64)
    (arg : UInt64 → AccountView → ByteSlice → Ptr → ι) :
    Routes progId (dispatchEntry tbl dflt err arg) tbl dflt (entryArg arg) := by
  intro c metas signers ix hCpi sPost hB hRun
  obtain ⟨hLen, hBody⟩ := dispatch_opcode_peel (body := fun n acc0 ix pid op => tbl.run dflt op (arg n acc0 ix pid))
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB) hRun
  have hOp := serializeTx_ix_byte c metas signers ix progId hB.2.2 (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hLen)
  rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at hOp
  exact (show (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = ixOpcode ix from hOp) ▸ hBody
/-- **Dispatch-wide preservation** on `ops`: a successful dispatch ran exactly one matching branch (`opDispatch_ok`). -/
theorem dispatch_preserves {ops : UInt8 → Prop} {argOf : TxArg ι} (hR : Routes progId prog tbl dflt argOf)
    (hD : Rejects dflt) (hBr : ∀ b ∈ tbl, ops b.1 → BranchPreserves progId argOf b.1 b.2 P) :
    TxPreserves progId (prog ACC_MEM_LO) (fun ix => ops (ixOpcode ix)) P := by
  intro c metas signers ix hCpi sPost hOp hB hPol hRun
  rcases HandlerAuto.opDispatch_ok (hR c metas signers ix hCpi sPost hB hRun) with ⟨m, hm, hok⟩ | ⟨_, hd⟩
  · obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have h1 : b.1 = ixOpcode ix := congrArg Prod.fst he
    have h2 : b.2 _ = m := congrArg Prod.snd he
    exact hBr b hb (h1 ▸ hOp) c metas signers ix hCpi sPost h1.symm hB hPol (h2 ▸ hok)
  · exact absurd hd (hD _ _ _)
/-- Lift to `executeChainTxnWithCpi` (a failed run reverts, so `P` must be reflexive). -/
theorem TxPreserves.exec (h : TxPreserves progId (prog ACC_MEM_LO) G P) (hRefl : ∀ sg c, P sg c c) (hG : G ix)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) :
    P signers c (executeChainTxnWithCpi c progId prog metas signers ix hCpi) := executeChainTxnWithCpi_preserves
  (Inv := P signers c) (hRefl signers c) fun sPost hOk => h c metas signers ix hCpi sPost hG hB hPol hOk
/-- Dispatch-wide chain invariant over any `ProgramAgaveTrace` (obligations may use `ExtendedSignerOk`). -/
theorem dispatch_inv_trace {Inv : Chain → Prop} (h : TxPreserves progId (prog ACC_MEM_LO) (fun _ => True)
      (fun sg c c' => ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas sg → Inv c → Inv c'))
    (hTick : ∀ c1 c2, Inv c1 → c1.slot.toNat ≤ c2.slot.toNat → c2.accts = c1.accts → Inv c2)
    (hExt : ∀ e c1 c2, Inv c1 → e ≠ progId → PlainExternalIxStep e isOffCurve isProgPda allowedSigners c1 c2 → Inv c2)
    (hInit : Inv c0) (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      guard c0 cN) : Inv cN := trace_preserves_inv_of_step hTick hExt
  (fun _ _ _ _ _ hInv hB hPol _ hSg => h.exec (fun _ _ _ => id) trivial hB hPol hSg hInv) hInit hTr
/-! ### 2. `FieldUnchanged` & `FieldFrameAcrossOps` -/
/-- Account `k` keeps its owner, its data size and every byte of the field `f` from `c` to `c'`. -/
def FieldUnchanged (k : Pubkey) (f : FieldSpan) (c c' : Chain) : Prop :=
  ∀ a, c.accts k = some a → a.lamports ≠ 0 →
    ∃ a', c'.accts k = some a' ∧ a'.lamports ≠ 0 ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ i, f.off.toNat ≤ i → i < f.endNat → byteArrayRead a'.data i = byteArrayRead a.data i
namespace FieldUnchanged
theorem refl : FieldUnchanged k f c c := fun _ h hLam => ⟨_, h, hLam, rfl, rfl, fun _ _ _ => rfl⟩
theorem trans (h1 : FieldUnchanged k f c1 c2) (h2 : FieldUnchanged k f c2 c3) : FieldUnchanged k f c1 c3 :=
  fun a hA hLam =>
    have ⟨a1, hA1, hL1, hO1, hS1, hB1⟩ := h1 a hA hLam
    have ⟨a2, hA2, hL2, hO2, hS2, hB2⟩ := h2 a1 hA1 hL1
    ⟨a2, hA2, hL2, hO2.trans hO1, hS2.trans hS1, fun i hl hu => (hB2 i hl hu).trans (hB1 i hl hu)⟩
theorem of_accts_eq (h : c2.accts = c1.accts) : FieldUnchanged k f c1 c2 := fun a g hLam => h ▸ refl a (h ▸ g) hLam
/-- A `u64` inside the field reads back identically. -/
theorem readU64 (h : FieldUnchanged k f c1 c2) {a a' : ChainAcct} (hA : c1.accts k = some a)
    (hA' : c2.accts k = some a') (hLam : a.lamports ≠ 0) {off : Nat}
    (hLo : f.off.toNat ≤ off) (hHi : off + 8 ≤ f.endNat) :
    byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off := by
  obtain ⟨a2, hA2, _, _, _, hBy⟩ := h a hA hLam
  cases hA'.symm.trans hA2
  exact byteArrayReadU64_eq_of_bytes fun i hi => hBy (off + i) (by omega) (by omega)
end FieldUnchanged
/-- Every opcode outside `writers` leaves field `f` of account `k` bit-for-bit unchanged. -/
abbrev FieldFrameAcrossOps (progId : Pubkey) (prog : SvmProgram) (k : Pubkey) (f : FieldSpan) (writers : List UInt8) :=
  TxPreserves progId (prog ACC_MEM_LO) (fun ix => ixOpcode ix ∉ writers) (fun _ => FieldUnchanged k f)
/-- **Whole trace**: if the trace invariant `Inv` (same obligations as `dispatch_inv_trace`) gates the `writers` off
    (`hGate`), field `f` of a program-owned account is bit-for-bit invariant across ANY `ProgramAgaveTrace`. -/
theorem FieldFrameAcrossOps.trace (h : FieldFrameAcrossOps progId prog k f writers) {Inv : Chain → Prop}
    (hGate : TxPreserves progId (prog ACC_MEM_LO) (ixOpcode · ∈ writers) fun _ c c' => Inv c → FieldUnchanged k f c c')
    (hInv : TxPreserves progId (prog ACC_MEM_LO) (fun _ => True) (fun _ c c' => Inv c → Inv c'))
    (hTick : ∀ c1 c2, Inv c1 → c1.slot.toNat ≤ c2.slot.toNat → c2.accts = c1.accts → Inv c2)
    (hExt : ∀ e c1 c2, Inv c1 → e ≠ progId → PlainExternalIxStep e isOffCurve isProgPda allowedSigners c1 c2 → Inv c2)
    (hInit : Inv c0) {a0 : ChainAcct} (hA : c0.accts k = some a0) (hOwn : a0.owner = progId)
    (hLam0 : a0.lamports ≠ 0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas guard c0 cN) :
    FieldUnchanged k f c0 cN :=
  (dispatch_inv_trace (Inv := fun c => Inv c ∧ FieldUnchanged k f c0 c)
    (fun c metas sg ix hCpi sPost _ hB hPol hRun _ hI => ⟨hInv c metas sg ix hCpi sPost trivial hB hPol hRun hI.1,
      hI.2.trans (if hw : ixOpcode ix ∈ writers then hGate c metas sg ix hCpi sPost hw hB hPol hRun hI.1
        else h c metas sg ix hCpi sPost hw hB hPol hRun)⟩)
    (fun c1 c2 hI hSlot hAcc => ⟨hTick c1 c2 hI.1 hSlot hAcc, hI.2.trans (.of_accts_eq hAcc)⟩)
    (fun e c1 c2 hI hNe hE => ⟨hExt e c1 c2 hI.1 hNe hE, hI.2.trans fun _ hA1 _ =>
      have ⟨a1', hA1', hL1', hO1, _⟩ := hI.2 a0 hA hLam0
      have ⟨lam', hMono, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hE.toAgaveExternalIxStep hA1' (hO1.trans hOwn)
      Option.some.inj (hA1'.symm.trans hA1) ▸
        ⟨{ a1' with lamports := lam' }, hPost,
          fun h0 => hL1' (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
            dsimp only at h0
            rw [h0] at hMono
            exact Nat.eq_zero_of_le_zero hMono))),
          rfl, rfl, fun _ _ _ => rfl⟩⟩)
    ⟨hInit, .refl⟩ hTr).2
/-! ### 3. `commitTx` Readback Bridges -/
/-- The footprint `W` misses the header (`owner`/`lamports`/`dataLen`) and the field `f` of every slot of `k`. -/
abbrev FieldAvoids (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (k : Pubkey) (f : FieldSpan)
    (W : Ptr → Prop) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(specIdxLt hj)).isDup = false →
    (metas[j]'hj).key = k → (∀ x, inSpanNat (slotBasePtr c metas signers j + 40) 48 x → ¬ W x) ∧
    ∀ i, f.off.toNat ≤ i → i < f.endNat → ¬ W (slotDataPtr c metas signers j + UInt64.ofNat i)
/-- Account memory outside `W` survives a `StepFrame` from the serialized pre-state. -/
private theorem stepFrame_acc_mem (hFr : StepFrame W n (serializeTxWithCpi c metas signers ix progId hCpi) sPost)
    (x : UInt64) (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hW : ¬ W x) :
    sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x :=
  hFr.mem x fun h => h.elim (fun hl => absurd hx (Nat.not_le.mpr (Nat.lt_of_lt_of_le hl
    (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide)))) hW
/-- **Untouched-field commit readback** from a `StepFrame` whose footprint avoids the field. -/
theorem commit_readback_untouched_field (f : FieldSpan) (hB : AgaveTxBounds c metas signers ix)
    (hFr : StepFrame W n (serializeTxWithCpi c metas signers ix progId hCpi) sPost)
    (hAvoid : FieldAvoids c metas signers k f W) :
    FieldUnchanged k f c (commitTx c metas signers sPost) := by
  intro a hA hLam
  have hLamPost : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(specIdxLt hj)).isDup = false →
      metaIsWritable metas k = true →
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) ≠ 0 := by
    intro j hj hkj hnd _
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by
      unfold Chain.acctOrEmpty
      rw [hkj, hA]
    have hNW := hI.2.1
    rw [hOr] at hNW
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAccLo := hI.1
    have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by omega)
    rw [h40] at hP40
    have hP72 := u64_add_toNat_noWrap
      (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := ABI.accLamportsOffset) (by
        rw [h72]
        omega)
    rw [h72] at hP72
    have hEq := readU64_eq_of_memEqRange
      (s1 := sPost) (s2 := serializeTxWithCpi c metas signers ix progId hCpi)
      (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) (by omega) fun x hx => by
        unfold inSpan at hx
        exact stepFrame_acc_mem hFr x (by omega) ((hAvoid j hj hnd hkj).1 x (by
          change inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 48 x
          unfold inSpanNat
          omega))
    rw [hEq, serializeTxWithCpi_readU64]
    have hPre := hI.2.2.2.2.2.1
    rw [hkj] at hPre
    simpa [Chain.acctOrEmpty, hA, hPre] using hLam
  have ⟨a', h1, hO, hSz, _, hBy⟩ := commitTx_preserves_frozen_bytes_of_mem_agree c metas signers ix progId
    hCpi sPost W k a (fun i => f.off.toNat ≤ i ∧ i < f.endNat) hB hA hLamPost (stepFrame_acc_mem hFr)
    fun j hj hnd hk =>
      ⟨fun x hx => (hAvoid j hj hnd hk).1 x (by
          have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
          have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by
            unfold Chain.acctOrEmpty
            rw [hk, hA]
          have hNW := hI.2.1
          rw [hOr] at hNW
          have h40 : (40 : UInt64).toNat = 40 := rfl
          have h80 : (80 : UInt64).toNat = 80 := rfl
          have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by omega)
          have hP80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by omega)
          rw [h40] at hP40
          rw [h80] at hP80
          change inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 48 x
          unfold inSlotOwnerDataLen at hx
          unfold inSpanNat at hx ⊢
          rcases hx with hOw | hDL
          · omega
          · omega),
       fun i _ hi => (hAvoid j hj hnd hk).2 i hi.1 hi.2⟩
  have hLam' : a'.lamports ≠ 0 := by
    by_cases hWrt : metaIsWritable metas k = true
    · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
      have hLA := commitTx_acctOrEmpty_writable_lamports c metas signers sPost hWrt hj hkj hnd
      simp only [Chain.acctOrEmpty, h1] at hLA
      rw [hLA]
      exact hLamPost j hj hkj hnd hWrt
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hA] at h1
      cases h1
      exact hLam
  exact ⟨a', h1, hLam', hO, hSz, fun i hl hu => hBy i ⟨hl, hu⟩⟩
/-- **Updated-`u64` commit readback**: a writable non-duplicate slot commits the post-state memory word. -/
theorem commit_readback_updated_u64 {a : ChainAcct} {j off : Nat} (hB : AgaveTxBounds c metas signers ix)
    (hFr : StepFrame W n (serializeTxWithCpi c metas signers ix progId hCpi) sPost)
    (hOld : c.accts k = some a) (hj : j < metas.length) (hk : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(specIdxLt hj)).isDup = false) (hWrt : metaIsWritable metas k = true)
    (hLamNz : sPost.readU64 (slotBasePtr c metas signers j + ABI.accLamportsOffset) ≠ 0)
    (hFit : off + 8 ≤ a.data.size) (hHdr : ∀ x, inSlotOwnerDataLen (slotBasePtr c metas signers j) x → ¬ W x) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      byteArrayReadU64 a'.data off = sPost.readU64 (slotDataPtr c metas signers j + UInt64.ofNat off) := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hMem : ∀ x, inSlotOwnerDataLen (slotBasePtr c metas signers j) x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x := fun x hx =>
    stepFrame_acc_mem hFr x (inSlotHeaderOrData_ge_accLo hI.1 hI.2.1
      (hx.elim Or.inl fun h => Or.inr (Or.inl h))) (hHdr x hx)
  obtain ⟨a', h1, hO, hSz, _, _, _, _, h64, _⟩ := commitTx_writable_slot_read c metas signers ix progId
    sPost k a hB hOld j hj hk hnd hWrt hLamNz (fun x hx => hMem x (Or.inl hx)) (fun x hx => hMem x (Or.inr hx))
  exact ⟨a', h1, hO, hSz, h64 off hFit⟩
/-- Finite-key account sum `∑ k ∈ keys, val (c.acctOrEmpty k)`. -/
abbrev acctSum (val : ChainAcct → Nat) (keys : List Pubkey) (c : Chain) := sumListMap (val <| c.acctOrEmpty ·) keys
/-- **Multi-account commit lift**: a `MultiSlotCommitFrame` shifts a sum by exactly its dirty keys' values. -/
theorem multiAccountCommitLift {val : ChainAcct → Nat} {dirty : List Nat} (hk : keys.Nodup)
    (fr : MultiSlotCommitFrame c metas signers sPost dirty) (hd : (dirtyKeysOfMetas metas dirty).Nodup)
    (hsub : ∀ x ∈ dirtyKeysOfMetas metas dirty, x ∈ keys) :
    acctSum val keys (commitTx c metas signers sPost) + acctSum val (dirtyKeysOfMetas metas dirty) c =
      acctSum val keys c + acctSum val (dirtyKeysOfMetas metas dirty) (commitTx c metas signers sPost) :=
  sumListMap_delta_nodup _ _ keys _ hk hd hsub fun _ _ hx => congrArg val (fr.untouched_acctOrEmpty hx)
/-! ### 4. Tactics: `svm_dispatch_cases`, `svm_field_unchanged`, `svm_peel_guard` -/
/-- Split `h : (if op == k₀ then h₀ else ... else dflt) s = .ok r t` (or a literal `DispatchTable.run`) into one goal
    per opcode, `h` staying the handler run. Opcode facts get hygienic names, a `SolanaM.fail` default is discharged. -/
syntax "svm_dispatch_cases " ident : tactic
macro_rules | `(tactic| svm_dispatch_cases $h:ident) => `(tactic| first
      | exact absurd $h (DoStep.do_fail_ne_ok _ _ _ _)
      | focus
          have hSplit := HandlerAuto.if_op_dispatch $h
          try clear $h
          rcases hSplit with ⟨hOp, $h⟩ | ⟨hNe, $h⟩
          try dsimp only at $h:ident
          try subst hOp
          rotate_left
          try svm_dispatch_cases $h
          rotate_right)
open Lean Elab Tactic Meta
open LeanSVM.Verify.MetaTacticCore

private def closeFieldUnchanged (g : MVarId) : MetaM (Option MVarId) := do
  if ← withReducible (tryAssumption g) then return none
  if ← tryCommit (do return (← applyConstR g ``FieldUnchanged.refl).isEmpty) then return none
  if ← tryCommit (do
      let [h] ← applyConstR g ``FieldUnchanged.of_accts_eq | return false
      withReducible (tryAssumption h)) then return none
  let lctx ← g.withContext getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← g.withContext (instantiateMVars d.type)
    if !(ty.isAppOf ``TxPreserves || ty.isAppOf ``FieldFrameAcrossOps) then continue
    let ok ← tryCommit <| g.withContext do
      let exec ← mkConstWithFreshMVarLevels ``TxPreserves.exec
      let (mvs, bis, _) ← forallMetaTelescope (← inferType exec)
      let some hIdx := bis.findIdx? (·.isExplicit) | return false
      unless ← withReducible (isDefEq (← inferType mvs[hIdx]!) ty) do return false
      mvs[hIdx]!.mvarId!.assign d.toExpr
      let spec := mkAppN exec (mvs.extract 0 (hIdx + 1))
      let gRefl :: rest ← withReducible (g.apply spec) | return false
      let (_, gRefl') ← gRefl.intros
      unless (← applyConstR gRefl' ``FieldUnchanged.refl).isEmpty do return false
      let allClosed ← rest.allM fun sg => do
        if ← sg.isAssigned then return true
        withReducible (tryAssumption sg)
      unless allClosed do return false
      (mvs.extract 0 (hIdx + 1)).allM (·.mvarId!.isAssigned)
    if ok then return none
  for mustClose in [true, false] do
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← g.withContext (instantiateMVars d.type)
      unless ty.isAppOf ``StepFrame do continue
      let res ← observing? <| g.withContext do
        let gB :: gFr :: gAvoid :: rest ← applyConstR g ``commit_readback_untouched_field
          | throwError "unexpected subgoals"
        unless ← withReducible (isDefEq (← gFr.getType) ty) do throwError "frame mismatch"
        gFr.assign d.toExpr
        unless ← withReducible (tryAssumption gB) do throwError "no bounds"
        unless ← rest.allM (·.isAssigned) do throwError "unresolved implicits"
        if mustClose then
          unless ← withReducible (tryAssumption gAvoid) do throwError "no avoid"
          return none
        else
          return some gAvoid
      if let some out := res then return out
  throwError "svm_field_unchanged: no hypothesis, equality, `TxPreserves` or matching `StepFrame` closes the goal"

/-- Close `FieldUnchanged k f c c'` by a hypothesis, reflexivity, an account-map equality, a `TxPreserves`, or a
    commit readback from a `StepFrame` hypothesis that reducibly matches the goal's states, preferring one whose
    `FieldAvoids` is in context (otherwise the first, leaving `FieldAvoids` as the goal). -/
elab "svm_field_unchanged" : tactic => do
  let g ← getMainGoal
  match ← closeFieldUnchanged g with
  | none => replaceMainGoal []
  | some rem => replaceMainGoal [rem]
/-- Peel the leading steps of `h : m s = .ok r t` by the head constant of each action (`requireSigner`,
    `requireWritable`, terminal `SolanaM.require`, else `svm_peel_step_ext`). Guards become `hGuard1`, `hGuard2`, ... -/
elab "svm_peel_guard " h:ident : tactic => withMainContext do
  let (run, hg) := (mkIdent (← mkFreshUserName `hPeelRun), mkIdent `hg)
  replaceMainGoal [← (← getMainGoal).rename (← getFVarId h) run.getId]
  let mut (guards, steps) := (0, 0)
  repeat
    let before := (← withMainContext getLCtx).findFromUserName? `hg |>.map (·.fvarId)
    let some (_, .app fn _, _) := (← withMainContext do instantiateMVars (← (← getFVarId run).getType)).eq? | break
    let isBind := fn.isAppOfArity ``Bind.bind 6
    let lem? := match (if isBind then fn.appFn!.appArg! else fn).getAppFn.constName?, isBind with
      | some ``AccountView.requireSigner, true | some ``LeanSVM.requireSigner, true => some ``bind_checkSigner_ok
      | some ``AccountView.requireWritable, true | some ``LeanSVM.requireWritable, true => some ``bind_checkWritable_ok
      | some ``SolanaM.require, false => some ``DoStep.do_require_ok
      | _, _ => none
    let tac ← match lem? with
      | some lem => `(tactic|
          (replace $run:ident := $(mkIdent lem) $run
           obtain ⟨$hg:ident, $run:ident⟩ := $run
           svm_norm_guard $hg))
      | none => `(tactic| svm_peel_step_ext $run)
    unless (isBind || lem?.isSome) && (← tryTactic (evalTactic tac)) do break
    steps := steps + 1
    let some d := (← withMainContext getLCtx).findFromUserName? `hg | continue
    if before != some d.fvarId then
      guards := guards + 1
      replaceMainGoal [← (← getMainGoal).rename d.fvarId (Name.mkSimple s!"hGuard{guards}")]
  replaceMainGoal [← (← getMainGoal).rename (← withMainContext (getFVarId run)) h.getId]
  if steps == 0 then throwError "svm_peel_guard: no peelable step in {h}"
/-! ### 5. Self-Test: Mock Dispatch With a Real Same-Account Store and a Gated Writer -/
namespace SelfTest
/-- Opcode 1 (never writes `[0, 8)`): signer and writable guards, then a REAL store into bytes `[8, 16)` of `a`. -/
private def hStamp (a : AccountView) : SolanaM Unit := do
  AccountView.requireSigner a
  checkWritable a
  storeU64 (AccountView.dataPtr a) 8 7
/-- Opcode 3, the ONLY writer of `[0, 8)`: re-initialises the balance word of a bankrupt (zero-balance) account. -/
private def hReset (a : AccountView) : SolanaM Unit := do
  let bal ← loadU64 (AccountView.dataPtr a) 0
  SolanaM.require (bal == 0) Err.invalidArgument
  storeU64 (AccountView.dataPtr a) 0 100
private def mockTable : DispatchTable AccountView := [(3, hReset), (1, hStamp)]
private abbrev mockDflt (_ : AccountView) : SolanaM Unit := SolanaM.fail Err.invalidInstructionData
private abbrev mockArg (_ : UInt64) (a : AccountView) (_ : ByteSlice) (_ : Ptr) : AccountView := a
private def mockProg : SvmProgram := dispatchEntry mockTable mockDflt Err.invalidInstructionData mockArg
variable {a : AccountView} {s t : SvmState}
/-- `svm_peel_guard` regressions: `requireSigner → checkWritable → storeU64`, then a run hypothesis named `hg`. -/
private theorem hStamp_run (hRun : hStamp a s = .ok () t) : s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ storeU64 (AccountView.dataPtr a) 8 7 s = .ok () t := by
  unfold hStamp at hRun
  svm_peel_guard hRun
  exact ⟨hGuard1, hGuard2, hRun⟩
private theorem hReset_run (hRun : hReset a s = .ok () t) :
    s.readU64 (AccountView.dataPtr a + 0) = 0 ∧ storeU64 (AccountView.dataPtr a) 0 100 s = .ok () t := by
  have hg := hRun
  unfold hReset at hg
  svm_peel_guard hg
  exact ⟨hGuard1, hg⟩
/-- Regression 3 (terminal `SolanaM.require`), and clean failure of all three tactics on non-matching input. -/
example (b : UInt64) (hRun : (loadU64 a 0 >>= fun v => SolanaM.require (v != b) 1) s = .ok () t) :
    s.readU64 (a + 0) ≠ b ∧ t = s := by
  svm_peel_guard hRun
  fail_if_success svm_peel_guard hRun
  fail_if_success svm_dispatch_cases hRun
  fail_if_success svm_field_unchanged
  exact ⟨hGuard1, hRun⟩
/-- `svm_dispatch_cases` regression: a run hypothesis itself named `hOp`, then the `DispatchTable.run` form. -/
example (op : UInt8) (hRun : (if op == 3 then hReset a else if op == 1 then hStamp a
    else SolanaM.fail Err.invalidInstructionData) s = .ok () t) :
    op ∈ [3, 1] ∧ (op = 1 → s.readU8 (a + ABI.accIsSignerOffset) ≠ 0) := by
  have hOp := hRun
  svm_dispatch_cases hOp
  · exact ⟨by decide, fun h1 => absurd h1 (by decide)⟩
  · exact ⟨by decide, fun _ => (hStamp_run hOp).1⟩
example (op : UInt8) (h : mockTable.run mockDflt op a s = .ok () t) : op ∈ [3, 1] := by
  svm_dispatch_cases h
  all_goals decide
private theorem spec0_nonDup : ∀ {metas : List TxAccMeta} (h0 : 0 < metas.length),
    ((txAccSpecs c metas signers)[0]'(specIdxLt h0)).isDup = false
  | _ :: _, _ => by simp [txAccSpecs, txAccSpecsAux, findKeyIdx]
/-- A word stored at offset `o ≤ 8` of slot 0's data misses the header and balance word of EVERY non-duplicate slot
    `j`, the same account (`j = 0`) included as long as `o = 8`. -/
private theorem slot0_store_avoids (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(specIdxLt hj)).isDup = false) {o : UInt64} (ho : o.toNat ≤ 8)
    (hjo : j = 0 → o.toNat = 8) :
    (∀ x, inSpanNat (slotBasePtr c metas signers j + 40) 48 x → ¬ WSpan (slotDataPtr c metas signers 0 + o) 8 x) ∧
    ∀ i, (0 : UInt64).toNat ≤ i → i < FieldSpan.endNat ⟨0, 8⟩ →
      ¬ WSpan (slotDataPtr c metas signers 0 + o) 8 (slotDataPtr c metas signers j + UInt64.ofNat i) := by
  have h0 : 0 < metas.length := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have : ABI.maxPermittedDataIncrease.toNat = 10240 ∧ (40 : UInt64).toNat = 40 := by decide
  have hI0 := (serializeTx_slot_info c metas signers ix Pubkey.zero hB h0 (spec0_nonDup h0)).2.1
  have hIj := (serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hnd).2.1
  have hSep : j ≠ 0 → _ := fun hne =>
    serializeTx_nonDup_disj_slots c metas signers ix Pubkey.zero hB h0 hj (Ne.symm hne) (spec0_nonDup h0) hnd
  obtain ⟨p, hp⟩ : ∃ p : Nat → Ptr, ∀ i, accPtr ACC_MEM_LO (txAccSpecs c metas signers) i = p i := ⟨_, fun _ => rfl⟩
  simp only [slotBasePtr, slotDataPtr, hp] at hI0 hIj hSep ⊢
  have hK : (p j).toNat = (p 0).toNat ∧ o.toNat = 8 ∨ _ := (Nat.eq_zero_or_pos j).imp (fun h => ⟨by rw [h], hjo h⟩)
    fun h => hSep (Nat.ne_of_gt h)
  have hD := And.intro (dataPtr_toNat_of_lt (a := p 0) (by omega)) (dataPtr_toNat_of_lt (a := p j) (by omega))
  have hW := u64_add_toNat_noWrap (a := AccountView.dataPtr (p 0)) (b := o) (by omega)
  have hH := u64_add_toNat_noWrap (a := p j) (b := 40) (by omega)
  refine ⟨fun x hx hw => ?_, fun i _ hi hw => ?_⟩
  · simp only [WSpan, inSpanNat] at hx hw
    omega
  · have hi : i < 8 := hi
    have hN := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hi (by decide))
    have hJ := u64_add_toNat_noWrap (a := AccountView.dataPtr (p j)) (b := UInt64.ofNat i) (by omega)
    unfold WSpan at hw
    omega
/-- `k` is a live program-owned account whose balance word `[0, 8)` is nonzero: the non-bankrupt trace invariant. -/
private def Solvent (progId k : Pubkey) (c : Chain) : Prop :=
  ∃ a, c.accts k = some a ∧ a.owner = progId ∧ a.lamports ≠ 0 ∧ 8 ≤ a.data.size ∧ byteArrayReadU64 a.data 0 ≠ 0
private theorem Solvent.frame (h : Solvent progId k c) (u : FieldUnchanged k ⟨0, 8⟩ c c') : Solvent progId k c' :=
  have ⟨_, hA, hO, hLam, hSz, hNz⟩ := h
  have ⟨a', hA', hLam', hO', hS', _⟩ := u _ hA hLam
  ⟨a', hA', hO'.trans hO, hLam', hS' ▸ hSz, (u.readU64 hA hA' hLam (off := 0) (by decide) (by decide)) ▸ hNz⟩
/-- Opcode 1 fixes the balance word of EVERY account although it stores into `[8, 16)` of the same account.
    `svm_field_unchanged` regression: it skips the older `True`-footprint frame without a `FieldAvoids` to pick
    the concrete `WSpan` store frame. -/
private theorem stamp_safe (progId k : Pubkey) :
    BranchPreserves progId (entryArg mockArg) 1 hStamp (fun _ => FieldUnchanged k ⟨0, 8⟩) := by
  intro c metas signers ix hCpi sPost _ hB _ hRun
  have _ := (StepFrame.of_storeU64 (hStamp_run hRun).2.2).weaken (W₂ := fun _ => True) fun _ _ => trivial
  have _ := StepFrame.of_storeU64 (hStamp_run hRun).2.2
  have _ : FieldAvoids c metas signers k ⟨0, 8⟩ (WSpan (slotDataPtr c metas signers 0 + 8) 8) :=
    fun j hj hnd _ => slot0_store_avoids hB hj hnd (by decide) fun _ => rfl
  svm_field_unchanged
/-- **The gate**: opcode 3 run from a `Solvent` state fixes the balance word of `k` (if `k` is in slot 0 the
    serialized balance is the nonzero chain balance, so the bankruptcy guard rejects). -/
private theorem reset_gated (progId k : Pubkey) : BranchPreserves progId (entryArg mockArg) 3 hReset
    (fun _ c c' => Solvent progId k c → FieldUnchanged k ⟨0, 8⟩ c c') := by
  intro c metas signers ix hCpi sPost _ hB _ hRun ⟨a, hA, _, _, hSz, hNz⟩
  obtain ⟨hZero, hSt⟩ := hReset_run hRun
  refine commit_readback_untouched_field _ hB (StepFrame.of_storeU64 hSt) fun j hj hnd hk =>
    slot0_store_avoids hB hj hnd (by decide) fun h0 => absurd ?_ hNz
  subst h0
  have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd 0
  simp only [Chain.acctOrEmpty, hk, hA] at hR
  simp only [serializeTxWithCpi_readU64, entryArg, mockArg] at hZero
  exact (hR hSz).symm.trans hZero
private theorem mock_rejects : Rejects mockDflt := fun _ s t => DoStep.do_fail_ne_ok _ () s t
/-- `FieldFrameAcrossOps` with a REAL writer: opcode 3 is the only opcode that can touch the balance word. -/
private theorem mock_fieldFrame (progId k : Pubkey) : FieldFrameAcrossOps progId mockProg k ⟨0, 8⟩ [3] :=
  dispatch_preserves (ops := (· ∉ [3])) (dispatchEntry_routes _ _ _ _ _) mock_rejects fun _ hb hNe =>
    List.mem_singleton.mp ((List.mem_cons.mp hb).resolve_left fun h => hNe (by simp [h])) ▸ stamp_safe progId k
/-- Dispatch-wide: from a solvent state EVERY opcode, the gated writer included, fixes the balance word. -/
private theorem mock_gated (progId k : Pubkey) : TxPreserves progId (mockProg ACC_MEM_LO) (fun _ => True)
    (fun _ c c' => Solvent progId k c → FieldUnchanged k ⟨0, 8⟩ c c') :=
  dispatch_preserves (ops := fun _ => True) (dispatchEntry_routes _ _ _ _ _) mock_rejects fun _ hb _ =>
    (List.mem_cons.mp hb).elim (fun h => h ▸ reset_gated progId k) fun h => List.mem_singleton.mp h ▸
      fun c metas sg ix hCpi sPost hOp hB hPol hRun _ => stamp_safe progId k c metas sg ix hCpi sPost hOp hB hPol hRun
private theorem solvent_ext {e : Pubkey} (hS : Solvent progId k c) (hNe : e ≠ progId)
    (hE : AgaveExternalIxStep e isOffCurve isProgPda allowedSigners c c') : Solvent progId k c' :=
  have ⟨_, hA, hO, hLam, hR⟩ := hS
  have ⟨lam', hMono, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hE hA hO
  ⟨_, hPost, hO,
    fun h0 => hLam (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      dsimp only at h0
      rw [h0] at hMono
      exact Nat.eq_zero_of_le_zero hMono))), hR⟩
/-- **Gated-writer trace** (`dispatch_inv_trace`, `FieldFrameAcrossOps.trace`): across ANY `ProgramAgaveTrace` of
    `mockProg` a solvent program-owned account stays solvent and its balance word is bit-for-bit frozen, although
    opcode 3 writes that word: the `Solvent` invariant gates the writer off (non-bankrupt is never reset). -/
private theorem mock_trace (hInit : Solvent progId k c0) (hTr : ProgramAgaveTrace progId mockProg isOffCurve
    isProgPda allowedSigners allowedInboundPdas guard c0 cN) : Solvent progId k cN ∧ FieldUnchanged k ⟨0, 8⟩ c0 cN :=
  have ⟨_, hA, hOwn, hLam0, _⟩ := id hInit
  have hTx : TxPreserves progId (mockProg ACC_MEM_LO) (fun _ => True) (fun _ c c' => Solvent progId k c →
      Solvent progId k c') := fun c metas sg ix hCpi sPost h1 hB hPol hRun hS =>
    hS.frame (mock_gated progId k c metas sg ix hCpi sPost h1 hB hPol hRun hS)
  have hTick := fun (c1 c2 : Chain) (hS : Solvent progId k c1) (_ : c1.slot.toNat ≤ c2.slot.toNat)
    (hAcc : c2.accts = c1.accts) => hS.frame (.of_accts_eq hAcc)
  have hFu := (mock_fieldFrame progId k).trace
    (fun c metas sg ix hCpi sPost _ => mock_gated progId k c metas sg ix hCpi sPost trivial)
    hTx hTick (fun _ _ _ hS ne hE => solvent_ext hS ne hE.toAgaveExternalIxStep) hInit hA hOwn hLam0 hTr
  ⟨hInit.frame hFu, hFu⟩
/-- **Real same-account store, both readbacks**: after opcode 1 on slot 0 the commit reads `7` at offset 8
    (`commit_readback_updated_u64`) and the SAME account's balance word is unchanged (`FieldUnchanged.readU64`). -/
example {old : ChainAcct} (hB : AgaveTxBounds c metas signers ix) (hj : 0 < metas.length)
    (hOld : c.accts (metas[0]'hj).key = some old) (hLam : old.lamports ≠ 0) (hFit : 8 + 8 ≤ old.data.size)
    (hRun : hStamp (slotBasePtr c metas signers 0) (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts (metas[0]'hj).key = some a' ∧
      byteArrayReadU64 a'.data 8 = 7 ∧ byteArrayReadU64 a'.data 0 = byteArrayReadU64 old.data 0 := by
  obtain ⟨_, hWr, hSt⟩ := hStamp_run hRun
  have hnd := spec0_nonDup (c := c) (signers := signers) hj
  have hFr := StepFrame.of_storeU64 hSt
  have hAvoid : FieldAvoids c metas signers (metas[0]'hj).key ⟨0, 8⟩ (WSpan (slotDataPtr c metas signers 0 + 8) 8) :=
    fun j hj' hnd' _ => slot0_store_avoids hB hj' hnd' (by decide) fun _ => rfl
  have hLamNz : sPost.readU64 (slotBasePtr c metas signers 0 + ABI.accLamportsOffset) ≠ 0 := by
    have hI := (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.1
    have hOr : c.acctOrEmpty (metas[0]'hj).key = old := by
      unfold Chain.acctOrEmpty
      rw [hOld]
    rw [hOr] at hI
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    dsimp only [slotBasePtr] at hI ⊢
    have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 40) (by omega)
    rw [h40] at hP40
    have hP72 := u64_add_toNat_noWrap
      (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := ABI.accLamportsOffset) (by
        rw [h72]
        omega)
    rw [h72] at hP72
    have hEq := readU64_eq_of_memEqRange
      (s1 := sPost) (s2 := serializeTxWithCpi c metas signers ix progId hCpi)
      (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accLamportsOffset) (by omega) fun x hx => by
        unfold inSpan at hx
        have hAccLo := (serializeTx_slot_info c metas signers ix progId hB hj hnd).1
        exact stepFrame_acc_mem hFr x (by omega) ((hAvoid 0 hj hnd rfl).1 x (by
          dsimp only [slotBasePtr]
          unfold inSpanNat
          omega))
    rw [hEq, serializeTxWithCpi_readU64]
    have hPre := (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.2.2.1
    simpa [Chain.acctOrEmpty, hOld, hPre] using hLam
  obtain ⟨a', hA', _, _, h8⟩ := commit_readback_updated_u64 hB hFr hOld hj rfl hnd
    ((serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.2.2.2.2.2.1.mp hWr) hLamNz hFit
    fun x hx => (hAvoid 0 hj hnd rfl).1 x (by
      have hI := (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.1
      have hOr : c.acctOrEmpty (metas[0]'hj).key = old := by
        unfold Chain.acctOrEmpty
        rw [hOld]
      rw [hOr] at hI
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h80 : (80 : UInt64).toNat = 80 := rfl
      dsimp only [slotBasePtr] at hx ⊢
      have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 40) (by omega)
      have hP80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 80) (by omega)
      rw [h40] at hP40
      rw [h80] at hP80
      unfold inSlotOwnerDataLen at hx
      unfold inSpanNat at hx ⊢
      rcases hx with hOw | hDL
      · omega
      · omega)
  have hU : FieldUnchanged (metas[0]'hj).key ⟨0, 8⟩ c (commitTx c metas signers sPost) := by svm_field_unchanged
  exact ⟨a', hA', h8.trans ((storeU64_ok_iff _ _ _ _ _ _).mp hSt ▸ readU64_writeU64_same' _ _ _),
    hU.readU64 hOld hA' hLam (by decide) (by decide)⟩
/-- `svm_field_unchanged` on its three other goal shapes, and `multiAccountCommitLift` on a one-slot dirty set. -/
example {val : ChainAcct → Nat} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hEq : c'.accts = c.accts) (hOp : ixOpcode ix ∉ [(3 : UInt8)]) (h0 : 0 < metas.length) (hk : keys.Nodup)
    (hm : (metas[0]'h0).key ∈ keys) (fr : MultiSlotCommitFrame c metas signers sPost [0]) :
    FieldUnchanged k f c c ∧ FieldUnchanged k f c c' ∧
      FieldUnchanged k ⟨0, 8⟩ c (executeChainTxnWithCpi c progId mockProg metas signers ix hCpi) ∧
      acctSum val keys (commitTx c metas signers sPost) + val (c.acctOrEmpty (metas[0]'h0).key) =
        acctSum val keys c + val ((commitTx c metas signers sPost).acctOrEmpty (metas[0]'h0).key) := by
  have hFF := mock_fieldFrame progId k
  have hLift := multiAccountCommitLift (val := val) hk fr
  simp [dirtyKeysOfMetas, h0, sumListMap] at hLift
  exact ⟨by svm_field_unchanged, by svm_field_unchanged, by svm_field_unchanged, hLift hm⟩
example (hB : AgaveTxBounds c metas [] ix) (hPol : CpiPolicyAgave progId hCpi)
    (hOp : ixOpcode ix ∉ [(3 : UInt8)]) :
    FieldUnchanged k ⟨0, 8⟩ c (executeChainTxnWithCpi c progId mockProg metas [] ix hCpi) := by
  have hFF := mock_fieldFrame progId k
  svm_field_unchanged
end SelfTest
end LeanSVM.Verify.DispatchWaveAuto
#eval show Lean.Elab.Command.CommandElabM Unit from Lean.Elab.Command.liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DispatchWaveAuto."
