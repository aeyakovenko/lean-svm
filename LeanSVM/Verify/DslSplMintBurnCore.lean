import LeanSVM.Verify.DslMultiPda
import LeanSVM.Verify.SignedMint
import LeanSVM.Verify.TokenTransferAuto

/-!
# LeanSVM.Verify.DslSplMintBurnCore

Core 0-heap stack CPI builder and staging theorems for declarative SPL Token `MintTo` (op 7)
and `Burn` (op 8) CPI effects (`lean-svm#143`), supporting both user-signed (`signer = none`)
and arbitrary multi-seed PDA-signed (`signer = some pdaSpec : PdaSpecN ι`) calls.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslSplMintBurn

open LeanSVM LeanSVM.CPI LeanSVM.Verify MathSpecs CpiInvokeAuto
open LeanSVM.Verify.Query LeanSVM.Verify.TokenTransferAuto
open LeanSVM.Verify.DslMultiPda
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-! ### 1. Declarative `SplMintBurnCall` Structure & 0-Heap Stack CPI Runner -/

/-- Declarative SPL Token `MintTo` (op 7) / `Burn` (op 8) CPI effect specification:
    - `op`: `.mintTo` (`[mint(W), dest(W), auth(S)]`, op 7) or `.burn` (`[dest(W), mint(W), auth(S)]`, op 8)
    - `mint`: SPL Mint account slot
    - `dest`: recipient token account (`.mintTo`) or source/escrow token account (`.burn`)
    - `auth`: mint authority (`.mintTo`) or token owner/PDA authority (`.burn`)
    - `tokProg`: SPL Token program slot
    - `amount`: pure amount computed from `(read, slot, compute)`
    - `signer`: `none` for user-signed, or `some pdaSpec` for arbitrary multi-seed PDA-signed CPI. -/
structure SplMintBurnCall (ι α β : Type) where
  op      : MintBurnOp
  mint    : ι
  dest    : ι
  auth    : ι
  tokProg : ι
  amount  : α → UInt64 → β → UInt64
  signer  : Option (PdaSpecN ι) := none

/-- First writable account view in SPL Token instruction order (`mint` for `MintTo`, `dest` for `Burn`). -/
@[inline] def firstAcct (op : MintBurnOp) (mint dest : AccountView) : AccountView :=
  match op with
  | .mintTo => mint
  | .burn => dest

/-- Second writable account view in SPL Token instruction order (`dest` for `MintTo`, `mint` for `Burn`). -/
@[inline] def secondAcct (op : MintBurnOp) (mint dest : AccountView) : AccountView :=
  match op with
  | .mintTo => dest
  | .burn => mint

/-- 3-account meta entries for `MintTo` or `Burn`: `[(first, W), (second, W), (auth, S)]`. -/
def mintBurnEntries (op : MintBurnOp) (mint dest auth : AccountView) : List MetaEntry :=
  [(firstAcct op mint dest, 1, 0), (secondAcct op mint dest, 1, 0), (auth, 0, 1)]

/-- 3-account views in SPL Token instruction order. -/
def mintBurnViews (op : MintBurnOp) (mint dest auth : AccountView) : List AccountView :=
  [firstAcct op mint dest, secondAcct op mint dest, auth]

/-- Stack buffer layout (`272B`, 0B heap) for a 3-account 9-byte `MintTo` / `Burn` CPI call. -/
def mintBurnLayout (buf : Ptr) (op : MintBurnOp) (mint dest auth : AccountView)
    (seedsPtr seedsLen : Ptr) : CpiBufLayout :=
  metasFirstLayout buf (mintBurnEntries op mint dest auth) (mintBurnViews op mint dest auth)
    seedsPtr seedsLen

/-- Stack-only (`272B` stack, 0B heap) SPL Token `MintTo` / `Burn` CPI invoker taking explicit
    `(seedsPtr, seedsLen)` (pass `(0, 0)` for user-signed or `(signersArr, 1)` from `PdaSpecN.signerGroup`). -/
@[inline] def invokeMintBurnCpi (op : MintBurnOp) (tokProg mint dest auth : AccountView)
    (amount seedsPtr seedsLen : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  let a0 := firstAcct op mint dest
  let a1 := secondAcct op mint dest
  storeU8 data 0 op.opcode
  storeU64 data 1 amount
  writeMeta metas a0 1 0
  writeMeta (metas + 16) a1 1 0
  writeMeta (metas + 32) auth 0 1
  writeAccountInfo infos a0
  writeAccountInfo (infos + 56) a1
  writeAccountInfo (infos + 112) auth
  writeInstruction buf tokProg.keyPtr metas 3 data 9
  SignedMint.invoke ⟨buf, infos, 3, seedsPtr, seedsLen⟩

namespace SplMintBurnCall

variable {ι α β : Type} (c : SplMintBurnCall ι α β)

/-- Execute the declared `SplMintBurnCall` (0B heap: `272B` stack user-signed, `712B` stack PDA-signed). -/
@[inline] def run (a : α) (slot : UInt64) (b : β) (cur : Query.Cursor ι) : SolanaM Unit := do
  let amt := c.amount a slot b
  match c.signer with
  | none =>
    invokeMintBurnCpi c.op (cur.slot c.tokProg) (cur.slot c.mint) (cur.slot c.dest)
      (cur.slot c.auth) amt 0 0
  | some pda =>
    let (seedsPtr, seedsLen) ← pda.signerGroup cur
    invokeMintBurnCpi c.op (cur.slot c.tokProg) (cur.slot c.mint) (cur.slot c.dest)
      (cur.slot c.auth) amt seedsPtr seedsLen

/-- Adapter usable directly as `CpiUpdate2.after` / `VerifiedCpiHandler2.after`. -/
@[inline] def toAfter : α → UInt64 → β → Query.Cursor ι → SolanaM Unit :=
  fun a slot b cur => c.run a slot b cur

end SplMintBurnCall

/-! ### 2. Exact Staging Theorems (`invokeMintBurnCpi_stage`, `SplMintBurnCall.stage`) -/

private theorem step_bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : (m >>= k) s = k a s' := by
  simp [Bind.bind, SolanaM.bind, h]

/-- Exact staging theorem for `invokeMintBurnCpi`:
    stages the 9-byte `[op.opcode] ++ u64ToLeBytes amount` payload and 3-account metas/infos on
    stack (`272B`, 0B heap), preserving all memory outside `[s.stackSp - 272, s.stackSp)` and
    reducing `invokeMintBurnCpi` to `SignedMint.invoke L.call u`. -/
theorem invokeMintBurnCpi_stage (op : MintBurnOp) (tokProg mint dest auth : AccountView)
    (amount seedsPtr seedsLen : UInt64) (s : SvmState)
    (room : StackRoom s 272)
    (hNz : 272 < s.stackSp)
    (mem : ∀ a ∈ mintBurnViews op mint dest auth, inAccMem a 88) :
    let buf := s.stackSp - 272
    let L := mintBurnLayout buf op mint dest auth seedsPtr seedsLen
    ∃ u, CpiInvokeSpec s u L.call tokProg ⟨buf + 256, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf s.stackSp s u ∧ CpiStaging.CfgKept s u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [op.opcode] ++ u64ToLeBytes amount ∧
      invokeMintBurnCpi op tokProg mint dest auth amount seedsPtr seedsLen s =
        SignedMint.invoke L.call u := by
  intro buf L
  obtain ⟨alloc, bg, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 272) rfl room hNz rfl
  have layoutFit : L.Fits buf s.stackSp :=
    bg.fits_metasFirst (entries := mintBurnEntries op mint dest auth)
      (views := mintBurnViews op mint dest auth) (groups := seedsPtr) (count := seedsLen)
      (by decide : 40 + 16 * 3 + 56 * 3 ≤ (272 : UInt64).toNat)
      (by decide : 3 ≤ 255) (by decide : 3 ≤ 255)
  obtain ⟨_, _, _, u, data, metas, infos, hdr, wire, hScr, hCfg, _, _, _, payload, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 88) (kd := 256) tokProg op.opcode amount
      bg layoutFit mem rfl rfl rfl (by decide) (by decide : 40 + 16 * 3 ≤ 256)
      (by decide : 88 + 56 * 3 ≤ 256) (by decide)
  have size : (op.opcode :: u64ToLeBytes amount : List UInt8).length = 9 := by
    simp [u64ToLeBytes]
  have hBytes : memReadBytes u.mem (L.call.inv u).dataPtr 9 = [op.opcode] ++ u64ToLeBytes amount :=
    wire.bytes_of_ready_len payload size
  refine ⟨u, wire, hScr, hCfg, hBytes, ?_⟩
  unfold invokeMintBurnCpi
  simp only [L, mintBurnLayout, metasFirstLayout, mintBurnEntries, mintBurnViews,
    List.length_cons, List.length_nil, writeMetasList, writeInfosList, Nat.reduceAdd,
    Nat.reduceMul, show UInt64.ofNat 88 = 88 from rfl, u64_add_assoc, UInt64.reduceAdd]
    at metas infos
  simp only [bind_ok_iff] at data metas infos
  obtain ⟨⟨⟩, _, opS, amtS⟩ := data
  obtain ⟨⟨⟩, _, m1, ⟨⟩, _, m2, ⟨⟩, _, m3, -, rfl⟩ := metas
  obtain ⟨⟨⟩, _, i1, ⟨⟩, _, i2, ⟨⟩, _, i3, -, rfl⟩ := infos
  rw [step_bind alloc]
  simp only [u64_add_assoc, UInt64.reduceAdd] at opS amtS m1 m2 m3 i1 i2 i3 ⊢
  change writeInstruction buf tokProg.keyPtr (buf + 40) 3 (buf + 256) 9 _ = _ at hdr
  rw [step_bind opS, step_bind amtS, step_bind m1, step_bind m2, step_bind m3,
    step_bind i1, step_bind i2, step_bind i3, step_bind hdr]
  rfl

/-- Helper: preserving `decodeSignerSeedGroup` when `u.mem` agrees with `s'.mem` on all seed slots. -/
private theorem decodeSignerSeedGroup_congr {m1 m2 : UInt64 → UInt8} :
    ∀ (n : Nat) (p : Ptr),
      (∀ i : Nat, i < n →
        memReadU64 m1 (p + UInt64.ofNat (i * 16)) = memReadU64 m2 (p + UInt64.ofNat (i * 16)) ∧
        memReadU64 m1 (p + UInt64.ofNat (i * 16) + 8) = memReadU64 m2 (p + UInt64.ofNat (i * 16) + 8) ∧
        (let addr := memReadU64 m1 (p + UInt64.ofNat (i * 16))
         let slen := memReadU64 m1 (p + UInt64.ofNat (i * 16) + 8)
         memReadBytes m1 addr slen.toNat = memReadBytes m2 addr slen.toNat)) →
      decodeSignerSeedGroup m1 p n = decodeSignerSeedGroup m2 p n := by
  intro n
  induction n with
  | zero =>
    intro p _
    rfl
  | succ k ih =>
    intro p h
    unfold decodeSignerSeedGroup
    dsimp only
    have h0 := h 0 (Nat.zero_lt_succ k)
    have hZ : p + UInt64.ofNat (0 * 16) = p := by
      rw [show UInt64.ofNat (0 * 16) = 0 from rfl, u64_add_0]
    rw [hZ] at h0
    rw [h0.1, h0.2.1]
    split
    · rfl
    · have hBytes : memReadBytes m1 (memReadU64 m2 p) (memReadU64 m2 (p + 8)).toNat =
          memReadBytes m2 (memReadU64 m2 p) (memReadU64 m2 (p + 8)).toNat := by
        have hB := h0.2.2
        dsimp only at hB
        rw [h0.1, h0.2.1] at hB
        exact hB
      have hTail : decodeSignerSeedGroup m1 (p + 16) k = decodeSignerSeedGroup m2 (p + 16) k := by
        refine ih (p + 16) fun j hj => ?_
        have hSucc := h (j + 1) (Nat.succ_lt_succ hj)
        have hPtr : p + 16 + UInt64.ofNat (j * 16) = p + UInt64.ofNat ((j + 1) * 16) := by
          rw [u64_add_assoc]
          congr 1
          rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add]
          congr 1
          omega
        rw [hPtr]
        exact hSucc
      rw [hBytes, hTail]

/-- Every seed pointer written by `writeSeedEntries` into `buf + (idx + i) * 16` lies at or above `buf`. -/
private theorem writeSeedEntries_addrs_ge {ι : Type} {buf sp0 : Ptr} {cur : Query.Cursor ι}
    {x : Query.Inputs ι} (_hBufLo : STACK_MEM_LO.toNat ≤ buf.toNat)
    (hBuf440 : buf.toNat + 440 ≤ sp0.toNat) (hSpHi : sp0.toNat ≤ STACK_MEM_HI.toNat) :
    ∀ (entries : List (SeedSrc ι)) (idx constOff : Nat) (s s' : SvmState) (cOut : Nat),
      idx + entries.length ≤ 16 → constOff + constBytesTotal entries ≤ MULTI_PDA_CONST_CAP →
      (∀ e ∈ entries, e.Fits x ∧ e.PtrAbove cur sp0) →
      writeSeedEntries buf cur idx constOff entries s = .ok cOut s' →
      ∀ (i : Nat), i < entries.length →
        let addr := memReadU64 s'.mem (buf + UInt64.ofNat ((idx + i) * 16))
        let slen := memReadU64 s'.mem (buf + UInt64.ofNat ((idx + i) * 16) + 8)
        ∀ j : Nat, j < slen.toNat → buf.toNat ≤ (addr + UInt64.ofNat j).toNat := by
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hCapVal : MULTI_PDA_CONST_CAP = 128 := rfl
  intro entries
  induction entries with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ i hi
    exact absurd hi (Nat.not_lt_zero _)
  | cons src rest ih =>
    intro idx constOff s s' cOut hLen hConst hAll hRun i hi
    have hSrc := hAll src List.mem_cons_self
    have hRestAll : ∀ e ∈ rest, e.Fits x ∧ e.PtrAbove cur sp0 :=
      fun e he => hAll e (List.mem_cons_of_mem _ he)
    have hLen' : idx + 1 + rest.length ≤ 16 := by
      simp only [List.length_cons] at hLen
      omega
    have hConst' : constOff + src.constSize + constBytesTotal rest ≤ MULTI_PDA_CONST_CAP := by
      unfold constBytesTotal at hConst
      omega
    have hDescBase : (buf + UInt64.ofNat (idx * 16)).toNat = buf.toNat + idx * 16 :=
      add_nat_toNat (by omega)
    have hDesc8 : (buf + (UInt64.ofNat (idx * 16) + 8)).toNat = buf.toNat + idx * 16 + 8 := by
      have hIdx : (UInt64.ofNat (idx * 16)).toNat = idx * 16 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h1 : (UInt64.ofNat (idx * 16) + 8).toNat = idx * 16 + 8 := by
        have hNW : (UInt64.ofNat (idx * 16)).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
          rw [hIdx]
          change idx * 16 + 8 < 2 ^ 64
          omega
        rw [u64_add_toNat_noWrap hNW, hIdx]
        rfl
      rw [u64_add_toNat_noWrap (by omega), h1]
      omega
    have hDesc8Eq : buf + UInt64.ofNat (idx * 16) + 8 = buf + (UInt64.ofNat (idx * 16) + 8) :=
      u64_add_assoc _ _ _
    have hFinish : ∀ (sMid : SvmState) (addr slen : UInt64),
        writeSeedEntries buf cur (idx + 1) (constOff + src.constSize) rest sMid = .ok cOut s' →
        sMid.readU64 (buf + UInt64.ofNat (idx * 16)) = addr →
        sMid.readU64 (buf + UInt64.ofNat (idx * 16) + 8) = slen →
        (∀ j : Nat, j < slen.toNat → buf.toNat ≤ (addr + UInt64.ofNat j).toNat) →
        ∀ j : Nat, j < (memReadU64 s'.mem (buf + UInt64.ofNat ((idx + i) * 16) + 8)).toNat →
          buf.toNat ≤ (memReadU64 s'.mem (buf + UInt64.ofNat ((idx + i) * 16)) + UInt64.ofNat j).toNat := by
      intro sMid addr slen hTail hR0 hR1 hOwn
      cases i with
      | zero =>
        rw [Nat.add_zero]
        -- `writeSeedEntries` on `idx + 1` only writes bytes at `≥ buf + (idx + 1) * 16` or `≥ buf + 312`.
        have hFrameTail : ∀ (entries' : List (SeedSrc ι)) (idx' c' : Nat) (st st' : SvmState) (co : Nat),
            idx' + entries'.length ≤ 16 → c' + constBytesTotal entries' ≤ MULTI_PDA_CONST_CAP →
            writeSeedEntries buf cur idx' c' entries' st = .ok co st' →
            ∀ a : UInt64, a.toNat < buf.toNat + idx' * 16 → st'.mem a = st.mem a := by
          intro entries'
          induction entries' with
          | nil =>
            intro _ _ st st' _ _ _ hE a _
            injection hE with _ hEq
            rw [← hEq]
          | cons e es ihF =>
            intro idx' c' st st' co hL' hC' hE a ha
            have hL'' : idx' + 1 + es.length ≤ 16 := by
              simp only [List.length_cons] at hL'
              omega
            have hC'' : c' + e.constSize + constBytesTotal es ≤ MULTI_PDA_CONST_CAP := by
              unfold constBytesTotal at hC'
              omega
            have hDB : (buf + UInt64.ofNat (idx' * 16)).toNat = buf.toNat + idx' * 16 :=
              add_nat_toNat (by omega)
            have hD8 : (buf + (UInt64.ofNat (idx' * 16) + 8)).toNat = buf.toNat + idx' * 16 + 8 := by
              have hI : (UInt64.ofNat (idx' * 16)).toNat = idx' * 16 := by
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              have h1 : (UInt64.ofNat (idx' * 16) + 8).toNat = idx' * 16 + 8 := by
                have hNW : (UInt64.ofNat (idx' * 16)).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
                  rw [hI]
                  change idx' * 16 + 8 < 2 ^ 64
                  omega
                rw [u64_add_toNat_noWrap hNW, hI]
                rfl
              rw [u64_add_toNat_noWrap (by omega), h1]
              omega
            have hStep2 : ∀ (st0 : SvmState) (p l : UInt64),
                let st1 := (st0.writeU64 (buf + UInt64.ofNat (idx' * 16)) p).writeU64
                  (buf + (UInt64.ofNat (idx' * 16) + 8)) l
                st1.mem a = st0.mem a := fun st0 p l => by
              dsimp only
              have hOut1 : a.toNat < (buf + (UInt64.ofNat (idx' * 16) + 8)).toNat ∨
                  (buf + (UInt64.ofNat (idx' * 16) + 8)).toNat + 8 ≤ a.toNat := Or.inl (by omega)
              have hOut0 : a.toNat < (buf + UInt64.ofNat (idx' * 16)).toNat ∨
                  (buf + UInt64.ofNat (idx' * 16)).toNat + 8 ≤ a.toNat := Or.inl (by omega)
              rw [writeU64_mem_out _ _ a _ (by omega) hOut1,
                writeU64_mem_out _ _ a _ (by omega) hOut0]
            unfold writeSeedEntries at hE
            cases e with
            | key _ =>
              have hS := ihF (idx' + 1) c' _ st' co hL'' hC'' hE a (by omega)
              exact hS.trans (hStep2 st _ _)
            | field _ _ _ =>
              have hS := ihF (idx' + 1) c' _ st' co hL'' hC'' hE a (by omega)
              exact hS.trans (hStep2 st _ _)
            | ix _ _ =>
              have hS := ihF (idx' + 1) c' _ st' co hL'' hC'' hE a (by omega)
              exact hS.trans (hStep2 st _ _)
            | const bs =>
              have hCB : (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c').toNat = buf.toNat + 312 + c' := by
                have h312 : (buf + MULTI_PDA_CONST_OFF).toNat = buf.toNat + 312 := by
                  have hNW : buf.toNat + MULTI_PDA_CONST_OFF.toNat < 2 ^ 64 := by
                    change buf.toNat + 312 < 2 ^ 64
                    omega
                  rw [u64_add_toNat_noWrap hNW]
                  rfl
                rw [add_nat_toNat (by omega), h312]
              have hWCB : ∀ (st0 : SvmState) (off : UInt64) (bs' : List UInt8),
                  (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c').toNat + off.toNat + bs'.length < 2 ^ 64 →
                  a.toNat < (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c').toNat + off.toNat →
                  ∃ st1, writeConstBytes (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c') off bs' st0 = .ok () st1 ∧
                    st1.mem a = st0.mem a := by
                intro st0 off bs'
                induction bs' generalizing st0 off with
                | nil =>
                  intro _ _
                  exact ⟨st0, rfl, rfl⟩
                | cons b0 rest0 ihB =>
                  intro hNW0 hLt0
                  have hNW0' : (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c').toNat + off.toNat +
                      (rest0.length + 1) < 2 ^ 64 := by
                    simp only [List.length_cons] at hNW0
                    exact hNW0
                  have hP : (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c' + off).toNat =
                      (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c').toNat + off.toNat :=
                    u64_add_toNat_noWrap (by omega)
                  have hO1 : (off + 1).toNat = off.toNat + 1 := by
                    have hNW1 : off.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
                      change off.toNat + 1 < 2 ^ 64
                      omega
                    rw [u64_add_toNat_noWrap hNW1]
                    rfl
                  obtain ⟨st1, hB1, hMem1⟩ := ihB (st0.writeU8 (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c' + off) b0)
                    (off + 1) (by omega) (by omega)
                  have hNe : a ≠ buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c' + off := fun hEq => by
                    have := congrArg UInt64.toNat hEq
                    omega
                  refine ⟨st1, ?_, hMem1.trans (by simp [SvmState.writeU8, hNe])⟩
                  unfold writeConstBytes
                  have hSt8 : storeU8 (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c') off b0 st0 =
                      .ok () (st0.writeU8 (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c' + off) b0) := rfl
                  rw [step_bind hSt8]
                  exact hB1
              have hC0 : (0 : UInt64).toNat = 0 := rfl
              have hBsNW : (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c').toNat +
                  (0 : UInt64).toNat + bs.length < 2 ^ 64 := by
                unfold constBytesTotal at hC'
                simp only [SeedSrc.constSize] at hC'
                omega
              have hLtC0 : a.toNat < (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat c').toNat +
                  (0 : UInt64).toNat := by
                rw [hCB, hC0]
                omega
              obtain ⟨stC, hStC, hMemC⟩ := hWCB st 0 bs hBsNW hLtC0
              dsimp only at hE
              rw [step_bind hStC] at hE
              have hCNext : c' + bs.length + constBytesTotal es ≤ MULTI_PDA_CONST_CAP := by
                unfold constBytesTotal at hC'
                simp only [SeedSrc.constSize] at hC'
                omega
              have hS := ihF (idx' + 1) (c' + bs.length) _ st' co hL'' hCNext hE a (by omega)
              exact (hS.trans (hStep2 stC _ _)).trans hMemC
        have hEqR0 : memReadU64 s'.mem (buf + UInt64.ofNat (idx * 16)) = addr := by
          have hE := readU64_eq_of_memEqRange (s1 := s') (s2 := sMid)
            (a := buf + UInt64.ofNat (idx * 16)) (by omega) fun a ha => by
            unfold inSpan at ha
            rw [hDescBase, show (8 : UInt64).toNat = 8 from rfl] at ha
            exact hFrameTail rest (idx + 1) (constOff + src.constSize) sMid s' cOut
              hLen' hConst' hTail a (by omega)
          exact hE.trans hR0
        have hEqR1 : memReadU64 s'.mem (buf + UInt64.ofNat (idx * 16) + 8) = slen := by
          have hD8Lt : (buf + UInt64.ofNat (idx * 16) + 8).toNat + 8 ≤ 2 ^ 64 := by
            rw [hDesc8Eq, hDesc8]
            omega
          have hE := readU64_eq_of_memEqRange (s1 := s') (s2 := sMid) hD8Lt fun a ha => by
            unfold inSpan at ha
            rw [hDesc8Eq, hDesc8, show (8 : UInt64).toNat = 8 from rfl] at ha
            exact hFrameTail rest (idx + 1) (constOff + src.constSize) sMid s' cOut
              hLen' hConst' hTail a (by omega)
          exact hE.trans hR1
        rw [hEqR0, hEqR1]
        exact hOwn
      | succ i' =>
        have hIdxEq : idx + (i' + 1) = idx + 1 + i' := by omega
        rw [hIdxEq]
        exact ih (idx + 1) (constOff + src.constSize) sMid s' cOut
          hLen' hConst' hRestAll hTail i' (Nat.lt_of_succ_lt_succ hi)
    have hTwoR : ∀ (s1 : SvmState) (p l : UInt64),
        let s2 := (s1.writeU64 (buf + UInt64.ofNat (idx * 16)) p).writeU64
          (buf + (UInt64.ofNat (idx * 16) + 8)) l
        s2.readU64 (buf + UInt64.ofNat (idx * 16)) = p ∧
        s2.readU64 (buf + UInt64.ofNat (idx * 16) + 8) = l := fun s1 p l => by
      refine ⟨?_, ?_⟩
      · refine (readU64_eq_of_memEqRange (by omega) fun a ha => writeU64_mem_out _ _ a l (by omega)
          (Or.inl (by
            unfold inSpan at ha
            rw [hDescBase, show (8 : UInt64).toNat = 8 from rfl] at ha
            omega))).trans (readU64_writeU64_same' s1 _ p)
      · rw [hDesc8Eq]
        exact readU64_writeU64_same' _ _ l
    unfold writeSeedEntries at hRun
    cases src with
    | key k =>
      have hTwo := hTwoR s (AccountView.keyPtr (cur.slot k)) 32
      exact hFinish _ _ _ hRun hTwo.1 hTwo.2 fun j hj => by
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hAb : sp0.toNat ≤ (AccountView.keyPtr (cur.slot k)).toNat ∧
            (AccountView.keyPtr (cur.slot k)).toNat + 32 ≤ 2 ^ 64 := hSrc.2
        have hJ := add_nat_toNat (p := AccountView.keyPtr (cur.slot k)) (k := j) (by omega)
        omega
    | field k off len =>
      have hTwo := hTwoR s (AccountView.dataPtr (cur.slot k) + off) len
      exact hFinish _ _ _ hRun hTwo.1 hTwo.2 fun j hj => by
        have hAb : sp0.toNat ≤ (AccountView.dataPtr (cur.slot k) + off).toNat ∧
            (AccountView.dataPtr (cur.slot k) + off).toNat + len.toNat ≤ 2 ^ 64 := hSrc.2
        have hJ := add_nat_toNat (p := AccountView.dataPtr (cur.slot k) + off) (k := j) (by omega)
        omega
    | ix off len =>
      have hTwo := hTwoR s (cur.ix.ptr + off) len
      exact hFinish _ _ _ hRun hTwo.1 hTwo.2 fun j hj => by
        have hAb : sp0.toNat ≤ (cur.ix.ptr + off).toNat ∧
            (cur.ix.ptr + off).toNat + len.toNat ≤ 2 ^ 64 := hSrc.2
        have hJ := add_nat_toNat (p := cur.ix.ptr + off) (k := j) (by omega)
        omega
    | const bs =>
      have hCB : (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff).toNat = buf.toNat + 312 + constOff := by
        have h312 : (buf + MULTI_PDA_CONST_OFF).toNat = buf.toNat + 312 := by
          have hNW : buf.toNat + MULTI_PDA_CONST_OFF.toNat < 2 ^ 64 := by
            change buf.toNat + 312 < 2 ^ 64
            omega
          rw [u64_add_toNat_noWrap hNW]
          rfl
        rw [add_nat_toNat (by omega), h312]
      have hWCB : ∀ (st0 : SvmState) (off : UInt64) (bs' : List UInt8),
          ∃ st1, writeConstBytes (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff) off bs' st0 = .ok () st1 := by
        intro st0 off bs'
        induction bs' generalizing st0 off with
        | nil => exact ⟨st0, rfl⟩
        | cons b0 rest0 ihB =>
          obtain ⟨st1, hB1⟩ := ihB (st0.writeU8 (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff + off) b0) (off + 1)
          refine ⟨st1, ?_⟩
          unfold writeConstBytes
          have hSt8 : storeU8 (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff) off b0 st0 =
              .ok () (st0.writeU8 (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff + off) b0) := rfl
          rw [step_bind hSt8]
          exact hB1
      obtain ⟨sC, hSC⟩ := hWCB s 0 bs
      dsimp only at hRun
      rw [step_bind hSC] at hRun
      have hTwo := hTwoR sC (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff) (UInt64.ofNat bs.length)
      exact hFinish _ _ _ hRun hTwo.1 hTwo.2 fun j hj => by
        have hBsLe : constOff + bs.length ≤ 128 := by
          unfold constBytesTotal at hConst
          simp only [SeedSrc.constSize] at hConst
          omega
        have hLenN : (UInt64.ofNat bs.length).toNat = bs.length := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hJ := add_nat_toNat (p := buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff) (k := j) (by omega)
        omega

/-- Exact staging theorem for `SplMintBurnCall.run` in the **user-signed** case (`signer = none`). -/
theorem SplMintBurnCall.stage_user {ι α β : Type} (c : SplMintBurnCall ι α β) (hNone : c.signer = none)
    (a : α) (slot : UInt64) (b : β) (cur : Query.Cursor ι) (s : SvmState)
    (room : StackRoom s 272) (hNz : 272 < s.stackSp)
    (mem : ∀ v ∈ mintBurnViews c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth), inAccMem v 88) :
    let buf := s.stackSp - 272
    let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth) 0 0
    ∃ u, CpiInvokeSpec s u L.call (cur.slot c.tokProg) ⟨buf + 256, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf s.stackSp s u ∧ CpiStaging.CfgKept s u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [c.op.opcode] ++ u64ToLeBytes (c.amount a slot b) ∧
      c.run a slot b cur s = SignedMint.invoke L.call u := by
  intro buf L
  obtain ⟨u, wire, hScr, hCfg, hBytes, hRun⟩ :=
    invokeMintBurnCpi_stage c.op (cur.slot c.tokProg) (cur.slot c.mint) (cur.slot c.dest)
      (cur.slot c.auth) (c.amount a slot b) 0 0 s room hNz mem
  refine ⟨u, wire, hScr, hCfg, hBytes, ?_⟩
  unfold SplMintBurnCall.run
  rw [hNone]
  exact hRun

/-- Exact staging theorem for `SplMintBurnCall.run` in the **multi-seed PDA-signed** case
    (`signer = some pda`, replacing Reward #254 `tokenBurnSigned_build_prefix` and Incentives Op 3
    signed-mint staging in one unified theorem!).
    Uses `440B + 272B = 712B` stack (0B heap), preserves `decodeSignerSeedGroup` = `some (pda.seedBytes x)`
    AND the `SolSignerSeedsC` header at `sigBuf + 256` on the exact state `u` passed to `sysInvokeSignedC`. -/
theorem SplMintBurnCall.stage_pda {ι α β : Type} {l : Nat} (c : SplMintBurnCall ι α β)
    (pda : PdaSpecN ι) (hSome : c.signer = some pda)
    (a : α) (slot : UInt64) (b : β) {x : Query.Inputs ι} {cur : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x cur s) (hVal : pda.Valid x cur s.stackSp)
    (hRoom : STACK_MEM_LO.toNat + 712 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : ∀ v ∈ mintBurnViews c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth), inAccMem v 88) :
    let sigBuf := s.stackSp - MULTI_PDA_FRAME
    let buf := sigBuf - 272
    let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth)
      (sigBuf + MULTI_PDA_SIGNERS_OFF) 1
    ∃ sSig u,
      pda.signerGroup cur s = .ok (sigBuf + MULTI_PDA_SIGNERS_OFF, 1) sSig ∧
      CpiInvokeSpec sSig u L.call (cur.slot c.tokProg) ⟨buf + 256, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf sigBuf sSig u ∧ CpiStaging.CfgKept sSig u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [c.op.opcode] ++ u64ToLeBytes (c.amount a slot b) ∧
      u.readU64 (sigBuf + MULTI_PDA_SIGNERS_OFF) = sigBuf ∧
      u.readU64 (sigBuf + MULTI_PDA_SIGNERS_OFF + 8) = UInt64.ofNat pda.allSeeds.length ∧
      decodeSignerSeedGroup u.mem sigBuf pda.allSeeds.length = some (pda.seedBytes x) ∧
      MemStackOr s u (fun _ => False) ∧
      c.run a slot b cur s = SignedMint.invoke L.call u := by
  intro sigBuf buf L
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hRoom440 : STACK_MEM_LO.toNat + 440 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    ⟨by omega, hRoom.2⟩
  obtain ⟨sSig, hSigRun, hSigFr, _, hSigSp, hSigR0, hSigR1, hDecG⟩ :=
    signerGroup_exec pda hDec hVal hRoom440
  change sSig.stackSp = sigBuf at hSigSp
  have h440 : MULTI_PDA_FRAME.toNat = 440 := rfl
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have hSigBufNat : sigBuf.toNat = s.stackSp.toNat - 440 := by
    rw [u64_sub_toNat_noWrap (by omega), h440]
  have hBufNat : buf.toNat = sigBuf.toNat - 272 := by
    rw [u64_sub_toNat_noWrap (by omega), h272]
  have hRoom272 : StackRoom sSig 272 := by
    rw [StackRoom, hSigSp]
    exact ⟨by omega, by omega⟩
  have hNz272 : 272 < sSig.stackSp := by
    rw [hSigSp, UInt64.lt_iff_toNat_lt]
    have hLoVal : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  obtain ⟨u, wire, hScr, hCfg, hBytes, hCpiRun⟩ :=
    invokeMintBurnCpi_stage c.op (cur.slot c.tokProg) (cur.slot c.mint) (cur.slot c.dest)
      (cur.slot c.auth) (c.amount a slot b) (sigBuf + MULTI_PDA_SIGNERS_OFF) 1 sSig hRoom272 hNz272 mem
  have hAboveSig : ∀ addr : UInt64, sigBuf.toNat ≤ addr.toNat → u.mem addr = sSig.mem addr :=
    fun addr ha => hScr.outside addr (Or.inr (by
      rw [hSigSp]
      exact ha))
  have hSigPtr : (sigBuf + MULTI_PDA_SIGNERS_OFF).toNat = sigBuf.toNat + 256 := by
    have hNW : sigBuf.toNat + MULTI_PDA_SIGNERS_OFF.toNat < 2 ^ 64 := by
      change sigBuf.toNat + 256 < 2 ^ 64
      omega
    rw [u64_add_toNat_noWrap hNW]
    rfl
  have hSig8 : (sigBuf + MULTI_PDA_SIGNERS_OFF + 8).toNat = sigBuf.toNat + 264 := by
    have hNW : (sigBuf + MULTI_PDA_SIGNERS_OFF).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
      rw [hSigPtr]
      change sigBuf.toNat + 256 + 8 < 2 ^ 64
      omega
    rw [u64_add_toNat_noWrap hNW, hSigPtr]
    rfl
  have hUR0 : u.readU64 (sigBuf + MULTI_PDA_SIGNERS_OFF) = sigBuf := by
    refine (readU64_eq_of_memEqRange (by omega) fun addr ha => ?_).trans hSigR0
    unfold inSpan at ha
    rw [hSigPtr] at ha
    exact hAboveSig addr (by omega)
  have hUR1 : u.readU64 (sigBuf + MULTI_PDA_SIGNERS_OFF + 8) = UInt64.ofNat pda.allSeeds.length := by
    refine (readU64_eq_of_memEqRange (by omega) fun addr ha => ?_).trans hSigR1
    unfold inSpan at ha
    rw [hSig8] at ha
    exact hAboveSig addr (by omega)
  have hLen16 : pda.allSeeds.length ≤ 16 := by
    simp only [PdaSpecN.allSeeds, List.length_cons, List.length_append, List.length_nil]
    have := hVal.1
    omega
  have hUDecG : decodeSignerSeedGroup u.mem sigBuf pda.allSeeds.length = some (pda.seedBytes x) := by
    rw [← hDecG]
    refine decodeSignerSeedGroup_congr pda.allSeeds.length sigBuf fun i hi => ?_
    have hOff : (sigBuf + UInt64.ofNat (i * 16)).toNat = sigBuf.toNat + i * 16 :=
      add_nat_toNat (by omega)
    have hOff8 : (sigBuf + UInt64.ofNat (i * 16) + 8).toNat = sigBuf.toNat + i * 16 + 8 := by
      have hNW : (sigBuf + UInt64.ofNat (i * 16)).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
        rw [hOff]
        change sigBuf.toNat + i * 16 + 8 < 2 ^ 64
        omega
      rw [u64_add_toNat_noWrap hNW, hOff]
      rfl
    have hR0Eq : memReadU64 u.mem (sigBuf + UInt64.ofNat (i * 16)) =
        memReadU64 sSig.mem (sigBuf + UInt64.ofNat (i * 16)) :=
      readU64_eq_of_memEqRange (by omega) fun addr ha => by
        unfold inSpan at ha
        rw [hOff] at ha
        exact hAboveSig addr (by omega)
    have hR1Eq : memReadU64 u.mem (sigBuf + UInt64.ofNat (i * 16) + 8) =
        memReadU64 sSig.mem (sigBuf + UInt64.ofNat (i * 16) + 8) :=
      readU64_eq_of_memEqRange (by omega) fun addr ha => by
        unfold inSpan at ha
        rw [hOff8] at ha
        exact hAboveSig addr (by omega)
    refine ⟨hR0Eq, hR1Eq, ?_⟩
    dsimp only
    rw [hR0Eq, hR1Eq]
    have hAddrGe : ∀ j : Nat, j < (memReadU64 sSig.mem (sigBuf + UInt64.ofNat (i * 16) + 8)).toNat →
        sigBuf.toNat ≤ (memReadU64 sSig.mem (sigBuf + UInt64.ofNat (i * 16)) + UInt64.ofNat j).toNat := by
      have hSigUnfold : ∃ cOut, writeSeedEntries sigBuf cur 0 0 pda.allSeeds
          ((({ s with stackSp := sigBuf }).writeU64 (sigBuf + MULTI_PDA_SIGNERS_OFF) sigBuf).writeU64
            (sigBuf + MULTI_PDA_SIGNERS_OFF + 8) (UInt64.ofNat pda.allSeeds.length)) = .ok cOut sSig := by
        unfold PdaSpecN.signerGroup at hSigRun
        have hAlloc : stackAlloc MULTI_PDA_FRAME s = .ok sigBuf { s with stackSp := sigBuf } := rfl
        have hSt0 : storeU64 (sigBuf + MULTI_PDA_SIGNERS_OFF) 0 sigBuf { s with stackSp := sigBuf } =
            .ok () (({ s with stackSp := sigBuf }).writeU64 (sigBuf + MULTI_PDA_SIGNERS_OFF) sigBuf) := by
          unfold storeU64 rawStoreU64
          rw [u64_add_0]
        have hSt1 : storeU64 (sigBuf + MULTI_PDA_SIGNERS_OFF) 8 (UInt64.ofNat pda.allSeeds.length)
            (({ s with stackSp := sigBuf }).writeU64 (sigBuf + MULTI_PDA_SIGNERS_OFF) sigBuf) =
            .ok () ((({ s with stackSp := sigBuf }).writeU64 (sigBuf + MULTI_PDA_SIGNERS_OFF) sigBuf).writeU64
              (sigBuf + MULTI_PDA_SIGNERS_OFF + 8) (UInt64.ofNat pda.allSeeds.length)) := rfl
        rw [step_bind hAlloc, step_bind hSt0, step_bind hSt1] at hSigRun
        rcases (bind_ok_iff ..).mp hSigRun with ⟨cOut, stW, hW, hRet⟩
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRet
        exact ⟨cOut, hW⟩
      obtain ⟨cOut, hWRun⟩ := hSigUnfold
      have hGe := writeSeedEntries_addrs_ge (buf := sigBuf) (sp0 := s.stackSp) (cur := cur) (x := x)
        (by omega) (by omega) hRoom.2 pda.allSeeds 0 0 _ sSig cOut (by omega)
        (by simpa using hVal.2.1) hVal.2.2.2.2.2 hWRun i hi
      simpa using hGe
    exact memReadBytes_congr _ fun j hj => hAboveSig _ (hAddrGe j hj)
  have hMemStack : MemStackOr s u (fun _ => False) := by
    intro addr ha
    have hGeHi : STACK_MEM_HI.toNat ≤ addr.toNat := by
      by_cases h2 : STACK_MEM_HI.toNat ≤ addr.toNat
      · exact h2
      · exfalso
        exact ha (Or.inl (by omega))
    have hGeSig : sSig.stackSp.toNat ≤ addr.toNat := by
      rw [hSigSp]
      omega
    have hU : u.mem addr = sSig.mem addr := hScr.outside addr (Or.inr hGeSig)
    rw [hU]
    exact hSigFr addr ha
  refine ⟨sSig, u, hSigRun, ?_, ?_, hCfg, ?_, hUR0, hUR1, hUDecG, hMemStack, ?_⟩
  · simpa [hSigSp] using wire
  · simpa [hSigSp] using hScr
  · simpa [hSigSp] using hBytes
  · unfold SplMintBurnCall.run
    rw [hSome]
    dsimp only
    rw [step_bind hSigRun]
    simpa [hSigSp] using hCpiRun

end LeanSVM.Verify.DslSplMintBurn
