import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Compiler.Driver

/-!
Non-vacuity, compiler-lowering, and hygiene test suite for `LeanSVM.Verify.DslMultiWrite`:
- Realistic 4-target trade-settlement handler (`demoSettle4 : VerifiedHandler4 (Fin 5) ...`):
  2 portfolios + market + dex (4 distinct writable program accounts) + 1 read-only keeper signer,
  plus 3-target `demoSettle3 : VerifiedHandler3 (Fin 4) ...` (portfolio + market + dex + keeper).
- Live `LeanSVM.Compiler.compileEntrypoint` regression gate proving BOTH unrolled 3-target and
  4-target handlers (anchored by kernel `rfl` via `unroll_multi`) compile with **0 heap bytes**.
- Proves concrete positive non-vacuity witness on a real `LocalTxSetup` (all 4 accounts updated
  atomically, cash + fee conserved, keeper untouched) + negative reject witnesses (missing signer
  AND aliased prefix, both preserving chain state).
- Runs `Hygiene.auditNamespace` on both `DslMultiWrite.` and `DslMultiWriteTest.`.
-/
namespace LeanSVM.Verify.DslMultiWriteTest
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite

/-! ### 1. Realistic 4-Target & 3-Target Handlers + Zero-Heap `compileEntrypoint` Gate -/

def PORT_MAGIC : UInt64 := 0x504F525430303031
def MKT_MAGIC  : UInt64 := 0x4D4B543030303031
def DEX_MAGIC  : UInt64 := 0x4445583030303031

def mkPortSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, PORT_MAGIC)

def mkMktSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, MKT_MAGIC)

def mkDexSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, DEX_MAGIC)

def mkKeeperSpec (n : Nat) : AccountSpec (Fin n) where
  signer := true

def settleDistinct : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def settle3Distinct : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (1, 2)]

def demoSettle4 : VerifiedHandler4 (Fin 5) 16
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  VerifiedHandlerN.mk4 0 1 2 3
    [(0, mkPortSpec 5), (1, mkPortSpec 5), (2, mkMktSpec 5), (3, mkDexSpec 5), (4, mkKeeperSpec 5)]
    settleDistinct
    (do
      let cashA ← Query.word 0 8
      let posA ← Query.word 0 16
      let cashB ← Query.word 1 8
      let posB ← Query.word 1 16
      let oi ← Query.word 2 8
      let feePool ← Query.word 3 8
      let trades ← Query.word 3 16
      let notional ← Query.arg 0
      let fee ← Query.arg 8
      return (cashA, posA, cashB, posB, oi, feePool, trades, notional, fee))
    (fun r _slot => do
      let (cashA, posA, cashB, posB, oi, feePool, trades, notional, fee) := r
      let afterNotional ← Scalar.sub cashA notional
      let cashA' ← Scalar.sub afterNotional fee
      let cashB' ← Scalar.add cashB notional
      let posA' ← Scalar.add posA notional
      let posB' ← Scalar.sub posB notional
      let oi' ← Scalar.add oi notional
      let feePool' ← Scalar.add feePool fee
      let trades' ← Scalar.add trades 1
      return (cashA', posA', cashB', posB', oi', feePool', trades'))
    (fun _ _ o => Writes.put 8 o.1 (Writes.put 16 o.2.1 Writes.nil))
    (fun _ _ o => Writes.put 8 o.2.2.1 (Writes.put 16 o.2.2.2.1 Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.2.2.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ _ o => Writes.put 8 o.2.2.2.2.2.1 (Writes.put 16 o.2.2.2.2.2.2 Writes.nil))
    (fun _ slot o => ⟨11, o.1, o.2.2.1, o.2.2.2.2.1, slot⟩)

def demoSettle3 : VerifiedHandler3 (Fin 4) 16
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  VerifiedHandlerN.mk3 0 1 2
    [(0, mkPortSpec 4), (1, mkMktSpec 4), (2, mkDexSpec 4), (3, mkKeeperSpec 4)]
    settle3Distinct
    (do
      let cash ← Query.word 0 8
      let oi ← Query.word 1 8
      let feePool ← Query.word 2 8
      let notional ← Query.arg 0
      let fee ← Query.arg 8
      return (cash, oi, feePool, notional, fee))
    (fun r _slot => do
      let (cash, oi, feePool, notional, fee) := r
      let cash' ← Scalar.sub cash fee
      let oi' ← Scalar.add oi notional
      let feePool' ← Scalar.add feePool fee
      return (cash', oi', feePool'))
    (fun _ _ o => Writes.put 8 o.1 Writes.nil)
    (fun _ slot o => Writes.put 8 o.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ _ o => Writes.put 8 o.2.2 Writes.nil)
    (fun _ slot o => ⟨12, o.1, o.2.1, o.2.2, slot⟩)

@[inline] def demoSettle4Entry (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  demoSettle4.entry clock Err.invalidAccountData input

@[inline] def demoSettle3Unrolled (a0 a1 a2 a3 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    SolanaM Unit :=
  unroll_multi [demoSettle3, mkPortSpec, mkMktSpec, mkDexSpec, mkKeeperSpec, settle3Distinct]
    (demoSettle3.run noClock (Query.Cursor.fixed (slot4 a0 a1 a2 a3) ix pid))

@[inline] def demoSettle4Unrolled (a0 a1 a2 a3 a4 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    SolanaM Unit :=
  unroll_multi [demoSettle4, mkPortSpec, mkMktSpec, mkDexSpec, mkKeeperSpec, settleDistinct]
    (demoSettle4.run noClock (Query.Cursor.fixed (slot5 a0 a1 a2 a3 a4) ix pid))

theorem demoSettle3_unrolled_eq (a0 a1 a2 a3 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    demoSettle3Unrolled a0 a1 a2 a3 ix pid =
      demoSettle3.run noClock (Query.Cursor.fixed (slot4 a0 a1 a2 a3) ix pid) := rfl

theorem demoSettle4_unrolled_eq (a0 a1 a2 a3 a4 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    demoSettle4Unrolled a0 a1 a2 a3 a4 ix pid =
      demoSettle4.run noClock (Query.Cursor.fixed (slot5 a0 a1 a2 a3 a4) ix pid) := rfl

def demoSettle3CompiledEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, a3, ix, pid) ← Input.parseStrict4 input Err.invalidAccountData
  demoSettle3Unrolled a0 a1 a2 a3 ix pid

def demoSettle4CompiledEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, a3, a4, ix, pid) ← Input.parseStrict5 input Err.invalidAccountData
  demoSettle4Unrolled a0 a1 a2 a3 a4 ix pid

-- Live compiler gate: BOTH unrolled 3-target and 4-target entrypoints MUST compile via
-- `LeanSVM.Compiler.compileEntrypoint` with 0 heap bytes.
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``demoSettle3CompiledEntry, ``demoSettle4CompiledEntry] do
    match LeanSVM.Compiler.compileEntrypoint env nm with
    | .ok res =>
      if res.heapBytes != 0 then
        throwError "compileEntrypoint allocated {res.heapBytes} heap bytes for {nm}"
    | .error err => throwError "compileEntrypoint failed for {nm}: {err}"

/-! ### 2. Generic Layer-1 Extractors on 3-Target and 4-Target Handlers -/

theorem demoSettle3_bounded : demoSettle3.toUpdateN.Bounded :=
  demoSettle3.bounded
    (fun p hp => by
      simp only [demoSettle3, VerifiedHandlerN.mk3, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : (mkPortSpec 4).Sat x 0 := hSat (0, mkPortSpec 4) (by simp [demoSettle3, VerifiedHandlerN.mk3])
      have h1 : (mkMktSpec 4).Sat x 1 := hSat (1, mkMktSpec 4) (by simp [demoSettle3, VerifiedHandlerN.mk3])
      have h2 : (mkDexSpec 4).Sat x 2 := hSat (2, mkDexSpec 4) (by simp [demoSettle3, VerifiedHandlerN.mk3])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
          ⟨h2.fits (by decide) (by decide), fun _ _ =>
            ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩)

theorem demoSettle3_safe : demoSettle3.toUpdateN.Safe :=
  demoSettle3.safe (tSpecs := vec3 (mkPortSpec 4) (mkMktSpec 4) (mkDexSpec 4))
    (fun i j hij =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩ =>
          Or.inl (by simp [demoSettle3, VerifiedHandlerN.mk3, vec3, settle3Distinct])
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
          Or.inr (by simp [demoSettle3, VerifiedHandlerN.mk3, vec3, settle3Distinct]))
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => by simp [demoSettle3, VerifiedHandlerN.mk3, vec3])
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl)
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl)
    (fun _ _ _ _ _ _ _ _ _ i f hf =>
      match i with
      | ⟨0, _⟩ | ⟨2, _⟩ => by
        simp only [demoSettle3, VerifiedHandlerN.mk3, vec3, Writes.put, Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        dsimp only [mkPortSpec, mkDexSpec, vec3]
        decide
      | ⟨1, _⟩ => by
        simp only [demoSettle3, VerifiedHandlerN.mk3, vec3, Writes.put, Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · dsimp only [mkMktSpec, vec3]
          decide
        · dsimp only [mkMktSpec, vec3]
          decide)

theorem demoSettle4_bounded : demoSettle4.toUpdateN.Bounded :=
  demoSettle4.bounded
    (fun p hp => by
      simp only [demoSettle4, VerifiedHandlerN.mk4, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : (mkPortSpec 5).Sat x 0 := hSat (0, mkPortSpec 5) (by simp [demoSettle4, VerifiedHandlerN.mk4])
      have h1 : (mkPortSpec 5).Sat x 1 := hSat (1, mkPortSpec 5) (by simp [demoSettle4, VerifiedHandlerN.mk4])
      have h2 : (mkMktSpec 5).Sat x 2 := hSat (2, mkMktSpec 5) (by simp [demoSettle4, VerifiedHandlerN.mk4])
      have h3 : (mkDexSpec 5).Sat x 3 := hSat (3, mkDexSpec 5) (by simp [demoSettle4, VerifiedHandlerN.mk4])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
          ⟨h1.fits (by decide) (by decide), fun _ _ =>
            ⟨h1.fits (by decide) (by decide), fun _ _ =>
              ⟨h2.fits (by decide) (by decide), fun _ _ =>
                ⟨h3.fits (by decide) (by decide), fun _ _ =>
                  ⟨h3.fits (by decide) (by decide), fun _ _ =>
                    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)

theorem demoSettle4_safe : demoSettle4.toUpdateN.Safe :=
  demoSettle4.safe (tSpecs := vec4 (mkPortSpec 5) (mkPortSpec 5) (mkMktSpec 5) (mkDexSpec 5))
    (fun i j hij =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
      | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨3, _⟩ =>
          Or.inl (by simp [demoSettle4, VerifiedHandlerN.mk4, vec4, settleDistinct])
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨0, _⟩
      | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
          Or.inr (by simp [demoSettle4, VerifiedHandlerN.mk4, vec4, settleDistinct]))
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => by simp [demoSettle4, VerifiedHandlerN.mk4, vec4])
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl)
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl)
    (fun _ _ _ _ _ _ _ _ _ i f hf =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => by
        simp only [demoSettle4, VerifiedHandlerN.mk4, vec4, Writes.put, Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · dsimp only [mkPortSpec, mkMktSpec, mkDexSpec, vec4]
          decide
        · dsimp only [mkPortSpec, mkMktSpec, mkDexSpec, vec4]
          decide)

theorem demoSettle4_backward_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : 5 ≤ ms.length)
    (hNd : ∀ j : Fin 5, b.nonDup (prefixIndex 5 hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : demoSettle4Entry clock ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex 5 hLen
    demoSettle4.PostSpec (Query.inputs c ms sg ix pid idx) slot w post
      (fun i => b.dataPtr (idx (demoSettle4.targets i)).val) :=
  demoSettle4.backward_ok_prefix demoSettle4_bounded b hCpi sp Err.invalidAccountData hLen hNd time hOk

theorem demoSettle4_protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey}
    (x : Query.Inputs (Fin 5)) (slot : UInt64)
    (step : (demoSettle4.model x slot).Outcome pda s c ok result)
    (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  demoSettle4.protects x slot step other live

theorem demoSettle4_nonTarget {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (x : Query.Inputs (Fin 5)) (slot : UInt64)
    (step : (demoSettle4.model x slot).Outcome pda s c ok result)
    (ne : ∀ i : Fin 4, k ≠ x.key (demoSettle4.targets i))
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  demoSettle4.nonTarget_unchanged x slot step ne live

/-! ### 3. Concrete Non-Vacuity Witnesses (4-Target Success + 2 Rejections) -/

private def mkRec24 (m w1 w2 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes m ++ u64ToLeBytes w1 ++ u64ToLeBytes w2).toArray

private def settlePid  : Pubkey := ⟨1, 0, 0, 0⟩
private def portAKey   : Pubkey := ⟨2, 0, 0, 0⟩
private def portBKey   : Pubkey := ⟨3, 0, 0, 0⟩
private def marketKey  : Pubkey := ⟨4, 0, 0, 0⟩
private def dexKey     : Pubkey := ⟨5, 0, 0, 0⟩
private def keeperKey  : Pubkey := ⟨6, 0, 0, 0⟩

private def portAData0  : ByteArray := mkRec24 PORT_MAGIC 200 10
private def portBData0  : ByteArray := mkRec24 PORT_MAGIC 100 80
private def marketData0 : ByteArray := mkRec24 MKT_MAGIC 500 12
private def dexData0    : ByteArray := mkRec24 DEX_MAGIC 10 3
private def settleIx    : ByteArray := ByteArray.mk (u64ToLeBytes 50 ++ u64ToLeBytes 5).toArray

private def settleChain : Chain where
  accts := fun k =>
    if k = portAKey then some { key := portAKey, owner := settlePid, lamports := 1000, data := portAData0 }
    else if k = portBKey then some { key := portBKey, owner := settlePid, lamports := 1000, data := portBData0 }
    else if k = marketKey then some { key := marketKey, owner := settlePid, lamports := 1000, data := marketData0 }
    else if k = dexKey then some { key := dexKey, owner := settlePid, lamports := 1000, data := dexData0 }
    else if k = keeperKey then
      some { key := keeperKey, owner := systemProgId, lamports := 500, data := ByteArray.empty }
    else none
  slot := 77
  keysConsistent := by
    intro k a h
    by_cases h1 : k = portAKey
    · subst h1
      simp at h
      cases h
      rfl
    · by_cases h2 : k = portBKey
      · subst h2
        simp [h1] at h
        cases h
        rfl
      · by_cases h3 : k = marketKey
        · subst h3
          simp [h1, h2] at h
          cases h
          rfl
        · by_cases h4 : k = dexKey
          · subst h4
            simp [h1, h2, h3] at h
            cases h
            rfl
          · by_cases h5 : k = keeperKey
            · subst h5
              simp [h1, h2, h3, h4] at h
              cases h
              rfl
            · simp [h1, h2, h3, h4, h5] at h

private def settleMetas : List TxAccMeta :=
  [{ key := portAKey, isWritable := true },
   { key := portBKey, isWritable := true },
   { key := marketKey, isWritable := true },
   { key := dexKey, isWritable := true },
   { key := keeperKey, isWritable := false }]

private def aliasedMetas : List TxAccMeta :=
  [{ key := portAKey, isWritable := true },
   { key := portAKey, isWritable := true },
   { key := marketKey, isWritable := true },
   { key := dexKey, isWritable := true },
   { key := keeperKey, isWritable := false }]

private def constClock (v : UInt64) : SolanaM UInt64 := pure v

private theorem constClock_exec (v : UInt64) (s : SvmState) :
    TxForward.TxExecState (fun _ => False) (constClock v) s v s :=
  TxForward.fwd_pure s v

private theorem settleLocal (sg : List Pubkey) :
    LocalTxSetup settleChain settleMetas sg settleIx settlePid := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro m hm
  simp only [settleMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide

private def expWords : Fin 4 → Contract.Words :=
  vec4 [(8, 145), (16, 60)] [(8, 150), (16, 30)] [(8, 550), (16, 77)] [(8, 15), (16, 4)]

private theorem settle_eval_ok :
    demoSettle4.toUpdateN.eval
      (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid (prefixIndex 5 (by decide))) 77 =
      .ok expWords := by
  have h1 : ∀ i : Fin 4,
      (match demoSettle4.toUpdateN.eval
        (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid (prefixIndex 5 (by decide))) 77 with
      | .ok fs => some (fs i) | .error _ => none) = some (expWords i) := by
    intro i
    match i with
    | ⟨0, _⟩ => exact (by decide : (match demoSettle4.toUpdateN.eval
        (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid (prefixIndex 5 (by decide))) 77 with
      | .ok fs => some (fs 0) | .error _ => none) = some [(8, 145), (16, 60)])
    | ⟨1, _⟩ => exact (by decide : (match demoSettle4.toUpdateN.eval
        (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid (prefixIndex 5 (by decide))) 77 with
      | .ok fs => some (fs 1) | .error _ => none) = some [(8, 150), (16, 30)])
    | ⟨2, _⟩ => exact (by decide : (match demoSettle4.toUpdateN.eval
        (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid (prefixIndex 5 (by decide))) 77 with
      | .ok fs => some (fs 2) | .error _ => none) = some [(8, 550), (16, 77)])
    | ⟨3, _⟩ => exact (by decide : (match demoSettle4.toUpdateN.eval
        (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid (prefixIndex 5 (by decide))) 77 with
      | .ok fs => some (fs 3) | .error _ => none) = some [(8, 15), (16, 4)])
  cases hEv : demoSettle4.toUpdateN.eval
      (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid (prefixIndex 5 (by decide))) 77 with
  | error _ =>
    have h0 := h1 0
    rw [hEv] at h0
    cases h0
  | ok fs =>
    congr 1
    funext i
    have hi := h1 i
    rw [hEv] at hi
    exact Option.some.inj hi

/-- **4-Target Positive Non-Vacuity Witness**: atomically updates 2 portfolios + market + dex,
    conserves total cash (`145 + 150 + 15 = 310`), and keeps `keeperKey` untouched. -/
theorem demoSettle4_nonvacuous_ok :
    let prog := demoSettle4Entry (constClock 77)
    let next := executeChainTxn settleChain settlePid prog settleMetas [keeperKey] settleIx
    (∃ post, prog ACC_MEM_LO (serializeTx settleChain settleMetas [keeperKey] settleIx settlePid) = .ok () post) ∧
    (∃ a, next.accts portAKey = some a ∧ byteArrayReadU64 a.data 8 = 145 ∧ byteArrayReadU64 a.data 16 = 60) ∧
    (∃ b, next.accts portBKey = some b ∧ byteArrayReadU64 b.data 8 = 150 ∧ byteArrayReadU64 b.data 16 = 30) ∧
    (∃ m, next.accts marketKey = some m ∧ byteArrayReadU64 m.data 8 = 550 ∧ byteArrayReadU64 m.data 16 = 77) ∧
    (∃ d, next.accts dexKey = some d ∧ byteArrayReadU64 d.data 8 = 15 ∧ byteArrayReadU64 d.data 16 = 4) ∧
    next.accts keeperKey = settleChain.accts keeperKey := by
  let prog := demoSettle4Entry (constClock 77)
  let P : StrictInput.Prefix 5 settleChain settleMetas [keeperKey] settleIx settlePid :=
    StrictInput.Prefix.ofLocal 5 (settleLocal [keeperKey])
  have hVer := demoSettle4.verify_prefix demoSettle4_safe demoSettle4_bounded P
    Err.invalidAccountData STACK_MEM_HI 77 (by decide) (constClock_exec 77 _)
  have hStEq : ({ P.slots.sPre with stackSp := STACK_MEM_HI } : SvmState) =
      serializeTx settleChain settleMetas [keeperKey] settleIx settlePid := rfl
  have hVal : (demoSettle4.model (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid
      (prefixIndex 5 (by decide))) 77).Validates (fun _ _ => False) ⟨settlePid, settleMetas, [keeperKey]⟩
      settleChain (prog ACC_MEM_LO (serializeTx settleChain settleMetas [keeperKey] settleIx settlePid)) :=
    hStEq ▸ hVer.valid
  have hEn : (demoSettle4.model (Query.inputs settleChain settleMetas [keeperKey] settleIx settlePid
      (prefixIndex 5 (by decide))) 77).Enabled (fun _ _ => False)
      ⟨settlePid, settleMetas, [keeperKey]⟩ settleChain.acctOrEmpty :=
    (demoSettle4.toUpdateN.enabled demoSettle4_safe (prefixIndex 5 (by decide)) 77).mpr ⟨_, settle_eval_ok⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hSucc : Contract.succeeded
      (prog ACC_MEM_LO (serializeTx settleChain settleMetas [keeperKey] settleIx settlePid)) = true := by
    rw [hOk]
    rfl
  have hApp (k : Pubkey) (hWr : metaIsWritable settleMetas k = true) :
      (executeChainTxn settleChain settlePid prog settleMetas [keeperKey] settleIx).accts k =
        if ((contractN 4 (vec4 portAKey portBKey marketKey dexKey) expWords).apply
            settleChain.acctOrEmpty k).lamports == 0 then none
        else some ((contractN 4 (vec4 portAKey portBKey marketKey dexKey) expWords).apply
            settleChain.acctOrEmpty k) := by
    have hAcc := congrFun hOut.2 k
    simp only [hSucc, ↓reduceIte, Contract.commit, VerifiedHandlerN.model, UpdateN.model,
      settle_eval_ok, UpdateN.contract, hWr] at hAcc
    exact hAcc
  refine ⟨⟨post, hOk⟩, ?_, ?_, ?_, ?_, outcome_readOnly_unchanged hOut (by decide)⟩
  · have hA := hApp portAKey (by decide)
    have hV : (contractN 4 (vec4 portAKey portBKey marketKey dexKey) expWords).apply
        settleChain.acctOrEmpty portAKey =
        (Contract.words portAKey [(8, 145), (16, 60)]).apply settleChain.acctOrEmpty portAKey := by
      rw [show expWords = vec4 [(8, 145), (16, 60)] [(8, 150), (16, 30)] [(8, 550), (16, 77)] [(8, 15), (16, 4)]
        from rfl, contractN4_rfl]
      simp only [Contract.apply]
      rw [Update2.words_other dexKey portAKey _ _ (by decide),
        Update2.words_other marketKey portAKey _ _ (by decide),
        Update2.words_other portBKey portAKey _ _ (by decide)]
    rw [hV] at hA
    have hB : settleChain.acctOrEmpty portAKey =
        { key := portAKey, owner := settlePid, lamports := 1000, data := portAData0 } := by
      simp [settleChain, Chain.acctOrEmpty]
    simp only [Contract.words, Contract.apply, hB] at hA
    exact ⟨_, hA, by decide, by decide⟩
  · have hA := hApp portBKey (by decide)
    have hV : (contractN 4 (vec4 portAKey portBKey marketKey dexKey) expWords).apply
        settleChain.acctOrEmpty portBKey =
        (Contract.words portBKey [(8, 150), (16, 30)]).apply settleChain.acctOrEmpty portBKey := by
      rw [show expWords = vec4 [(8, 145), (16, 60)] [(8, 150), (16, 30)] [(8, 550), (16, 77)] [(8, 15), (16, 4)]
        from rfl, contractN4_rfl]
      simp only [Contract.apply]
      rw [Update2.words_other dexKey portBKey _ _ (by decide),
        Update2.words_other marketKey portBKey _ _ (by decide)]
      exact words_at portBKey _ (Update2.words_other portAKey portBKey _ _ (by decide))
    rw [hV] at hA
    have hB : settleChain.acctOrEmpty portBKey =
        { key := portBKey, owner := settlePid, lamports := 1000, data := portBData0 } := by
      simp [settleChain, Chain.acctOrEmpty, show portBKey ≠ portAKey by decide]
    simp only [Contract.words, Contract.apply, hB] at hA
    exact ⟨_, hA, by decide, by decide⟩
  · have hA := hApp marketKey (by decide)
    have hV : (contractN 4 (vec4 portAKey portBKey marketKey dexKey) expWords).apply
        settleChain.acctOrEmpty marketKey =
        (Contract.words marketKey [(8, 550), (16, 77)]).apply settleChain.acctOrEmpty marketKey := by
      rw [show expWords = vec4 [(8, 145), (16, 60)] [(8, 150), (16, 30)] [(8, 550), (16, 77)] [(8, 15), (16, 4)]
        from rfl, contractN4_rfl]
      simp only [Contract.apply]
      rw [Update2.words_other dexKey marketKey _ _ (by decide)]
      refine words_at marketKey _ ?_
      rw [Update2.words_other portBKey marketKey _ _ (by decide),
        Update2.words_other portAKey marketKey _ _ (by decide)]
    rw [hV] at hA
    have hB : settleChain.acctOrEmpty marketKey =
        { key := marketKey, owner := settlePid, lamports := 1000, data := marketData0 } := by
      simp [settleChain, Chain.acctOrEmpty, show marketKey ≠ portAKey by decide,
        show marketKey ≠ portBKey by decide]
    simp only [Contract.words, Contract.apply, hB] at hA
    exact ⟨_, hA, by decide, by decide⟩
  · have hA := hApp dexKey (by decide)
    have hV : (contractN 4 (vec4 portAKey portBKey marketKey dexKey) expWords).apply
        settleChain.acctOrEmpty dexKey =
        (Contract.words dexKey [(8, 15), (16, 4)]).apply settleChain.acctOrEmpty dexKey := by
      rw [show expWords = vec4 [(8, 145), (16, 60)] [(8, 150), (16, 30)] [(8, 550), (16, 77)] [(8, 15), (16, 4)]
        from rfl, contractN4_rfl]
      simp only [Contract.apply]
      refine words_at dexKey _ ?_
      rw [Update2.words_other marketKey dexKey _ _ (by decide),
        Update2.words_other portBKey dexKey _ _ (by decide),
        Update2.words_other portAKey dexKey _ _ (by decide)]
    rw [hV] at hA
    have hB : settleChain.acctOrEmpty dexKey =
        { key := dexKey, owner := settlePid, lamports := 1000, data := dexData0 } := by
      simp [settleChain, Chain.acctOrEmpty, show dexKey ≠ portAKey by decide,
        show dexKey ≠ portBKey by decide, show dexKey ≠ marketKey by decide]
    simp only [Contract.words, Contract.apply, hB] at hA
    exact ⟨_, hA, by decide, by decide⟩

/-- **Negative Reject Witness 1 (Missing Signer)**: dropping `keeperKey` on the SAME valid fixture
    rejects with `Err.missingRequiredSignature` and leaves chain state unchanged. -/
theorem demoSettle4_reject_missing_signer :
    let prog := demoSettle4Entry (constClock 77)
    (∃ t, prog ACC_MEM_LO (serializeTx settleChain settleMetas [] settleIx settlePid) =
      .err Err.missingRequiredSignature t) ∧
    (executeChainTxn settleChain settlePid prog settleMetas [] settleIx).accts = settleChain.accts := by
  let prog := demoSettle4Entry (constClock 77)
  let S := settleLocal []
  have hEval : demoSettle4.toUpdateN.eval
      (Query.inputs settleChain settleMetas [] settleIx settlePid (prefixIndex 5 (by decide))) 77 =
      .error Err.missingRequiredSignature := by
    have hErr : (match demoSettle4.toUpdateN.eval
        (Query.inputs settleChain settleMetas [] settleIx settlePid (prefixIndex 5 (by decide))) 77 with
      | .error e => some e | .ok _ => none) = some Err.missingRequiredSignature := by decide
    cases h : demoSettle4.toUpdateN.eval
        (Query.inputs settleChain settleMetas [] settleIx settlePid (prefixIndex 5 (by decide))) 77 with
    | ok _ =>
      rw [h] at hErr
      cases hErr
    | error e =>
      rw [h] at hErr
      exact congrArg Except.error (Option.some.inj hErr)
  have hParse := parsePrefixStrict_valid_mem (s := serializeTx settleChain settleMetas [] settleIx settlePid)
    5 Err.invalidAccountData S.slots (by decide) (fun _ => S.nonDup _) rfl
  have hErr := demoSettle4.run_error demoSettle4_bounded
    (cur := Query.slotCursor S.slots (prefixIndex 5 (by decide)))
    (x := Query.inputs settleChain settleMetas [] settleIx settlePid (prefixIndex 5 (by decide)))
    (s := serializeTx settleChain settleMetas [] settleIx settlePid)
    (w := serializeTx settleChain settleMetas [] settleIx settlePid)
    (clock := constClock 77) (slot := 77) S.slots.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots S.slots (prefixIndex 5 (by decide)) (fun _ => S.nonDup _) (MemStackOr.refl _ _) hIx)
    rfl hEval
  obtain ⟨t, ht⟩ := hErr
  have hStep : prog ACC_MEM_LO (serializeTx settleChain settleMetas [] settleIx settlePid) =
      .err Err.missingRequiredSignature t := by
    change (parsePrefixStrict 5 ACC_MEM_LO Err.invalidAccountData >>= fun cur =>
      demoSettle4.run (constClock 77) cur) (serializeTx settleChain settleMetas [] settleIx settlePid) = _
    rw [CheckedDispatch.bind_ok hParse]
    exact ht
  refine ⟨⟨t, hStep⟩, ?_⟩
  dsimp only [executeChainTxn]
  dsimp only [prog] at hStep
  rw [hStep]

/-- **Negative Reject Witness 2 (Aliased Prefix)**: duplicating `portAKey` in slots 0 and 1
    causes `demoSettle4Entry` to reject with `Err.invalidAccountData` and leave state unchanged. -/
theorem demoSettle4_reject_alias :
    let prog := demoSettle4Entry (constClock 77)
    let st := serializeTx settleChain aliasedMetas [keeperKey] settleIx settlePid
    prog ACC_MEM_LO st = .err Err.invalidAccountData st ∧
    (executeChainTxn settleChain settlePid prog aliasedMetas [keeperKey] settleIx).accts = settleChain.accts := by
  let prog := demoSettle4Entry (constClock 77)
  let st := serializeTx settleChain aliasedMetas [keeperKey] settleIx settlePid
  have hB : AgaveTxBounds settleChain aliasedMetas [keeperKey] settleIx :=
    TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide) (fun m hm => by
      simp only [aliasedMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals decide)
  have hv := serializeTxWithCpi_valid_input_of_bounds settleChain aliasedMetas [keeperKey]
    settleIx settlePid defaultCpiHandler hB
  have hAlias : StrictInput.Aliased 5 aliasedMetas := by
    unfold StrictInput.Aliased
    decide
  have hParse := parsePrefixStrict_reject_alias (c := settleChain) (ms := aliasedMetas)
    (sg := [keeperKey]) 5 Err.invalidAccountData hv hAlias (by decide)
  have hStep : prog ACC_MEM_LO st = .err Err.invalidAccountData st := by
    change (parsePrefixStrict 5 ACC_MEM_LO Err.invalidAccountData >>= fun cur =>
      demoSettle4.run (constClock 77) cur) st = _
    exact StrictInput.bind_error hParse
  refine ⟨hStep, ?_⟩
  dsimp only [executeChainTxn]
  dsimp only [prog, st] at hStep
  rw [hStep]

end LeanSVM.Verify.DslMultiWriteTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMultiWrite."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMultiWriteTest."
