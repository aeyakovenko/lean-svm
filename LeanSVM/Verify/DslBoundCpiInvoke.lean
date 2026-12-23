import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslCallSigner

/-!
# LeanSVM.Verify.DslBoundCpiInvoke

The invocation of a declared call: `BoundEntries`, `invokeBoundExt`, and what a successful run of it did
(`invokeBoundExt_spec`, `invokeBoundExt_spec_signer`). `DslBoundCpiExt` has the declaration for handlers.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.MathSpecs

private theorem passStep {i : UInt64} (lt : i < 16) : 16 - (i + 1).toNat < 16 - i.toNat := by
  have small : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp lt
  have step : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Convert declarative `(slot, isWritable, isSigner)` entries into `BoundMetaEntry` list. -/
@[inline] def toMetaEntries {ι : Type} (p : Query.Cursor ι)
    (entries : List (ι × Bool × Bool)) : List BoundMetaEntry :=
  entries.map fun e => (p.slot e.1, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0)

/-- Convert declarative `(slot, isWritable, isSigner)` entries into `AccountView` list. -/
@[inline] def toAccountViews {ι : Type} (p : Query.Cursor ι)
    (entries : List (ι × Bool × Bool)) : List AccountView :=
  entries.map fun e => p.slot e.1

/-- Straight-line CPS declarative CPI account-entry list (`BoundEntries.cons slot wr sg next`).
    CPS `done` eliminates `pure () >>= ...` so `unroll_entry` is instant and 0-heap! -/
structure BoundEntries (ι : Type) where
  list       : List (ι × Bool × Bool)
  num        : UInt64
  numEq      : num = UInt64.ofNat list.length
  infosOff   : UInt64
  infosOffEq : infosOff = UInt64.ofNat (40 + 16 * list.length)
  emitMetas  : Query.Cursor ι → Ptr → SolanaM Unit → SolanaM Unit
  emitInfos  : Query.Cursor ι → Ptr → SolanaM Unit → SolanaM Unit
  metasValid : ∀ p ptr done, emitMetas p ptr done =
    (writeMetasList ptr (toMetaEntries p list) >>= fun _ => done)
  infosValid : ∀ p ptr done, emitInfos p ptr done =
    (writeInfosList ptr (toAccountViews p list) >>= fun _ => done)

namespace BoundEntries
variable {ι : Type}

private theorem bind_assoc_local {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change (match (match m s with | .ok a s' => f a s' | .err c s' => .err c s') with
    | .ok b s'' => g b s'' | .err c s'' => .err c s'') =
    match m s with
    | .ok a s' => match f a s' with | .ok b s'' => g b s'' | .err c s'' => .err c s''
    | .err c s' => .err c s'
  cases m s with
  | ok a s' => rfl
  | err c s' => rfl

@[inline, dsl_unroll] def nil : BoundEntries ι where
  list := []
  num := 0
  numEq := rfl
  infosOff := 40
  infosOffEq := rfl
  emitMetas := fun _ _ done => done
  emitInfos := fun _ _ done => done
  metasValid := fun _ _ _ => rfl
  infosValid := fun _ _ _ => rfl

@[inline, dsl_unroll] def cons (slot : ι) (writable signer : Bool) (next : BoundEntries ι) :
    BoundEntries ι where
  list := (slot, writable, signer) :: next.list
  num := 1 + next.num
  numEq := by
    rw [next.numEq, List.length_cons, Nat.add_comm next.list.length 1, UInt64.ofNat_add]
    rfl
  infosOff := next.infosOff + 16
  infosOffEq := by
    rw [next.infosOffEq, List.length_cons, show (16 : UInt64) = UInt64.ofNat 16 from rfl,
      ← UInt64.ofNat_add]
    congr 1
  emitMetas := fun p ptr done =>
    CPI.writeMeta ptr (p.slot slot) (if writable then 1 else 0) (if signer then 1 else 0) >>=
      fun _ => next.emitMetas p (ptr + 16) done
  emitInfos := fun p ptr done =>
    CPI.writeAccountInfo ptr (p.slot slot) >>= fun _ => next.emitInfos p (ptr + 56) done
  metasValid := fun p ptr done => by
    rw [next.metasValid]
    simp only [toMetaEntries, List.map_cons, writeMetasList, bind_assoc_local]
  infosValid := fun p ptr done => by
    rw [next.infosValid]
    simp only [toAccountViews, List.map_cons, writeInfosList, bind_assoc_local]

end BoundEntries

/-- Straight-line CPS zero-heap CPI invocation equivalent to `CpiInvokeAuto.invokeSigned`. -/
@[inline, dsl_unroll] def invokeBoundExt {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64)
    (program : AccountView) (ix : IxBytes) (entries : BoundEntries ι)
    (signer : Option (CallSigner ι)) (p : Query.Cursor ι)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit :=
  requireProgTarget program target p err >>= fun _ =>
  stackAlloc ixReserve >>= fun ixBuf =>
  ix.emit ixBuf 0 (
    CallSigner.withOpt signer p fun groups count =>
      stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff
      entries.emitInfos p infos (
        entries.emitMetas p (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) entries.num ixBuf ix.len >>= fun _ =>
          sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc)))

/-! ### Passing on the accounts after the declared ones (`lean-svm#216`) -/

/-- The most accounts a call can pass on. The two loops below stop here. -/
abbrev maxPassed : Nat := 16

/-- The 56-byte account infos of the accounts `i` to `n - 1`, the first of them at `cur`, into the slots of the array
at `infos`. An account that repeats an earlier account of the instruction fails. The offsets are written as `i * 56`,
with a literal bound on `i`, so that the spill gate can bound them. -/
def passInfos (cur : AccountView) (infos : Ptr) (i n : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < n then
      AccountView.requireNonDup cur
      CPI.writeAccountInfo (infos + i * 56) cur
      let next ← AccountView.nextCursor cur
      passInfos next infos (i + 1) n
termination_by 16 - i.toNat
decreasing_by exact passStep _h

/-- Their 16-byte metas: read-only and not a signer, whatever flags the instruction gave. -/
def passMetas (cur : AccountView) (metas : Ptr) (i n : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < n then
      CPI.writeMeta (metas + i * 16) cur 0 0
      let next ← AccountView.nextCursor cur
      passMetas next metas (i + 1) n
termination_by 16 - i.toNat
decreasing_by exact passStep _h

/-- Write every info slot that the loop may fill once, so that the spill gate knows each one. -/
@[inline, dsl_unroll] def prefill (infos : Ptr) (acc : AccountView) : Nat → SolanaM Unit → SolanaM Unit
  | 0, done => done
  | k + 1, done => CPI.writeAccountInfo (infos + UInt64.ofNat (56 * k)) acc >>= fun _ => prefill infos acc k done

/-- `invokeBoundExt`, then the accounts after the declared ones, at most `max`, read-only and not signers. The `max`
info slots are written once before the loop fills the first ones, only so that the spill gate knows every slot when
the call is certified. The called program is given `num` accounts and never sees a slot after them. -/
@[inline, dsl_unroll] def invokeBoundPassed {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64)
    (program : AccountView) (ix : IxBytes) (entries : BoundEntries ι) (signer : Option (CallSigner ι))
    (p : Query.Cursor ι) (max : Nat) (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit :=
  requireProgTarget program target p err >>= fun _ =>
  SolanaM.require (p.rest.count ≤ UInt64.ofNat (min max maxPassed)) Err.invalidArgument >>= fun _ =>
  stackAlloc ixReserve >>= fun ixBuf =>
  ix.emit ixBuf 0 (
    CallSigner.withOpt signer p fun groups count =>
      stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff + UInt64.ofNat (16 * max)
      let num := entries.num + p.rest.count
      prefill (infos + entries.num * 56) program max (
        entries.emitInfos p infos (
          passInfos p.rest.start (infos + entries.num * 56) 0 p.rest.count >>= fun _ =>
          entries.emitMetas p (buf + 40) (
            passMetas p.rest.start (buf + entries.infosOff) 0 p.rest.count >>= fun _ =>
            CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) num ixBuf ix.len >>= fun _ =>
            sysInvokeSignedC buf infos num groups count >>= fun rc =>
            SolanaM.require (rc == 0) rc))))

theorem invokeBody_eq_invokeSigned {ι : Type} (reserve : UInt64)
    (program : AccountView) (ixBuf ixLen : UInt64) (entries : BoundEntries ι)
    (groups count : Ptr) (p : Query.Cursor ι) :
    (stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff
      entries.emitInfos p infos (
        entries.emitMetas p (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) entries.num ixBuf ixLen >>= fun _ =>
          sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))) =
    invokeSigned reserve program ⟨ixBuf, ixLen⟩
      (toMetaEntries p entries.list) (toAccountViews p entries.list) groups count := by
  funext s
  unfold invokeSigned marshal callArgs
  have hMLen : (toMetaEntries p entries.list).length = entries.list.length := List.length_map _
  have hVLen : (toAccountViews p entries.list).length = entries.list.length := List.length_map _
  simp only [entries.infosOffEq, entries.numEq, entries.infosValid, entries.metasValid,
    hMLen, hVLen, Bind.bind, SolanaM.bind]
  cases stackAlloc reserve s with
  | err _ _ => rfl
  | ok buf s1 =>
    dsimp only
    cases writeInfosList (buf + UInt64.ofNat (40 + 16 * entries.list.length))
        (toAccountViews p entries.list) s1 with
    | err _ _ => rfl
    | ok u1 s2 =>
      dsimp only
      cases writeMetasList (buf + 40) (toMetaEntries p entries.list) s2 with
      | err _ _ => rfl
      | ok u2 s3 => rfl

private theorem readPubkey_eq_above_ext {s u : SvmState} {p : Ptr}
    (hAbove : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (hLo : s.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey u p = readPubkey s p := by
  have hWord : ∀ off : Nat, off + 8 ≤ 32 →
      u.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
    intro off hOff
    have hPO : (p + UInt64.ofNat off).toNat = p.toNat + off := add_ofNat_toNat_ext (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hAbove x (Nat.le_trans hLo (by
        have := hx.1
        omega))
  unfold readPubkey
  have h0 := hWord 0 (by decide)
  have h8 := hWord 8 (by decide)
  have h16 := hWord 16 (by decide)
  have h24 := hWord 24 (by decide)
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  change Pubkey.mk (u.readU64 p) (u.readU64 (p + UInt64.ofNat 8))
      (u.readU64 (p + UInt64.ofNat 16)) (u.readU64 (p + UInt64.ofNat 24)) =
    Pubkey.mk (s.readU64 p) (s.readU64 (p + UInt64.ofNat 8))
      (s.readU64 (p + UInt64.ofNat 16)) (s.readU64 (p + UInt64.ofNat 24))
  rw [h0, h8, h16, h24]

/-- **Main Soundness Theorem (`invokeBoundExt_spec`)**. -/
private theorem writeMetasList_linkedCalleeProgs (ptr : Ptr) (es : List MetaEntry)
    {s t : SvmState} (h : writeMetasList ptr es s = .ok () t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction es generalizing ptr s with
  | nil =>
    cases h
    rfl
  | cons e rest ih =>
    unfold writeMetasList at h
    obtain ⟨_, m, h1, h2⟩ := (bind_ok_iff ..).mp h
    have hM : m.linkedCalleeProgs = s.linkedCalleeProgs := by
      unfold CPI.writeMeta storeU64 storeU8 rawStoreU64 rawStoreU8 at h1
      simp only [Bind.bind, SolanaM.bind] at h1
      cases h1
      rfl
    exact (ih (ptr + 16) h2).trans hM

private theorem writeInfosList_linkedCalleeProgs (ptr : Ptr) (vs : List AccountView)
    {s t : SvmState} (h : writeInfosList ptr vs s = .ok () t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction vs generalizing ptr s with
  | nil =>
    cases h
    rfl
  | cons v rest ih =>
    unfold writeInfosList at h
    obtain ⟨_, m, h1, h2⟩ := (bind_ok_iff ..).mp h
    have hM : m.linkedCalleeProgs = s.linkedCalleeProgs := by
      unfold CPI.writeAccountInfo storeU64 storeU8 rawStoreU64 rawStoreU8 AccountView.dataLen
        rawLoadU64 at h1
      simp only [Bind.bind, SolanaM.bind] at h1
      cases h1
      rfl
    exact (ih (ptr + 56) h2).trans hM

private theorem marshal_linkedCalleeProgs {call : CpiCallArgs} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {s u : SvmState}
    (h : marshal call program ix entries views s = .ok () u) :
    u.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold marshal at h
  obtain ⟨_, v1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, v2, h3, h4⟩ := (bind_ok_iff ..).mp h2
  have hIx : u.linkedCalleeProgs = v2.linkedCalleeProgs := by
    unfold CPI.writeInstruction storeU64 rawStoreU64 at h4
    simp only [Bind.bind, SolanaM.bind] at h4
    cases h4
    rfl
  exact hIx.trans ((writeMetasList_linkedCalleeProgs _ _ h3).trans
    (writeInfosList_linkedCalleeProgs _ _ h1))

/-- `invokeBoundExt_spec`, and the state in which a checked signer was written. `invokeBoundExt_signs` derives from it
    which address the call signs for. -/
theorem invokeBoundExt_spec_signer {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64}
    {s t : SvmState} {program : AccountView} {ix : IxBytes}
    {entries : BoundEntries ι} {signer : Option (CallSigner ι)}
    {p : Query.Cursor ι} {err : UInt64}
    (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hIxFit : ix.byteLen ≤ ixReserve.toNat)
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + (CallSigner.optReserve signer).toNat +
      reserve.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧
      (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : s.stackSp.toNat ≤ program.keyPtr.toNat)
    (hProgNW : program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : invokeBoundExt target reserve ixReserve program ix entries signer p err s = .ok () t) :
    let ixBuf := s.stackSp - ixReserve
    let spAfter := ixBuf - CallSigner.optReserve signer
    ∃ groups count sPre uPost,
      let call := callArgs (spAfter - reserve) (toMetaEntries p entries.list)
        (toAccountViews p entries.list) groups count
      BoundCpiTrace (target.read s p) program ⟨ixBuf, UInt64.ofNat ix.byteLen⟩
        (toMetaEntries p entries.list) (toAccountViews p entries.list) groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr ix.byteLen = ix.toBytes ∧
      (call.inv uPost).dataLen = UInt64.ofNat ix.byteLen ∧
      (signer = none → groups = 0 ∧ count = 0) ∧
      (signer.isSome = true → count = 1) ∧
      t.cpiTrace = s.cpiTrace ++ [call.inv uPost] ∧
      uPost.cpiHandler = s.cpiHandler ∧
      uPost.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → uPost.mem x = s.mem x) ∧
      (∀ sg, signer = some (.checked sg) → ∃ s1, sg.write p s1 = .ok groups sPre ∧
        MemStackOr s s1 (fun _ => False) ∧ s1.stackSp = ixBuf ∧ sPre.callerProgramId = s.callerProgramId ∧
        sPre.callerSlotPrivileges = s.callerSlotPrivileges ∧
        sPre.callerSlotOrigDataLens = s.callerSlotOrigDataLens) ∧
      uPost.callerProgramId = s.callerProgramId ∧ uPost.callerSlotPrivileges = s.callerSlotPrivileges ∧
      ((signer = none ∨ ∃ g, signer = some (.checked g)) →
        uPost.callerSlotOrigDataLens = s.callerSlotOrigDataLens) ∧
      sPre.stackSp.toNat ≤ s.stackSp.toNat ∧ (∀ x, s.stackSp.toNat ≤ x.toNat → sPre.mem x = s.mem x) := by
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hIxSp : (s.stackSp - ixReserve).toNat = s.stackSp.toNat - ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have hAllocIx := stackAlloc_ok_ext s ixReserve hIxAl
  unfold invokeBoundExt at hRun
  obtain ⟨⟨⟩, s0, hPin, hRest0⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hS0, hKeyEq⟩ := (requireProgTarget_ok_iff ..).mp hPin
  rw [hS0] at hRest0
  simp only [Bind.bind, SolanaM.bind, hAllocIx] at hRest0
  have hIxBuf0 : (s.stackSp - ixReserve + 0).toNat = s.stackSp.toNat - ixReserve.toNat := by
    rw [u64_add_0, hIxSp]
  let cont : SolanaM Unit :=
    CallSigner.withOpt signer p fun groups count =>
      stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff
      entries.emitInfos p infos (
        entries.emitMetas p (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) entries.num
            (s.stackSp - ixReserve) ix.len >>= fun _ =>
          sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))
  obtain ⟨s1, hIxW, hIxBytes, hIxFrame, hSp1, hH1, hP1, hT1, hPr1, _, hL1, _, hLens1⟩ :=
    IxBytes.write_spec (s.stackSp - ixReserve) 0 ix cont { s with stackSp := s.stackSp - ixReserve }
      (by omega) (by
        change 0 + ix.byteLen < 2 ^ 64
        omega)
  have hCont : cont s1 = .ok () t := by
    change ix.emit (s.stackSp - ixReserve) 0 cont { s with stackSp := s.stackSp - ixReserve } =
      .ok () t at hRest0
    exact hIxW.symm.trans hRest0
  have hOpt : ∃ groups count sPre,
      (stackAlloc reserve >>= fun buf =>
        let infos := buf + entries.infosOff
        entries.emitInfos p infos (
          entries.emitMetas p (buf + 40) (
            CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) entries.num
              (s.stackSp - ixReserve) ix.len >>= fun _ =>
            sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
            SolanaM.require (rc == 0) rc))) sPre = .ok () t ∧
      sPre.stackSp = (s.stackSp - ixReserve) - CallSigner.optReserve signer ∧
      (∀ x, (s.stackSp - ixReserve).toNat ≤ x.toNat → sPre.mem x = s1.mem x) ∧
      (signer = none → groups = 0 ∧ count = 0) ∧
      (signer.isSome = true → count = 1) ∧
      sPre.cpiTrace = s.cpiTrace ∧
      sPre.cpiHandler = s.cpiHandler ∧
      sPre.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (∀ sg, signer = some (.checked sg) → ∃ s1, sg.write p s1 = .ok groups sPre ∧
        MemStackOr s s1 (fun _ => False) ∧ s1.stackSp = s.stackSp - ixReserve ∧
        sPre.callerProgramId = s.callerProgramId ∧ sPre.callerSlotPrivileges = s.callerSlotPrivileges ∧
        sPre.callerSlotOrigDataLens = s.callerSlotOrigDataLens) ∧
      sPre.callerProgramId = s.callerProgramId ∧ sPre.callerSlotPrivileges = s.callerSlotPrivileges ∧
      (signer = none → sPre.callerSlotOrigDataLens = s.callerSlotOrigDataLens) := by
    have hFrame1 : MemStackOr s s1 (fun _ => False) := fun a hNot => by
      have ha : s.stackSp.toNat ≤ a.toNat :=
        Nat.le_trans hRoom.2 (Nat.le_of_not_lt fun hLt => hNot (Or.inl hLt))
      exact hIxFrame a (Or.inr (by omega))
    cases signer with
    | none =>
      refine ⟨0, 0, s1, hCont, ?_, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
        fun h => by simp at h, hT1, hH1, hL1, fun _ h => (by cases h), hP1, hPr1, fun _ => hLens1⟩
      simpa [CallSigner.optReserve] using hSp1
    | some pda =>
      obtain ⟨grp, sPre, hW, hSp2, hAb2, hH2, hP2, hT2, hPr2, hL2⟩ :=
        pda.write_spec p s1 (by
          simp only [CallSigner.optReserve] at hRoom
          rw [hSp1, hIxSp]
          exact ⟨by omega, by omega⟩)
      refine ⟨grp, 1, sPre, ?_, ?_, fun x hx => hAb2 x (by simpa [hSp1] using hx),
        (fun h => by cases h), (fun _ => rfl), hT2.trans hT1, hH2.trans hH1, hL2.trans hL1, fun sg h => ?_,
        hP2.trans hP1, hPr2.trans hPr1, fun no => (nomatch no)⟩
      · dsimp only [cont, CallSigner.withOpt] at hCont
        simp only [Bind.bind, SolanaM.bind, hW] at hCont
        exact hCont
      · simpa [CallSigner.optReserve, hSp1] using hSp2
      · cases h
        have hRoom1 : STACK_MEM_LO.toNat + 160 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
          have h160 : (CallSigner.optReserve (some (.checked sg))).toNat = 160 := rfl
          rw [h160] at hRoom
          rw [hSp1, hIxSp]
          exact ⟨by omega, by omega⟩
        obtain ⟨t', hW', hEq', _⟩ := sg.write_frame p s1 hRoom1
        have hSame := (SvmStep.ok.inj (hW'.symm.trans hW)).2
        rw [hSame] at hEq'
        generalize sPre.mem = m at hEq'
        refine ⟨s1, hW, hFrame1, hSp1, ?_, ?_, ?_⟩
        · rw [hEq']
          exact hP1
        · rw [hEq']
          exact hPr1
        · rw [hEq']
          exact hLens1
  obtain ⟨groups, count, sPre, hBodyOk, hSpPre, hAbovePre, hNone, hSome,
    hTracePre, hHandPre, hLinkPre, hSignPre, hProgPre, hPrivPre, hLensPre⟩ := hOpt
  have hBodyEq := congrFun (invokeBody_eq_invokeSigned reserve program (s.stackSp - ixReserve)
    ix.len entries groups count p) sPre
  have hInv : invokeSigned reserve program ⟨s.stackSp - ixReserve, UInt64.ofNat ix.byteLen⟩
      (toMetaEntries p entries.list) (toAccountViews p entries.list) groups count sPre =
      .ok () t := by
    dsimp only [IxBytes.byteLen]
    rw [← ix.lenEq]
    exact hBodyEq.symm.trans hBodyOk
  have hRoomPre : StackRoom sPre reserve.toNat := by
    unfold StackRoom
    have hSpPreNat : sPre.stackSp.toNat =
        s.stackSp.toNat - ixReserve.toNat - (CallSigner.optReserve signer).toNat := by
      rw [hSpPre, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hIxSp]
    exact ⟨by omega, by omega⟩
  have hFitInv : 40 + 16 * (toMetaEntries p entries.list).length +
      56 * (toAccountViews p entries.list).length ≤ reserve.toNat := by
    simp only [toMetaEntries, toAccountViews, List.length_map]
    omega
  have hHdrsInv : ∀ a ∈ toAccountViews p entries.list,
      ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
    exact hHeaders e he
  obtain ⟨uPost, hMar, wire, signed, _⟩ :=
    invokeSigned_spec hResAl hFitInv hRoomPre hHdrsInv hInv
  have hSpPreLe : sPre.stackSp.toNat ≤ (s.stackSp - ixReserve).toNat := by
    rw [hSpPre, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  have hMemAboveS : ∀ x, s.stackSp.toNat ≤ x.toNat → uPost.mem x = s.mem x := by
    intro x hx
    rw [wire.above x (by omega), hAbovePre x (by omega),
      hIxFrame x (Or.inr (by
        rw [u64_add_0, hIxSp]
        omega))]
  have hTarget : readPubkey uPost
      ((callArgs (sPre.stackSp - reserve) (toMetaEntries p entries.list)
        (toAccountViews p entries.list) groups count).inv uPost).progKeyPtr = target.read s p := by
    rw [wire.programPtr, readPubkey_eq_above_ext hMemAboveS hProgAbove hProgNW]
    exact hKeyEq
  have hDataBytes : memReadBytes uPost.mem
      ((callArgs (sPre.stackSp - reserve) (toMetaEntries p entries.list)
        (toAccountViews p entries.list) groups count).inv uPost).dataPtr ix.byteLen =
      ix.toBytes := by
    rw [wire.dataPtr]
    have hEqIx : memReadBytes uPost.mem (s.stackSp - ixReserve) ix.byteLen =
        memReadBytes s1.mem (s.stackSp - ixReserve) ix.byteLen := by
      apply memReadBytes_congr_ext (by omega)
      intro k hk
      have hPk : (s.stackSp - ixReserve + UInt64.ofNat k).toNat =
          (s.stackSp - ixReserve).toNat + k := add_ofNat_toNat_ext (by omega)
      rw [wire.above _ (by omega), hAbovePre _ (by omega)]
    rw [hEqIx]
    simpa [u64_add_0] using hIxBytes
  have hTrace : t.cpiTrace = s.cpiTrace ++
      [(callArgs (sPre.stackSp - reserve) (toMetaEntries p entries.list)
        (toAccountViews p entries.list) groups count).inv uPost] := by
    rw [signed.trace, wire.trace, hTracePre]
  have hUHand : uPost.cpiHandler = s.cpiHandler := wire.handler.trans hHandPre
  have hULink : uPost.linkedCalleeProgs = s.linkedCalleeProgs :=
    (marshal_linkedCalleeProgs hMar).trans hLinkPre
  rw [hSpPre] at wire signed hTarget hDataBytes hTrace
  refine ⟨groups, count, sPre, uPost, ?_, hDataBytes, wire.dataLen, hNone, hSome,
    hTrace, hUHand, hULink, hMemAboveS, hSignPre, ?_, ?_, fun which => ?_, ?_, fun x hx => ?_⟩
  · exact {
      wire      := wire
      signed    := signed
      targetEq  := hTarget
      metasEq   := wire.metas
      infosEq   := wire.infos
      seedsEq   := ⟨rfl, rfl⟩
      privValid := signed.privileges
      onlyThis  := by rw [signed.trace, wire.trace]
    }
  · exact wire.caller.trans hProgPre
  · exact wire.privileges.trans hPrivPre
  · refine wire.origDataLens.trans ?_
    rcases which with same | ⟨g, same⟩
    · exact hLensPre same
    · obtain ⟨_, _, _, _, _, _, lens⟩ := hSignPre g same
      exact lens
  · rw [hSpPre, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  · rw [hAbovePre x (by omega)]
    exact hIxFrame x (Or.inr (by
      rw [u64_add_0, hIxSp]
      omega))

theorem invokeBoundExt_spec {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64}
    {s t : SvmState} {program : AccountView} {ix : IxBytes}
    {entries : BoundEntries ι} {signer : Option (CallSigner ι)}
    {p : Query.Cursor ι} {err : UInt64}
    (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hIxFit : ix.byteLen ≤ ixReserve.toNat)
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + (CallSigner.optReserve signer).toNat +
      reserve.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧
      (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : s.stackSp.toNat ≤ program.keyPtr.toNat)
    (hProgNW : program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : invokeBoundExt target reserve ixReserve program ix entries signer p err s = .ok () t) :
    let ixBuf := s.stackSp - ixReserve
    let spAfter := ixBuf - CallSigner.optReserve signer
    ∃ groups count sPre uPost,
      let call := callArgs (spAfter - reserve) (toMetaEntries p entries.list)
        (toAccountViews p entries.list) groups count
      BoundCpiTrace (target.read s p) program ⟨ixBuf, UInt64.ofNat ix.byteLen⟩
        (toMetaEntries p entries.list) (toAccountViews p entries.list) groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr ix.byteLen = ix.toBytes ∧
      (call.inv uPost).dataLen = UInt64.ofNat ix.byteLen ∧
      (signer = none → groups = 0 ∧ count = 0) ∧
      (signer.isSome = true → count = 1) ∧
      t.cpiTrace = s.cpiTrace ++ [call.inv uPost] ∧
      uPost.cpiHandler = s.cpiHandler ∧
      uPost.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → uPost.mem x = s.mem x) := by
  obtain ⟨groups, count, sPre, uPost, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
    invokeBoundExt_spec_signer hIxAl hIxFit hResAl hResFit hRoom hHeaders hProgAbove hProgNW hRun
  exact ⟨groups, count, sPre, uPost, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Wrong-target rejection for BOTH `.const` and runtime `.key` targets! -/
theorem invokeBoundExt_rejects_wrong_target {ι : Type} {target : TargetKey ι}
    {reserve ixReserve : UInt64} {s : SvmState} {program : AccountView} {ix : IxBytes}
    {entries : BoundEntries ι} {signer : Option (CallSigner ι)}
    {p : Query.Cursor ι} {err : UInt64}
    (hNe : accKey s program ≠ target.read s p) :
    invokeBoundExt target reserve ixReserve program ix entries signer p err s = .err err s := by
  unfold invokeBoundExt
  simp only [Bind.bind, SolanaM.bind, requireProgTarget_reject program target p err s hNe]

end LeanSVM.Verify.DslBoundCpiExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBoundCpiExt."
