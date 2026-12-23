import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslBoundCpiCore

/-!
# LeanSVM.Verify.DslBoundCpiExt

Deliverable for `lean-svm#138` (`#128` Item `#26` gap) — Extended `BoundCpiSpec` with:
- Runtime stored-key or constant target (`TargetKey ι`),
- Unsigned (`signer := none`) and PDA-signed (`signer := some pda`) variants,
- Straight-line declarative instruction data (`IxBytes`),
- Straight-line declarative account entries (`BoundEntries ι`) driving both metas and infos
  with 0-heap sBPF v3 compilability (`compileEntrypointCertifiedStrict`),
- `invokeBoundExt_spec`, `invokeBoundExt_rejects_wrong_target`, `BoundCpiSpecExt`,
  `CpiUpdate2.only_invokes_bound_ext`, and `VerifiedCpiHandler2.only_invokes_bound_ext`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.MathSpecs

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
    (signer : Option (PdaSpecN ι)) (p : Query.Cursor ι)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit :=
  requireProgTarget program target p err >>= fun _ =>
  stackAlloc ixReserve >>= fun ixBuf =>
  ix.emit ixBuf 0 (
    PdaSpecN.withOpt signer p fun groups count =>
      stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff
      entries.emitInfos p infos (
        entries.emitMetas p (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) entries.num ixBuf ix.len >>= fun _ =>
          sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc)))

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

theorem invokeBoundExt_spec {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64}
    {s t : SvmState} {program : AccountView} {ix : IxBytes}
    {entries : BoundEntries ι} {signer : Option (PdaSpecN ι)}
    {p : Query.Cursor ι} {err : UInt64}
    (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hIxFit : ix.byteLen ≤ ixReserve.toNat)
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + (PdaSpecN.optReserve signer).toNat +
      reserve.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧
      (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : s.stackSp.toNat ≤ program.keyPtr.toNat)
    (hProgNW : program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : invokeBoundExt target reserve ixReserve program ix entries signer p err s = .ok () t) :
    let ixBuf := s.stackSp - ixReserve
    let spAfter := ixBuf - PdaSpecN.optReserve signer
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
    PdaSpecN.withOpt signer p fun groups count =>
      stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff
      entries.emitInfos p infos (
        entries.emitMetas p (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) entries.num
            (s.stackSp - ixReserve) ix.len >>= fun _ =>
          sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))
  obtain ⟨s1, hIxW, hIxBytes, hIxFrame, hSp1, hH1, _, hT1, _, _, hL1, _, _⟩ :=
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
      sPre.stackSp = (s.stackSp - ixReserve) - PdaSpecN.optReserve signer ∧
      (∀ x, (s.stackSp - ixReserve).toNat ≤ x.toNat → sPre.mem x = s1.mem x) ∧
      (signer = none → groups = 0 ∧ count = 0) ∧
      (signer.isSome = true → count = 1) ∧
      sPre.cpiTrace = s.cpiTrace ∧
      sPre.cpiHandler = s.cpiHandler ∧
      sPre.linkedCalleeProgs = s.linkedCalleeProgs := by
    cases signer with
    | none =>
      refine ⟨0, 0, s1, hCont, ?_, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
        fun h => by simp at h, hT1, hH1, hL1⟩
      simpa [PdaSpecN.optReserve] using hSp1
    | some pda =>
      obtain ⟨grp, sPre, hW, hSp2, hAb2, hH2, _, hT2, _, hL2⟩ :=
        pdaWrite_spec pda p s1 (by
          simp only [PdaSpecN.optReserve] at hRoom
          rw [hSp1, hIxSp]
          exact ⟨by omega, by omega⟩)
      refine ⟨grp, 1, sPre, ?_, ?_, fun x hx => hAb2 x (by simpa [hSp1] using hx),
        (fun h => by cases h), (fun _ => rfl), hT2.trans hT1, hH2.trans hH1, hL2.trans hL1⟩
      · dsimp only [cont, PdaSpecN.withOpt] at hCont
        simp only [Bind.bind, SolanaM.bind, hW] at hCont
        exact hCont
      · simpa [PdaSpecN.optReserve, hSp1] using hSp2
  obtain ⟨groups, count, sPre, hBodyOk, hSpPre, hAbovePre, hNone, hSome,
    hTracePre, hHandPre, hLinkPre⟩ := hOpt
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
        s.stackSp.toNat - ixReserve.toNat - (PdaSpecN.optReserve signer).toNat := by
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
    hTrace, hUHand, hULink, hMemAboveS⟩
  exact {
    wire      := wire
    signed    := signed
    targetEq  := hTarget
    metasEq   := wire.metas
    infosEq   := wire.infos
    seedsEq   := ⟨rfl, rfl⟩
    privValid := signed.privileges
    onlyThis  := by rw [signed.trace, wire.trace]
  }

/-- Wrong-target rejection for BOTH `.const` and runtime `.key` targets! -/
theorem invokeBoundExt_rejects_wrong_target {ι : Type} {target : TargetKey ι}
    {reserve ixReserve : UInt64} {s : SvmState} {program : AccountView} {ix : IxBytes}
    {entries : BoundEntries ι} {signer : Option (PdaSpecN ι)}
    {p : Query.Cursor ι} {err : UInt64}
    (hNe : accKey s program ≠ target.read s p) :
    invokeBoundExt target reserve ixReserve program ix entries signer p err s = .err err s := by
  unfold invokeBoundExt
  simp only [Bind.bind, SolanaM.bind, requireProgTarget_reject program target p err s hNe]

/-! ### Declarative `BoundCpiSpecExt` & `CpiUpdate2` / `VerifiedCpiHandler2` Integration -/

/-- Extended declarative bound-CPI specification with runtime `TargetKey ι`, declarative
    `IxBytes`, unified `BoundEntries ι`, and optional `PdaSpecN ι` signer. -/
structure BoundCpiSpecExt (ι α β : Type) where
  target    : TargetKey ι
  progSlot  : ι
  reserve   : UInt64
  ixReserve : UInt64
  data      : α → UInt64 → β → IxBytes
  entries   : α → UInt64 → β → BoundEntries ι
  signer    : α → UInt64 → β → Option (PdaSpecN ι) := fun _ _ _ => none
  err       : UInt64 := Err.incorrectProgramId

namespace BoundCpiSpecExt
variable {ι α β : Type}

@[inline, dsl_unroll] def toAfter (spec : BoundCpiSpecExt ι α β)
    (a : α) (slot : UInt64) (b : β) (p : Query.Cursor ι) : SolanaM Unit :=
  invokeBoundExt spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
    (spec.data a slot b) (spec.entries a slot b) (spec.signer a slot b) p spec.err

@[inline, dsl_unroll] def unsigned (target : TargetKey ι) (progSlot : ι) (reserve ixReserve : UInt64)
    (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι)
    (err : UInt64 := Err.incorrectProgramId) : BoundCpiSpecExt ι α β :=
  { target, progSlot, reserve, ixReserve, data, entries, signer := fun _ _ _ => none, err }

@[inline] def signed (target : TargetKey ι) (progSlot : ι) (reserve ixReserve : UInt64)
    (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι)
    (signer : α → UInt64 → β → PdaSpecN ι)
    (err : UInt64 := Err.incorrectProgramId) : BoundCpiSpecExt ι α β :=
  { target, progSlot, reserve, ixReserve, data, entries,
    signer := fun a s b => some (signer a s b), err }

end BoundCpiSpecExt

/-! ### Cross-Program Callee Contract Generation (`#138` + `#128 #3` Bridge) -/

/-- Generate a memory-level cross-program callee contract directly from a `BoundCpiSpecExt` and
    a callee audit promise `calleePromise` (e.g. Core Audit's `ClaimRewardBooksAndAuth`,
    eliminating hand-written `CoreClaimRewardCpi` glue in `Reward/CrossAudit.lean`). -/
theorem BoundCpiSpecExt.toAfter_with_callee {ι α β : Type}
    (spec : BoundCpiSpecExt ι α β)
    (calleePromise : Pubkey → List UInt8 → SvmState → SvmState → CpiInvocation → Prop)
    {a : α} {slot : UInt64} {b : β} {p : Query.Cursor ι} {mid postCpi : SvmState}
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom :
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ mid.stackSp.toNat ∧
      mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : mid.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hCallee : ∀ (call : CpiCallArgs) (uPost : SvmState),
      readPubkey uPost (call.inv uPost).progKeyPtr = spec.target.read mid p →
      memReadBytes uPost.mem (call.inv uPost).dataPtr (spec.data a slot b).byteLen =
        (spec.data a slot b).toBytes →
      (call.inv uPost).dataLen = UInt64.ofNat (spec.data a slot b).byteLen →
      SignedCpiCallSpec call uPost postCpi →
      calleePromise (spec.target.read mid p) (spec.data a slot b).toBytes uPost postCpi
        (call.inv uPost))
    (hRun : spec.toAfter a slot b p mid = .ok () postCpi) :
    let ixBuf := mid.stackSp - spec.ixReserve
    let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
    ∃ groups count sPre uPost,
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      BoundCpiTrace (spec.target.read mid p) (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost postCpi call ∧
      calleePromise (spec.target.read mid p) (spec.data a slot b).toBytes uPost postCpi
        (call.inv uPost) ∧
      (spec.signer a slot b = none → groups = 0 ∧ count = 0) ∧
      ((spec.signer a slot b).isSome = true → count = 1) := by
  obtain ⟨groups, count, sPre, uPost, hTrace, hData, hDataLen, hNone, hSome, _, _, _, _⟩ :=
    invokeBoundExt_spec hIxAl hIxFit hResAl hResFit hRoom hHeaders hProgAbove hProgNW hRun
  have hProm := hCallee _ uPost hTrace.targetEq hData hDataLen hTrace.signed
  exact ⟨groups, count, sPre, uPost, hTrace, hProm, hNone, hSome⟩

private theorem writeWords_eq_fold_ext (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit)
    (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem writeWords_stackSp_ext (ptr : Ptr) (st : SvmState) (fs : Contract.Words) :
    (Contract.writeWords ptr st fs).stackSp = st.stackSp := by
  induction fs generalizing st with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- **Handler-Level Binding Theorem (`CpiUpdate2.only_invokes_bound_ext`)**. -/
theorem CpiUpdate2.only_invokes_bound_ext {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (spec : BoundCpiSpecExt ι α β)
    (hAfter : u.after = spec.toAfter) (bound : u.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : ∀ a b, (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : ∀ a b, 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom : ∀ a b,
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ w.stackSp.toNat ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ a b, ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : u.run clock p s = .ok () t) :
    ∃ a b fs₁ fs₂ groups count sPre uPost,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂
      let ixBuf := mid.stackSp - spec.ixReserve
      let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      u.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      BoundCpiTrace (spec.target.read mid p) (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr (spec.data a slot b).byteLen =
        (spec.data a slot b).toBytes ∧
      (spec.signer a slot b = none → groups = 0 ∧ count = 0) ∧
      ((spec.signer a slot b).isSome = true → count = 1) ∧
      t.cpiTrace = w.cpiTrace ++ [call.inv uPost] ∧
      uPost.cpiHandler = w.cpiHandler ∧
      uPost.linkedCalleeProgs = w.linkedCalleeProgs ∧
      (∀ x, w.stackSp.toNat ≤ x.toNat → uPost.mem x = mid.mem x) := by
  have perf := u.performs bound packet reads time
  cases hEv : u.eval x slot with
  | error e =>
    rw [hEv] at perf
    obtain ⟨t', hErr⟩ := perf
    rw [hRun] at hErr
    cases hErr
  | ok r =>
    obtain ⟨a, b, fs₁, fs₂⟩ := r
    rw [hEv] at perf
    dsimp only [Query.CpiUpdate2.Performs] at perf
    rw [writeWords_eq_fold_ext, writeWords_eq_fold_ext, hAfter, hRun] at perf
    have hSpMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).stackSp =
        w.stackSp := by
      rw [writeWords_stackSp_ext, writeWords_stackSp_ext]
    have hHandMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).cpiHandler =
        w.cpiHandler := by
      have hW : ∀ (base : Ptr) (st : SvmState) (fs : List (UInt64 × UInt64)),
          (Contract.writeWords base st fs).cpiHandler = st.cpiHandler := by
        intro base st fs
        induction fs generalizing st with
        | nil => rfl
        | cons f rest ih => exact ih _
      rw [hW, hW]
    have hLinkMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).linkedCalleeProgs =
        w.linkedCalleeProgs := by
      have hW : ∀ (base : Ptr) (st : SvmState) (fs : List (UInt64 × UInt64)),
          (Contract.writeWords base st fs).linkedCalleeProgs = st.linkedCalleeProgs := by
        intro base st fs
        induction fs generalizing st with
        | nil => rfl
        | cons f rest ih => exact ih _
      rw [hW, hW]
    have hTrMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).cpiTrace =
        w.cpiTrace := by
      have hW : ∀ (base : Ptr) (st : SvmState) (fs : List (UInt64 × UInt64)),
          (Contract.writeWords base st fs).cpiTrace = st.cpiTrace := by
        intro base st fs
        induction fs generalizing st with
        | nil => rfl
        | cons f rest ih => exact ih _
      rw [hW, hW]
    obtain ⟨groups, count, sPre, uPost, hTrace, hData, _, hNone, hSome, hTr, hUHand, hULink, hAbove⟩ :=
      invokeBoundExt_spec hIxAl (hIxFit a b) hResAl (hResFit a b)
        (hSpMid.symm ▸ hRoom a b) (hHeaders a b) (hSpMid ▸ hProgAbove) hProgNW perf.symm
    exact ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, rfl, hTrace, hData, hNone, hSome,
      hTrMid ▸ hTr, hUHand.trans hHandMid, hULink.trans hLinkMid, fun x hx => hAbove x (hSpMid ▸ hx)⟩

/-- Direct wrapper of `CpiUpdate2.only_invokes_bound_ext` for `VerifiedCpiHandler2`. -/
theorem VerifiedCpiHandler2.only_invokes_bound_ext {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (spec : BoundCpiSpecExt ι α β)
    (hAfter : h.after = spec.toAfter) (bound : h.toCpiUpdate2.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : ∀ a b, (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : ∀ a b, 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom : ∀ a b,
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ w.stackSp.toNat ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ a b, ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : h.run clock p s = .ok () t) :
    ∃ a b fs₁ fs₂ groups count sPre uPost,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      let ixBuf := mid.stackSp - spec.ixReserve
      let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      h.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      BoundCpiTrace (spec.target.read mid p) (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr (spec.data a slot b).byteLen =
        (spec.data a slot b).toBytes ∧
      (spec.signer a slot b = none → groups = 0 ∧ count = 0) ∧
      ((spec.signer a slot b).isSome = true → count = 1) ∧
      t.cpiTrace = w.cpiTrace ++ [call.inv uPost] ∧
      uPost.cpiHandler = w.cpiHandler ∧
      uPost.linkedCalleeProgs = w.linkedCalleeProgs ∧
      (∀ x, w.stackSp.toNat ≤ x.toNat → uPost.mem x = mid.mem x) :=
  CpiUpdate2.only_invokes_bound_ext h.toCpiUpdate2 spec hAfter bound packet reads time
    hIxAl hIxFit hResAl hResFit hRoom hHeaders hProgAbove hProgNW hRun

/-- Convenience aliases matching `#138` spec terminology (`CpiTarget.storedKey`, `IxDataSpec`,
    `only_invokes_bound_target`). -/
abbrev CpiTarget := TargetKey
abbrev CpiTarget.storedKey {ι : Type} (i : ι) (off : UInt64) : CpiTarget ι :=
  TargetKey.field i off
abbrev IxDataSpec := IxBytes
abbrev only_invokes_bound_target := @VerifiedCpiHandler2.only_invokes_bound_ext

end LeanSVM.Verify.DslBoundCpiExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBoundCpiExt."
