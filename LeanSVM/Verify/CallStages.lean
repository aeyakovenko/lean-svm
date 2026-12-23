import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.LinkedCpiAuto

/-!
# LeanSVM.Verify.CallStages

`stages`: the states inside a successful unsigned call made with `invokeBoundExt`. Use it for what `CallRecord` does
not say: where the tables of the call lie, what the called program was given, and how to carry the call over to
another model of the called programs (`Stages.resume`). Not covered: calls signed by a program-derived address.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallStages

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.LinkedCpiAuto

/-- The account list lies right behind the 40-byte instruction header. -/
theorem metas_at {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} (bound : call.ixPtr.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (run : marshal call program ix entries views s = .ok () u) :
    (call.inv u).metasPtr = call.ixPtr + 40 ∧ (call.inv u).metasLen = UInt64.ofNat entries.length := by
  unfold marshal at run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, hPtr, hLen, _⟩ := IxHdrReady.of_write bound run
  exact ⟨(memReadU64_eq_readU64 ..).trans hPtr, (memReadU64_eq_readU64 ..).trans hLen⟩

theorem bind_ok_eq {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {v : α} (h : m s = .ok v s') :
    (m >>= k) s = k v s' := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem emit_seq (ix : IxBytes) (buf off : UInt64) (done : SolanaM Unit) (s : SvmState) :
    ix.emit buf off done s = (ix.emit buf off (pure ()) >>= fun _ => done) s := by
  rw [ix.valid, ix.valid]
  induction ix.atoms generalizing off s with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeIxAtoms, Bind.bind, SolanaM.bind]
    split
    · exact ih ..
    · rfl

theorem emit_free (ix : IxBytes) (buf off : UInt64) : SwapCpiFree (ix.emit buf off (pure ())) := by
  rw [ix.valid]
  induction ix.atoms generalizing off with
  | nil => exact SwapCpiFree.pure ()
  | cons x xs ih =>
    refine SwapCpiFree.bind ?_ fun _ => ih _
    cases x with
    | u8 v => exact SwapCpiFree.storeU8 _ _ _
    | u16 v => exact SwapCpiFree.storeU16 _ _ _
    | u32 v => exact SwapCpiFree.storeU32 _ _ _
    | u64 v => exact SwapCpiFree.storeU64 _ _ _

theorem marshal_free (call : CpiCallArgs) (program : AccountView) (ix : ByteSlice) (entries : List MetaEntry)
    (views : List AccountView) : SwapCpiFree (marshal call program ix entries views) :=
  SwapCpiFree.bind (SwapCpiFree.writeInfosList _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.writeMetasList _ _) fun _ =>
    SwapCpiFree.writeInstruction _ _ _ _ _ _

variable {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64} {s t : SvmState} {program : AccountView}
  {ix : IxBytes} {entries : BoundEntries ι} {p : Query.Cursor ι} {err : UInt64}

/-- A successful unsigned call from `s` to `t`, with the two states in between: `m`, after the instruction data was
    written, and `u`, in which the call is made. `resume`: if the call itself also succeeds from `u` with another
    `cpiHandler` or other linked programs, then the whole of `invokeBoundExt` does so from `s`, and ends there. -/
structure Stages (target : TargetKey ι) (reserve ixReserve : UInt64) (program : AccountView) (ix : IxBytes)
    (entries : BoundEntries ι) (p : Query.Cursor ι) (s m u t : SvmState) (call : CpiCallArgs) : Prop where
  pinned : accKey s program = target.read s p
  sp : m.stackSp = s.stackSp - ixReserve
  bytes : memReadBytes m.mem (s.stackSp - ixReserve) ix.byteLen = ix.toBytes
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → m.mem x = s.mem x
  trace : m.cpiTrace = s.cpiTrace
  wire : CpiInvokeSpec m u call program ⟨s.stackSp - ixReserve, UInt64.ofNat ix.byteLen⟩
    (toMetaEntries p entries.list) (toAccountViews p entries.list)
  signed : SignedCpiCallSpec call u t
  frame : AccountFrameAuto.StepFrame (writableByte call u) reserve.toNat m t
  infosAt : call.infosPtr = s.stackSp - ixReserve - reserve + UInt64.ofNat (40 + 16 * entries.list.length)
  infosLen : call.infosLen = UInt64.ofNat entries.list.length
  metasAt : (call.inv u).metasPtr = s.stackSp - ixReserve - reserve + 40
  metasLen : (call.inv u).metasLen = UInt64.ofNat entries.list.length
  linkedBefore : m.linkedCalleeProgs = s.linkedCalleeProgs
  linked : u.linkedCalleeProgs = s.linkedCalleeProgs
  handler : u.cpiHandler = s.cpiHandler
  privileges : u.callerSlotPrivileges = s.callerSlotPrivileges
  resume : ∀ cpi linked err t', CpiStep call 0 (swapCpi cpi linked u) t' →
    invokeBoundExt target reserve ixReserve program ix entries none p err (swapCpi cpi linked s) = .ok () t'

theorem invoke_resumed {u : SvmState} {ixS : ByteSlice} {es : List MetaEntry} {vs : List AccountView}
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hMar : marshal (callArgs (s.stackSp - reserve) es vs 0 0) program ixS es vs
      { s with stackSp := s.stackSp - reserve } = .ok () u)
    (hStep : CpiStep (callArgs (s.stackSp - reserve) es vs 0 0) 0 u t) :
    invokeSigned reserve program ixS es vs 0 0 s = .ok () t := by
  unfold invokeSigned
  rw [bind_ok_eq (stackAlloc_ok_ext s reserve hResAl), bind_ok_eq hMar]
  unfold CpiStep at hStep
  exact (bind_ok_eq (k := fun rc => SolanaM.require (rc == 0) rc) hStep).trans rfl

/-- `invokeBoundExt` from its parts: the program is the wanted one, the data was written (`m`), the tables were written
    (`u`), and the call succeeded. -/
theorem call_resumed {m u : SvmState} (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve) (hKey : accKey s program = target.read s p)
    (hEmit : ix.emit (s.stackSp - ixReserve) 0 (pure ()) { s with stackSp := s.stackSp - ixReserve } = .ok () m)
    (hMar : marshal (callArgs (m.stackSp - reserve) (toMetaEntries p entries.list) (toAccountViews p entries.list) 0 0)
      program ⟨s.stackSp - ixReserve, ix.len⟩ (toMetaEntries p entries.list) (toAccountViews p entries.list)
      { m with stackSp := m.stackSp - reserve } = .ok () u)
    (hStep : CpiStep (callArgs (m.stackSp - reserve) (toMetaEntries p entries.list) (toAccountViews p entries.list)
      0 0) 0 u t) : invokeBoundExt target reserve ixReserve program ix entries none p err s = .ok () t := by
  unfold invokeBoundExt
  rw [bind_ok_eq ((requireProgTarget_ok_iff ..).mpr ⟨rfl, hKey⟩), bind_ok_eq (stackAlloc_ok_ext s ixReserve hIxAl)]
  refine ((emit_seq ..).trans (bind_ok_eq hEmit)).trans ?_
  exact (congrFun (invokeBody_eq_invokeSigned reserve program (s.stackSp - ixReserve) ix.len entries 0 0 p) m).trans
    (invoke_resumed hResAl hMar hStep)

theorem stages (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hIxFit : ix.byteLen ≤ ixReserve.toNat) (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + reserve.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hRun : invokeBoundExt target reserve ixReserve program ix entries none p err s = .ok () t) :
    ∃ m u call, Stages target reserve ixReserve program ix entries p s m u t call := by
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hIxSp : (s.stackSp - ixReserve).toNat = s.stackSp.toNat - ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  unfold invokeBoundExt at hRun
  obtain ⟨⟨⟩, s0, hPin, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, hKey⟩ := (requireProgTarget_ok_iff ..).mp hPin
  simp only [Bind.bind, SolanaM.bind, stackAlloc_ok_ext s0 ixReserve hIxAl] at hRest
  obtain ⟨s1, hW, hBytes, hFrame, hSp, hHan, _, hTr, hPriv, _, hLnk, _⟩ := IxBytes.write_spec (s0.stackSp - ixReserve)
    0 ix (pure ())
    { s0 with stackSp := s0.stackSp - ixReserve } (by
      rw [u64_add_0, hIxSp]
      omega) (by
      change 0 + ix.byteLen < 2 ^ 64
      omega)
  have hW : ix.emit (s0.stackSp - ixReserve) 0 (pure ()) { s0 with stackSp := s0.stackSp - ixReserve } =
    .ok () s1 := hW
  have hBody := ((emit_seq ..).trans (bind_ok_eq hW)).symm.trans hRest
  have hInv : invokeSigned reserve program ⟨s0.stackSp - ixReserve, UInt64.ofNat ix.byteLen⟩
      (toMetaEntries p entries.list) (toAccountViews p entries.list) 0 0 s1 = .ok () t := by
    dsimp only [IxBytes.byteLen]
    rw [← ix.lenEq]
    exact (congrFun (invokeBody_eq_invokeSigned reserve program (s0.stackSp - ixReserve) ix.len entries 0 0 p)
      s1).symm.trans hBody
  have hSp' : s1.stackSp = s0.stackSp - ixReserve := hSp
  have hBuf : (s0.stackSp - ixReserve - reserve).toNat = s0.stackSp.toNat - ixReserve.toNat - reserve.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hIxSp]
  obtain ⟨u, hMar, wire, signed, frame⟩ := invokeSigned_spec hResAl (by
      simp only [toMetaEntries, toAccountViews, List.length_map]
      omega) (by
      unfold StackRoom
      rw [hSp']
      exact ⟨by omega, by omega⟩) (by
      intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact hHeaders e he) hInv
  obtain ⟨hPtr, hLen⟩ := metas_at (by
    dsimp only [callArgs]
    rw [hSp']
    omega) hMar
  refine ⟨s1, u, callArgs (s1.stackSp - reserve) (toMetaEntries p entries.list) (toAccountViews p entries.list) 0 0, ?_⟩
  exact {
    pinned := hKey
    sp := hSp'
    bytes := by simpa only [u64_add_0] using hBytes
    above := fun x hx => hFrame x (Or.inr (by
      rw [u64_add_0, hIxSp]
      omega))
    trace := hTr
    wire := wire
    signed := signed
    frame := frame
    infosAt := by
      dsimp only [callArgs]
      rw [hSp']
      simp only [toMetaEntries, List.length_map]
    infosLen := by
      dsimp only [callArgs]
      rw [toAccountViews, List.length_map]
    metasAt := by
      rw [hPtr]
      dsimp only [callArgs]
      rw [hSp']
    metasLen := by
      rw [hLen]
      simp only [toMetaEntries, List.length_map]
    linkedBefore := hLnk
    linked := (((marshal_free _ _ _ _ _).preserves_cfg hMar).2).trans hLnk
    handler := (((marshal_free _ _ _ _ _).preserves_cfg hMar).1).trans hHan
    privileges := wire.privileges.trans hPriv
    resume := fun cpi linked err t' hStep =>
      call_resumed hIxAl hResAl (by
        cases target with
        | const _ => exact hKey
        | key _ => exact hKey) ((emit_free _ _ _).ok cpi linked hW) (by
        have h := (marshal_free _ _ _ _ _).ok cpi linked hMar
        dsimp only [IxBytes.byteLen] at h
        rw [← ix.lenEq] at h
        exact h) hStep
  }

end LeanSVM.Verify.CallStages
