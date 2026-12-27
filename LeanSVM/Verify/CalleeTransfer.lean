import LeanSVM.Verify.CalleeImage
import LeanSVM.Verify.ConstructiveChainAuto

namespace LeanSVM.Verify.CpiCallerTransport.CalleeEntry
open CpiSlotEffect WireAuto.CpiBufAuto ConstructiveAuto ConstructiveChainAuto
open AccountView (dataPtr)

variable {s : SvmState} {specs : List SerializedAccSpec} {width : UInt64}
local notation "a" k:max => accPtr ACC_MEM_LO specs k

private theorem headSpan (h : CalleeEntry s specs width) {j : Nat} (lt : j < specs.length) :
    inAccMem (a j) 88 :=
  (slot_bounds h.valid lt (h.full j lt)).1.mono (Nat.le_add_right _ _)

private theorem pinned (h : CalleeEntry s specs width) {j : Nat} (lt : j < specs.length)
    {acct : ChainAcct} (img : AccountImage s (a j) acct) (exec : acct.executable = false) :
    AgaveAuto.CallerSlotConsistent s (a j) true :=
  ((h.cert_iff lt).mpr (by simp [img.exec exec])).consistent

private theorem recorded (h : CalleeEntry s specs width) {j : Nat} (lt : j < specs.length) :
    ProgramRecordInfo s (a j) :=
  .of_table h.valid h.table lt (h.full _ _) fun k hk _ same =>
    Classical.byContradiction fun ne => h.distinctKeys hk lt ne (by rw [h.key hk, h.key lt, same])

/-- A classic transfer in a nested program. The authority can be one of the other accounts. -/
theorem transfer (h : CalleeEntry s specs width)
    {token src mint dst auth : Nat} {source currency dest : ChainAcct} {amount : UInt64} {decimals : UInt8}
    (ht : token < specs.length) (hs : src < specs.length) (hm : mint < specs.length)
    (hd : dst < specs.length) (ha : auth < specs.length) (sd : src ≠ dst)
    (tok : accKey s (a token) = splTokenProgId)
    (ws : s.readU8 (a src + ABI.accIsWritableOffset) ≠ 0)
    (wd : s.readU8 (a dst + ABI.accIsWritableOffset) ≠ 0)
    (fs : AccountImage s (a src) source) (fm : AccountImage s (a mint) currency)
    (fd : AccountImage s (a dst) dest)
    (f : SplTransferFacts source currency dest (accKey s (a mint)) (accKey s (a auth)) amount decimals)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (direct : ¬ s.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)) :
    TransferInputsGeneral {s with cpiHandler := defaultCpiHandler}
      (a token) (a src) (a mint) (a dst) (a auth) amount decimals := by
  have sl := fs.length (n := 165) f.srcSize
  have ml := fm.length (n := 82) f.mintSize
  have dl := fd.length (n := 165) f.dstSize
  have rs := h.region hs (n := 253) (by
    rw [sl]
    decide)
  have rm := h.region hm (n := 170) (by
    rw [ml]
    decide)
  have rd := h.region hd (n := 253) (by
    rw [dl]
    decide)
  have bs := fs.data (n := 165) f.srcSize
  have bm := fm.data (n := 82) f.mintSize
  have bd := fd.data (n := 165) f.dstSize
  have ps := fs.recordRegion h hs (n := 165) f.srcSize
  have pd := fd.recordRegion h hd (n := 165) f.dstSize
  have sm : src ≠ mint := by
    rintro rfl
    exact absurd (sl.symm.trans ml) (by decide)
  have dm : dst ≠ mint := by
    rintro rfl
    exact absurd (dl.symm.trans ml) (by decide)
  have canonical {j : Nat} (lt : j < specs.length) (eq : accKey s (a auth) = accKey s (a j)) :
      a auth = a j :=
    congrArg _ (Classical.byContradiction fun ne => h.distinctKeys ha lt ne eq)
  refine ⟨rfl, budget, h.headSpan ht, rs.span, rm.span, rd.span, h.headSpan ha, tok,
    fs.owner.trans f.srcOwner, fm.owner.trans f.mintOwner, fd.owner.trans f.dstOwner,
    sl, ml, dl, h.writable hs ws, h.writable hd wd,
    (rb_u8_of_mem bm (off := 45) (by decide)).symm.trans f.mintInit,
    (rb_u8_of_mem bm (off := 44) (by decide)).symm.trans f.mintDecimals,
    (rb_u8_of_mem bs (off := 108) (by decide)).symm.trans f.srcInit,
    (rb_u8_of_mem bd (off := 108) (by decide)).symm.trans f.dstInit, ?_, ?_,
    (rb_u32_of_mem bs ps.span (off := 109) (by decide)).symm.trans f.srcNative,
    (rb_u32_of_mem bd pd.span (off := 109) (by decide)).symm.trans f.dstNative,
    (rb_pubkey_of_mem bs ps.span (off := 32) (by decide)).symm.trans f.srcAuthority, ?_,
    h.distinctKeys hs hd sd, h.distinctKeys hm hd (Ne.symm dm), h.distinctKeys hs hm sm,
    ⟨canonical hs, canonical hd, canonical hm⟩,
    (ps.field (off := 64) (n := 8) (by decide)).disjoint
      (pd.field (off := 64) (n := 8) (by decide)) h.valid sd,
    rs.disjoint rd h.valid sd, rs.disjoint rm h.valid sm, rd.disjoint rm h.valid dm,
    ?_, ?_, h.baseline, direct, ?_, h.pinned hs fs f.srcNonExec,
    ((h.cert_iff hm (m := false)).mpr rfl).consistent, h.pinned hd fd f.dstNonExec,
    ((h.cert_iff ha (m := false)).mpr rfl).consistent, ?_, fs.exec f.srcNonExec, fd.exec f.dstNonExec⟩
  · change readPubkey s (dataPtr (a src)) = accKey s (a mint)
    simpa only [u64_add_0] using (rb_pubkey_of_mem bs ps.span (off := 0) (by decide)).symm.trans f.srcMint
  · change readPubkey s (dataPtr (a dst)) = accKey s (a mint)
    simpa only [u64_add_0] using (rb_pubkey_of_mem bd pd.span (off := 0) (by decide)).symm.trans f.dstMint
  · exact f.noMatchingDelegate.imp
      (fun ne eq => ne ((rb_u32_of_mem bs ps.span (off := 72) (by decide)).trans eq))
      (fun ne eq => ne ((rb_pubkey_of_mem bs ps.span (off := 76) (by decide)).trans eq))
  · have eq : source.splAmount = splBalance s (a src) := rb_u64_of_mem bs ps.span (off := 64) (by decide)
    exact eq ▸ f.debit
  · have eq : dest.splAmount = splBalance s (a dst) := rb_u64_of_mem bd pd.span (off := 64) (by decide)
    exact eq ▸ f.credit
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.caller hs
    · exact h.caller hm
    · exact h.caller hd
    exact h.caller ha
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.recorded hs
    · exact h.recorded hm
    · exact h.recorded hd
    exact h.recorded ha

end LeanSVM.Verify.CpiCallerTransport.CalleeEntry
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport.CalleeEntry."
