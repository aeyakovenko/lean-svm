import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.TxEnv
import LeanSVM.Verify.Hygiene

/-!
# Constructive Solana execution

Forward rules certify the next state of real SDK actions. Transaction constructors
lift an execution to the Agave account database and use the existing commit frame.
-/

namespace LeanSVM.Verify.ConstructiveAuto

open LeanSVM Input ExecAuto FrameAuto MathSpecs TxForward TxBuilderAuto WireAuto
open WireAuto.CpiBufAuto
open HandlerAuto

private theorem bind_step {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s t u : SvmState} {r : α} {q : β} (h : m s = .ok r t) (next : k r t = .ok q u) :
    (m >>= k) s = .ok q u :=
  (bind_ok_iff ..).mpr ⟨r, t, h, next⟩

private theorem readbackAbove {s t : SvmState} {lo : UInt64} (h : ∀ x, lo.toNat ≤ x.toNat → t.mem x = s.mem x) :
    MemBelowBoundOr lo.toNat s t (fun _ => False) :=
  fun x hx => h x (Nat.le_of_not_gt (not_or.mp hx).1)
private theorem readU32_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 4 ≤ 2 ^ 64) : s2.readU32 p = s1.readU32 p :=
  (readbackAbove hEq).readU32_eq_of_disj hpLo hpNW (fun _ _ h => h)
private theorem readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 8 ≤ 2 ^ 64) : s2.readU64 p = s1.readU64 p :=
  (readbackAbove hEq).readU64_eq_of_disj hpLo hpNW (fun _ _ h => h)
private theorem readPubkey_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s2 p = readPubkey s1 p :=
  (readbackAbove hEq).readPubkey_eq_of_disj hpLo hpNW (fun _ _ h => h)
/-! SPL Token v1 PDA-signed transfer liveness. -/
theorem accountHeaderAbove {s t : SvmState} {a : AccountView}
    (h : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 < 2 ^ 64) :
    t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
    t.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) ∧
    t.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) := by
  have offset (off : UInt64) (fit : off.toNat + 1 ≤ 88) :
      (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have lenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have len := offset ABI.accDataLenOffset (by decide)
  have signer := offset ABI.accIsSignerOffset (by decide)
  have writable := offset ABI.accIsWritableOffset (by decide)
  exact ⟨readU64_of_eqHi h (by omega) (by omega), h _ (by omega), h _ (by omega)⟩
private theorem offsetNat (base off : UInt64) (n : Nat) (val : off.toNat = n)
    (fit : base.toNat + n < 2 ^ 64) : (base + off).toNat = base.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), val]
private theorem offsetsNat (base a b : UInt64) (m n : Nat) (ha : a.toNat = m) (hb : b.toNat = n)
    (fit : base.toNat + (m + n) < 2 ^ 64) : (base + a + b).toNat = base.toNat + (m + n) := by
  have first := offsetNat base a m ha (by omega)
  rw [offsetNat (base + a) b n hb (by omega), first]
  omega
private theorem inSpanNat_sub_of_le {p q x : Ptr} {width len : Nat}
    (lo : q.toNat ≤ p.toNat) (hi : p.toNat + width ≤ q.toNat + len)
    (h : inSpanNat p width x) : inSpanNat q len x :=
  ⟨Nat.le_trans lo h.1, Nat.lt_of_lt_of_le h.2 hi⟩

private theorem inSpanNat_disjoint_left {p q x : Ptr} {width len : Nat}
    (endBefore : p.toNat + width ≤ q.toNat) (h : inSpanNat q len x) : ¬ inSpanNat p width x :=
  fun hp => Nat.not_lt_of_le (Nat.le_trans endBefore h.1) hp.2

private theorem inSpanNat_disjoint_right {p q x : Ptr} {width len : Nat}
    (endBefore : p.toNat + width ≤ q.toNat) (h : inSpanNat p width x) : ¬ inSpanNat q len x :=
  fun hq => Nat.not_lt_of_le (Nat.le_trans endBefore hq.1) h.2

private def pda3Buffer {α : Type} (src mint dst auth : AccountView) (tag : UInt32)
    (key : Ptr) (bump : UInt8) (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let p ← stackAlloc 104
  storeU64 p 0 src
  storeU64 p 8 mint
  storeU64 p 16 dst
  storeU64 p 24 auth
  let seed := p + 32
  let signers := p + 88
  let _ ← CPI.writePdaSigner3 seed tag key bump
  k p signers
/-- Modular spec for the 104-byte PDA-3 signer-seeds + `accs4` stack buffer written by
  `CPI.tokenTransferCheckedSigned`. -/
theorem writePda3Sbuf_spec
    (s : SvmState) (src mint dst auth : AccountView) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (hSpLo : 104 ≤ s.stackSp.toNat) :
    let sbuf := s.stackSp - 104
    let seedBuf := sbuf + 32
    let seedsArr := sbuf + 40
    let signersArr := sbuf + 88
    ∃ stSbuf : SvmState, (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState),
        k sbuf signersArr stSbuf = .ok r sEnd → pda3Buffer src mint dst auth tagU32 keySeedPtr bump k s = .ok r sEnd) ∧
      stSbuf.slot = s.slot ∧ stSbuf.unixTimestamp = s.unixTimestamp ∧ stSbuf.epoch = s.epoch ∧
      stSbuf.stackSp = sbuf ∧ stSbuf.cpiHandler = s.cpiHandler ∧
      stSbuf.callerProgramId = s.callerProgramId ∧ stSbuf.txDataAllocated = s.txDataAllocated ∧
      stSbuf.callerSlotPrivileges = s.callerSlotPrivileges ∧
      stSbuf.cpiBaselineMem = s.cpiBaselineMem ∧ stSbuf.cpiBaselineSlots = s.cpiBaselineSlots ∧
      stSbuf.linkedCalleeProgs = s.linkedCalleeProgs ∧
      stSbuf.callerSlots = s.callerSlots ∧
      stSbuf.readU64 (sbuf + 0) = src ∧ stSbuf.readU64 (sbuf + 8) = mint ∧
      stSbuf.readU64 (sbuf + 16) = dst ∧ stSbuf.readU64 (sbuf + 24) = auth ∧
      stSbuf.readU32 seedBuf = tagU32 ∧ stSbuf.readU8 (seedBuf + 4) = bump ∧
      stSbuf.readU64 (seedsArr + 0) = seedBuf ∧ stSbuf.readU64 (seedsArr + 8) = 4 ∧
      stSbuf.readU64 (seedsArr + 16) = keySeedPtr ∧ stSbuf.readU64 (seedsArr + 24) = 32 ∧
      stSbuf.readU64 (seedsArr + 32) = seedBuf + 4 ∧ stSbuf.readU64 (seedsArr + 40) = 1 ∧
      stSbuf.readU64 (signersArr + 0) = seedsArr ∧ stSbuf.readU64 (signersArr + 8) = 3 ∧
      SymExec.MemBelowSpOr s stSbuf (fun _ => False) := by
  intro sbuf seedBuf seedsArr signersArr
  obtain ⟨t, run⟩ : ∃ t, pda3Buffer src mint dst auth tagU32 keySeedPtr bump
      (fun _ _ => pure ()) s = .ok () t := ⟨_, rfl⟩
  have metadata : t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp ∧ t.epoch = s.epoch ∧
      t.stackSp = sbuf ∧ t.cpiHandler = s.cpiHandler ∧
      t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated ∧
      t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.cpiBaselineMem = s.cpiBaselineMem ∧ t.cpiBaselineSlots = s.cpiBaselineSlots ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      t.callerSlots = s.callerSlots := by
    unfold pda3Buffer CPI.writePdaSigner3 at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨slot, stamp, epoch, sp, cpi, cid, alloc, priv, hBase, hSlots, hLinked, hOrig⟩ := metadata
  have extend {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState) (hk : k sbuf signersArr t = .ok r u) :
      pda3Buffer src mint dst auth tagU32 keySeedPtr bump k s = .ok r u := by
    unfold pda3Buffer CPI.writePdaSigner3 at run ⊢
    cases run
    exact hk
  unfold pda3Buffer CPI.writePdaSigner3 at run
  have hSpLt := s.stackSp.toNat_lt
  svm_symexec run
  have baseEq : sbuf = p := hp.symm
  have allocMem : s₁.mem = s.mem := by
    rw [hs₁]
    rfl
  simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0] at *
  refine ⟨t, extend, slot, stamp, epoch, sp, cpi, cid, alloc, priv, hBase, hSlots, hLinked, hOrig,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [baseEq]
    try simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0]
    svm_frame_close
private theorem writeInfosBelowStack (accounts : List AccountView) (p : Ptr) (s0 s t : SvmState)
    (fit : p.toNat + 56 * accounts.length ≤ STACK_MEM_HI.toNat)
    (above : ∀ a ∈ accounts, STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x) (run : writeInfosList p accounts s = .ok () t) :
    t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated ∧
      decodeCpiInfos t.mem p accounts.length = expectedCpiInfosList s0 p accounts ∧
      memEqOutside t.mem s.mem (inSpanNat p (56 * accounts.length)) := by
  induction accounts generalizing p s t with
  | nil =>
    have h : SvmStep.ok () s = .ok () t := run
    cases h
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    change (CPI.writeAccountInfo p a >>= fun _ => writeInfosList (p + 56) rest) s = _ at run
    obtain ⟨_, u, headRun, tailRun⟩ := (bind_ok_iff ..).mp run
    simp only [List.length_cons, Nat.mul_succ] at fit ⊢
    have limit := STACK_MEM_HI.toNat_lt
    have width : (56 : UInt64).toNat = 56 := rfl
    have next : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    obtain ⟨_, hc, hp, ha, k, l, len, d, o, sg, wr, frame⟩ :=
      writeAccountInfo_ok_spec p a s u (by omega) headRun
    have base := above a (by simp)
    have hdr := accountHeaderAbove same base.1 base.2
    obtain ⟨tc, tp, ta, decoded, tailFrame⟩ := ih (p + 56) u t (by omega)
      (fun b hb => above b (List.mem_cons_of_mem _ hb))
      (fun x hx => (frame x (fun h => by have := h.2; omega)).trans (same x hx)) tailRun
    refine ⟨tc.trans hc, tp.trans hp, ta.trans ha, ?_, ?_⟩
    · rw [decodeCpiInfos, expectedCpiInfosList, decoded]
      have eq (off : UInt64) (hfit : off.toNat + 8 ≤ 56) :
          memReadU64 t.mem (p + off) = u.readU64 (p + off) := by
        have addr : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => tailFrame x fun ⟨lo, _⟩ => by
          have width : (8 : UInt64).toNat = 8 := rfl
          have hi := hx.2
          omega
      have byte (off : UInt64) (hfit : off.toNat < 56) : t.mem (p + off) = u.mem (p + off) := by
        have addr : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        exact tailFrame _ (fun h => by have := h.1; omega)
      have firstWord := eq 0 (by decide)
      rw [u64_add_0] at firstWord
      simp only [expectedCpiInfo, firstWord, eq 8 (by decide), eq 16 (by decide), eq 24 (by decide),
        eq 32 (by decide), byte 48 (by decide), byte 49 (by decide), k, l, len, d, o, sg, wr, hdr.1, hdr.2.1, hdr.2.2]
    · intro x hx
      exact (tailFrame x fun h => hx ⟨by have := h.1; omega, by have := h.2; omega⟩).trans
        (frame x fun h => hx ⟨h.1, by have := h.2; omega⟩)
private def transferCheckedData (p amount : UInt64) (dec : UInt8) : SolanaM Unit := do
  storeU8 p 0 12
  storeU64 p 1 amount
  storeU8 p 9 dec
private def transferCheckedBuffer {α : Type} (tokProg src mint dst auth : AccountView)
    (amount : UInt64) (dec : UInt8) (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  transferCheckedData data amount dec
  writeMetasList metas [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  writeInfosList infos [src, mint, dst, auth]
  CPI.writeInstruction buf tokProg.keyPtr metas 4 data 10
  k buf infos
private def SameClockStack (s t : SvmState) : Prop :=
  t.stackSp = s.stackSp ∧ t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp ∧ t.epoch = s.epoch

private theorem SameClockStack.trans {s t u : SvmState} (h : SameClockStack s t) (k : SameClockStack t u) :
    SameClockStack s u :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.trans h.2.2.2⟩

private def SameCpiCfg (s t : SvmState) : Prop :=
  t.cpiBaselineMem = s.cpiBaselineMem ∧ t.cpiBaselineSlots = s.cpiBaselineSlots ∧
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧
    t.callerSlots = s.callerSlots

private theorem SameCpiCfg.trans {s t u : SvmState} (h : SameCpiCfg s t) (k : SameCpiCfg t u) :
    SameCpiCfg s u :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.trans h.2.2.2⟩

private theorem metaListClock (entries : List (AccountView × UInt8 × UInt8)) (p : Ptr)
    {s t : SvmState} (run : writeMetasList p entries s = .ok () t) : SameClockStack s t := by
  induction entries generalizing p s t with
  | nil => cases run; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same : SameClockStack s u := by replace head := (writeMeta_ok head).2; cases head; exact ⟨rfl, rfl, rfl, rfl⟩
    exact same.trans (ih (p + 16) tail)

private theorem infoListClock (accounts : List AccountView) (p : Ptr)
    {s t : SvmState} (run : writeInfosList p accounts s = .ok () t) : SameClockStack s t := by
  induction accounts generalizing p s t with
  | nil => cases run; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons acc rest ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same : SameClockStack s u := by cases head; exact ⟨rfl, rfl, rfl, rfl⟩
    exact same.trans (ih (p + 56) tail)

private theorem writeMetasList_callerSlotPrivileges (entries : List (AccountView × UInt8 × UInt8))
    (p : Ptr) {s t : SvmState} (run : writeMetasList p entries s = .ok () t) :
    t.callerSlotPrivileges = s.callerSlotPrivileges := by
  induction entries generalizing p s t with
  | nil =>
    cases run
    rfl
  | cons e rest ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have h1 := SplTokenSpecs.writeMeta_callerSlotPrivileges head
    exact (ih (p + 16) tail).trans h1

private theorem writeInfosList_callerSlotPrivileges (accounts : List AccountView) (p : Ptr)
    {s t : SvmState} (run : writeInfosList p accounts s = .ok () t) :
    t.callerSlotPrivileges = s.callerSlotPrivileges := by
  induction accounts generalizing p s t with
  | nil =>
    cases run
    rfl
  | cons acc rest ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have h1 := SplTokenSpecs.writeAccountInfo_callerSlotPrivileges head
    exact (ih (p + 56) tail).trans h1

private theorem metaListCpiCfg (entries : List (AccountView × UInt8 × UInt8)) (p : Ptr)
    {s t : SvmState} (run : writeMetasList p entries s = .ok () t) : SameCpiCfg s t := by
  induction entries generalizing p s t with
  | nil =>
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same : SameCpiCfg s u := by
      replace head := (writeMeta_ok head).2
      cases head
      exact ⟨rfl, rfl, rfl, rfl⟩
    exact same.trans (ih (p + 16) tail)

private theorem infoListCpiCfg (accounts : List AccountView) (p : Ptr)
    {s t : SvmState} (run : writeInfosList p accounts s = .ok () t) : SameCpiCfg s t := by
  induction accounts generalizing p s t with
  | nil =>
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons acc rest ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same : SameCpiCfg s u := by
      cases head
      exact ⟨rfl, rfl, rfl, rfl⟩
    exact same.trans (ih (p + 56) tail)

theorem cpiMetaFlagsValid_congr {m1 m2 : Ptr → UInt8} :
    ∀ (p : Ptr) (n : Nat),
      p.toNat + 16 * n < 2 ^ 64 →
      (∀ x : Ptr, inSpanNat p (16 * n) x → m1 x = m2 x) →
      cpiMetaFlagsValid m1 p n = cpiMetaFlagsValid m2 p n := by
  intro p n
  induction n generalizing p with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro hNW hEq
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hP16 : (p + 16).toNat = p.toNat + 16 := by
      rw [u64_add_toNat_noWrap (by
        rw [h16]
        omega), h16]
    have h8 : m1 (p + 8) = m2 (p + 8) := by
      apply hEq
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hP8 : (p + 8).toNat = p.toNat + 8 := by
        rw [u64_add_toNat_noWrap (by
          rw [h8n]
          omega), h8n]
      exact ⟨by omega, by omega⟩
    have h9 : m1 (p + 9) = m2 (p + 9) := by
      apply hEq
      have h9n : (9 : UInt64).toNat = 9 := rfl
      have hP9 : (p + 9).toNat = p.toNat + 9 := by
        rw [u64_add_toNat_noWrap (by
          rw [h9n]
          omega), h9n]
      exact ⟨by omega, by omega⟩
    have hTail := ih (p + 16) (by
      rw [hP16]
      omega) fun x hx =>
      hEq x ⟨by
        unfold inSpanNat at hx
        rw [hP16] at hx
        omega,
        by
        unfold inSpanNat at hx
        rw [hP16] at hx
        omega⟩
    unfold cpiMetaFlagsValid
    rw [h8, h9, hTail]

theorem cpiMetaFlagsValid_of_writeMetasList :
    ∀ (entries : List (AccountView × UInt8 × UInt8)) (metasPtr : Ptr) (s s' : SvmState),
      metasPtr.toNat + 16 * entries.length < 2 ^ 64 →
      (∀ e ∈ entries, e.2.1 ≤ 1 ∧ e.2.2 ≤ 1) →
      writeMetasList metasPtr entries s = .ok () s' →
      cpiMetaFlagsValid s'.mem metasPtr entries.length = true := by
  intro entries
  induction entries with
  | nil =>
    intro metasPtr s s' _ _ h
    unfold writeMetasList at h
    rw [pure_ok_iff] at h
    rfl
  | cons entry rest ih =>
    rcases entry with ⟨acc, w, sg⟩
    intro metasPtr s s' hNW hFlags h
    unfold writeMetasList at h
    rcases (bind_ok_iff _ _ () s s').mp h with ⟨_, s1, h1, h2⟩
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hLen : (⟨acc, w, sg⟩ :: rest).length = rest.length + 1 := rfl
    have hNW0 : metasPtr.toNat + 16 * (rest.length + 1) < 2 ^ 64 := hLen ▸ hNW
    have hP16 : (metasPtr + 16).toNat = metasPtr.toNat + 16 := by
      rw [u64_add_toNat_noWrap (by
        rw [h16]
        omega), h16]
    have hs1 := writeMeta_ok_spec metasPtr acc w sg s s1 (by omega) h1
    have hs2 := writeMetasList_ok_spec rest (metasPtr + 16) s1 s'
      (by
        rw [hP16]
        omega) h2
    have hB8 : s'.mem (metasPtr + 8) = w := by
      rw [hs2.2.2.2.2.2.2 _ fun hin => by
        unfold inSpanNat at hin
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [hP16, u64_add_toNat_noWrap (by
          rw [h8]
          omega), h8] at hin
        omega]
      exact hs1.2.2.2.2.2.1
    have hB9 : s'.mem (metasPtr + 9) = sg := by
      rw [hs2.2.2.2.2.2.2 _ fun hin => by
        unfold inSpanNat at hin
        have h9 : (9 : UInt64).toNat = 9 := rfl
        rw [hP16, u64_add_toNat_noWrap (by
          rw [h9]
          omega), h9] at hin
        omega]
      exact hs1.2.2.2.2.2.2.1
    have hSelf := hFlags (acc, w, sg) List.mem_cons_self
    have hTail := ih (metasPtr + 16) s1 s' (by
      rw [hP16]
      omega)
      (fun e he => hFlags e (List.mem_cons_of_mem _ he)) h2
    rw [hLen]
    unfold cpiMetaFlagsValid
    simp [hB8, hB9, hSelf.1, hSelf.2, hTail]

/-- A meta list on the stack can be written if no account marked writable is a program. -/
private theorem writeMetasList_runs (entries : List (AccountView × UInt8 × UInt8)) (p : Ptr) (s : SvmState)
    (fits : p.toNat + 16 * entries.length ≤ STACK_MEM_HI.toNat)
    (plain : ∀ e ∈ entries, e.2.1 = 0 ∨
      (STACK_MEM_HI.toNat ≤ (e.1 + ABI.accIsExecutableOffset).toNat ∧ s.readU8 (e.1 + ABI.accIsExecutableOffset) = 0)) :
    ∃ t, writeMetasList p entries s = .ok () t := by
  induction entries generalizing p s with
  | nil => exact ⟨s, rfl⟩
  | cons e rest ih =>
    obtain ⟨a, w, sg⟩ := e
    have room : p.toNat + 16 * (rest.length + 1) ≤ STACK_MEM_HI.toNat := fits
    have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have head : w = 0 ∨ s.readU8 (a + ABI.accIsExecutableOffset) = 0 :=
      (plain (a, w, sg) List.mem_cons_self).imp_right And.right
    obtain ⟨u, run⟩ : ∃ u, CPI.writeMeta p a w sg s = .ok () u := by
      rw [writeMeta_of_notProgram head]
      exact ⟨_, rfl⟩
    obtain ⟨-, -, -, -, -, -, -, outside⟩ := writeMeta_ok_spec p a w sg s u (by omega) run
    have next : (p + 16).toNat = p.toNat + 16 := offsetNat p 16 16 rfl (by omega)
    obtain ⟨t, tail⟩ := ih (p + 16) u (by omega) fun e member =>
      (plain e (List.mem_cons_of_mem _ member)).imp_right fun ⟨far, byte⟩ =>
        ⟨far, (outside _ fun inside => by unfold inSpanNat at inside; omega).trans byte⟩
    exact ⟨t, (bind_ok_iff ..).mpr ⟨(), u, run, tail⟩⟩

/-- Modular spec for the 344-byte `TransferChecked` CPI stack frame inside `CPI.cpiExecTransferChecked`. -/
theorem writeTransferCheckedBuf_spec
    (st : SvmState) (tokProg src mint dst auth : AccountView) (amount : UInt64) (dec : UInt8)
    (hSpLo : 344 ≤ st.stackSp.toNat) (hSpHi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSrcHi : STACK_MEM_HI.toNat ≤ src.toNat) (hSrcNW : src.toNat + 88 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstHi : STACK_MEM_HI.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 88 < 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hSrcPlain : st.readU8 (src + ABI.accIsExecutableOffset) = 0)
    (hDstPlain : st.readU8 (dst + ABI.accIsExecutableOffset) = 0) :
    let buf := st.stackSp - 344
    let metas := buf + 40
    let infos := buf + 104
    let data := buf + 328
    ∃ sPre : SvmState,
      (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState), k buf infos sPre = .ok r sEnd →
        transferCheckedBuffer tokProg src mint dst auth amount dec k st = .ok r sEnd) ∧
      sPre.stackSp = buf ∧ sPre.slot = st.slot ∧
      sPre.unixTimestamp = st.unixTimestamp ∧ sPre.epoch = st.epoch ∧
      sPre.cpiHandler = st.cpiHandler ∧ sPre.callerProgramId = st.callerProgramId ∧
      sPre.txDataAllocated = st.txDataAllocated ∧
      sPre.callerSlotPrivileges = st.callerSlotPrivileges ∧
      sPre.cpiBaselineMem = st.cpiBaselineMem ∧
      sPre.cpiBaselineSlots = st.cpiBaselineSlots ∧ sPre.linkedCalleeProgs = st.linkedCalleeProgs ∧
      sPre.callerSlots = st.callerSlots ∧
      memReadU64 sPre.mem buf = AccountView.keyPtr tokProg ∧ memReadU64 sPre.mem (buf + 8) = metas ∧
      memReadU64 sPre.mem (buf + 16) = 4 ∧ memReadU64 sPre.mem (buf + 24) = data ∧ memReadU64 sPre.mem (buf + 32)
        = 10 ∧ sPre.mem data = 12 ∧ memReadU64 sPre.mem (data + 1) = amount ∧ sPre.mem (data + 9) = dec ∧
      decodeCpiMetas sPre.mem metas 4 =
        [ { pubkeyPtr := AccountView.keyPtr src,  isWritable := true,  isSigner := false },
          { pubkeyPtr := AccountView.keyPtr mint, isWritable := false, isSigner := false },
          { pubkeyPtr := AccountView.keyPtr dst,  isWritable := true,  isSigner := false },
          { pubkeyPtr := AccountView.keyPtr auth, isWritable := false, isSigner := true  } ] ∧
      decodeCpiInfos sPre.mem infos 4 = expectedCpiInfosList st infos [src, mint, dst, auth] ∧
      cpiMetaFlagsValid sPre.mem metas 4 = true ∧
      (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPre.mem x = st.mem x) := by
  intro buf metas infos data
  have hBuf : buf.toNat = st.stackSp.toNat - 344 := u64_sub_toNat_noWrap hSpLo
  have metaAddr : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have infoAddr : infos.toNat = buf.toNat + 104 := offsetNat buf 104 104 rfl (by omega)
  have dataAddr : data.toNat = buf.toNat + 328 := offsetNat buf 328 328 rfl (by omega)
  have amountAddr := offsetsNat buf 328 1 328 1 rfl rfl (by omega)
  have decimalsAddr := offsetsNat buf 328 9 328 9 rfl rfl (by omega)
  change (data + 1).toNat = _ at amountAddr
  change (data + 9).toNat = _ at decimalsAddr
  have word : (8 : UInt64).toNat = 8 := rfl
  have byte : (1 : UInt64).toNat = 1 := rfl
  let alloc := { st with stackSp := buf }
  obtain ⟨sd, ds⟩ : ∃ sd, transferCheckedData data amount dec alloc = .ok () sd := by
    unfold transferCheckedData
    svm_fwd
  have dataSpec := ds
  unfold transferCheckedData at dataSpec
  svm_symexec dataSpec
  have dataOutside : memEqOutside sd.mem st.mem (inSpanNat data 10) := by
    intro x h
    have outside (p : Ptr) (w : Nat) (lo : data.toNat ≤ p.toNat)
        (hi : p.toNat + w ≤ data.toNat + 10) : ¬ SymExec.WSpan p w x :=
      fun hw => h (inSpanNat_sub_of_le lo hi ((SymExec.WSpan.iff_inSpanNat (by omega)).mp hw))
    rw [halloc₃, SymExec.mem_writeU8_of_not_wspan _ _ (outside _ _ (by omega) (by omega)),
      halloc₂, SymExec.mem_writeU64_of_not_wspan _ _ (outside _ _ (by omega) (by omega)), halloc₁, u64_add_0,
      SymExec.mem_writeU8_of_not_wspan _ _ (outside _ _ (by omega) (by omega))]
  let entries : List (AccountView × UInt8 × UInt8) := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  let accounts := [src, mint, dst, auth]
  have plainAt (a : AccountView) (hi : STACK_MEM_HI.toNat ≤ a.toNat) (fit : a.toNat + 88 < 2 ^ 64)
      (byte : st.readU8 (a + ABI.accIsExecutableOffset) = 0) :
      STACK_MEM_HI.toNat ≤ (a + ABI.accIsExecutableOffset).toNat ∧ sd.readU8 (a + ABI.accIsExecutableOffset) = 0 := by
    have small : (ABI.accIsExecutableOffset : UInt64).toNat = 3 := rfl
    have at_ : (a + ABI.accIsExecutableOffset).toNat = a.toNat + 3 := offsetNat a _ 3 small (by omega)
    refine ⟨by omega, (dataOutside _ fun inside => ?_).trans byte⟩
    unfold inSpanNat at inside
    omega
  obtain ⟨sm, ms⟩ : ∃ sm, writeMetasList metas entries sd = .ok () sm := by
    refine writeMetasList_runs entries metas sd (by simp only [entries, List.length_cons, List.length_nil]; omega)
      fun e member => ?_
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact .inr (plainAt src hSrcHi hSrcNW hSrcPlain)
    · exact .inl rfl
    · exact .inr (plainAt dst hDstHi hDstNW hDstPlain)
    · exact .inl rfl
  have metaFit : metas.toNat + 64 < 2 ^ 64 := by omega
  obtain ⟨_, mc, mi, ma, _, metaRead, metaOutside⟩ := writeMetasList_ok_spec entries metas sd sm metaFit ms
  change memEqOutside sm.mem sd.mem (inSpanNat metas 64) at metaOutside
  obtain ⟨si, is⟩ : ∃ si, writeInfosList infos accounts sm = .ok () si := ⟨_, rfl⟩
  have infoFit : infos.toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨ic, ii, ia, infoRead, infoOutside⟩ :=
    writeInfosBelowStack accounts infos st sm si infoFit (fun a ha => by
        simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
      (fun x hx => (metaOutside x (fun ⟨_, upper⟩ => by omega)).trans (dataOutside x (fun ⟨_, upper⟩ => by omega))) is
  change memEqOutside si.mem sm.mem (inSpanNat infos 224) at infoOutside
  obtain ⟨t, instr⟩ : ∃ t, CPI.writeInstruction buf tokProg.keyPtr metas 4 data 10 si = .ok () t := ⟨_, rfl⟩
  obtain ⟨_, tc, ti, ta, pk, mp, nm, dp, dl, instrOutside⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) instr
  have afterData : ∀ x, inSpanNat data 10 x → t.mem x = sd.mem x := fun x hx =>
    (instrOutside x (inSpanNat_disjoint_left (by omega) hx)).trans
      ((infoOutside x (inSpanNat_disjoint_left (by omega) hx)).trans
        (metaOutside x (inSpanNat_disjoint_left (by omega) hx)))
  have afterMetas : ∀ x, inSpanNat metas 64 x → t.mem x = sm.mem x := fun x hx =>
    (instrOutside x (inSpanNat_disjoint_left (by omega) hx)).trans
      (infoOutside x (inSpanNat_disjoint_right (by omega) hx))
  have sdMeta : sd.cpiHandler = st.cpiHandler ∧ sd.callerProgramId = st.callerProgramId ∧
      sd.txDataAllocated = st.txDataAllocated := by
    rw [halloc₃, halloc₂, halloc₁]
    exact ⟨rfl, rfl, rfl⟩
  have afterD : SameClockStack alloc sd := by
    rw [halloc₃, halloc₂, halloc₁]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have afterIx : SameClockStack si t := by
    cases instr
    exact ⟨rfl, rfl, rfl, rfl⟩
  have afterDCfg : SameCpiCfg alloc sd := by
    rw [halloc₃, halloc₂, halloc₁]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have afterIxCfg : SameCpiCfg si t := by
    cases instr
    exact ⟨rfl, rfl, rfl, rfl⟩
  have bufMeta := afterD.trans ((metaListClock _ _ ms).trans ((infoListClock _ _ is).trans afterIx))
  have bufPriv : t.callerSlotPrivileges = st.callerSlotPrivileges := by
    have hD : sd.callerSlotPrivileges = st.callerSlotPrivileges := by
      rw [halloc₃, halloc₂, halloc₁]
      rfl
    exact (SplTokenSpecs.writeInstruction_callerSlotPrivileges instr).trans
      ((writeInfosList_callerSlotPrivileges accounts infos is).trans
        ((writeMetasList_callerSlotPrivileges entries metas ms).trans hD))
  have bufCfg := afterDCfg.trans ((metaListCpiCfg _ _ ms).trans ((infoListCpiCfg _ _ is).trans afterIxCfg))
  refine ⟨t, ?_, bufMeta.1, bufMeta.2.1, bufMeta.2.2.1, bufMeta.2.2.2,
    tc.trans (ic.trans (mc.trans sdMeta.1)), ti.trans (ii.trans (mi.trans sdMeta.2.1)),
    ta.trans (ia.trans (ma.trans sdMeta.2.2)), bufPriv,
    bufCfg.1, bufCfg.2.1, bufCfg.2.2.1, bufCfg.2.2.2,
    pk, mp, nm, dp, dl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α k r u hk
    unfold transferCheckedBuffer
    exact bind_step (show stackAlloc 344 st = .ok buf alloc from rfl)
      (bind_step ds (bind_step ms (bind_step is (bind_step instr hk))))
  · have addressNe : data ≠ data + 9 := fun e => by
      have := congrArg UInt64.toNat e
      omega
    rw [afterData _ ⟨Nat.le_refl _, by omega⟩, halloc₃, mem_writeU8_ne _ _ _ _ addressNe, halloc₂,
      mem_writeU64_outside_span _ _ _ _ (by omega) (fun ⟨lo, _⟩ => by omega), halloc₁, u64_add_0]
    exact mem_writeU8_same _ _ _
  · rw [memReadU64_eq_readU64]
    have read := readU64_eq_of_memEqRange (s1 := t) (s2 := sd) (a := data + 1)
      (by omega) (fun x ⟨lo, hi⟩ => afterData x ⟨by omega, by omega⟩)
    rw [read]
    svm_frame_close
  · rw [afterData _ ⟨by omega, by omega⟩]
    change sd.readU8 (data + 9) = dec
    svm_frame_close
  · exact (decodeCpiMetas_congr metas 4 (by omega) afterMetas).trans metaRead
  · rw [decodeCpiInfos_congr infos 4 (by omega) (fun x hx =>
      instrOutside x (inSpanNat_disjoint_left (by omega) hx))]
    exact infoRead
  · have hSmFlags : cpiMetaFlagsValid sm.mem metas 4 = true := by
      refine cpiMetaFlagsValid_of_writeMetasList entries metas sd sm metaFit (fun e he => ?_) ms
      simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨show (1 : UInt8) ≤ 1 from by decide, show (0 : UInt8) ≤ 1 from by decide⟩
      · exact ⟨show (0 : UInt8) ≤ 1 from by decide, show (0 : UInt8) ≤ 1 from by decide⟩
      · exact ⟨show (1 : UInt8) ≤ 1 from by decide, show (0 : UInt8) ≤ 1 from by decide⟩
      · exact ⟨show (0 : UInt8) ≤ 1 from by decide, show (1 : UInt8) ≤ 1 from by decide⟩
    exact (cpiMetaFlagsValid_congr metas 4 (by omega) afterMetas).trans hSmFlags
  · intro x hx
    have fit (base : Ptr) (width : Nat) (lo : buf.toNat ≤ base.toNat)
        (hi : base.toNat + width ≤ buf.toNat + 344) : ¬ inSpanNat base width x :=
      fun h => hx (inSpanNat_sub_of_le lo hi h)
    rw [instrOutside x (fit _ _ (by omega) (by omega)), infoOutside x (fit _ _ (by omega) (by omega)),
      metaOutside x (fit _ _ (by omega) (by omega)), dataOutside x (fit _ _ (by omega) (by omega))]
/-- Prove `cpiSignedBySeeds` for a 3-seed PDA buffer written by `writePda3Sbuf_spec`. -/
theorem pda3_signedBySeeds_ok
    (s stSbuf sPre : SvmState) (seed : Ptr) (authority : AccountView) (tagU32 : UInt32) (bump : UInt8) (sbuf : Ptr)
    (hCallerL : s.callerProgramId.length = 32) (hCidPre : sPre.callerProgramId = s.callerProgramId)
    (hSbufLo : 0 < sbuf.toNat) (hSbufHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (hSeedHi : STACK_MEM_HI.toNat ≤ seed.toNat) (hSeedNW : seed.toNat + 32 ≤ 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hPreSbuf : ∀ x : UInt64, inSpanNat sbuf 104 x → sPre.mem x = stSbuf.mem x)
    (hPreAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s.mem x)
    (hSbufTag : stSbuf.readU32 (sbuf + 32) = tagU32) (hSbufBump : stSbuf.mem (sbuf + 32 + 4) = bump)
    (hSbufSeed0 : stSbuf.readU64 (sbuf + 40 + 0) = sbuf + 32) (hSbufSeed1 : stSbuf.readU64 (sbuf + 40 + 8) = 4)
    (hSbufSeed2 : stSbuf.readU64 (sbuf + 40 + 16) = seed) (hSbufSeed3 : stSbuf.readU64 (sbuf + 40 +
      24) = 32)
    (hSbufSeed4 : stSbuf.readU64 (sbuf + 40 + 32) = sbuf + 32 + 4) (hSbufSeed5 : stSbuf.readU64 (sbuf + 40 + 40) = 1)
    (hSbufSig0 : stSbuf.readU64 (sbuf + 88 + 0) = sbuf + 40) (hSbufSig1 : stSbuf.readU64 (sbuf + 88 + 8) = 3)
    (hPda : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s authority))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s authority)) :
    cpiSignedBySeeds sPre.mem sPre.callerProgramId (AccountView.keyPtr authority) (sbuf + 88) 1 = true := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x20003FFF8 := by decide
  let seedBuf := sbuf + 32
  let seedsArr := sbuf + 40
  let signersArr := sbuf + 88
  have hSeedN  : seedBuf.toNat = sbuf.toNat + 32 := offsetNat sbuf 32 32 rfl (by omega)
  have hSeed4N : (seedBuf + 4).toNat = sbuf.toNat + 36 := offsetsNat sbuf 32 4 32 4 rfl rfl (by omega)
  have hSeedsN : seedsArr.toNat = sbuf.toNat + 40 := offsetNat sbuf 40 40 rfl (by omega)
  have hSigN   : signersArr.toNat = sbuf.toNat + 88 := offsetNat sbuf 88 88 rfl (by omega)
  have hSig8N  : (signersArr + 8).toNat = sbuf.toNat + 96 := offsetsNat sbuf 88 8 88 8 rfl rfl (by omega)
  have hSa8N   : (seedsArr + 8).toNat = sbuf.toNat + 48 := offsetsNat sbuf 40 8 40 8 rfl rfl (by omega)
  have hSa16N  : (seedsArr + 16).toNat = sbuf.toNat + 56 := offsetsNat sbuf 40 16 40 16 rfl rfl (by omega)
  have hSa24N  : (seedsArr + 24).toNat = sbuf.toNat + 64 := offsetsNat sbuf 40 24 40 24 rfl rfl (by omega)
  have hSa32N  : (seedsArr + 32).toNat = sbuf.toNat + 72 := offsetsNat sbuf 40 32 40 32 rfl rfl (by omega)
  have hSa40N  : (seedsArr + 40).toNat = sbuf.toNat + 80 := offsetsNat sbuf 40 40 40 40 rfl rfl (by omega)
  have hRead : ∀ p : UInt64, sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 104 →
      memReadU64 sPre.mem p = stSbuf.readU64 p := fun p h1 h2 => by
    rw [memReadU64_eq_readU64]
    have width : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) (fun x ⟨lo, hi⟩ => hPreSbuf x ⟨by omega, by omega⟩)
  have hNe0 (p : UInt64) (hp : 0 < p.toNat) : p ≠ 0 := by
    rintro rfl
    exact (Nat.lt_irrefl 0) hp
  have hSignersNe0 := hNe0 signersArr (by omega)
  have hSeedsNe0 := hNe0 seedsArr (by omega)
  have hSeedBufNe0 := hNe0 seedBuf (by omega)
  have hSeedBuf4Ne0 := hNe0 (seedBuf + 4) (by omega)
  have hKeyNe0 := hNe0 seed (by omega)
  unfold cpiSignedBySeeds
  have hG1 : ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS || signersArr == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hSignersNe0, show ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) by decide]
  rw [hG1, show (1 : UInt64).toNat = 1 from rfl]; unfold cpiSignedBySeedsLoop
  have hS0 : memReadU64 sPre.mem signersArr = seedsArr := by
    simpa [u64_add_0] using (hRead signersArr (by omega) (by omega)).trans (by rw [← u64_add_0 signersArr]; exact
      hSbufSig0)
  rw [hS0, (hRead (signersArr + 8) (by omega) (by omega)).trans hSbufSig1, hCidPre]
  have hG2 : ((3 : UInt64) > MAX_PDA_SEEDS || ((3 : UInt64) != 0 && seedsArr == 0) || s.callerProgramId.length != 32)
    = false := by
    simp [beq_eq_false_iff_ne.mpr hSeedsNe0, hCallerL, show ¬ ((3 : UInt64) > MAX_PDA_SEEDS) by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, hG2, show (3 : UInt64).toNat = 3 from rfl]
  have hDecGroup : decodeSignerSeedGroup sPre.mem seedsArr 3 =
      some (pda3SeedsBytes tagU32 (readPubkey s seed) bump) := by
    unfold decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup
    have hE1 : memReadU64 sPre.mem (seedsArr + 8) = 4 := (hRead (seedsArr + 8) (by omega) (by omega)).trans hSbufSeed1
    have hE2 : memReadU64 sPre.mem (seedsArr + 16) = seed := (hRead (seedsArr + 16) (by omega) (by
      omega)).trans hSbufSeed2
    have hE3 : memReadU64 sPre.mem (seedsArr + 24) = 32 := (hRead (seedsArr + 24) (by omega) (by omega)).trans
      hSbufSeed3
    have hE4 : memReadU64 sPre.mem (seedsArr + 32) = seedBuf + 4 := (hRead (seedsArr + 32) (by omega) (by
      omega)).trans hSbufSeed4
    have hE5 : memReadU64 sPre.mem (seedsArr + 40) = 1 := (hRead (seedsArr + 40) (by omega) (by omega)).trans hSbufSeed5
    have seedPtr : memReadU64 sPre.mem seedsArr = seedBuf :=
      (hRead seedsArr (by omega) (by omega)).trans (by simpa only [u64_add_0] using hSbufSeed0)
    rw [show seedsArr + 16 + 16 = seedsArr + 32 from u64_add_assoc _ _ _,
      show seedsArr + 16 + 8 = seedsArr + 24 from u64_add_assoc _ _ _,
      show seedsArr + 32 + 8 = seedsArr + 40 from u64_add_assoc _ _ _, seedPtr, hE1, hE2, hE3, hE4, hE5]
    have g1 : ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && seedBuf == 0)) = false := by simp
      [beq_eq_false_iff_ne.mpr hSeedBufNe0, show ¬ ((4 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g2 : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && seed == 0)) = false := by
      simp [beq_eq_false_iff_ne.mpr hKeyNe0, show ¬ ((32 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g3 : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && seedBuf + 4 == 0)) = false := by simp
      [beq_eq_false_iff_ne.mpr hSeedBuf4Ne0, show ¬ ((1 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    simp only [g1, g2, g3, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl, show (32 :
      UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl]
    have hb0 : memReadBytes sPre.mem seedBuf 4 = u32ToLeBytes tagU32 := by
      have width : (4 : UInt64).toNat = 4 := rfl
      rw [memReadBytes_4_eq_u32ToLeBytes, memReadU32_eq_readU32,
        readU32_eq_of_memEqRange (s2 := stSbuf) (by omega) (fun x ⟨lo, hi⟩ =>
          hPreSbuf x ⟨by omega, by omega⟩), hSbufTag]
    have hb1 : memReadBytes sPre.mem (seed) 32 = pubkeyToBytes (readPubkey s seed) := by
      rw [memReadBytes_32_eq_pubkeyToBytes, readPubkey_of_eqHi hPreAcc (by omega) (by omega)]
    have hb2 : memReadBytes sPre.mem (seedBuf + 4) 1 = [bump] := by
      unfold memReadBytes memReadBytes; rw [hPreSbuf (seedBuf + 4) ⟨by omega, by omega⟩, hSbufBump]
    rw [hb0, hb1, hb2]; simp [pda3SeedsBytes, List.append_assoc]
  rw [hDecGroup]
  have hvk := keyPtr_toNat_of_lt (a := authority) (by omega)
  have hVk : memReadBytes sPre.mem (AccountView.keyPtr authority) 32 = pubkeyToBytes (accKey s authority) := by
    rw [memReadBytes_32_eq_pubkeyToBytes, readPubkey_of_eqHi hPreAcc (by omega) (by omega)]
    rfl
  have hOff : LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes (accKey s authority)) = true :=
    (concreteIsOffCurvePda_iff_isOffCurveBytes (accKey s authority)).mp hPdaOffCurve
  have hHash : Sha256.hash (pda3SeedsBytes tagU32 (readPubkey s seed) bump ++ (s.callerProgramId ++ pdaMarkerBytes)) =
      pubkeyToBytes (accKey s authority) := by
    simpa [pdaDerive, List.append_assoc] using hPda
  rw [hVk, ← hPda]; simp [pdaDerive, hHash, hOff]
private def transferCheckedBody (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0
  let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16
  let auth ← loadU64 accs4Ptr 24
  transferCheckedBuffer tokProg source mint dest auth amount decimals fun buf infos => do
    let rc ← sysInvokeSignedC buf infos 4 signersPtr (if signersPtr == 0 then 0 else 1)
    SolanaM.require (rc == 0) rc
open Lean Elab Tactic in
local elab "unfoldTransferChecked" : tactic => do
  let name := mkPrivateNameCore `LeanSVM.CPI `LeanSVM.CPI.cpiExecTransferChecked
  evalTactic (← `(tactic| unfold $(mkIdent name):ident))
theorem tokenTransferCheckedSigned_eq_body
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8)
    (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst auth amt dec tag seed bump =
      pda3Buffer src mint dst auth tag seed bump
        (fun sbuf signers => transferCheckedBody tokProg sbuf amt dec signers) := by
  unfold CPI.tokenTransferCheckedSigned
  unfoldTransferChecked
  simp only [pda3Buffer, CPI.writePdaSigner3, transferCheckedBody, transferCheckedBuffer,
    transferCheckedData, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private def accountBuffer {α : Type} (src mint dst auth : AccountView) (k : Ptr → SolanaM α) :
    SolanaM α := do
  let p ← stackAlloc 32
  storeU64 p 0 src
  storeU64 p 8 mint
  storeU64 p 16 dst
  storeU64 p 24 auth
  k p

private theorem tokenTransferChecked_eq_body
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) :
    CPI.tokenTransferChecked tokProg src mint dst auth amt dec =
      accountBuffer src mint dst auth (fun p => transferCheckedBody tokProg p amt dec 0) := by
  unfold CPI.tokenTransferChecked
  unfoldTransferChecked
  simp only [accountBuffer, transferCheckedBody, transferCheckedBuffer, transferCheckedData,
    writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

theorem decodedDataLen (mem : UInt64 → UInt8) (p : Ptr) (n : Nat)
    {info : CpiAccountInfo} (member : info ∈ decodeCpiInfos mem p n) :
    memReadU64 mem (info.infoPtr + 16) = info.dataLen := by
  induction n generalizing p with
  | zero => cases member
  | succ n ih =>
    rw [decodeCpiInfos, List.mem_cons] at member
    exact member.elim (fun h => h ▸ rfl) (ih (p + 56))
theorem cpiNoGrowth (mem next : UInt64 → UInt8) (inv : CpiInvocation) (infos : List CpiAccountInfo)
    (sizes : ∀ info ∈ infos, memReadU64 next (info.infoPtr + 16) = info.dataLen) :
    cpiTotalDataIncrease mem next inv infos = 0 := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    simp [cpiTotalDataIncrease, sizes info List.mem_cons_self,
      ih (fun i hi => sizes i (List.mem_cons_of_mem _ hi)), UInt64.lt_irrefl]

/-- Runtime checks needed before the transfer when a linked call tracks a memory snapshot. -/
abbrev TransferBaseline (s : SvmState) : Prop :=
  s.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
      s.cpiBaselineSlots = true ∧
    ∀ slot ∈ s.cpiBaselineSlots, STACK_MEM_HI.toNat ≤ slot.1.toNat ∧
      slot.1.toNat + 88 + (memReadU64 (s.cpiBaselineMem.getD s.mem) (slot.1 + 80)).toNat < 2 ^ 64

/-- The two balance words written by a distinct-account, non-native SPL Token transfer. -/
def transferBalanceWrites (src dst : AccountView) (x : Ptr) : Prop :=
  inSpan (src.dataPtr + 64) 8 x ∨ inSpan (dst.dataPtr + 64) 8 x

/-- Every program record under the account's key says of it what its own header says, and the header
says it is a program. True of every serialized input. -/
def ProgramRecordInfo (s : SvmState) (acc : AccountView) : Prop :=
  ∀ cs ∈ s.callerSlots, cs.isExecutable = true → cs.key = memReadBytes s.mem (AccountView.keyPtr acc) 32 →
    cs.info = expectedCpiInfo s cs.info.infoPtr acc ∧ s.readU8 (acc + ABI.accIsExecutableOffset) ≠ 0

theorem ProgramRecordInfo.own {s : SvmState} {acc : AccountView} (h : ProgramRecordInfo s acc) :
    ProgramRecordOwn s acc := fun cs among program key =>
  ⟨by rw [(h cs among program key).1]; rfl, (h cs among program key).2⟩

/-- A state that kept the account's header and the table keeps the record fact. -/
theorem ProgramRecordInfo.of_header {s t : SvmState} {acc : AccountView} (h : ProgramRecordInfo s acc)
    (slots : t.callerSlots = s.callerSlots) (fits : acc.toNat + 88 ≤ 2 ^ 64)
    (same : ∀ x : UInt64, acc.toNat ≤ x.toNat → x.toNat < acc.toNat + 88 → t.mem x = s.mem x) :
    ProgramRecordInfo t acc := by
  have at_ (off : UInt64) (n : Nat) (val : off.toNat = n) (small : n < 88) : (acc + off).toNat = acc.toNat + n :=
    offsetNat acc off n val (by omega)
  have byte (off : UInt64) (n : Nat) (val : off.toNat = n) (small : n < 88) : t.mem (acc + off) = s.mem (acc + off) := by
    have := at_ off n val small
    exact same _ (by omega) (by omega)
  have keys : memReadBytes t.mem (AccountView.keyPtr acc) 32 = memReadBytes s.mem (AccountView.keyPtr acc) 32 := by
    have key : (AccountView.keyPtr acc).toNat = acc.toNat + 8 := at_ ABI.accKeyOffset 8 rfl (by omega)
    rw [memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes (readPubkey_eq_of_memEqRange (s1 := t) (s2 := s) (by omega)
      fun x hx => same x (by unfold inSpan at hx; omega) (by
        unfold inSpan at hx
        have : (32 : UInt64).toNat = 32 := rfl
        omega))
  have length : t.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) := by
    have len : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := at_ _ 80 rfl (by omega)
    exact readU64_eq_of_memEqRange (s1 := t) (s2 := s) (by omega) fun x hx => same x
      (by unfold inSpan at hx; omega) (by
        unfold inSpan at hx
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  intro cs among program key
  rw [slots] at among
  obtain ⟨info, exe⟩ := h cs among program (key.trans keys)
  refine ⟨info.trans ?_, fun zero => exe ?_⟩
  · simp only [expectedCpiInfo, length, byte ABI.accIsSignerOffset 1 rfl (by omega),
      byte ABI.accIsWritableOffset 2 rfl (by omega)]
  · exact (byte ABI.accIsExecutableOffset 3 rfl (by omega)).symm.trans zero

/-- A serialized account whose key no other serialized account has agrees with its own record. -/
theorem ProgramRecordInfo.of_table {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (table : s.callerSlots = callerSlotsOfSpecs input specs)
    {k : Nat} (hk : k < specs.length) (nd : (specs[k]'hk).isDup = false)
    (unique : ∀ j (hj : j < specs.length), (specs[j]'hj).isDup = false → (specs[j]'hj).key = (specs[k]'hk).key → j = k) :
    ProgramRecordInfo s (accPtr input specs k) := by
  intro cs among program key
  have own := ProgramRecordOwn.of_table hv table hk nd unique cs among program key
  rw [table, mem_callerSlotsOfSpecs] at among
  obtain ⟨j, hj, ndj, rfl⟩ := among
  have slot := hv.slotsValid k hk
  unfold ValidAccSlot at slot
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at slot
  obtain ⟨-, signer, writable, -, ownKey, -, -, length, -⟩ := slot
  have same : (specs[j]'hj).key = (specs[k]'hk).key := by
    apply pubkeyToBytes_injective
    rw [memReadBytes_32_eq_pubkeyToBytes_mem] at key
    exact key.trans (congrArg pubkeyToBytes ownKey)
  obtain rfl := unique j hj ndj same
  refine ⟨?_, own.2⟩
  have signed : s.mem (accPtr input specs j + ABI.accIsSignerOffset) = (specs[j]'hj).isSigner := signer
  have written : s.mem (accPtr input specs j + ABI.accIsWritableOffset) = (specs[j]'hj).isWritable := writable
  simp only [callerSlotOfSpec, expectedCpiInfo, length, signed, written]
  rfl

/-- Every account of a serialized transaction agrees with its record. -/
theorem ProgramRecordInfo.of_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) : ProgramRecordInfo b.sPre (b.slotPtr i.val) := by
  have hi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hi' : i.val < b.specs.length := (txAccSpecs_length c metas signers).symm ▸ hi
  refine .of_table b.validInput rfl hi' (b.hNonDup i nd) fun j hj ndj same => ?_
  have hjM : j < metas.length := (txAccSpecs_length c metas signers) ▸ hj
  refine Classical.byContradiction fun ne => ?_
  rw [show (b.specs[j]'hj).key = _ from (txAccSpecs_nonDup_fields c metas signers hjM ndj).1,
    show (b.specs[i.val]'hi').key = _ from (txAccSpecs_nonDup_fields c metas signers hi (b.hNonDup i nd)).1] at same
  exact txAccSpecs_nonDup_key_ne c metas signers hjM hi ne ndj (b.hNonDup i nd) same

/-- The header of a serialized account that is no program says so. -/
theorem notProgram_of_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) (plain : (b.acct i).executable = false) :
    b.sPre.readU8 (b.slotPtr i.val + ABI.accIsExecutableOffset) = 0 := by
  have hi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hi' : i.val < b.specs.length := (txAccSpecs_length c metas signers).symm ▸ hi
  have slot := b.validInput.slotsValid i.val hi'
  unfold ValidAccSlot at slot
  simp only [show (b.specs[i.val]'hi').isDup = false from b.hNonDup i nd, Bool.false_eq_true, ↓reduceIte] at slot
  refine slot.2.2.2.1.trans ?_
  rw [show (b.specs[i.val]'hi').isExecutable = _ from
    (txAccSpecs_nonDup_fields c metas signers hi (b.hNonDup i nd)).2.2.2.2.2.1]
  change (if (b.acct i).executable then (1 : UInt8) else 0) = 0
  rw [plain]
  rfl

/-- What is taken for `acc` is what the caller wrote, or a record that says the same. -/
private theorem resolvedInfo {s : SvmState} {acc : AccountView} (records : ProgramRecordInfo s acc)
    {mem : Ptr → UInt8}
    (keys : memReadBytes mem (AccountView.keyPtr acc) 32 = memReadBytes s.mem (AccountView.keyPtr acc) 32)
    {i r : CpiAccountInfo} (taken : cpiTakenFor mem s.callerSlots (AccountView.keyPtr acc) i r) :
    r = i ∨ ∃ q, r = expectedCpiInfo s q acc := by
  rcases taken with rfl | ⟨cs, among, program, key, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨cs.info.infoPtr, ?_⟩
    rw [(records cs among program (key.trans keys)).1]
    rfl

/-- Input facts for the classic SPL Token owner-authorized transfer path. Equal account keys
    among the supplied views identify the same serialized account, including authority aliases. -/
structure TransferInputs (s : SvmState) (token src mint dst auth : AccountView)
    (amount : UInt64) (decimals : UInt8) : Prop where
  handler : s.cpiHandler = defaultCpiHandler
  budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  tokenSpan : inAccMem token 88
  sourceSpan : inAccMem src 253
  mintSpan : inAccMem mint 170
  destSpan : inAccMem dst 253
  authoritySpan : inAccMem auth 88
  tokenKey : accKey s token = splTokenProgId
  sourceOwner : accOwner s src = splTokenProgId
  mintOwner : accOwner s mint = splTokenProgId
  destOwner : accOwner s dst = splTokenProgId
  sourceSize : s.readU64 (src + ABI.accDataLenOffset) = 165
  mintSize : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSize : s.readU64 (dst + ABI.accDataLenOffset) = 165
  sourceWritable : SplTokenSpecs.accCallerWritable s src = true
  destWritable : SplTokenSpecs.accCallerWritable s dst = true
  mintInitialized : s.mem (mint.dataPtr + 45) = 1
  mintDecimals : s.mem (mint.dataPtr + 44) = decimals
  sourceInitialized : s.mem (src.dataPtr + 108) = 1
  destInitialized : s.mem (dst.dataPtr + 108) = 1
  sourceMint : readPubkey s src.dataPtr = accKey s mint
  destMint : readPubkey s dst.dataPtr = accKey s mint
  sourceNonNative : s.readU32 (src.dataPtr + 109) = 0
  destNonNative : s.readU32 (dst.dataPtr + 109) = 0
  sourceAuthority : readPubkey s (src.dataPtr + 32) = accKey s auth
  noMatchingDelegate : s.readU32 (src.dataPtr + 72) ≠ 1 ∨
    readPubkey s (src.dataPtr + 76) ≠ accKey s auth
  distinct : accKey s src ≠ accKey s dst
  canonical : ∀ a ∈ [src, mint, dst, auth], ∀ b ∈ [src, mint, dst, auth],
    accKey s a = accKey s b → a = b
  balanceDisjoint : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8
  srcDstDisjoint : spansDisjoint src 253 dst 253
  debit : amount.toNat ≤ (splBalance s src).toNat
  credit : (splBalance s dst).toNat + amount.toNat < 2 ^ 64
  baseline : TransferBaseline s
  directMode : ¬ s.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)
  callerSlots : ∀ a ∈ [src, mint, dst, auth], CallerAccount s a
  sourceSlotOk : AgaveAuto.CallerSlotConsistent s src true
  mintSlotOk : AgaveAuto.CallerSlotConsistent s mint false
  destSlotOk : AgaveAuto.CallerSlotConsistent s dst true
  authSlotOk : AgaveAuto.CallerSlotConsistent s auth false
  records : ∀ a ∈ [src, mint, dst, auth], ProgramRecordInfo s a
  sourcePlain : s.readU8 (src + ABI.accIsExecutableOffset) = 0
  destPlain : s.readU8 (dst + ABI.accIsExecutableOffset) = 0

/-- Input facts for a PDA-signed classic SPL Token transfer without a global canonical-key
    requirement on the four `AccountInfo` slots. The `src` and `mint` keys stay distinct, an
    `auth` alias is legal only as the very same view, and the `src`/`dst` slots stay disjoint
    from the whole `mint` slot, so no legal-alias shape can corrupt a neighbour slot. -/
structure TransferInputsGeneral (s : SvmState) (token src mint dst auth : AccountView)
    (amount : UInt64) (decimals : UInt8) : Prop where
  handler : s.cpiHandler = defaultCpiHandler
  budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  tokenSpan : inAccMem token 88
  sourceSpan : inAccMem src 253
  mintSpan : inAccMem mint 170
  destSpan : inAccMem dst 253
  authoritySpan : inAccMem auth 88
  tokenKey : accKey s token = splTokenProgId
  sourceOwner : accOwner s src = splTokenProgId
  mintOwner : accOwner s mint = splTokenProgId
  destOwner : accOwner s dst = splTokenProgId
  sourceSize : s.readU64 (src + ABI.accDataLenOffset) = 165
  mintSize : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSize : s.readU64 (dst + ABI.accDataLenOffset) = 165
  sourceWritable : SplTokenSpecs.accCallerWritable s src = true
  destWritable : SplTokenSpecs.accCallerWritable s dst = true
  mintInitialized : s.mem (mint.dataPtr + 45) = 1
  mintDecimals : s.mem (mint.dataPtr + 44) = decimals
  sourceInitialized : s.mem (src.dataPtr + 108) = 1
  destInitialized : s.mem (dst.dataPtr + 108) = 1
  sourceMint : readPubkey s src.dataPtr = accKey s mint
  destMint : readPubkey s dst.dataPtr = accKey s mint
  sourceNonNative : s.readU32 (src.dataPtr + 109) = 0
  destNonNative : s.readU32 (dst.dataPtr + 109) = 0
  sourceAuthority : readPubkey s (src.dataPtr + 32) = accKey s auth
  noMatchingDelegate : s.readU32 (src.dataPtr + 72) ≠ 1 ∨
    readPubkey s (src.dataPtr + 76) ≠ accKey s auth
  distinct : accKey s src ≠ accKey s dst
  mintDistinct : accKey s mint ≠ accKey s dst
  srcMintDistinct : accKey s src ≠ accKey s mint
  authCanonical : (accKey s auth = accKey s src → auth = src) ∧
    (accKey s auth = accKey s dst → auth = dst) ∧ (accKey s auth = accKey s mint → auth = mint)
  balanceDisjoint : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8
  srcDstDisjoint : spansDisjoint src 253 dst 253
  srcMintDisjoint : spansDisjoint src 253 mint 170
  dstMintDisjoint : spansDisjoint dst 253 mint 170
  debit : amount.toNat ≤ (splBalance s src).toNat
  credit : (splBalance s dst).toNat + amount.toNat < 2 ^ 64
  baseline : TransferBaseline s
  directMode : ¬ s.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)
  callerSlots : ∀ a ∈ [src, mint, dst, auth], CallerAccount s a
  sourceSlotOk : AgaveAuto.CallerSlotConsistent s src true
  mintSlotOk : AgaveAuto.CallerSlotConsistent s mint false
  destSlotOk : AgaveAuto.CallerSlotConsistent s dst true
  authSlotOk : AgaveAuto.CallerSlotConsistent s auth false
  records : ∀ a ∈ [src, mint, dst, auth], ProgramRecordInfo s a
  sourcePlain : s.readU8 (src + ABI.accIsExecutableOffset) = 0
  destPlain : s.readU8 (dst + ABI.accIsExecutableOffset) = 0

/-- Lift canonical `TransferInputs` to `TransferInputsGeneral`. The key-separation fields follow
    from `canonical` plus the 165 vs 82 data lengths. The cross-slot disjointness against `mint`
    is an extra premise, because `canonical` never forbade two distinct keys in overlapping
    slots. -/
theorem TransferInputs.toGeneral {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (input : TransferInputs s token src mint dst auth amount decimals)
    (hSrcMintDisj : spansDisjoint src 253 mint 170)
    (hDstMintDisj : spansDisjoint dst 253 mint 170) :
    TransferInputsGeneral s token src mint dst auth amount decimals := by
  refine {
    callerSlots := input.callerSlots
    sourceSlotOk := input.sourceSlotOk
    mintSlotOk := input.mintSlotOk
    destSlotOk := input.destSlotOk
    authSlotOk := input.authSlotOk
    records := input.records
    sourcePlain := input.sourcePlain
    destPlain := input.destPlain
    handler := input.handler
    budget := input.budget
    tokenSpan := input.tokenSpan
    sourceSpan := input.sourceSpan
    mintSpan := input.mintSpan
    destSpan := input.destSpan
    authoritySpan := input.authoritySpan
    tokenKey := input.tokenKey
    sourceOwner := input.sourceOwner
    mintOwner := input.mintOwner
    destOwner := input.destOwner
    sourceSize := input.sourceSize
    mintSize := input.mintSize
    destSize := input.destSize
    sourceWritable := input.sourceWritable
    destWritable := input.destWritable
    mintInitialized := input.mintInitialized
    mintDecimals := input.mintDecimals
    sourceInitialized := input.sourceInitialized
    destInitialized := input.destInitialized
    sourceMint := input.sourceMint
    destMint := input.destMint
    sourceNonNative := input.sourceNonNative
    destNonNative := input.destNonNative
    sourceAuthority := input.sourceAuthority
    noMatchingDelegate := input.noMatchingDelegate
    distinct := input.distinct
    balanceDisjoint := input.balanceDisjoint
    srcDstDisjoint := input.srcDstDisjoint
    srcMintDisjoint := hSrcMintDisj
    dstMintDisjoint := hDstMintDisj
    debit := input.debit
    credit := input.credit
    baseline := input.baseline
    directMode := input.directMode
    mintDistinct := ?_
    srcMintDistinct := ?_
    authCanonical := ?_
  }
  · intro hEq
    have hViewEq := input.canonical mint (by simp) dst (by simp) hEq
    have hSizes := input.mintSize
    rw [hViewEq, input.destSize] at hSizes
    contradiction
  · intro hEq
    have hViewEq := input.canonical src (by simp) mint (by simp) hEq
    have hSizes := input.sourceSize
    rw [hViewEq, input.mintSize] at hSizes
    contradiction
  · exact ⟨fun h => input.canonical auth (by simp) src (by simp) h,
      fun h => input.canonical auth (by simp) dst (by simp) h,
      fun h => input.canonical auth (by simp) mint (by simp) h⟩

private theorem nonzeroPtr {p : Ptr} (h : 0 < p.toNat) : p ≠ 0 := by
  rintro rfl
  exact Nat.lt_irrefl 0 h

private theorem findPrivilege (mem : Ptr → UInt8) (key : Ptr) (infos : List CpiAccountInfo)
    (test : CpiAccountInfo → Bool)
    (present : ∃ info ∈ infos, info.keyPtr = key)
    (allowed : ∀ info ∈ infos, memEq32 mem info.keyPtr key = true → test info = true) :
    ((infos.find? fun info => memEq32 mem info.keyPtr key).map test).getD false = true := by
  induction infos with
  | nil => simp at present
  | cons info rest ih =>
    cases h : memEq32 mem info.keyPtr key with
    | true =>
      rw [List.find?_cons, h]
      exact allowed info List.mem_cons_self h
    | false =>
      rw [List.find?_cons, h]
      apply ih
      · obtain ⟨other, member, eq⟩ := present
        rcases List.mem_cons.mp member with rfl | tail
        · rw [eq, memEq32_self] at h
          contradiction
        · exact ⟨other, tail, eq⟩
      · exact fun other member => allowed other (List.mem_cons_of_mem _ member)

private theorem cpiSignedBySeedsLoop_congr_key {mem : Ptr → UInt8}
    {callerProgramId : List UInt8} {key1 key2 signersPtr : Ptr}
    (hKey : memReadBytes mem key1 32 = memReadBytes mem key2 32) :
    ∀ n,
      cpiSignedBySeedsLoop mem callerProgramId key1 signersPtr n =
        cpiSignedBySeedsLoop mem callerProgramId key2 signersPtr n
  | 0 => rfl
  | n + 1 => by
    simp [cpiSignedBySeedsLoop, hKey, cpiSignedBySeedsLoop_congr_key hKey n]

private theorem cpiSignedBySeeds_congr_key {mem : Ptr → UInt8} {callerProgramId : List UInt8}
    {key1 key2 signersPtr seedsLen : Ptr} (hKey : memEq32 mem key1 key2 = true) :
    cpiSignedBySeeds mem callerProgramId key1 signersPtr seedsLen =
      cpiSignedBySeeds mem callerProgramId key2 signersPtr seedsLen := by
  have hPub : memReadPubkey mem key1 = memReadPubkey mem key2 :=
    (memEq32_iff_memReadPubkey mem key1 key2).mp hKey
  have hBytes : memReadBytes mem key1 32 = memReadBytes mem key2 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, hPub]
  unfold cpiSignedBySeeds
  split
  · rfl
  · simp [cpiSignedBySeedsLoop_congr_key hBytes]

theorem balanceWriteAllowed {s : SvmState} {inv : CpiInvocation} {proposed : Ptr → UInt8}
    {i : CpiAccountInfo} {idx : Nat} {x : Ptr}
    (member : i ∈ cpiActiveInfos s.mem inv) (wr : cpiCalleeIsWritable s.mem inv idx i = true)
    (own : memEq32 s.mem i.ownerPtr inv.progKeyPtr = true) (size : i.dataLen = 165)
    (addr : (i.dataPtr + 64).toNat = i.dataPtr.toNat + 64) (within : inSpan (i.dataPtr + 64) 8 x) :
    cpiAddrWritable s.mem proposed inv x = true := by
  have lower := within.1
  have upper := within.2
  have width : (8 : UInt64).toNat = 8 := rfl
  have hNWLen : i.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [size]
    decide
  have hLenMax : i.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    rw [size]
    decide
  apply cpiAddrWritable_of_owned_data _ _ _ _ _ member
    (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ wr) own hNWLen hLenMax
  rw [size, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by omega)]
  change x.toNat - i.dataPtr.toNat < 165
  omega

/-- Pointwise lamports preservation on writable CPI infos preserves `cpiLamportsSumDedup`. -/
theorem cpiLamportsSumDedup_eq_of_pointwise {origMem prop : UInt64 → UInt8}
    {inv : CpiInvocation} (l : List CpiAccountInfo)
    (hLam : ∀ info ∈ l, cpiMetaAllowsWrite origMem inv info = true →
      memReadU64 prop info.lamportsPtr = memReadU64 origMem info.lamportsPtr) :
    cpiLamportsSumDedup origMem prop inv prop l =
      cpiLamportsSumDedup origMem prop inv origMem l := by
  induction l with
  | nil => rfl
  | cons info rest ih =>
    unfold cpiLamportsSumDedup
    cases hW : cpiMetaAllowsWrite origMem inv info
    · simp only [Bool.not_false, ↓reduceIte]
      exact ih (fun x hx hw => hLam x (List.mem_cons_of_mem _ hx) hw)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ih (fun x hx hw => hLam x (List.mem_cons_of_mem _ hx) hw)
      · rw [hLam info List.mem_cons_self hW,
          ih (fun x hx hw => hLam x (List.mem_cons_of_mem _ hx) hw)]

/-- A write to the two balances leaves the lamports of the source and of the destination, and so those of an authority
that is one of them. -/
private theorem cpiLamportsBalanced_of_transfer {pre : SvmState} {proposed : Ptr → UInt8}
    {inv : CpiInvocation} {src mint dst auth : AccountView}
    {si mi di ai : CpiAccountInfo}
    (hInfos : inv.infos = [si, mi, di, ai])
    (hMetas : decodeCpiMetas pre.mem inv.metasPtr inv.metasLen.toNat =
      [⟨src.keyPtr, true, false⟩, ⟨mint.keyPtr, false, false⟩,
       ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩])
    (outside : ∀ x, ¬ transferBalanceWrites src dst x → proposed x = pre.mem x)
    (srcSpan : inAccMem src 253) (dstSpan : inAccMem dst 253)
    (slots : spansDisjoint src 253 dst 253)
    (hSi : si.lamportsPtr = src + ABI.accLamportsOffset)
    (hDi : di.lamportsPtr = dst + ABI.accLamportsOffset)
    (hAi : ai.lamportsPtr = auth + ABI.accLamportsOffset)
    (hMiNeSrc : memEq32 pre.mem mi.keyPtr src.keyPtr = false)
    (hMiNeDst : memEq32 pre.mem mi.keyPtr dst.keyPtr = false)
    (hAiSrc : memEq32 pre.mem ai.keyPtr src.keyPtr = true → auth = src)
    (hAiDst : memEq32 pre.mem ai.keyPtr dst.keyPtr = true → auth = dst) :
    cpiLamportsBalanced pre.mem proposed inv = true := by
  have apart (a : AccountView) (ha : a = src ∨ a = dst) :
      memReadU64 proposed (a + ABI.accLamportsOffset) = memReadU64 pre.mem (a + ABI.accLamportsOffset) := by
    have hSpan : inAccMem a 253 := by
      rcases ha with rfl | rfl
      · exact srcSpan
      · exact dstSpan
    have h72 : (a + 72).toNat = a.toNat + 72 := u64_add_toNat_noWrap (b := 72) (by
      have := hSpan.2
      have width : (72 : UInt64).toNat = 72 := rfl
      omega)
    have hIn : inAccMem (a + 72) 8 := ⟨by
      have := hSpan.1
      omega, by
      have := hSpan.2
      omega⟩
    change memReadU64 proposed (a + 72) = memReadU64 pre.mem (a + 72)
    simp only [memReadU64_eq_readU64]
    refine readU64_eq_of_memEqRange (s1 := { pre with mem := proposed }) (s2 := pre) hIn.noWrap
      fun x hx => outside x fun h => ?_
    have h1 := hx.1
    have h2 := hx.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h253 : (253 : UInt64).toNat = 253 := rfl
    have hDisj := slots
    simp only [spansDisjoint] at hDisj
    rcases h with hs | hd
    · have := hs.1
      have := hs.2
      have : (src.dataPtr + 64).toNat = src.toNat + 152 := by
        have h88 : src.dataPtr.toNat = src.toNat + 88 :=
          u64_add_toNat_noWrap (b := 88) (by
            have := srcSpan.2
            have width : (88 : UInt64).toNat = 88 := rfl
            omega)
        have h64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 :=
          u64_add_toNat_noWrap (b := 64) (by
            have := srcSpan.2
            have width : (64 : UInt64).toNat = 64 := rfl
            omega)
        omega
      rcases ha with rfl | rfl <;> omega
    · have := hd.1
      have := hd.2
      have : (dst.dataPtr + 64).toNat = dst.toNat + 152 := by
        have h88 : dst.dataPtr.toNat = dst.toNat + 88 :=
          u64_add_toNat_noWrap (b := 88) (by
            have := dstSpan.2
            have width : (88 : UInt64).toNat = 88 := rfl
            omega)
        have h64 : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 :=
          u64_add_toNat_noWrap (b := 64) (by
            have := dstSpan.2
            have width : (64 : UInt64).toNat = 64 := rfl
            omega)
        omega
      rcases ha with rfl | rfl <;> omega
  refine beq_iff_eq.mpr (cpiLamportsSumDedup_eq_of_pointwise _ fun info hm hW => ?_).symm
  have hMem := cpiActiveInfos_mem hm
  rw [hInfos] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  unfold cpiMetaAllowsWrite at hW
  split at hW
  · cases hW
  rw [hMetas] at hW
  simp only [List.any_cons, List.any_nil, Bool.true_and, Bool.false_and, Bool.or_false,
    Bool.false_or, Bool.or_eq_true] at hW
  rcases hMem with rfl | rfl | rfl | rfl
  · rw [hSi]
    exact apart _ (.inl rfl)
  · rw [hMiNeSrc, hMiNeDst] at hW
    simp at hW
  · rw [hDi]
    exact apart _ (.inr rfl)
  · rw [hAi]
    rcases hW with hEq | hEq
    · exact apart _ (.inl (hAiSrc hEq))
    · exact apart _ (.inr (hAiDst hEq))

private theorem cpiDataLensValid_of_transfer {pre : SvmState} {proposed : Ptr → UInt8}
    {inv : CpiInvocation} {src mint dst auth : AccountView}
    {si mi di ai : CpiAccountInfo}
    (hInfos : inv.infos = [si, mi, di, ai])
    (hMetas : decodeCpiMetas pre.mem inv.metasPtr inv.metasLen.toNat =
      [⟨src.keyPtr, true, false⟩, ⟨mint.keyPtr, false, false⟩,
       ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩])
    (hSiLen : si.dataLen = 165) (hDiLen : di.dataLen = 165)
    (hSiSlot : memReadU64 pre.mem (si.lamportsPtr + 8) = 165)
    (hDiSlot : memReadU64 pre.mem (di.lamportsPtr + 8) = 165)
    (hMiSlot : mi.dataLen = memReadU64 pre.mem (mi.lamportsPtr + 8))
    (hAiSlot : ai.dataLen = memReadU64 pre.mem (ai.lamportsPtr + 8))
    (hSiInfo : memReadU64 proposed (si.infoPtr + 16) = 165)
    (hDiInfo : memReadU64 proposed (di.infoPtr + 16) = 165)
    (hSiSlotProp : memReadU64 proposed (si.lamportsPtr + 8) = 165)
    (hDiSlotProp : memReadU64 proposed (di.lamportsPtr + 8) = 165)
    (hMiNeSrc : memEq32 pre.mem mi.keyPtr src.keyPtr = false)
    (hMiNeDst : memEq32 pre.mem mi.keyPtr dst.keyPtr = false)
    (hAiInfo : memReadU64 proposed (ai.infoPtr + 16) = ai.dataLen)
    (hAiSrc : memEq32 pre.mem ai.keyPtr src.keyPtr = true →
      ai.dataLen = 165 ∧ memReadU64 pre.mem (ai.lamportsPtr + 8) = 165 ∧
        memReadU64 proposed (ai.lamportsPtr + 8) = 165)
    (hAiDst : memEq32 pre.mem ai.keyPtr dst.keyPtr = true →
      ai.dataLen = 165 ∧ memReadU64 pre.mem (ai.lamportsPtr + 8) = 165 ∧
        memReadU64 proposed (ai.lamportsPtr + 8) = 165) :
    cpiDataLensValid pre.mem proposed inv inv.infos = true := by
  have h165 : ((165 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN) ∧
      ((165 : UInt64).toNat ≤ (165 : UInt64).toNat + MAX_PERMITTED_DATA_INCREASE.toNat) := by
    simp only [MAX_ACCOUNT_DATA_LEN, MAX_PERMITTED_DATA_INCREASE]
    decide
  have hCheck (info : CpiAccountInfo)
      (hL : info.dataLen = 165)
      (hS0 : memReadU64 pre.mem (info.lamportsPtr + 8) = 165)
      (hI1 : memReadU64 proposed (info.infoPtr + 16) = 165)
      (hS1 : memReadU64 proposed (info.lamportsPtr + 8) = 165) :
      ((info.dataLen == memReadU64 pre.mem (info.lamportsPtr + 8) || cpiCallerMayResize pre.mem inv info) &&
       if !cpiMetaAllowsWrite pre.mem inv info then true
       else if !cpiGrowthOk inv info (memReadU64 proposed (info.infoPtr + 16)) then false
       else if !memEq32 pre.mem info.ownerPtr inv.progKeyPtr then
         cpiLensAgree pre.mem proposed info
       else
         let newInfoLen := memReadU64 proposed (info.infoPtr + 16)
         (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) &&
         cpiLensAgree pre.mem proposed info &&
         (newInfoLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
         (newInfoLen ≤ MAX_ACCOUNT_DATA_LEN)) = true := by
    have hGrow : cpiGrowthOk inv info (memReadU64 proposed (info.infoPtr + 16)) = true := by
      simp [cpiGrowthOk, hI1, hL]
    have hLen : (info.dataLen == memReadU64 pre.mem (info.lamportsPtr + 8)) = true := by
      rw [hL, hS0, beq_self_eq_true]
    have hAgree : cpiLensAgree pre.mem proposed info = true := by
      simp [cpiLensAgree, hI1, hS1]
    simp only [hLen, Bool.true_or, Bool.true_and, hGrow, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · exact hAgree
      · simp only [hL, hI1, hAgree, decide_eq_true_eq.mpr h165.1,
          decide_eq_true_eq.mpr h165.2, Bool.and_self]
  unfold cpiDataLensValid
  rw [hInfos, List.all_eq_true]
  intro info hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  · exact hCheck info hSiLen hSiSlot hSiInfo hSiSlotProp
  · have hNotW : cpiMetaAllowsWrite pre.mem inv info = false := by
      unfold cpiMetaAllowsWrite
      split
      · rfl
      · rw [hMetas]
        simp [hMiNeSrc, hMiNeDst]
    simp [hNotW, ← hMiSlot]
  · exact hCheck info hDiLen hDiSlot hDiInfo hDiSlotProp
  · by_cases hW : cpiMetaAllowsWrite pre.mem inv info = true
    · unfold cpiMetaAllowsWrite at hW
      split at hW
      · cases hW
      · rw [hMetas] at hW
        simp only [List.any_cons, List.any_nil, Bool.true_and, Bool.false_and, Bool.or_false,
          Bool.false_or, Bool.or_eq_true] at hW
        rcases hW with hEq | hEq
        · obtain ⟨hL, hS0, hS1⟩ := hAiSrc hEq
          exact hCheck info hL hS0 (hAiInfo.trans hL) hS1
        · obtain ⟨hL, hS0, hS1⟩ := hAiDst hEq
          exact hCheck info hL hS0 (hAiInfo.trans hL) hS1
    · have hWf : cpiMetaAllowsWrite pre.mem inv info = false := Bool.eq_false_iff.mpr hW
      simp [hWf, ← hAiSlot]

private theorem readBalanceOfMemory {t : SvmState} {proposed : Ptr → UInt8}
    {a : AccountView} {v : UInt64} (frame : ∀ x, t.mem x = proposed x)
    (fit : (a.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (read : memReadU64 proposed (a.dataPtr + 64) = v) : splBalance t a = v := by
  change t.readU64 (a.dataPtr + 64) = v
  exact (readU64_eq_of_memEqRange (s2 := { t with mem := proposed }) fit (fun x _ => frame x)).trans read

private theorem memEqRangeBool_congr_right (m0 m1 m2 : UInt64 → UInt8) (base : UInt64) (n : Nat)
    (hBound : base.toNat + n < 2 ^ 64)
    (hEq : ∀ x : UInt64, base.toNat ≤ x.toNat → x.toNat < base.toNat + n → m1 x = m2 x) :
    memEqRangeBool m0 m1 base n = memEqRangeBool m0 m2 base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold memEqRangeBool
    have h0 : m1 base = m2 base := hEq base (Nat.le_refl _) (by omega)
    have h1 : (base + 1).toNat = base.toNat + 1 := u64_add_toNat_noWrap (b := 1) (by
      have hOne : (1 : UInt64).toNat = 1 := rfl
      omega)
    have hRec := ih (base + 1) (by omega) (fun x hlo hhi => hEq x (by omega) (by omega))
    rw [h0, hRec]

private theorem memZeroBool_congr (m1 m2 : UInt64 → UInt8) (base : UInt64) (n : Nat)
    (hBound : base.toNat + n < 2 ^ 64)
    (hEq : ∀ x : UInt64, base.toNat ≤ x.toNat → x.toNat < base.toNat + n → m1 x = m2 x) :
    memZeroBool m1 base n = memZeroBool m2 base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold memZeroBool
    have h0 : m1 base = m2 base := hEq base (Nat.le_refl _) (by omega)
    have h1 : (base + 1).toNat = base.toNat + 1 := u64_add_toNat_noWrap (b := 1) (by
      have hOne : (1 : UInt64).toNat = 1 := rfl
      omega)
    rw [h0, ih (base + 1) (by omega) (fun x hlo hhi => hEq x (by omega) (by omega))]

private theorem cpiDirectDiffValid_congr_curMem (baseMem m1 m2 : UInt64 → UInt8)
    (progId : List UInt8) (slots : List (UInt64 × Bool))
    (hAbove : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → m1 x = m2 x)
    (hSlots : ∀ slot ∈ slots, STACK_MEM_HI.toNat ≤ slot.1.toNat ∧
      slot.1.toNat + 88 + (memReadU64 baseMem (slot.1 + 80)).toNat < 2 ^ 64) :
    cpiDirectDiffValid baseMem m1 progId slots =
      cpiDirectDiffValid baseMem m2 progId slots := by
  unfold cpiDirectDiffValid
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.all_cons]
    have ⟨hLo, hNW⟩ := hSlots slot List.mem_cons_self
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h72n : (72 : UInt64).toNat = 72 := rfl
    have h80n : (80 : UInt64).toNat = 80 := rfl
    have h88n : (88 : UInt64).toNat = 88 := rfl
    have h40 : (slot.1 + 40).toNat = slot.1.toNat + 40 := u64_add_toNat_noWrap (by omega)
    have h72 : (slot.1 + 72).toNat = slot.1.toNat + 72 := u64_add_toNat_noWrap (by omega)
    have h80 : (slot.1 + 80).toNat = slot.1.toNat + 80 := u64_add_toNat_noWrap (by omega)
    have h88 : (slot.1 + 88).toNat = slot.1.toNat + 88 := u64_add_toNat_noWrap (by omega)
    have hLam : memReadU64 m1 (slot.1 + 72) = memReadU64 m2 (slot.1 + 72) := by
      rw [memReadU64_eq_readU64 { SvmState.empty with mem := m1 },
        memReadU64_eq_readU64 { SvmState.empty with mem := m2 }]
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hAbove x (by
        unfold inSpan at hx
        omega))
    have hLen : memReadU64 m1 (slot.1 + 80) = memReadU64 m2 (slot.1 + 80) := by
      rw [memReadU64_eq_readU64 { SvmState.empty with mem := m1 },
        memReadU64_eq_readU64 { SvmState.empty with mem := m2 }]
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hAbove x (by
        unfold inSpan at hx
        omega))
    have hOwn : memEqRangeBool baseMem m1 (slot.1 + 40) 32 =
        memEqRangeBool baseMem m2 (slot.1 + 40) 32 :=
      memEqRangeBool_congr_right baseMem m1 m2 (slot.1 + 40) 32 (by omega)
        (fun x hlo _ => hAbove x (by omega))
    have hData : memEqRangeBool baseMem m1 (slot.1 + 88) (memReadU64 baseMem (slot.1 + 80)).toNat =
        memEqRangeBool baseMem m2 (slot.1 + 88) (memReadU64 baseMem (slot.1 + 80)).toNat :=
      memEqRangeBool_congr_right baseMem m1 m2 (slot.1 + 88)
        (memReadU64 baseMem (slot.1 + 80)).toNat (by omega) (fun x hlo _ => hAbove x (by omega))
    have hZero (n : Nat) :
        (decide ((slot.1 + 88).toNat + n < 2 ^ 64) && memZeroBool m1 (slot.1 + 88) n) =
          (decide ((slot.1 + 88).toNat + n < 2 ^ 64) && memZeroBool m2 (slot.1 + 88) n) := by
      by_cases fits : (slot.1 + 88).toNat + n < 2 ^ 64
      · rw [memZeroBool_congr m1 m2 (slot.1 + 88) n fits (fun x hlo _ => hAbove x (by omega))]
      · simp only [fits, decide_false, Bool.false_and]
    rw [hLam, hLen, hOwn, hData, hZero, ih (fun s hs => hSlots s (List.mem_cons_of_mem _ hs))]

private theorem transfer_priv_ok {s pre : SvmState} {inv : CpiInvocation}
    {src mint dst auth : AccountView} {si mi di ai ai' : CpiAccountInfo}
    (hSeeds : cpiSignerSeedsValid pre.mem inv = true)
    (hGuard : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false)
    (hMLenNz : (inv.metasLen == 0) = false)
    (hFlags : cpiMetaFlagsValid pre.mem inv.metasPtr inv.metasLen.toNat = true)
    (hMetas : decodeCpiMetas pre.mem inv.metasPtr inv.metasLen.toNat =
      [⟨src.keyPtr, true, false⟩, ⟨mint.keyPtr, false, false⟩,
        ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩])
    (_hInfos : inv.infos = [si, mi, di, ai])
    (hSlots : inv.callerSlots = s.callerSlots)
    (hAgree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
    (hSrcFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr src.keyPtr) = some si)
    (hMintFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr mint.keyPtr) = some mi)
    (hDstFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr dst.keyPtr) = some di)
    (hAuthFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr) = some ai')
    (hSw : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem si).2 = true)
    (hDw : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem di).2 = true)
    (hAuthPriv : ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem ai').1 ||
      cpiSignedBySeeds pre.mem inv.callerProgramId ai'.keyPtr inv.seedsPtr inv.seedsLen) = true)
    (hSrcOk : AgaveAuto.CallerSlotConsistent s src true)
    (hMintOk : AgaveAuto.CallerSlotConsistent s mint false)
    (hDstOk : AgaveAuto.CallerSlotConsistent s dst true)
    (hAuthOk : AgaveAuto.CallerSlotConsistent s auth false)
    (hSiKey : si.keyPtr = src.keyPtr) (hSiLam : si.lamportsPtr = src + ABI.accLamportsOffset)
    (hMiKey : mi.keyPtr = mint.keyPtr) (hMiLam : mi.lamportsPtr = mint + ABI.accLamportsOffset)
    (hDiKey : di.keyPtr = dst.keyPtr) (hDiLam : di.lamportsPtr = dst + ABI.accLamportsOffset)
    (_hAiKey : ai'.keyPtr = auth.keyPtr)
    (hAiLam : ∀ (cs : CpiCallerSlot), cpiCallerSlotLookup pre.mem inv auth.keyPtr = some cs →
      cs.info.keyPtr = auth.keyPtr →
      ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem cs.info).1 ||
        cpiSignedBySeeds pre.mem inv.callerProgramId auth.keyPtr inv.seedsPtr inv.seedsLen) = true) :
    cpiPrivilegesValid pre.mem inv = true := by
  unfold cpiPrivilegesValid
  simp only [hSeeds, Bool.not_true, hGuard, Bool.false_eq_true, ↓reduceIte, hMLenNz, hFlags,
    hMetas, List.all_cons, List.all_nil, Bool.and_true]
  cases hEmp : inv.callerSlots.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have mS := hSrcOk.to_match hAgree hSlots hSiKey hSiLam
    have mM := hMintOk.to_match hAgree hSlots hMiKey hMiLam
    have mD := hDstOk.to_match hAgree hSlots hDiKey hDiLam
    have hNotEmp : inv.callerSlots ≠ [] := by
      intro h
      rw [h] at hEmp
      cases hEmp
    rcases mS with h | ⟨csS, hLookupS, -, hPrivS⟩
    · exact absurd h hNotEmp
    rcases mM with h | ⟨csM, hLookupM, _, _⟩
    · exact absurd h hNotEmp
    rcases mD with h | ⟨csD, hLookupD, -, hPrivD⟩
    · exact absurd h hNotEmp
    rcases hAuthOk with hEmpA | ⟨csA, hFindA, _, hCsAKey, _, _, hBytes⟩
    · exact absurd (hSlots.trans hEmpA) hNotEmp
    have hLookupA : cpiCallerSlotLookup pre.mem inv auth.keyPtr = some csA := by
      unfold cpiCallerSlotLookup
      rw [hSlots, hBytes pre.mem hAgree]
      exact hFindA
    simp only [hLookupS, hLookupM, hLookupD, hLookupA]
    have hInfoS : (inv.infos.find? fun info => memEq32 pre.mem info.keyPtr src.keyPtr).isSome = true := by
      rw [hSrcFind]
      rfl
    have hInfoM : (inv.infos.find? fun info => memEq32 pre.mem info.keyPtr mint.keyPtr).isSome = true := by
      rw [hMintFind]
      rfl
    have hInfoD : (inv.infos.find? fun info => memEq32 pre.mem info.keyPtr dst.keyPtr).isSome = true := by
      rw [hDstFind]
      rfl
    have hInfoA : (inv.infos.find? fun info => memEq32 pre.mem info.keyPtr auth.keyPtr).isSome = true := by
      rw [hAuthFind]
      rfl
    have hCSw : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem csS.info).2 = true := by
      rw [← hPrivS]
      exact hSw
    have hCDw : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem csD.info).2 = true := by
      rw [← hPrivD]
      exact hDw
    have hCSa := hAiLam csA hLookupA hCsAKey
    simp only [hInfoS, hInfoM, hInfoD, hInfoA, Bool.or_true, Bool.false_or,
      Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_true]
    simp [hCSw, hCDw, hCSa]
  · simp only [↓reduceIte, hSrcFind, hMintFind, hDstFind, hAuthFind, Bool.false_or,
      Bool.not_false, Bool.true_or, Bool.and_true, hSw, hDw, hAuthPriv]

private theorem transferInvoke {s st : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8} {signers : Ptr}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom st 345)
    (prior : MemStackOr s st (fun _ => False))
    (hc : st.cpiHandler = s.cpiHandler) (budget : st.txDataAllocated = s.txDataAllocated)
    (privEq : st.callerSlotPrivileges = s.callerSlotPrivileges)
    (caller : st.callerProgramId = s.callerProgramId)
    (hBase : st.cpiBaselineMem = s.cpiBaselineMem)
    (hSlots : st.cpiBaselineSlots = s.cpiBaselineSlots)
    (hLinked : st.linkedCalleeProgs = s.linkedCalleeProgs)
    (hOrig : st.callerSlots = s.callerSlots)
    (sign : ∀ (pre : SvmState),
      (∀ x, ¬ inSpanNat (st.stackSp - 344) 344 x → pre.mem x = st.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x) →
      pre.callerProgramId = st.callerProgramId →
      (if signers == 0 then SplTokenSpecs.accCallerSigner s auth
       else cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers 1) = true) :
    TxExecution (transferBalanceWrites src dst)
      (transferCheckedBuffer token src mint dst auth amount dec fun b infos => do
        let rc ← sysInvokeSignedC b infos 4 signers (if signers == 0 then 0 else 1)
        SolanaM.require (rc == 0) rc) st (fun _ t =>
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount) := by
  let buf := st.stackSp - 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  have hStackHi : STACK_MEM_HI.toNat = 0x20003FFF8 := by decide
  have lo := room.1
  have hi := room.2
  have natBuf : buf.toNat = st.stackSp.toNat - 344 := by
    exact u64_sub_toNat_noWrap (by
      change 344 ≤ st.stackSp.toNat
      omega)
  have bufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  have metaN : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have infoN : infos.toNat = buf.toNat + 104 := offsetNat buf 104 104 rfl (by omega)
  have sourceH := input.sourceSpan
  have mintH := input.mintSpan
  have destH := input.destSpan
  have authH := input.authoritySpan
  have hdr : ∀ a ∈ [src, mint, dst, auth], inAccMem a 88 := by
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact sourceH.mono (by decide)
    · exact mintH.mono (by decide)
    · exact destH.mono (by decide)
    · exact authH
  have plainNow (a : AccountView) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (fit : a.toNat + 88 < 2 ^ 64)
      (byte : s.readU8 (a + ABI.accIsExecutableOffset) = 0) : st.readU8 (a + ABI.accIsExecutableOffset) = 0 := by
    have at_ : (a + ABI.accIsExecutableOffset).toNat = a.toNat + 3 := offsetNat a _ 3 rfl (by omega)
    exact (prior _ fun w => w.elim (Nat.not_lt.mpr (by omega)) id).trans byte
  obtain ⟨pre, runBuf, stackPre, slotPre, timePre, epochPre, handPre, pidPre, usagePre, privPre,
      preBase, preSlots, preLinked, preOrig,
      ixKey, ixMetas, ixCount, ixData, ixLen, opcode, amt, decimals, metaList, infoList,
      metaFlags, bufFrame⟩ :=
    writeTransferCheckedBuf_spec st token src mint dst auth amount dec (by omega) hi
      (stackHi_le_of_accLo sourceH.1)
      (by
        have h := sourceH.2
        omega)
      (stackHi_le_of_accLo mintH.1)
      (by
        have h := mintH.2
        omega)
      (stackHi_le_of_accLo destH.1)
      (by
        have h := destH.2
        omega)
      (stackHi_le_of_accLo authH.1) authH.2 (plainNow src sourceH.1 (by have := sourceH.2; omega) input.sourcePlain)
      (plainNow dst destH.1 (by have := destH.2; omega) input.destPlain)
  have above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x := fun x hx =>
    (bufFrame x fun h => by
      have upper : x.toNat < buf.toNat + 344 := h.2
      omega).trans
      (prior x fun h => h.elim (Nat.not_lt.mpr hx) id)
  let count : UInt64 := if signers == 0 then 0 else 1
  let inv := decodeCpiInvocation pre.mem buf infos 4 signers count
    pre.callerProgramId pre.txDataAllocated pre.callerSlotPrivileges
    pre.slot pre.epochStartTimestamp pre.epoch pre.leaderScheduleEpoch pre.unixTimestamp pre.rent
    pre.callerSlots
  have invKey : inv.progKeyPtr = token.keyPtr := ixKey
  have invData : inv.dataPtr = data := ixData
  have invLen : inv.dataLen = 10 := ixLen
  have invMetas : inv.metasPtr = metas := ixMetas
  have invCount : inv.metasLen = 4 := ixCount
  have actualMetas : decodeCpiMetas pre.mem inv.metasPtr inv.metasLen.toNat =
      [⟨src.keyPtr, true, false⟩, ⟨mint.keyPtr, false, false⟩,
        ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩] := by
    rw [invMetas, invCount]
    exact metaList
  have sameHdr (a : AccountView) (h : inAccMem a 88) :
      st.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
      st.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) ∧
      st.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) :=
    accountHeaderAbove (fun x hx => prior x (fun h => h.elim (Nat.not_lt.mpr hx) id)) (stackHi_le_of_accLo h.1) h.2
  have sameInfo (p a : Ptr) (h : inAccMem a 88) : expectedCpiInfo st p a = expectedCpiInfo s p a := by
    obtain ⟨len, sig, wr⟩ := sameHdr a h
    simp only [expectedCpiInfo, len, sig, wr]
  let si := expectedCpiInfo s infos src
  let mi := expectedCpiInfo s (infos + 56) mint
  let di := expectedCpiInfo s (infos + 112) dst
  let ai := expectedCpiInfo s (infos + 168) auth
  have siSize : si.dataLen = 165 := input.sourceSize
  have miSize : mi.dataLen = 82 := input.mintSize
  have diSize : di.dataLen = 165 := input.destSize
  have prePriv : pre.callerSlotPrivileges = s.callerSlotPrivileges := privPre.trans privEq
  have sw : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem si).2 = true := by
    change (cpiCallerPrivileges pre.callerSlotPrivileges pre.mem si).2 = true
    have hSNW := sourceH.2
    rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := src)
      rfl (stackHi_le_of_accLo sourceH.1) (by omega) above]
    exact input.sourceWritable
  have dw : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem di).2 = true := by
    change (cpiCallerPrivileges pre.callerSlotPrivileges pre.mem di).2 = true
    have hDNW := destH.2
    rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := dst)
      rfl (stackHi_le_of_accLo destH.1) (by omega) above]
    exact input.destWritable
  have actualInfos : inv.infos = [si, mi, di, ai] := by
    change decodeCpiInfos pre.mem infos 4 = _
    rw [infoList]
    change [expectedCpiInfo st infos src, expectedCpiInfo st (infos + 56) mint,
      expectedCpiInfo st (infos + 56 + 56) dst, expectedCpiInfo st (infos + 56 + 56 + 56) auth] = _
    simp only [sameInfo _ _ (sourceH.mono (by decide : 88 ≤ 253)),
      sameInfo _ _ (mintH.mono (by decide : 88 ≤ 170)), sameInfo _ _ (destH.mono (by decide : 88 ≤ 253)),
      sameInfo _ _ authH, si, mi, di, ai, u64_add_assoc, UInt64.reduceAdd]
  have pk (p : Ptr) (h : inAccMem p 32) : readPubkey pre p = readPubkey s p :=
    readPubkey_of_eqHi above (stackHi_le_of_accLo h.1) h.noWrap
  have sameKey (a : AccountView) (h : inAccMem a 88) : readPubkey pre a.keyPtr = accKey s a :=
    pk _ (inAccMem_hdr_key h)
  have keyEq (a b : AccountView) (ha : inAccMem a 88) (hb : inAccMem b 88) :
      memEq32 pre.mem a.keyPtr b.keyPtr = true ↔ accKey s a = accKey s b := by
    rw [memEq32_iff_readPubkey, sameKey a ha, sameKey b hb]
  have srcDst : memEq32 pre.mem src.keyPtr dst.keyPtr = false :=
    Bool.eq_false_iff.mpr fun e => input.distinct ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp e)
  have mintDst : memEq32 pre.mem mint.keyPtr dst.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := input.canonical mint (by simp) dst (by simp)
      ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp h)
    have size := input.mintSize
    rw [eq, input.destSize] at size
    contradiction
  have authOk :
      (SplTokenSpecs.accCallerSigner s auth ||
        cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers count) = true := by
    have hS := sign pre bufFrame above pidPre
    by_cases hs : signers = 0
    · simp only [hs, beq_self_eq_true, ↓reduceIte] at hS
      simp [hS]
    · have hNz : (signers == 0) = false := beq_false_of_ne hs
      simp only [hNz, Bool.false_eq_true, ↓reduceIte] at hS
      change (SplTokenSpecs.accCallerSigner s auth ||
        cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers
          (if signers == 0 then 0 else 1)) = true
      simp [hNz, hS]
  have metaPtr : metas ≠ 0 := nonzeroPtr (by omega)
  have noMeta : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    simp [invCount, invMetas, metaPtr]
  have w0 : cpiCalleeIsWritable pre.mem inv 0 si = true := by
    unfold cpiCalleeIsWritable
    rw [sw]
    simp only [Bool.not_true, Bool.false_or, noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas,
      si, expectedCpiInfo, List.getElem?_cons_zero, List.any_cons, Bool.true_and, memEq32_self,
      Bool.true_or]
  have w2 : cpiCalleeIsWritable pre.mem inv 2 di = true := by
    unfold cpiCalleeIsWritable
    rw [dw]
    simp only [Bool.not_true, Bool.false_or, noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas,
      di, expectedCpiInfo, List.getElem?_cons_succ, List.getElem?_cons_zero, List.any_cons,
      Bool.true_and, memEq32_self, Bool.true_or, Bool.or_true]
  have s3 : cpiCalleeIsSigner pre.mem inv 3 ai = true := by
    unfold cpiCalleeIsSigner
    simp only [noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ai, expectedCpiInfo, memEq32_self, List.any_cons, Bool.true_and,
      Bool.true_or, Bool.or_true, Bool.and_true]
    change ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem ai).1 ||
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers count) = true
    have hANW := authH.2
    rw [show inv.callerSlotPrivileges = s.callerSlotPrivileges from prePriv,
      SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := auth)
        rfl (stackHi_le_of_accLo authH.1) (by omega) above]
    exact authOk
  have hSeedsValid : cpiSignerSeedsValid pre.mem inv = true := by
    by_cases hs : signers = 0
    · apply cpiSignerSeedsValid_of_zero
      change (if signers == 0 then (0 : UInt64) else 1) = 0
      simp [hs]
    · have hNz : (signers == 0) = false := beq_false_of_ne hs
      have hS := sign pre bufFrame above pidPre
      simp only [hNz, Bool.false_eq_true, ↓reduceIte] at hS
      refine cpiSignerSeedsValid_of_signedOne pre.mem inv auth.keyPtr ?_ ?_
      · change (if signers == 0 then (0 : UInt64) else 1) = 1
        simp [hNz]
      · change cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers
          (if signers == 0 then 0 else 1) = true
        simp [hNz, hS]
  have authFind : (([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr).map
      (fun i => (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem i).1 ||
        cpiSignedBySeeds pre.mem pre.callerProgramId i.keyPtr signers count)).getD false = true := by
    apply findPrivilege
    · exact ⟨ai, by simp, rfl⟩
    intro info mem eq
    have matchAuth (a : AccountView) (p : Ptr) (ha : a ∈ [src, mint, dst, auth])
        (e : memEq32 pre.mem a.keyPtr auth.keyPtr = true) :
        ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem (expectedCpiInfo s p a)).1 ||
          cpiSignedBySeeds pre.mem pre.callerProgramId a.keyPtr signers count) = true := by
      have same := input.canonical a ha auth (by simp) ((keyEq _ _ (hdr _ ha) authH).mp e)
      subst a
      change ((cpiCallerPrivileges pre.callerSlotPrivileges pre.mem
        (expectedCpiInfo s p auth)).1 || _) = true
      have hANW := authH.2
      rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := auth)
        rfl (stackHi_le_of_accLo authH.1) (by omega) above]
      exact authOk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact matchAuth src _ (by simp) eq
    · exact matchAuth mint _ (by simp) eq
    · exact matchAuth dst _ (by simp) eq
    · exact matchAuth auth _ (by simp) eq
  have srcMint : memEq32 pre.mem src.keyPtr mint.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := input.canonical src (by simp) mint (by simp)
      ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp h)
    have size := input.sourceSize
    rw [eq, input.mintSize] at size
    contradiction
  have hSrcFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr src.keyPtr) = some si := by
    rw [actualInfos]
    simp [show si.keyPtr = src.keyPtr from rfl, memEq32_self]
  have hMintFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr mint.keyPtr) = some mi := by
    rw [actualInfos]
    simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
      srcMint, memEq32_self]
  have hDstFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr dst.keyPtr) = some di := by
    rw [actualInfos]
    simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
      show di.keyPtr = dst.keyPtr from rfl, memEq32_self, srcDst, mintDst]
  have hAuthInfoRes : ∃ ai',
      (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr) = some ai' ∧
      ai'.keyPtr = auth.keyPtr ∧
      ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem ai').1 ||
        cpiSignedBySeeds pre.mem inv.callerProgramId ai'.keyPtr inv.seedsPtr inv.seedsLen) = true := by
    rw [actualInfos]
    cases hEqS : memEq32 pre.mem src.keyPtr auth.keyPtr
    · cases hEqM : memEq32 pre.mem mint.keyPtr auth.keyPtr
      · cases hEqD : memEq32 pre.mem dst.keyPtr auth.keyPtr
        · refine ⟨ai, by simp [si, mi, di, ai, expectedCpiInfo, hEqS, hEqM, hEqD, memEq32_self], rfl, ?_⟩
          have hANW := authH.2
          change ((cpiCallerPrivileges pre.callerSlotPrivileges pre.mem ai).1 ||
            cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers count) = true
          rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := auth)
            rfl (stackHi_le_of_accLo authH.1) (by omega) above]
          exact authOk
        · have same := input.canonical dst (by simp) auth (by simp) ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqD)
          subst same
          refine ⟨di, by simp [si, mi, di, expectedCpiInfo, hEqS, hEqM, hEqD], rfl, ?_⟩
          have hANW := authH.2
          change ((cpiCallerPrivileges pre.callerSlotPrivileges pre.mem di).1 ||
            cpiSignedBySeeds pre.mem pre.callerProgramId dst.keyPtr signers count) = true
          rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := dst)
            rfl (stackHi_le_of_accLo authH.1) (by omega) above]
          exact authOk
      · have same := input.canonical mint (by simp) auth (by simp) ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqM)
        subst same
        refine ⟨mi, by simp [si, mi, expectedCpiInfo, hEqS, hEqM], rfl, ?_⟩
        have hANW := authH.2
        change ((cpiCallerPrivileges pre.callerSlotPrivileges pre.mem mi).1 ||
          cpiSignedBySeeds pre.mem pre.callerProgramId mint.keyPtr signers count) = true
        rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := mint)
          rfl (stackHi_le_of_accLo authH.1) (by omega) above]
        exact authOk
    · have same := input.canonical src (by simp) auth (by simp) ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqS)
      subst same
      refine ⟨si, by simp [si, expectedCpiInfo, hEqS], rfl, ?_⟩
      have hANW := authH.2
      change ((cpiCallerPrivileges pre.callerSlotPrivileges pre.mem si).1 ||
        cpiSignedBySeeds pre.mem pre.callerProgramId src.keyPtr signers count) = true
      rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := src)
        rfl (stackHi_le_of_accLo authH.1) (by omega) above]
      exact authOk
  obtain ⟨ai0, hAuthFind0, hAi0Key, hAi0Priv⟩ := hAuthInfoRes
  have priv : cpiPrivilegesValid pre.mem inv = true := by
    have guard : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
      simp [invCount, invMetas, metaPtr]
    have hMLenNz : (inv.metasLen == 0) = false := by
      rw [invCount]
      decide
    have hInvFlags : cpiMetaFlagsValid pre.mem inv.metasPtr inv.metasLen.toNat = true := by
      rw [invMetas, invCount]
      exact metaFlags
    refine transfer_priv_ok hSeedsValid guard hMLenNz hInvFlags actualMetas actualInfos
      (by simp [inv, decodeCpiInvocation, preOrig, hOrig]) above
      hSrcFind hMintFind hDstFind hAuthFind0 sw dw hAi0Priv
      input.sourceSlotOk input.mintSlotOk input.destSlotOk input.authSlotOk
      rfl rfl rfl rfl rfl rfl hAi0Key (fun cs hLookupCs hCsKey => ?_)
    have hANW := authH.2
    have hCpiCs : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem cs.info).1 =
        (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem ai).1 := by
      have hLookupCs' : s.callerSlots.find? (fun c => c.key == memReadBytes pre.mem auth.keyPtr 32) =
          some cs := by
        simpa [cpiCallerSlotLookup, inv, decodeCpiInvocation, preOrig, hOrig] using hLookupCs
      rcases input.authSlotOk with hEmp | ⟨csA, hFindA, _, _, hCsALam, _, hBytes⟩
      · rw [hEmp] at hLookupCs'
        cases hLookupCs'
      · have hEqCs : csA = cs := by
          rw [hBytes pre.mem above, hFindA] at hLookupCs'
          exact Option.some.inj hLookupCs'
        subst hEqCs
        unfold cpiCallerPrivileges
        rw [hCsALam]
        rfl
    rw [hCpiCs]
    change ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem ai).1 ||
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers count) = true
    rw [show inv.callerSlotPrivileges = s.callerSlotPrivileges from prePriv,
      SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := auth)
        rfl (stackHi_le_of_accLo authH.1) (by omega) above]
    exact authOk
  have own (a : AccountView) (h : inAccMem a 88) (owner : accOwner s a = splTokenProgId) :
      memEq32 pre.mem a.ownerPtr inv.progKeyPtr = true := by
    rw [invKey, memEq32_iff_readPubkey, pk _ (inAccMem_hdr_owner h), sameKey _ input.tokenSpan]
    exact owner.trans input.tokenKey.symm
  have sourceOwn := own src (hdr _ (by simp)) input.sourceOwner
  have destOwn := own dst (hdr _ (by simp)) input.destOwner
  have sourceField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 165) : inAccMem (src.dataPtr + off) w :=
    inAccMem_data_field sourceH fit
  have destField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 165) : inAccMem (dst.dataPtr + off) w :=
    inAccMem_data_field destH fit
  have mintField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 82) : inAccMem (mint.dataPtr + off) w :=
    inAccMem_data_field mintH fit
  have sb := sourceField 64 8 (by decide)
  have db := destField 64 8 (by decide)
  have read32 (p : Ptr) (h : inAccMem p 4) : memReadU32 pre.mem p = s.readU32 p := by
    rw [memReadU32_eq_readU32, readU32_of_eqHi above (stackHi_le_of_accLo h.1) h.noWrap]
  have read64 (p : Ptr) (h : inAccMem p 8) : memReadU64 pre.mem p = s.readU64 p := by
    rw [memReadU64_eq_readU64, readU64_of_eqHi above (stackHi_le_of_accLo h.1) h.noWrap]
  have sourceBal : memReadU64 pre.mem (src.dataPtr + 64) = splBalance s src := read64 _ sb
  have destBal : memReadU64 pre.mem (dst.dataPtr + 64) = splBalance s dst := read64 _ db
  have hAuthRes : ∃ ai',
      ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr) = some ai' ∧
      ai'.keyPtr = auth.keyPtr ∧ cpiCalleeIsSigner pre.mem inv 3 ai' = true := by
    have mkSigner (a : AccountView) (p : Ptr) (ha : a ∈ [src, mint, dst, auth])
        (e : memEq32 pre.mem a.keyPtr auth.keyPtr = true) :
        a.keyPtr = auth.keyPtr ∧ cpiCalleeIsSigner pre.mem inv 3 (expectedCpiInfo s p a) = true := by
      have same := input.canonical a ha auth (by simp) ((keyEq _ _ (hdr _ ha) authH).mp e)
      subst a
      refine ⟨rfl, ?_⟩
      unfold cpiCalleeIsSigner
      simp only [noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas, List.getElem?_cons_succ,
        List.getElem?_cons_zero, expectedCpiInfo, memEq32_self, List.any_cons, Bool.true_and,
        Bool.true_or, Bool.or_true, Bool.and_true]
      change ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem
        (expectedCpiInfo s p auth)).1 ||
        cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers count) = true
      have hANW := authH.2
      rw [show inv.callerSlotPrivileges = s.callerSlotPrivileges from prePriv,
        SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := auth)
          rfl (stackHi_le_of_accLo authH.1) (by omega) above]
      exact authOk
    cases hEqS : memEq32 pre.mem src.keyPtr auth.keyPtr
    · cases hEqM : memEq32 pre.mem mint.keyPtr auth.keyPtr
      · cases hEqD : memEq32 pre.mem dst.keyPtr auth.keyPtr
        · exact ⟨ai, by simp [si, mi, di, ai, expectedCpiInfo, hEqS, hEqM, hEqD, memEq32_self], rfl, s3⟩
        · have ⟨hk, hs⟩ := mkSigner dst (infos + 112) (by simp) hEqD
          exact ⟨di, by simp [si, mi, di, expectedCpiInfo, hEqS, hEqM, hEqD], hk, hs⟩
      · have ⟨hk, hs⟩ := mkSigner mint (infos + 56) (by simp) hEqM
        exact ⟨mi, by simp [si, mi, expectedCpiInfo, hEqS, hEqM], hk, hs⟩
    · have ⟨hk, hs⟩ := mkSigner src infos (by simp) hEqS
      exact ⟨si, by simp [si, expectedCpiInfo, hEqS], hk, hs⟩
  rcases hAuthRes with ⟨ai', hAuthFind, hAiKey, hAiSigner⟩
  have slotsEq : inv.callerSlots = s.callerSlots := by
    simp [inv, decodeCpiInvocation, preOrig, hOrig]
  have keys (a : AccountView) (ha : a ∈ [src, mint, dst, auth]) :
      memReadBytes pre.mem a.keyPtr 32 = memReadBytes s.mem a.keyPtr 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, pk _ (inAccMem_hdr_key (hdr a ha))]
  have recSrc : s.callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes pre.mem src.keyPtr 32) = none :=
    (input.records src (by simp)).own.noProgramRecord input.sourcePlain (keys src (by simp))
  have recDst : s.callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes pre.mem dst.keyPtr 32) = none :=
    (input.records dst (by simp)).own.noProgramRecord input.destPlain (keys dst (by simp))
  have hSrcNo : cpiNoProgramRecord pre.mem inv.callerSlots si.keyPtr := by rw [slotsEq]; exact recSrc
  have hDstNo : cpiNoProgramRecord pre.mem inv.callerSlots di.keyPtr := by rw [slotsEq]; exact recDst
  have hMintFound : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr mint.keyPtr) = some mi := by
    simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
      show memEq32 pre.mem src.keyPtr mint.keyPtr = false from srcMint, memEq32_self]
  obtain ⟨ar, authTaken, step3⟩ := resolveCpiMetaInfos_cons_taken (mem := pre.mem) (infos := [si, mi, di, ai])
    (slots := s.callerSlots) (m := ⟨auth.keyPtr, false, true⟩) (ms := []) (rest := []) hAuthFind rfl
  have authAs := resolvedInfo (input.records auth (by simp)) (keys auth (by simp)) authTaken
  have arKey : ar.keyPtr = auth.keyPtr := by
    rcases authAs with rfl | ⟨_, rfl⟩
    · exact hAiKey
    · rfl
  have arSigner : cpiCalleeIsSigner pre.mem inv 3 ar = true := by
    rcases authAs with rfl | ⟨_, rfl⟩
    · exact hAiSigner
    · exact s3
  have hDstFirst : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr dst.keyPtr) = some di := by
    simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
      show di.keyPtr = dst.keyPtr from rfl, memEq32_self, srcDst, mintDst]
  obtain ⟨dr, dstTaken, step2⟩ := resolveCpiMetaInfos_cons_taken (mem := pre.mem) (infos := [si, mi, di, ai])
    (slots := s.callerSlots) (m := ⟨dst.keyPtr, true, false⟩) hDstFirst step3
  rw [dstTaken.eq_of_noProgramRecord recDst] at step2
  obtain ⟨mr, mintTaken, step1⟩ := resolveCpiMetaInfos_cons_taken (mem := pre.mem) (infos := [si, mi, di, ai])
    (slots := s.callerSlots) (m := ⟨mint.keyPtr, false, false⟩) hMintFound step2
  obtain ⟨q, rfl⟩ : ∃ q, mr = expectedCpiInfo s q mint := by
    rcases resolvedInfo (input.records mint (by simp)) (keys mint (by simp)) mintTaken with rfl | found
    · exact ⟨_, rfl⟩
    · exact found
  have hSrcFirst : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr src.keyPtr) = some si := by
    simp [show si.keyPtr = src.keyPtr from rfl, memEq32_self]
  obtain ⟨sr, srcTaken, step0⟩ := resolveCpiMetaInfos_cons_taken (mem := pre.mem) (infos := [si, mi, di, ai])
    (slots := s.callerSlots) (m := ⟨src.keyPtr, true, false⟩) hSrcFirst step1
  rw [srcTaken.eq_of_noProgramRecord recSrc] at step0
  have hResolved : resolveDefaultCpiInfos pre.mem inv = some [si, expectedCpiInfo s q mint, di, ar] := by
    have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
      simp [invCount, invMetas, metaPtr]
    simp only [resolveDefaultCpiInfos, hGuard, Bool.false_eq_true, ↓reduceIte, actualMetas, actualInfos, slotsEq]
    exact step0
  have callee := defaultCpiHandler_splTransferChecked_succeeds pre.mem inv si (expectedCpiInfo s q mint) di ar []
    (by
      rw [isSplTokenV1Inv_iff_readPubkey, invKey, sameKey _ input.tokenSpan]
      exact input.tokenKey)
    (by
      rw [invLen]
      decide)
    (invData ▸ opcode) hResolved w0 w2 arSigner sourceOwn
    (own mint (hdr _ (by simp)) input.mintOwner) destOwn siSize diSize miSize
    ((above _ (stackHi_le_of_accLo (mintField 45 1 (by decide)).1)).trans input.mintInitialized)
    (by
      change pre.mem (mint.dataPtr + 44) = pre.mem (inv.dataPtr + 9)
      rw [invData, decimals, above _ (stackHi_le_of_accLo (mintField 44 1 (by decide)).1)]
      exact input.mintDecimals)
    ((above _ (stackHi_le_of_accLo (sourceField 108 1 (by decide)).1)).trans input.sourceInitialized)
    ((above _ (stackHi_le_of_accLo (destField 108 1 (by decide)).1)).trans input.destInitialized)
    (by change memEq32 pre.mem src.dataPtr mint.keyPtr = true
        rw [memEq32_iff_readPubkey, pk _ (inAccMem_data_sub0 sourceH (by decide)), sameKey _ (hdr _ (by simp))]
        exact input.sourceMint)
    (by change memEq32 pre.mem src.dataPtr dst.dataPtr = true
        rw [memEq32_iff_readPubkey, pk _ (inAccMem_data_sub0 sourceH (by decide)),
          pk _ (inAccMem_data_sub0 destH (by decide))]
        exact input.sourceMint.trans input.destMint.symm)
    ((read32 _ (sourceField 109 4 (by decide))).trans input.sourceNonNative)
    ((read32 _ (destField 109 4 (by decide))).trans input.destNonNative)
    (by rw [arKey]
        change memEq32 pre.mem (src.dataPtr + 32) auth.keyPtr = true
        rw [memEq32_iff_readPubkey, pk _ (sourceField 32 32 (by decide)), sameKey _ authH]
        exact input.sourceAuthority)
    (by
      rw [arKey]
      change (memReadU32 pre.mem (src.dataPtr + 72) == 1 &&
        memEq32 pre.mem (src.dataPtr + 76) auth.keyPtr) = false
      rw [read32 _ (sourceField 72 4 (by decide))]
      rcases input.noMatchingDelegate with tag | key
      · simp [tag]
      · have different : memEq32 pre.mem (src.dataPtr + 76) auth.keyPtr = false := by
          apply Bool.eq_false_iff.mpr
          intro matching
          rw [memEq32_iff_readPubkey, pk _ (sourceField 76 32 (by decide)),
            sameKey _ authH] at matching
          exact key matching
        simp [different])
    srcDst input.balanceDisjoint sb.noWrap db.noWrap
    (by
      change (memReadU64 pre.mem (inv.dataPtr + 1)).toNat ≤ _
      rw [invData, amt]
      exact (sourceBal ▸ input.debit))
    (by
      change _ + (memReadU64 pre.mem (inv.dataPtr + 1)).toNat < _
      rw [invData, amt]
      exact (destBal ▸ input.credit))
  dsimp only [si, di, expectedCpiInfo] at callee
  rw [invData, amt, sourceBal, destBal] at callee
  let proposed := memWriteU64 (memWriteU64 pre.mem (src.dataPtr + 64) (splBalance s src - amount))
    (dst.dataPtr + 64) (splBalance s dst + amount)
  have outside (x : Ptr) (h : ¬ transferBalanceWrites src dst x) : proposed x = pre.mem x := by
    dsimp only [proposed]
    rw [memWriteU64_outside _ _ _ _ db.noWrap (fun hx => h (.inr hx)),
      memWriteU64_outside _ _ _ _ sb.noWrap (fun hx => h (.inl hx))]
  have lenEq (p : Ptr) (fit : p.toNat + 24 ≤ STACK_MEM_HI.toNat) :
      memReadU64 proposed (p + 16) = memReadU64 pre.mem (p + 16) := by
    have hp := offsetNat p 16 16 rfl (by omega)
    simp only [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (s1 := { pre with mem := proposed }) (s2 := pre) (by omega)
      fun x hx => outside x fun h => by
        have upper := hx.2
        have width : (8 : UInt64).toNat = 8 := rfl
        rcases h with h | h
        · have hx1 := h.1
          have hs1 := stackHi_le_of_accLo sb.1
          omega
        · have hx1 := h.1
          have hd1 := stackHi_le_of_accLo db.1
          omega
  have propInfoLen : ∀ info ∈ inv.infos, memReadU64 proposed (info.infoPtr + 16) = info.dataLen := by
    intro info member
    rw [← decodedDataLen pre.mem infos 4 member]
    rw [actualInfos] at member
    have i56 : (infos + 56).toNat = buf.toNat + 160 := offsetsNat buf 104 56 104 56 rfl rfl (by omega)
    have i112 : (infos + 112).toNat = buf.toNat + 216 := offsetsNat buf 104 112 104 112 rfl rfl (by omega)
    have i168 : (infos + 168).toNat = buf.toNat + 272 := offsetsNat buf 104 168 104 168 rfl rfl (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
  have growth : cpiTotalDataIncrease pre.mem proposed inv inv.infos = 0 :=
    cpiNoGrowth pre.mem proposed inv inv.infos propInfoLen
  have slotLenProp (a : AccountView) (hSpan : inAccMem a 253) (hSz : s.readU64 (a + ABI.accDataLenOffset) = 165)
      (hDisj : ∀ x, inSpan (a + 80) 8 x → ¬ transferBalanceWrites src dst x) :
      memReadU64 pre.mem (a + ABI.accLamportsOffset + 8) = 165 ∧
        memReadU64 proposed (a + ABI.accLamportsOffset + 8) = 165 := by
    have hAddr : a + ABI.accLamportsOffset + 8 = a + ABI.accDataLenOffset := by
      dsimp only [ABI.accLamportsOffset, ABI.accDataLenOffset]
      rw [UInt64.add_assoc]
      rfl
    have h80Nat : (80 : UInt64).toNat = 80 := rfl
    have h80NoWrap : (a + 80).toNat = a.toNat + 80 :=
      u64_add_toNat_noWrap (by
        have := hSpan.2
        omega)
    have hIn : inAccMem (a + 80) 8 := ⟨by
      have := hSpan.1
      omega, by
      have := hSpan.2
      omega⟩
    have hPre : memReadU64 pre.mem (a + 80) = 165 := (read64 _ hIn).trans hSz
    have hProp : memReadU64 proposed (a + 80) = memReadU64 pre.mem (a + 80) := by
      simp only [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange (s1 := { pre with mem := proposed }) (s2 := pre) hIn.noWrap
        (fun x hx => outside x (hDisj x hx))
    rw [hAddr]
    exact ⟨hPre, hProp.trans hPre⟩
  have h80Nat : (80 : UInt64).toNat = 80 := rfl
  have h88Nat : ABI.accDataOffset.toNat = 88 := rfl
  have h64Nat : (64 : UInt64).toNat = 64 := rfl
  have hS152 : (src.dataPtr + 64).toNat = src.toNat + 152 := by
    have h88 : src.dataPtr.toNat = src.toNat + 88 :=
      u64_add_toNat_noWrap (by
        have := input.sourceSpan.2
        omega)
    have h64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 :=
      u64_add_toNat_noWrap (by
        have := input.sourceSpan.2
        omega)
    omega
  have hD152 : (dst.dataPtr + 64).toNat = dst.toNat + 152 := by
    have h88 : dst.dataPtr.toNat = dst.toNat + 88 :=
      u64_add_toNat_noWrap (by
        have := input.destSpan.2
        omega)
    have h64 : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 :=
      u64_add_toNat_noWrap (by
        have := input.destSpan.2
        omega)
    omega
  have hSrcLen := slotLenProp src input.sourceSpan input.sourceSize (fun x hx h => by
    have h1 := hx.1
    have h2 := hx.2
    have h80 : (src + 80).toNat = src.toNat + 80 :=
      u64_add_toNat_noWrap (by
        have := input.sourceSpan.2
        omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases h with hs | hd
    · have := hs.1
      omega
    · have hDisj := input.srcDstDisjoint
      simp only [spansDisjoint] at hDisj
      have h253 : (253 : UInt64).toNat = 253 := rfl
      have := hd.1
      have := hd.2
      omega)
  have hDstLen := slotLenProp dst input.destSpan input.destSize (fun x hx h => by
    have h1 := hx.1
    have h2 := hx.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h80 : (dst + 80).toNat = dst.toNat + 80 :=
      u64_add_toNat_noWrap (by
        have := input.destSpan.2
        omega)
    rcases h with hs | hd
    · have hDisj := input.srcDstDisjoint
      simp only [spansDisjoint] at hDisj
      have h253 : (253 : UInt64).toNat = 253 := rfl
      have := hs.1
      have := hs.2
      omega
    · have := hd.1
      omega)
  have hMiNeSrc : memEq32 pre.mem mi.keyPtr src.keyPtr = false := by
    cases h : memEq32 pre.mem mi.keyPtr src.keyPtr
    · rfl
    · exfalso
      have eq := input.canonical mint (by simp) src (by simp) ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp h)
      have sz := input.mintSize
      rw [eq, input.sourceSize] at sz
      contradiction
  have hMiNeDst : memEq32 pre.mem mi.keyPtr dst.keyPtr = false := mintDst
  have slotNow (a : AccountView) (h : inAccMem a 88) :
      memReadU64 pre.mem (a + ABI.accLamportsOffset + 8) = s.readU64 (a + ABI.accDataLenOffset) := by
    have hAddr : a + ABI.accLamportsOffset + 8 = a + ABI.accDataLenOffset := by
      dsimp only [ABI.accLamportsOffset, ABI.accDataLenOffset]
      rw [UInt64.add_assoc]
      rfl
    have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 :=
      u64_add_toNat_noWrap (by
        have := h.2
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        omega)
    rw [hAddr]
    have low := h.1
    have high := h.2
    have width : (8 : UInt64).toNat = 8 := rfl
    exact read64 _ ⟨by omega, by omega⟩
  have slotsInv : inv.callerSlots = s.callerSlots := by
    simp [inv, decodeCpiInvocation, preOrig, hOrig]
  have dataLens : cpiDataLensValid pre.mem proposed inv inv.infos = true := by
    refine cpiDataLensValid_of_transfer (inv := inv) actualInfos actualMetas siSize diSize
      hSrcLen.1 hDstLen.1 (slotNow mint (hdr _ (by simp))).symm (slotNow auth authH).symm ?_ ?_ hSrcLen.2 hDstLen.2 hMiNeSrc hMiNeDst ?_ ?_ ?_
    · exact (propInfoLen si (by
        rw [actualInfos]
        exact List.mem_cons_self)).trans siSize
    · exact (propInfoLen di (by
        rw [actualInfos]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans diSize
    · exact propInfoLen ai (by
        rw [actualInfos]
        exact List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · intro hEq
      have eq := input.canonical auth (by simp) src (by simp) ((keyEq _ _ authH (hdr _ (by simp))).mp hEq)
      subst eq
      exact ⟨siSize, hSrcLen.1, hSrcLen.2⟩
    · intro hEq
      have eq := input.canonical auth (by simp) dst (by simp) ((keyEq _ _ authH (hdr _ (by simp))).mp hEq)
      subst eq
      exact ⟨diSize, hDstLen.1, hDstLen.2⟩
  have handler : pre.cpiHandler pre.mem inv = (0, proposed) := by
    rw [handPre, hc, input.handler]
    exact callee.1
  have baseOk : pre.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (pre.cpiBaselineMem.getD pre.mem) pre.mem pre.callerProgramId
        pre.cpiBaselineSlots = true := by
    intro hSome
    rw [preBase, hBase] at hSome
    have ⟨hValid, hSlotBounds⟩ := input.baseline hSome
    rw [preBase, hBase, preSlots, hSlots, pidPre, caller]
    have hGet : s.cpiBaselineMem.getD pre.mem = s.cpiBaselineMem.getD s.mem := by
      cases hb : s.cpiBaselineMem with
      | none => simp [hb] at hSome
      | some _ => rfl
    rw [hGet]
    exact (cpiDirectDiffValid_congr_curMem (s.cpiBaselineMem.getD s.mem) pre.mem s.mem
      s.callerProgramId s.cpiBaselineSlots above hSlotBounds).trans hValid
  have modeDirect : cpiModeOf pre inv = .direct := by
    unfold cpiModeOf
    have hKey32 : memReadBytes pre.mem inv.progKeyPtr 32 = pubkeyToBytes splTokenProgId := by
      rw [invKey, memReadBytes_32_eq_pubkeyToBytes, pk _ (inAccMem_hdr_key input.tokenSpan)]
      exact congrArg pubkeyToBytes input.tokenKey
    have hNot : pre.linkedCalleeProgs.contains (memReadBytes pre.mem inv.progKeyPtr 32) = false := by
      rw [hKey32, preLinked, hLinked]
      exact Bool.eq_false_iff.mpr input.directMode
    rw [hNot]
    rfl
  have balanced : cpiLamportsBalanced pre.mem proposed inv = true :=
    cpiLamportsBalanced_of_transfer (inv := inv) actualInfos actualMetas outside input.sourceSpan input.destSpan
      input.srcDstDisjoint rfl rfl rfl hMiNeSrc hMiNeDst
      (fun hEq => input.canonical auth (by simp) src (by simp) ((keyEq _ _ authH (hdr _ (by simp))).mp hEq))
      (fun hEq => input.canonical auth (by simp) dst (by simp) ((keyEq _ _ authH (hdr _ (by simp))).mp hEq))
  have pinned : cpiAccountInfosValid pre.mem inv = true := by
    refine cpiAccountInfosValid_of_all pre.mem inv ?_ ?_ (by
      rw [actualInfos]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨input.sourceSlotOk.keyed above slotsInv rfl rfl, input.mintSlotOk.keyed above slotsInv rfl rfl,
        input.destSlotOk.keyed above slotsInv rfl rfl, input.authSlotOk.keyed above slotsInv rfl rfl⟩)
    · rw [actualInfos]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨expectedCpiInfo_pinned s infos src (input.callerSlots src (by simp)),
        expectedCpiInfo_pinned s (infos + 56) mint (input.callerSlots mint (by simp)),
        expectedCpiInfo_pinned s (infos + 112) dst (input.callerSlots dst (by simp)),
        expectedCpiInfo_pinned s (infos + 168) auth (input.callerSlots auth (by simp))⟩
    · rw [actualInfos, show inv.callerSlotPrivileges = s.callerSlotPrivileges from prePriv]
      simp only [si, mi, di, ai, expectedCpiInfo, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨(input.callerSlots src (by simp)).2.2.1, (input.callerSlots mint (by simp)).2.2.1,
        (input.callerSlots dst (by simp)).2.2.1, (input.callerSlots auth (by simp)).2.2.1⟩
  have activeDL := cpiDataLensValid_active pre.mem proposed inv dataLens
  have activeGrowth := cpiNoGrowth pre.mem proposed inv (cpiActiveInfos pre.mem inv)
    (fun info hm => propInfoLen info (cpiActiveInfos_mem hm))
  have invBudget :
      pre.txDataAllocated ≤
        pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv (cpiActiveInfos pre.mem inv) ∧
      pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv (cpiActiveInfos pre.mem inv) ≤
        MAX_TX_DATA_ALLOC := by
    rw [activeGrowth, u64_add_0, usagePre, budget]
    exact ⟨UInt64.le_refl _, input.budget⟩
  have recorded : cpiInfoLensValid inv.callerSlots inv.infos = true := by
    refine cpiInfoLensValid_of fun info member cs found => ?_
    rw [actualInfos] at member
    rw [slotsInv] at found
    have small : info.dataLen = 165 →
        info.dataLen.toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := fun h => by
      rw [h, show (165 : UInt64).toNat = 165 from rfl,
        show MAX_PERMITTED_DATA_INCREASE.toNat = 10240 from rfl]
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact small siSize
    · exact (input.callerSlots mint (by simp)).2.2.2.length found
    · exact small diSize
    · exact (input.callerSlots auth (by simp)).2.2.2.length found
  obtain ⟨post, run⟩ := AgaveAuto.invoke_ok (al := 4) (sp := signers) (sl := count)
    (nonzeroPtr (p := buf) (by omega)) (fun _ => nonzeroPtr (p := infos) (by omega)) (by decide)
    priv pinned activeDL recorded baseOk handler balanced invBudget
  obtain ⟨_, _, _, mem, eq, postSp, _, _, postSlot, postMem, _, _⟩ :=
    sysInvokeSignedC_ok0_elim buf infos 4 signers count pre post run
  change pre.cpiHandler pre.mem inv = _ at eq
  rw [handler] at eq
  injection eq with memEq
  subst mem
  have postEq (x : Ptr) : post.mem x = proposed x := by
    rw [postMem]
    by_cases h : transferBalanceWrites src dst x
    · have allow : cpiAddrWritable pre.mem proposed inv x = true := by
        rcases h with hs | hd
        · exact balanceWriteAllowed
            (mem_cpiActiveInfos_of_writable_head pre.mem inv si [mi, di, ai] actualInfos priv
              (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0) hSrcNo)
            w0 sourceOwn siSize
            ((inAccMem_data (len := 165) sourceH).add_toNat (by decide)) hs
        · have hDstF : (inv.infos.find? fun j => memEq32 pre.mem j.keyPtr di.keyPtr) = some di :=
            hDstFind
          exact balanceWriteAllowed
            (mem_cpiActiveInfos_of_writable_find? pre.mem inv di priv
              (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w2) hDstF hDstNo)
            w2 destOwn diSize
            ((inAccMem_data (len := 165) destH).add_toNat (by decide)) hd
      rw [show decodeCpiInvocation pre.mem buf infos 4 signers count pre.callerProgramId
        pre.txDataAllocated pre.callerSlotPrivileges pre.slot pre.epochStartTimestamp pre.epoch
        pre.leaderScheduleEpoch pre.unixTimestamp pre.rent pre.callerSlots = inv from rfl]
      rw [cpiAddrWritable_mono_mode _ _ _ _ _ allow]
      rfl
    · rw [outside x h]
      split
      · rfl
      · rfl
  have memFrame : MemStackOr st post (transferBalanceWrites src dst) := by
    intro x hx
    rw [postEq, outside x (fun h => hx (.inr h))]
    exact bufFrame x fun h => hx (.inl (Nat.lt_of_lt_of_le h.2 bufHi))
  have invokeMeta := sysInvokeSignedC_preservesMeta buf infos 4 signers count pre 0 post run
  have spent : post.stackSp.toNat ≤ st.stackSp.toNat := by
    rw [postSp, stackPre, natBuf]
    omega
  have execution := runBuf (fun b inf => do
    let rc ← sysInvokeSignedC b inf 4 signers count
    SolanaM.require (rc == 0) rc) () post (bind_step run rfl)
  exact ⟨(), post, ⟨execution, memFrame, spent, postSlot.trans slotPre,
    invokeMeta.2.2.2.2.1.trans timePre, invokeMeta.2.2.1.trans epochPre⟩,
    readBalanceOfMemory postEq sb.noWrap callee.2.1,
    readBalanceOfMemory postEq db.noWrap callee.2.2⟩

/-- A successful CPI resets a linked caller's guard to the committed memory. -/
theorem invoke_baseline {ix infos n seeds k : Ptr} {s t : SvmState}
    (ok : sysInvokeSignedC ix infos n seeds k s = .ok 0 t)
    (linked : s.cpiBaselineMem.isSome = true) : t.cpiBaselineMem = some t.mem := by
  unfold sysInvokeSignedC at ok
  dsimp only at ok
  repeat
    split at ok
    · cases ok
  cases ok
  simp only

private theorem transferInvokeSignedGeneral {s st : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8} {signers : Ptr}
    (input : TransferInputsGeneral { s with cpiHandler := defaultCpiHandler } token src mint dst auth amount dec)
    (spl : ∀ m i, isSplTokenV1Inv m i → s.cpiHandler m i = defaultCpiHandler m i) (room : StackRoom st 345)
    (prior : MemStackOr s st (fun _ => False))
    (hc : st.cpiHandler = s.cpiHandler) (budget : st.txDataAllocated = s.txDataAllocated)
    (privEq : st.callerSlotPrivileges = s.callerSlotPrivileges)
    (caller : st.callerProgramId = s.callerProgramId)
    (hBase : st.cpiBaselineMem = s.cpiBaselineMem)
    (hSlots : st.cpiBaselineSlots = s.cpiBaselineSlots)
    (hLinked : st.linkedCalleeProgs = s.linkedCalleeProgs)
    (hOrig : st.callerSlots = s.callerSlots)
    (sign : ∀ (pre : SvmState),
      (∀ x, ¬ inSpanNat (st.stackSp - 344) 344 x → pre.mem x = st.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x) →
      pre.callerProgramId = st.callerProgramId →
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers
        (if signers == 0 then 0 else 1) = true) :
    TxExecution (transferBalanceWrites src dst)
      (transferCheckedBuffer token src mint dst auth amount dec fun b infos => do
        let rc ← sysInvokeSignedC b infos 4 signers (if signers == 0 then 0 else 1)
        SolanaM.require (rc == 0) rc) st (fun _ t =>
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount ∧
        (s.cpiBaselineMem.isSome = true → t.cpiBaselineMem = some t.mem)) := by
  let buf := st.stackSp - 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  have hStackHi : STACK_MEM_HI.toNat = 0x20003FFF8 := by decide
  have lo := room.1
  have hi := room.2
  have natBuf : buf.toNat = st.stackSp.toNat - 344 := by
    exact u64_sub_toNat_noWrap (by
      change 344 ≤ st.stackSp.toNat
      omega)
  have bufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  have metaN : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have infoN : infos.toNat = buf.toNat + 104 := offsetNat buf 104 104 rfl (by omega)
  have sourceH := input.sourceSpan
  have mintH := input.mintSpan
  have destH := input.destSpan
  have authH := input.authoritySpan
  have hdr : ∀ a ∈ [src, mint, dst, auth], inAccMem a 88 := by
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact sourceH.mono (by decide)
    · exact mintH.mono (by decide)
    · exact destH.mono (by decide)
    · exact authH
  have plainNow (a : AccountView) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (fit : a.toNat + 88 < 2 ^ 64)
      (byte : s.readU8 (a + ABI.accIsExecutableOffset) = 0) : st.readU8 (a + ABI.accIsExecutableOffset) = 0 := by
    have at_ : (a + ABI.accIsExecutableOffset).toNat = a.toNat + 3 := offsetNat a _ 3 rfl (by omega)
    exact (prior _ fun w => w.elim (Nat.not_lt.mpr (by omega)) id).trans byte
  obtain ⟨pre, runBuf, stackPre, slotPre, timePre, epochPre, handPre, pidPre, usagePre, privPre,
      preBase, preSlots, preLinked, preOrig,
      ixKey, ixMetas, ixCount, ixData, ixLen, opcode, amt, decimals, metaList, infoList,
      metaFlags, bufFrame⟩ :=
    writeTransferCheckedBuf_spec st token src mint dst auth amount dec (by omega) hi
      (stackHi_le_of_accLo sourceH.1)
      (by
        have h := sourceH.2
        omega)
      (stackHi_le_of_accLo mintH.1)
      (by
        have h := mintH.2
        omega)
      (stackHi_le_of_accLo destH.1)
      (by
        have h := destH.2
        omega)
      (stackHi_le_of_accLo authH.1) authH.2 (plainNow src sourceH.1 (by have := sourceH.2; omega) input.sourcePlain)
      (plainNow dst destH.1 (by have := destH.2; omega) input.destPlain)
  have above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x := fun x hx =>
    (bufFrame x fun h => by
      have upper : x.toNat < buf.toNat + 344 := h.2
      omega).trans
      (prior x fun h => h.elim (Nat.not_lt.mpr hx) id)
  let count : UInt64 := if signers == 0 then 0 else 1
  let inv := decodeCpiInvocation pre.mem buf infos 4 signers count
    pre.callerProgramId pre.txDataAllocated pre.callerSlotPrivileges
    pre.slot pre.epochStartTimestamp pre.epoch pre.leaderScheduleEpoch pre.unixTimestamp pre.rent
    pre.callerSlots
  have invKey : inv.progKeyPtr = token.keyPtr := ixKey
  have invData : inv.dataPtr = data := ixData
  have invLen : inv.dataLen = 10 := ixLen
  have invMetas : inv.metasPtr = metas := ixMetas
  have invCount : inv.metasLen = 4 := ixCount
  have actualMetas : decodeCpiMetas pre.mem inv.metasPtr inv.metasLen.toNat =
      [⟨src.keyPtr, true, false⟩, ⟨mint.keyPtr, false, false⟩,
        ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩] := by
    rw [invMetas, invCount]
    exact metaList
  have sameHdr (a : AccountView) (h : inAccMem a 88) :
      st.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
      st.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) ∧
      st.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) :=
    accountHeaderAbove (fun x hx => prior x (fun h => h.elim (Nat.not_lt.mpr hx) id)) (stackHi_le_of_accLo h.1) h.2
  have sameInfo (p a : Ptr) (h : inAccMem a 88) : expectedCpiInfo st p a = expectedCpiInfo s p a := by
    obtain ⟨len, sig, wr⟩ := sameHdr a h
    simp only [expectedCpiInfo, len, sig, wr]
  let si := expectedCpiInfo s infos src
  let mi := expectedCpiInfo s (infos + 56) mint
  let di := expectedCpiInfo s (infos + 112) dst
  let ai := expectedCpiInfo s (infos + 168) auth
  have siSize : si.dataLen = 165 := input.sourceSize
  have miSize : mi.dataLen = 82 := input.mintSize
  have diSize : di.dataLen = 165 := input.destSize
  have prePriv : pre.callerSlotPrivileges = s.callerSlotPrivileges := privPre.trans privEq
  have sw : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem si).2 = true := by
    change (cpiCallerPrivileges pre.callerSlotPrivileges pre.mem si).2 = true
    have hSNW := sourceH.2
    rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := src)
      rfl (stackHi_le_of_accLo sourceH.1) (by omega) above]
    exact input.sourceWritable
  have dw : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem di).2 = true := by
    change (cpiCallerPrivileges pre.callerSlotPrivileges pre.mem di).2 = true
    have hDNW := destH.2
    rw [prePriv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := dst)
      rfl (stackHi_le_of_accLo destH.1) (by omega) above]
    exact input.destWritable
  have actualInfos : inv.infos = [si, mi, di, ai] := by
    change decodeCpiInfos pre.mem infos 4 = _
    rw [infoList]
    change [expectedCpiInfo st infos src, expectedCpiInfo st (infos + 56) mint,
      expectedCpiInfo st (infos + 56 + 56) dst, expectedCpiInfo st (infos + 56 + 56 + 56) auth] = _
    simp only [sameInfo _ _ (sourceH.mono (by decide : 88 ≤ 253)),
      sameInfo _ _ (mintH.mono (by decide : 88 ≤ 170)), sameInfo _ _ (destH.mono (by decide : 88 ≤ 253)),
      sameInfo _ _ authH, si, mi, di, ai, u64_add_assoc, UInt64.reduceAdd]
  have pk (p : Ptr) (h : inAccMem p 32) : readPubkey pre p = readPubkey s p :=
    readPubkey_of_eqHi above (stackHi_le_of_accLo h.1) h.noWrap
  have sameKey (a : AccountView) (h : inAccMem a 88) : readPubkey pre a.keyPtr = accKey s a :=
    pk _ (inAccMem_hdr_key h)
  have keyEq (a b : AccountView) (ha : inAccMem a 88) (hb : inAccMem b 88) :
      memEq32 pre.mem a.keyPtr b.keyPtr = true ↔ accKey s a = accKey s b := by
    rw [memEq32_iff_readPubkey, sameKey a ha, sameKey b hb]
  have srcDst : memEq32 pre.mem src.keyPtr dst.keyPtr = false :=
    Bool.eq_false_iff.mpr fun e => input.distinct ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp e)
  have mintDst : memEq32 pre.mem mint.keyPtr dst.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact input.mintDistinct ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp h)
  have authOk := sign pre bufFrame above pidPre
  have hCountOne : count = 1 := by
    by_cases hs : signers = 0
    · have hC0 : (if signers == 0 then (0 : UInt64) else 1) = 0 := by simp [hs]
      rw [hC0] at authOk
      simp [cpiSignedBySeeds] at authOk
    · have hNz : (signers == 0) = false := beq_false_of_ne hs
      change (if signers == 0 then (0 : UInt64) else 1) = 1
      simp [hNz]
  have authOkCount :
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers count = true := by
    simpa [count] using authOk
  have metaPtr : metas ≠ 0 := nonzeroPtr (by omega)
  have noMeta : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    simp [invCount, invMetas, metaPtr]
  have w0 : cpiCalleeIsWritable pre.mem inv 0 si = true := by
    unfold cpiCalleeIsWritable
    rw [sw]
    simp only [Bool.not_true, Bool.false_or, noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas,
      si, expectedCpiInfo, List.getElem?_cons_zero, List.any_cons, Bool.true_and, memEq32_self,
      Bool.true_or]
  have w2 : cpiCalleeIsWritable pre.mem inv 2 di = true := by
    unfold cpiCalleeIsWritable
    rw [dw]
    simp only [Bool.not_true, Bool.false_or, noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas,
      di, expectedCpiInfo, List.getElem?_cons_succ, List.getElem?_cons_zero, List.any_cons,
      Bool.true_and, memEq32_self, Bool.true_or, Bool.or_true]
  have s3 : cpiCalleeIsSigner pre.mem inv 3 ai = true := by
    unfold cpiCalleeIsSigner
    simp only [noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ai, expectedCpiInfo, memEq32_self, List.any_cons, Bool.true_and,
      Bool.true_or, Bool.or_true, Bool.and_true]
    exact (Bool.or_eq_true _ _).mpr (Or.inr authOkCount)
  have hSeedsValid : cpiSignerSeedsValid pre.mem inv = true :=
    cpiSignerSeedsValid_of_signedOne pre.mem inv auth.keyPtr hCountOne authOkCount
  have authFind : (([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr).map
      (fun i => (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem i).1 ||
        cpiSignedBySeeds pre.mem pre.callerProgramId i.keyPtr signers count)).getD false = true := by
    apply findPrivilege
    · exact ⟨ai, by simp, rfl⟩
    intro info mem eq
    have matchAuth (a : AccountView) (p : Ptr) (_ha : a ∈ [src, mint, dst, auth])
        (e : memEq32 pre.mem a.keyPtr auth.keyPtr = true) :
        ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem (expectedCpiInfo s p a)).1 ||
          cpiSignedBySeeds pre.mem pre.callerProgramId a.keyPtr signers count) = true := by
      have hSigned := cpiSignedBySeeds_congr_key
        (callerProgramId := pre.callerProgramId) (key1 := a.keyPtr) (key2 := auth.keyPtr)
        (signersPtr := signers) (seedsLen := count) e
      simp [hSigned, authOkCount]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact matchAuth src _ (by simp) eq
    · exact matchAuth mint _ (by simp) eq
    · exact matchAuth dst _ (by simp) eq
    · exact matchAuth auth _ (by simp) eq
  have srcMint : memEq32 pre.mem src.keyPtr mint.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h =>
      input.srcMintDistinct ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp h)
  have hSrcFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr src.keyPtr) = some si := by
    rw [actualInfos]
    simp [show si.keyPtr = src.keyPtr from rfl, memEq32_self]
  have hMintFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr mint.keyPtr) = some mi := by
    rw [actualInfos]
    simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
      srcMint, memEq32_self]
  have hDstFind : (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr dst.keyPtr) = some di := by
    rw [actualInfos]
    simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
      show di.keyPtr = dst.keyPtr from rfl, memEq32_self, srcDst, mintDst]
  have hAuthInfoRes : ∃ ai',
      (inv.infos.find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr) = some ai' ∧
      ai'.keyPtr = auth.keyPtr ∧
      ((cpiCallerPrivileges inv.callerSlotPrivileges pre.mem ai').1 ||
        cpiSignedBySeeds pre.mem inv.callerProgramId ai'.keyPtr inv.seedsPtr inv.seedsLen) = true := by
    rw [actualInfos]
    cases hEqS : memEq32 pre.mem src.keyPtr auth.keyPtr
    · cases hEqM : memEq32 pre.mem mint.keyPtr auth.keyPtr
      · cases hEqD : memEq32 pre.mem dst.keyPtr auth.keyPtr
        · refine ⟨ai, by simp [si, mi, di, ai, expectedCpiInfo, hEqS, hEqM, hEqD, memEq32_self], rfl, ?_⟩
          exact (Bool.or_eq_true _ _).mpr (Or.inr authOkCount)
        · have same := input.authCanonical.2.1 ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqD).symm
          subst same
          refine ⟨di, by simp [si, mi, di, expectedCpiInfo, hEqS, hEqM, hEqD], rfl, ?_⟩
          exact (Bool.or_eq_true _ _).mpr (Or.inr authOkCount)
      · have same := input.authCanonical.2.2 ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqM).symm
        subst same
        refine ⟨mi, by simp [si, mi, expectedCpiInfo, hEqS, hEqM], rfl, ?_⟩
        exact (Bool.or_eq_true _ _).mpr (Or.inr authOkCount)
    · have same := input.authCanonical.1 ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqS).symm
      subst same
      refine ⟨si, by simp [si, expectedCpiInfo, hEqS], rfl, ?_⟩
      exact (Bool.or_eq_true _ _).mpr (Or.inr authOkCount)
  obtain ⟨ai0, hAuthFind0, hAi0Key, hAi0Priv⟩ := hAuthInfoRes
  have priv : cpiPrivilegesValid pre.mem inv = true := by
    have guard : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
      simp [invCount, invMetas, metaPtr]
    have hMLenNz : (inv.metasLen == 0) = false := by
      rw [invCount]
      decide
    have hInvFlags : cpiMetaFlagsValid pre.mem inv.metasPtr inv.metasLen.toNat = true := by
      rw [invMetas, invCount]
      exact metaFlags
    refine transfer_priv_ok hSeedsValid guard hMLenNz hInvFlags actualMetas actualInfos
      (by simp [inv, decodeCpiInvocation, preOrig, hOrig]) above
      hSrcFind hMintFind hDstFind hAuthFind0 sw dw hAi0Priv
      input.sourceSlotOk input.mintSlotOk input.destSlotOk input.authSlotOk
      rfl rfl rfl rfl rfl rfl hAi0Key (fun cs _ _ => ?_)
    exact (Bool.or_eq_true _ _).mpr (Or.inr authOkCount)
  have own (a : AccountView) (h : inAccMem a 88) (owner : accOwner s a = splTokenProgId) :
      memEq32 pre.mem a.ownerPtr inv.progKeyPtr = true := by
    rw [invKey, memEq32_iff_readPubkey, pk _ (inAccMem_hdr_owner h), sameKey _ input.tokenSpan]
    exact owner.trans input.tokenKey.symm
  have sourceOwn := own src (hdr _ (by simp)) input.sourceOwner
  have destOwn := own dst (hdr _ (by simp)) input.destOwner
  have sourceField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 165) : inAccMem (src.dataPtr + off) w :=
    inAccMem_data_field sourceH fit
  have destField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 165) : inAccMem (dst.dataPtr + off) w :=
    inAccMem_data_field destH fit
  have mintField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 82) : inAccMem (mint.dataPtr + off) w :=
    inAccMem_data_field mintH fit
  have sb := sourceField 64 8 (by decide)
  have db := destField 64 8 (by decide)
  have read32 (p : Ptr) (h : inAccMem p 4) : memReadU32 pre.mem p = s.readU32 p := by
    rw [memReadU32_eq_readU32, readU32_of_eqHi above (stackHi_le_of_accLo h.1) h.noWrap]
  have read64 (p : Ptr) (h : inAccMem p 8) : memReadU64 pre.mem p = s.readU64 p := by
    rw [memReadU64_eq_readU64, readU64_of_eqHi above (stackHi_le_of_accLo h.1) h.noWrap]
  have sourceBal : memReadU64 pre.mem (src.dataPtr + 64) = splBalance s src := read64 _ sb
  have destBal : memReadU64 pre.mem (dst.dataPtr + 64) = splBalance s dst := read64 _ db
  have hAuthRes : ∃ ai',
      ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr) = some ai' ∧
      ai'.keyPtr = auth.keyPtr ∧ cpiCalleeIsSigner pre.mem inv 3 ai' = true := by
    have mkSigner (a : AccountView) (p : Ptr) (same : a = auth) :
        a.keyPtr = auth.keyPtr ∧ cpiCalleeIsSigner pre.mem inv 3 (expectedCpiInfo s p a) = true := by
      subst a
      refine ⟨rfl, ?_⟩
      unfold cpiCalleeIsSigner
      simp only [noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas, List.getElem?_cons_succ,
        List.getElem?_cons_zero, expectedCpiInfo, memEq32_self, List.any_cons, Bool.true_and,
        Bool.true_or, Bool.or_true, Bool.and_true]
      exact (Bool.or_eq_true _ _).mpr (Or.inr authOkCount)
    cases hEqS : memEq32 pre.mem src.keyPtr auth.keyPtr
    · cases hEqM : memEq32 pre.mem mint.keyPtr auth.keyPtr
      · cases hEqD : memEq32 pre.mem dst.keyPtr auth.keyPtr
        · exact ⟨ai, by simp [si, mi, di, ai, expectedCpiInfo, hEqS, hEqM, hEqD, memEq32_self], rfl, s3⟩
        · have ⟨hk, hs⟩ := mkSigner dst (infos + 112)
            (input.authCanonical.2.1 ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqD).symm).symm
          exact ⟨di, by simp [si, mi, di, expectedCpiInfo, hEqS, hEqM, hEqD], hk, hs⟩
      · have ⟨hk, hs⟩ := mkSigner mint (infos + 56)
          (input.authCanonical.2.2 ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqM).symm).symm
        exact ⟨mi, by simp [si, mi, expectedCpiInfo, hEqS, hEqM], hk, hs⟩
    · have ⟨hk, hs⟩ := mkSigner src infos
        (input.authCanonical.1 ((keyEq _ _ (hdr _ (by simp)) authH).mp hEqS).symm).symm
      exact ⟨si, by simp [si, expectedCpiInfo, hEqS], hk, hs⟩
  rcases hAuthRes with ⟨ai', hAuthFind, hAiKey, hAiSigner⟩
  have slotsEq : inv.callerSlots = s.callerSlots := by
    simp [inv, decodeCpiInvocation, preOrig, hOrig]
  have keys (a : AccountView) (ha : a ∈ [src, mint, dst, auth]) :
      memReadBytes pre.mem a.keyPtr 32 = memReadBytes s.mem a.keyPtr 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, pk _ (inAccMem_hdr_key (hdr a ha))]
  have recSrc : s.callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes pre.mem src.keyPtr 32) = none :=
    (input.records src (by simp)).own.noProgramRecord input.sourcePlain (keys src (by simp))
  have recDst : s.callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes pre.mem dst.keyPtr 32) = none :=
    (input.records dst (by simp)).own.noProgramRecord input.destPlain (keys dst (by simp))
  have hSrcNo : cpiNoProgramRecord pre.mem inv.callerSlots si.keyPtr := by rw [slotsEq]; exact recSrc
  have hDstNo : cpiNoProgramRecord pre.mem inv.callerSlots di.keyPtr := by rw [slotsEq]; exact recDst
  have hMintFound : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr mint.keyPtr) = some mi := by
    simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
      show memEq32 pre.mem src.keyPtr mint.keyPtr = false from srcMint, memEq32_self]
  obtain ⟨ar, authTaken, step3⟩ := resolveCpiMetaInfos_cons_taken (mem := pre.mem) (infos := [si, mi, di, ai])
    (slots := s.callerSlots) (m := ⟨auth.keyPtr, false, true⟩) (ms := []) (rest := []) hAuthFind rfl
  have authAs := resolvedInfo (input.records auth (by simp)) (keys auth (by simp)) authTaken
  have arKey : ar.keyPtr = auth.keyPtr := by
    rcases authAs with rfl | ⟨_, rfl⟩
    · exact hAiKey
    · rfl
  have arSigner : cpiCalleeIsSigner pre.mem inv 3 ar = true := by
    rcases authAs with rfl | ⟨_, rfl⟩
    · exact hAiSigner
    · exact s3
  have hDstFirst : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr dst.keyPtr) = some di := by
    simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
      show di.keyPtr = dst.keyPtr from rfl, memEq32_self, srcDst, mintDst]
  obtain ⟨dr, dstTaken, step2⟩ := resolveCpiMetaInfos_cons_taken (mem := pre.mem) (infos := [si, mi, di, ai])
    (slots := s.callerSlots) (m := ⟨dst.keyPtr, true, false⟩) hDstFirst step3
  rw [dstTaken.eq_of_noProgramRecord recDst] at step2
  obtain ⟨mr, mintTaken, step1⟩ := resolveCpiMetaInfos_cons_taken (mem := pre.mem) (infos := [si, mi, di, ai])
    (slots := s.callerSlots) (m := ⟨mint.keyPtr, false, false⟩) hMintFound step2
  obtain ⟨q, rfl⟩ : ∃ q, mr = expectedCpiInfo s q mint := by
    rcases resolvedInfo (input.records mint (by simp)) (keys mint (by simp)) mintTaken with rfl | found
    · exact ⟨_, rfl⟩
    · exact found
  have hSrcFirst : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr src.keyPtr) = some si := by
    simp [show si.keyPtr = src.keyPtr from rfl, memEq32_self]
  obtain ⟨sr, srcTaken, step0⟩ := resolveCpiMetaInfos_cons_taken (mem := pre.mem) (infos := [si, mi, di, ai])
    (slots := s.callerSlots) (m := ⟨src.keyPtr, true, false⟩) hSrcFirst step1
  rw [srcTaken.eq_of_noProgramRecord recSrc] at step0
  have hResolved : resolveDefaultCpiInfos pre.mem inv = some [si, expectedCpiInfo s q mint, di, ar] := by
    have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
      simp [invCount, invMetas, metaPtr]
    simp only [resolveDefaultCpiInfos, hGuard, Bool.false_eq_true, ↓reduceIte, actualMetas, actualInfos, slotsEq]
    exact step0
  have tokenCall : isSplTokenV1Inv pre.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey, invKey, sameKey _ input.tokenSpan]
    exact input.tokenKey
  have callee := defaultCpiHandler_splTransferChecked_succeeds pre.mem inv si (expectedCpiInfo s q mint) di ar [] tokenCall
    (by
      rw [invLen]
      decide)
    (invData ▸ opcode) hResolved w0 w2 arSigner sourceOwn
    (own mint (hdr _ (by simp)) input.mintOwner) destOwn siSize diSize miSize
    ((above _ (stackHi_le_of_accLo (mintField 45 1 (by decide)).1)).trans input.mintInitialized)
    (by
      change pre.mem (mint.dataPtr + 44) = pre.mem (inv.dataPtr + 9)
      rw [invData, decimals, above _ (stackHi_le_of_accLo (mintField 44 1 (by decide)).1)]
      exact input.mintDecimals)
    ((above _ (stackHi_le_of_accLo (sourceField 108 1 (by decide)).1)).trans input.sourceInitialized)
    ((above _ (stackHi_le_of_accLo (destField 108 1 (by decide)).1)).trans input.destInitialized)
    (by change memEq32 pre.mem src.dataPtr mint.keyPtr = true
        rw [memEq32_iff_readPubkey, pk _ (inAccMem_data_sub0 sourceH (by decide)), sameKey _ (hdr _ (by simp))]
        exact input.sourceMint)
    (by change memEq32 pre.mem src.dataPtr dst.dataPtr = true
        rw [memEq32_iff_readPubkey, pk _ (inAccMem_data_sub0 sourceH (by decide)),
          pk _ (inAccMem_data_sub0 destH (by decide))]
        exact input.sourceMint.trans input.destMint.symm)
    ((read32 _ (sourceField 109 4 (by decide))).trans input.sourceNonNative)
    ((read32 _ (destField 109 4 (by decide))).trans input.destNonNative)
    (by rw [arKey]
        change memEq32 pre.mem (src.dataPtr + 32) auth.keyPtr = true
        rw [memEq32_iff_readPubkey, pk _ (sourceField 32 32 (by decide)), sameKey _ authH]
        exact input.sourceAuthority)
    (by
      rw [arKey]
      change (memReadU32 pre.mem (src.dataPtr + 72) == 1 &&
        memEq32 pre.mem (src.dataPtr + 76) auth.keyPtr) = false
      rw [read32 _ (sourceField 72 4 (by decide))]
      rcases input.noMatchingDelegate with tag | key
      · change s.readU32 (src.dataPtr + 72) ≠ 1 at tag
        simp [tag]
      · have different : memEq32 pre.mem (src.dataPtr + 76) auth.keyPtr = false := by
          apply Bool.eq_false_iff.mpr
          intro matching
          rw [memEq32_iff_readPubkey, pk _ (sourceField 76 32 (by decide)),
            sameKey _ authH] at matching
          exact key matching
        simp [different])
    srcDst input.balanceDisjoint sb.noWrap db.noWrap
    (by
      change (memReadU64 pre.mem (inv.dataPtr + 1)).toNat ≤ _
      rw [invData, amt]
      exact (sourceBal ▸ input.debit))
    (by
      change _ + (memReadU64 pre.mem (inv.dataPtr + 1)).toNat < _
      rw [invData, amt]
      exact (destBal ▸ input.credit))
  dsimp only [si, di, expectedCpiInfo] at callee
  rw [invData, amt, sourceBal, destBal] at callee
  let proposed := memWriteU64 (memWriteU64 pre.mem (src.dataPtr + 64) (splBalance s src - amount))
    (dst.dataPtr + 64) (splBalance s dst + amount)
  have outside (x : Ptr) (h : ¬ transferBalanceWrites src dst x) : proposed x = pre.mem x := by
    dsimp only [proposed]
    rw [memWriteU64_outside _ _ _ _ db.noWrap (fun hx => h (.inr hx)),
      memWriteU64_outside _ _ _ _ sb.noWrap (fun hx => h (.inl hx))]
  have lenEq (p : Ptr) (fit : p.toNat + 24 ≤ STACK_MEM_HI.toNat) :
      memReadU64 proposed (p + 16) = memReadU64 pre.mem (p + 16) := by
    have hp := offsetNat p 16 16 rfl (by omega)
    simp only [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (s1 := { pre with mem := proposed }) (s2 := pre) (by omega)
      fun x hx => outside x fun h => by
        have upper := hx.2
        have width : (8 : UInt64).toNat = 8 := rfl
        rcases h with h | h
        · have hx1 := h.1
          have hs1 := stackHi_le_of_accLo sb.1
          omega
        · have hx1 := h.1
          have hd1 := stackHi_le_of_accLo db.1
          omega
  have propInfoLen : ∀ info ∈ inv.infos, memReadU64 proposed (info.infoPtr + 16) = info.dataLen := by
    intro info member
    rw [← decodedDataLen pre.mem infos 4 member]
    rw [actualInfos] at member
    have i56 : (infos + 56).toNat = buf.toNat + 160 := offsetsNat buf 104 56 104 56 rfl rfl (by omega)
    have i112 : (infos + 112).toNat = buf.toNat + 216 := offsetsNat buf 104 112 104 112 rfl rfl (by omega)
    have i168 : (infos + 168).toNat = buf.toNat + 272 := offsetsNat buf 104 168 104 168 rfl rfl (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
  have growth : cpiTotalDataIncrease pre.mem proposed inv inv.infos = 0 :=
    cpiNoGrowth pre.mem proposed inv inv.infos propInfoLen
  have slotLenProp (a : AccountView) (hSpan : inAccMem a 253) (hSz : s.readU64 (a + ABI.accDataLenOffset) = 165)
      (hDisj : ∀ x, inSpan (a + 80) 8 x → ¬ transferBalanceWrites src dst x) :
      memReadU64 pre.mem (a + ABI.accLamportsOffset + 8) = 165 ∧
        memReadU64 proposed (a + ABI.accLamportsOffset + 8) = 165 := by
    have hAddr : a + ABI.accLamportsOffset + 8 = a + ABI.accDataLenOffset := by
      dsimp only [ABI.accLamportsOffset, ABI.accDataLenOffset]
      rw [UInt64.add_assoc]
      rfl
    have h80Nat : (80 : UInt64).toNat = 80 := rfl
    have h80NoWrap : (a + 80).toNat = a.toNat + 80 :=
      u64_add_toNat_noWrap (by
        have := hSpan.2
        omega)
    have hIn : inAccMem (a + 80) 8 := ⟨by
      have := hSpan.1
      omega, by
      have := hSpan.2
      omega⟩
    have hPre : memReadU64 pre.mem (a + 80) = 165 := (read64 _ hIn).trans hSz
    have hProp : memReadU64 proposed (a + 80) = memReadU64 pre.mem (a + 80) := by
      simp only [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange (s1 := { pre with mem := proposed }) (s2 := pre) hIn.noWrap
        (fun x hx => outside x (hDisj x hx))
    rw [hAddr]
    exact ⟨hPre, hProp.trans hPre⟩
  have h80Nat : (80 : UInt64).toNat = 80 := rfl
  have h88Nat : ABI.accDataOffset.toNat = 88 := rfl
  have h64Nat : (64 : UInt64).toNat = 64 := rfl
  have hS152 : (src.dataPtr + 64).toNat = src.toNat + 152 := by
    have h88 : src.dataPtr.toNat = src.toNat + 88 :=
      u64_add_toNat_noWrap (by
        have := input.sourceSpan.2
        omega)
    have h64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 :=
      u64_add_toNat_noWrap (by
        have := input.sourceSpan.2
        omega)
    omega
  have hD152 : (dst.dataPtr + 64).toNat = dst.toNat + 152 := by
    have h88 : dst.dataPtr.toNat = dst.toNat + 88 :=
      u64_add_toNat_noWrap (by
        have := input.destSpan.2
        omega)
    have h64 : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 :=
      u64_add_toNat_noWrap (by
        have := input.destSpan.2
        omega)
    omega
  have hSrcLen := slotLenProp src input.sourceSpan input.sourceSize (fun x hx h => by
    have h1 := hx.1
    have h2 := hx.2
    have h80 : (src + 80).toNat = src.toNat + 80 :=
      u64_add_toNat_noWrap (by
        have := input.sourceSpan.2
        omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases h with hs | hd
    · have := hs.1
      omega
    · have hDisj := input.srcDstDisjoint
      simp only [spansDisjoint] at hDisj
      have h253 : (253 : UInt64).toNat = 253 := rfl
      have := hd.1
      have := hd.2
      omega)
  have hDstLen := slotLenProp dst input.destSpan input.destSize (fun x hx h => by
    have h1 := hx.1
    have h2 := hx.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h80 : (dst + 80).toNat = dst.toNat + 80 :=
      u64_add_toNat_noWrap (by
        have := input.destSpan.2
        omega)
    rcases h with hs | hd
    · have hDisj := input.srcDstDisjoint
      simp only [spansDisjoint] at hDisj
      have h253 : (253 : UInt64).toNat = 253 := rfl
      have := hs.1
      have := hs.2
      omega
    · have := hd.1
      omega)
  have hMiNeSrc : memEq32 pre.mem mi.keyPtr src.keyPtr = false := by
    cases h : memEq32 pre.mem mi.keyPtr src.keyPtr
    · rfl
    · exact False.elim (input.srcMintDistinct ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp h).symm)
  have hMiNeDst : memEq32 pre.mem mi.keyPtr dst.keyPtr = false := mintDst
  have slotNow (a : AccountView) (h : inAccMem a 88) :
      memReadU64 pre.mem (a + ABI.accLamportsOffset + 8) = s.readU64 (a + ABI.accDataLenOffset) := by
    have hAddr : a + ABI.accLamportsOffset + 8 = a + ABI.accDataLenOffset := by
      dsimp only [ABI.accLamportsOffset, ABI.accDataLenOffset]
      rw [UInt64.add_assoc]
      rfl
    have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 :=
      u64_add_toNat_noWrap (by
        have := h.2
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        omega)
    rw [hAddr]
    have low := h.1
    have high := h.2
    have width : (8 : UInt64).toNat = 8 := rfl
    exact read64 _ ⟨by omega, by omega⟩
  have slotsInv : inv.callerSlots = s.callerSlots := by
    simp [inv, decodeCpiInvocation, preOrig, hOrig]
  have dataLens : cpiDataLensValid pre.mem proposed inv inv.infos = true := by
    refine cpiDataLensValid_of_transfer (inv := inv) actualInfos actualMetas siSize diSize
      hSrcLen.1 hDstLen.1 (slotNow mint (hdr _ (by simp))).symm (slotNow auth authH).symm ?_ ?_ hSrcLen.2 hDstLen.2 hMiNeSrc hMiNeDst ?_ ?_ ?_
    · exact (propInfoLen si (by
        rw [actualInfos]
        exact List.mem_cons_self)).trans siSize
    · exact (propInfoLen di (by
        rw [actualInfos]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans diSize
    · exact propInfoLen ai (by
        rw [actualInfos]
        exact List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · intro hEq
      have eq := input.authCanonical.1 ((keyEq _ _ authH (hdr _ (by simp))).mp hEq)
      subst eq
      exact ⟨siSize, hSrcLen.1, hSrcLen.2⟩
    · intro hEq
      have eq := input.authCanonical.2.1 ((keyEq _ _ authH (hdr _ (by simp))).mp hEq)
      subst eq
      exact ⟨diSize, hDstLen.1, hDstLen.2⟩
  have handler : pre.cpiHandler pre.mem inv = (0, proposed) := by
    rw [handPre, hc, spl _ _ tokenCall]
    exact callee.1
  have baseOk : pre.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (pre.cpiBaselineMem.getD pre.mem) pre.mem pre.callerProgramId
        pre.cpiBaselineSlots = true := by
    intro hSome
    rw [preBase, hBase] at hSome
    have ⟨hValid, hSlotBounds⟩ := input.baseline hSome
    rw [preBase, hBase, preSlots, hSlots, pidPre, caller]
    have hGet : s.cpiBaselineMem.getD pre.mem = s.cpiBaselineMem.getD s.mem := by
      cases hb : s.cpiBaselineMem with
      | none => simp [hb] at hSome
      | some _ => rfl
    rw [hGet]
    exact (cpiDirectDiffValid_congr_curMem (s.cpiBaselineMem.getD s.mem) pre.mem s.mem
      s.callerProgramId s.cpiBaselineSlots above hSlotBounds).trans hValid
  have modeDirect : cpiModeOf pre inv = .direct := by
    unfold cpiModeOf
    have hKey32 : memReadBytes pre.mem inv.progKeyPtr 32 = pubkeyToBytes splTokenProgId := by
      rw [invKey, memReadBytes_32_eq_pubkeyToBytes, pk _ (inAccMem_hdr_key input.tokenSpan)]
      exact congrArg pubkeyToBytes input.tokenKey
    have hNot : pre.linkedCalleeProgs.contains (memReadBytes pre.mem inv.progKeyPtr 32) = false := by
      rw [hKey32, preLinked, hLinked]
      exact Bool.eq_false_iff.mpr input.directMode
    rw [hNot]
    rfl
  have balanced : cpiLamportsBalanced pre.mem proposed inv = true :=
    cpiLamportsBalanced_of_transfer (inv := inv) actualInfos actualMetas outside input.sourceSpan input.destSpan
      input.srcDstDisjoint rfl rfl rfl hMiNeSrc hMiNeDst
      (fun hEq => input.authCanonical.1 ((keyEq _ _ authH (hdr _ (by simp))).mp hEq))
      (fun hEq => input.authCanonical.2.1 ((keyEq _ _ authH (hdr _ (by simp))).mp hEq))
  have pinned : cpiAccountInfosValid pre.mem inv = true := by
    refine cpiAccountInfosValid_of_all pre.mem inv ?_ ?_ (by
      rw [actualInfos]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨input.sourceSlotOk.keyed above slotsInv rfl rfl, input.mintSlotOk.keyed above slotsInv rfl rfl,
        input.destSlotOk.keyed above slotsInv rfl rfl, input.authSlotOk.keyed above slotsInv rfl rfl⟩)
    · rw [actualInfos]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨expectedCpiInfo_pinned s infos src (input.callerSlots src (by simp)),
        expectedCpiInfo_pinned s (infos + 56) mint (input.callerSlots mint (by simp)),
        expectedCpiInfo_pinned s (infos + 112) dst (input.callerSlots dst (by simp)),
        expectedCpiInfo_pinned s (infos + 168) auth (input.callerSlots auth (by simp))⟩
    · rw [actualInfos, show inv.callerSlotPrivileges = s.callerSlotPrivileges from prePriv]
      simp only [si, mi, di, ai, expectedCpiInfo, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨(input.callerSlots src (by simp)).2.2.1, (input.callerSlots mint (by simp)).2.2.1,
        (input.callerSlots dst (by simp)).2.2.1, (input.callerSlots auth (by simp)).2.2.1⟩
  have activeDL := cpiDataLensValid_active pre.mem proposed inv dataLens
  have activeGrowth := cpiNoGrowth pre.mem proposed inv (cpiActiveInfos pre.mem inv)
    (fun info hm => propInfoLen info (cpiActiveInfos_mem hm))
  have invBudget :
      pre.txDataAllocated ≤
        pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv (cpiActiveInfos pre.mem inv) ∧
      pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv (cpiActiveInfos pre.mem inv) ≤
        MAX_TX_DATA_ALLOC := by
    rw [activeGrowth, u64_add_0, usagePre, budget]
    exact ⟨UInt64.le_refl _, input.budget⟩
  have recorded : cpiInfoLensValid inv.callerSlots inv.infos = true := by
    refine cpiInfoLensValid_of fun info member cs found => ?_
    rw [actualInfos] at member
    rw [slotsInv] at found
    have small : info.dataLen = 165 →
        info.dataLen.toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := fun h => by
      rw [h, show (165 : UInt64).toNat = 165 from rfl,
        show MAX_PERMITTED_DATA_INCREASE.toNat = 10240 from rfl]
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact small siSize
    · exact (input.callerSlots mint (by simp)).2.2.2.length found
    · exact small diSize
    · exact (input.callerSlots auth (by simp)).2.2.2.length found
  obtain ⟨post, run⟩ := AgaveAuto.invoke_ok (al := 4) (sp := signers) (sl := count)
    (nonzeroPtr (p := buf) (by omega)) (fun _ => nonzeroPtr (p := infos) (by omega)) (by decide)
    priv pinned activeDL recorded baseOk handler balanced invBudget
  obtain ⟨_, _, _, mem, eq, postSp, _, _, postSlot, postMem, _, _⟩ :=
    sysInvokeSignedC_ok0_elim buf infos 4 signers count pre post run
  change pre.cpiHandler pre.mem inv = _ at eq
  rw [handler] at eq
  injection eq with memEq
  subst mem
  have postEq (x : Ptr) : post.mem x = proposed x := by
    rw [postMem]
    by_cases h : transferBalanceWrites src dst x
    · have allow : cpiAddrWritable pre.mem proposed inv x = true := by
        rcases h with hs | hd
        · exact balanceWriteAllowed
            (mem_cpiActiveInfos_of_writable_head pre.mem inv si [mi, di, ai] actualInfos priv
              (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0) hSrcNo)
            w0 sourceOwn siSize
            ((inAccMem_data (len := 165) sourceH).add_toNat (by decide)) hs
        · have hDstF : (inv.infos.find? fun j => memEq32 pre.mem j.keyPtr di.keyPtr) = some di :=
            hDstFind
          exact balanceWriteAllowed
            (mem_cpiActiveInfos_of_writable_find? pre.mem inv di priv
              (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w2) hDstF hDstNo)
            w2 destOwn diSize
            ((inAccMem_data (len := 165) destH).add_toNat (by decide)) hd
      rw [show decodeCpiInvocation pre.mem buf infos 4 signers count pre.callerProgramId
        pre.txDataAllocated pre.callerSlotPrivileges pre.slot pre.epochStartTimestamp pre.epoch
        pre.leaderScheduleEpoch pre.unixTimestamp pre.rent pre.callerSlots = inv from rfl]
      rw [cpiAddrWritable_mono_mode _ _ _ _ _ allow]
      rfl
    · rw [outside x h]
      split
      · rfl
      · rfl
  have memFrame : MemStackOr st post (transferBalanceWrites src dst) := by
    intro x hx
    rw [postEq, outside x (fun h => hx (.inr h))]
    exact bufFrame x fun h => hx (.inl (Nat.lt_of_lt_of_le h.2 bufHi))
  have invokeMeta := sysInvokeSignedC_preservesMeta buf infos 4 signers count pre 0 post run
  have spent : post.stackSp.toNat ≤ st.stackSp.toNat := by
    rw [postSp, stackPre, natBuf]
    omega
  have execution := runBuf (fun b inf => do
    let rc ← sysInvokeSignedC b inf 4 signers count
    SolanaM.require (rc == 0) rc) () post (bind_step run rfl)
  exact ⟨(), post, ⟨execution, memFrame, spent, postSlot.trans slotPre,
    invokeMeta.2.2.2.2.1.trans timePre, invokeMeta.2.2.1.trans epochPre⟩,
    readBalanceOfMemory postEq sb.noWrap callee.2.1,
    readBalanceOfMemory postEq db.noWrap callee.2.2,
    fun linked => invoke_baseline run (by rw [preBase, hBase, linked])⟩

theorem transferBodyRun {st t : SvmState} {token src mint dst auth : AccountView}
    {p signers amount : Ptr} {dec : UInt8}
    (h0 : st.readU64 (p + 0) = src) (h1 : st.readU64 (p + 8) = mint)
    (h2 : st.readU64 (p + 16) = dst) (h3 : st.readU64 (p + 24) = auth)
    (run : (transferCheckedBuffer token src mint dst auth amount dec fun b infos => do
      let rc ← sysInvokeSignedC b infos 4 signers (if signers == 0 then 0 else 1)
      SolanaM.require (rc == 0) rc) st = .ok () t) :
    transferCheckedBody token p amount dec signers st = .ok () t := by
  unfold transferCheckedBody
  exact bind_step ((loadU64_ok_iff ..).mpr ⟨h0.symm, rfl⟩)
    (bind_step ((loadU64_ok_iff ..).mpr ⟨h1.symm, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨h2.symm, rfl⟩)
        (bind_step ((loadU64_ok_iff ..).mpr ⟨h3.symm, rfl⟩) run)))

/-- A PDA-signed classic SPL Token transfer executes with exact balances and a two-word
    account-memory footprint. The seed pointer can refer to any preserved 32-byte input. -/
@[svm_fwd_rule]
theorem tokenTransferCheckedSigned_succeeds {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 449)
    (seedSpan : inAccMem seed 32) (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    TxExecution (transferBalanceWrites src dst)
      (CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump) s (fun _ t =>
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount) := by
  have lo := room.1
  have hi := room.2
  have maxSp : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have authH := input.authoritySpan
  obtain ⟨st, extend, slot, stamp, epoch, sp, handler, caller, alloc, privSt,
    hBase, hSlots, hLinked, hOrig, h0, h1, h2, h3, tTag, tBump,
    se0, se1, se2, se3, se4, se5, sg0, sg1, mem⟩ :=
    writePda3Sbuf_spec s src mint dst auth tag seed bump (by omega)
  let p := s.stackSp - 104
  have pn : p.toNat = s.stackSp.toNat - 104 := by
    exact u64_sub_toNat_noWrap (by
      change 104 ≤ s.stackSp.toNat
      omega)
  have stRoom : StackRoom st 345 := by
    have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
    exact ⟨by omega, by omega⟩
  have frame : MemStackOr s st (fun _ => False) := by
    intro x hx
    have above := Nat.le_of_not_gt (fun h => hx (.inl h))
    exact mem x (fun h => h.elim (fun hl => by omega) id)
  have signed (pre : SvmState)
      (out : ∀ x, ¬ inSpanNat (st.stackSp - 344) 344 x → pre.mem x = st.mem x)
      (above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
      (pid : pre.callerProgramId = st.callerProgramId) :
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr (p + 88) 1 = true := by
    have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
    have sub := u64_sub_toNat_noWrap (a := st.stackSp) (b := 344) (by
      change 344 ≤ st.stackSp.toNat
      omega)
    have bufN : (st.stackSp - 344).toNat = p.toNat - 344 := by
      rw [sub, stN]
      rfl
    exact pda3_signedBySeeds_ok s st pre seed auth tag bump p callerLen (pid.trans caller)
      (show 0 < p.toNat by omega) (by omega) (stackHi_le_of_accLo seedSpan.1)
        seedSpan.noWrap (stackHi_le_of_accLo authH.1) authH.2
      (fun x hx => out x fun h => by
        have upper : x.toNat < (st.stackSp - 344).toNat + 344 := h.2
        have lower : p.toNat ≤ x.toNat := hx.1
        omega)
      above tTag tBump se0 se1 se2 se3 se4 se5 sg0 sg1 pda offCurve
  have sg : (p + 88).toNat = p.toNat + 88 := offsetNat p 88 88 rfl (by omega)
  have count : (if (p + 88) == 0 then (0 : UInt64) else 1) = 1 := by
    simp [nonzeroPtr (p := p + 88) (by omega)]
  obtain ⟨⟨⟩, post, exec, balances⟩ := transferInvoke (st := st) (signers := p + 88)
    input stRoom frame handler alloc privSt caller hBase hSlots hLinked hOrig fun pre out above pid => by
      have hNz : (p + 88 == 0) = false := beq_false_of_ne (nonzeroPtr (p := p + 88) (by omega))
      simp only [hNz, Bool.false_eq_true, ↓reduceIte]
      exact signed pre out above pid
  have run := transferBodyRun h0 h1 h2 h3 exec.run
  refine ⟨(), post, ⟨?_, (frame.weaken (fun _ h => h.elim)).trans_same exec.mem, ?_, exec.slotEq.trans slot,
    exec.clockUnixTs.trans stamp, exec.clockEpoch.trans epoch⟩, balances⟩
  · rw [tokenTransferCheckedSigned_eq_body]
    exact extend _ () post run
  · exact Nat.le_trans exec.spGe (by
      rw [show st.stackSp = p from sp, pn]
      omega)

/-- A linked runtime need agree with SPL only at token invocations. The record update in
the input checks leaves memory and all caller privileges unchanged. The post-state is ready
for the enclosing callee’s final direct-write check. -/
theorem tokenTransferCheckedSigned_succeeds_linked
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral { s with cpiHandler := defaultCpiHandler } token src mint dst auth amount dec)
    (spl : ∀ m i, isSplTokenV1Inv m i → s.cpiHandler m i = defaultCpiHandler m i)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    TxExecution (transferBalanceWrites src dst)
      (CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump) s
      (fun _ t =>
        splBalance t src = splBalance s src - amount ∧
        splBalance t dst = splBalance s dst + amount ∧
        (s.cpiBaselineMem.isSome = true → t.cpiBaselineMem = some t.mem)) := by
  have lo := room.1
  have hi := room.2
  have maxSp : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have authH := input.authoritySpan
  obtain ⟨st, extend, slot, stamp, epoch, sp, handler, caller, alloc, privSt,
    hBase, hSlots, hLinked, hOrig, h0, h1, h2, h3, tTag, tBump,
    se0, se1, se2, se3, se4, se5, sg0, sg1, mem⟩ :=
    writePda3Sbuf_spec s src mint dst auth tag seed bump (by omega)
  let p := s.stackSp - 104
  have pn : p.toNat = s.stackSp.toNat - 104 := by
    exact u64_sub_toNat_noWrap (by
      change 104 ≤ s.stackSp.toNat
      omega)
  have stRoom : StackRoom st 345 := by
    have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
    exact ⟨by omega, by omega⟩
  have frame : MemStackOr s st (fun _ => False) := by
    intro x hx
    have above := Nat.le_of_not_gt (fun h => hx (.inl h))
    exact mem x (fun h => h.elim (fun hl => by omega) id)
  have signed (pre : SvmState)
      (out : ∀ x, ¬ inSpanNat (st.stackSp - 344) 344 x → pre.mem x = st.mem x)
      (above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
      (pid : pre.callerProgramId = st.callerProgramId) :
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr (p + 88) 1 = true := by
    have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
    have sub := u64_sub_toNat_noWrap (a := st.stackSp) (b := 344) (by
      change 344 ≤ st.stackSp.toNat
      omega)
    have bufN : (st.stackSp - 344).toNat = p.toNat - 344 := by
      rw [sub, stN]
      rfl
    exact pda3_signedBySeeds_ok s st pre seed auth tag bump p callerLen (pid.trans caller)
      (show 0 < p.toNat by omega) (by omega) (stackHi_le_of_accLo seedSpan.1)
        seedSpan.noWrap (stackHi_le_of_accLo authH.1) authH.2
      (fun x hx => out x fun h => by
        have upper : x.toNat < (st.stackSp - 344).toNat + 344 := h.2
        have lower : p.toNat ≤ x.toNat := hx.1
        omega)
      above tTag tBump se0 se1 se2 se3 se4 se5 sg0 sg1 pda offCurve
  have sg : (p + 88).toNat = p.toNat + 88 := offsetNat p 88 88 rfl (by omega)
  have count : (if (p + 88) == 0 then (0 : UInt64) else 1) = 1 := by
    have hNe : p + 88 ≠ 0 := by
      apply nonzeroPtr
      rw [sg]
      omega
    simp [beq_eq_false_iff_ne.mpr hNe]
  obtain ⟨⟨⟩, post, exec, balances⟩ :=
    transferInvokeSignedGeneral (st := st) (signers := p + 88) input spl stRoom frame handler alloc privSt
      caller hBase hSlots hLinked hOrig
      (fun pre out above pid => by
        have hNe : p + 88 ≠ 0 := by
          apply nonzeroPtr
          rw [sg]
          omega
        simpa [hNe] using signed pre out above pid)
  have run := transferBodyRun h0 h1 h2 h3 exec.run
  refine ⟨(), post, ⟨?_, (frame.weaken (fun _ h => h.elim)).trans_same exec.mem, ?_,
    exec.slotEq.trans slot, exec.clockUnixTs.trans stamp, exec.clockEpoch.trans epoch⟩, balances⟩
  · rw [tokenTransferCheckedSigned_eq_body]
    exact extend _ () post run
  · exact Nat.le_trans exec.spGe (by
      rw [show st.stackSp = p from sp, pn]
      omega)

theorem tokenTransferCheckedSigned_succeeds_general
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    TxExecution (transferBalanceWrites src dst)
      (CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump) s
      (fun _ t =>
        splBalance t src = splBalance s src - amount ∧
        splBalance t dst = splBalance s dst + amount) := by
  have eq : { s with cpiHandler := defaultCpiHandler } = s := by rw [← input.handler]
  obtain ⟨r, t, run, debit, credit, _⟩ := tokenTransferCheckedSigned_succeeds_linked (s := s) (eq.symm ▸ input)
    (fun m i _ => by rw [input.handler]) room seedSpan callerLen pda offCurve
  exact ⟨r, t, run, debit, credit⟩

private theorem accountBufferRun (s : SvmState) (src mint dst auth : AccountView) (room : StackRoom s 377) :
    let p := s.stackSp - 32
    ∃ st : SvmState,
      (∀ {α : Type} (k : Ptr → SolanaM α) (r : α) (t : SvmState),
        k p st = .ok r t → accountBuffer src mint dst auth k s = .ok r t) ∧
      st.stackSp = p ∧ st.cpiHandler = s.cpiHandler ∧ st.txDataAllocated = s.txDataAllocated ∧
      st.callerSlotPrivileges = s.callerSlotPrivileges ∧
      st.callerProgramId = s.callerProgramId ∧ st.cpiBaselineMem = s.cpiBaselineMem ∧
      st.cpiBaselineSlots = s.cpiBaselineSlots ∧ st.linkedCalleeProgs = s.linkedCalleeProgs ∧
      st.callerSlots = s.callerSlots ∧
      st.slot = s.slot ∧ st.unixTimestamp = s.unixTimestamp ∧ st.epoch = s.epoch ∧
      st.readU64 (p + 0) = src ∧ st.readU64 (p + 8) = mint ∧
      st.readU64 (p + 16) = dst ∧ st.readU64 (p + 24) = auth ∧
      MemStackOr s st (fun _ => False) := by
  intro buf
  have lo := room.1
  have hi := room.2
  have pn : buf.toNat = s.stackSp.toNat - 32 := u64_sub_toNat_noWrap (by change 32 ≤ s.stackSp.toNat; omega)
  obtain ⟨st, run⟩ : ∃ t, accountBuffer src mint dst auth (fun _ => pure ()) s = .ok () t := ⟨_, rfl⟩
  have metadata : st.stackSp = buf ∧ st.cpiHandler = s.cpiHandler ∧ st.txDataAllocated = s.txDataAllocated ∧
      st.callerSlotPrivileges = s.callerSlotPrivileges ∧
      st.callerProgramId = s.callerProgramId ∧ st.cpiBaselineMem = s.cpiBaselineMem ∧
      st.cpiBaselineSlots = s.cpiBaselineSlots ∧ st.linkedCalleeProgs = s.linkedCalleeProgs ∧
      st.callerSlots = s.callerSlots ∧
      st.slot = s.slot ∧ st.unixTimestamp = s.unixTimestamp ∧ st.epoch = s.epoch := by
    unfold accountBuffer at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have extend {α : Type} (k : Ptr → SolanaM α) (r : α) (t : SvmState) (h : k buf st = .ok r t) :
      accountBuffer src mint dst auth k s = .ok r t := by
    unfold accountBuffer at run ⊢
    cases run
    exact h
  unfold accountBuffer at run
  have hSpLt := s.stackSp.toNat_lt
  svm_symexec run
  have base : buf = p := hp.symm
  have pN : p.toNat = s.stackSp.toNat - 32 := (congrArg UInt64.toNat base).symm.trans pn
  have stackBound : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have word : (8 : UInt64).toNat = 8 := rfl
  have p0 : (p + 0).toNat = p.toNat := by rw [u64_add_0]
  have p8 := offsetNat p 8 8 rfl (by omega)
  have p16 := offsetNat p 16 16 rfl (by omega)
  have p24 := offsetNat p 24 24 rfl (by omega)
  have allocMem : s₁.mem = s.mem := by rw [hs₁]; rfl
  refine ⟨st, extend, metadata.1, metadata.2.1, metadata.2.2.1, metadata.2.2.2.1,
    metadata.2.2.2.2.1, metadata.2.2.2.2.2.1, metadata.2.2.2.2.2.2.1,
    metadata.2.2.2.2.2.2.2.1, metadata.2.2.2.2.2.2.2.2.1,
    metadata.2.2.2.2.2.2.2.2.2.1, metadata.2.2.2.2.2.2.2.2.2.2.1,
    metadata.2.2.2.2.2.2.2.2.2.2.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [base]
    change st.readU64 (p + 0) = src
    rw [hs₅, readU64_writeU64_disjoint_span, hs₄, readU64_writeU64_disjoint_span,
      hs₃, readU64_writeU64_disjoint_span, hs₂, SvmState.readU64_writeU64_same] <;>
      first | omega | (unfold spansDisjoint; omega)
  · rw [base]; svm_frame_close
  · rw [base]; svm_frame_close
  · rw [base]; svm_frame_close
  · intro x hx
    have above := Nat.le_of_not_gt (fun h => hx (.inl h))
    have fit : ¬ (x.toNat < s.stackSp.toNat ∨ False) := fun h => h.elim (by omega) id
    exact (show SymExec.MemBelowSpOr s st (fun _ => False) by svm_frame_close) x fit

/-- A transaction signer authorizes a classic SPL Token transfer without PDA seeds. -/
@[svm_fwd_rule]
theorem tokenTransferChecked_succeeds {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 377)
    (signer : SplTokenSpecs.accCallerSigner s auth = true) :
    TxExecution (transferBalanceWrites src dst)
      (CPI.tokenTransferChecked token src mint dst auth amount dec) s (fun _ t =>
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount) := by
  have lo := room.1
  have hi := room.2
  obtain ⟨st, extend, sp, hand, budget, privSt, caller, hBase, hSlots, hLinked, hOrig,
      slot, stamp, epoch, h0, h1, h2, h3, frame⟩ :=
    accountBufferRun s src mint dst auth room
  have sn : st.stackSp.toNat = s.stackSp.toNat - 32 := by
    rw [sp, u64_sub_toNat_noWrap (by change 32 ≤ s.stackSp.toNat; omega)]
    rfl
  have stRoom : StackRoom st 345 := ⟨by omega, by omega⟩
  obtain ⟨⟨⟩, post, exec, balances⟩ := transferInvoke (signers := 0) input stRoom frame hand budget
    privSt caller hBase hSlots hLinked hOrig (fun _ _ _ _ => by simp [signer])
  refine ⟨(), post, ⟨?_, ?_, Nat.le_trans exec.spGe (by omega),
    exec.slotEq.trans slot, exec.clockUnixTs.trans stamp, exec.clockEpoch.trans epoch⟩, balances⟩
  · rw [tokenTransferChecked_eq_body]
    exact extend _ () post (transferBodyRun h0 h1 h2 h3 exec.run)
  · exact (frame.weaken (fun _ h => h.elim)).trans_same exec.mem

/-- Transfer postconditions stated independently of the richer transaction execution certificate. -/
structure TransferPost (src dst : AccountView) (amount : UInt64) (s t : SvmState) : Prop where
  sourceBalance : splBalance t src = splBalance s src - amount
  destBalance : splBalance t dst = splBalance s dst + amount
  memory : MemStackOr s t (transferBalanceWrites src dst)

theorem TransferPost.unchanged {src dst : AccountView} {amount : UInt64} {s t : SvmState}
    (post : TransferPost src dst amount s t) {base size : Ptr}
    (span : SpanValid base size) (disjoint : Avoids base size (transferBalanceWrites src dst)) :
    AccMemUnchanged s t base size :=
  post.memory.accMemUnchanged span disjoint

theorem tokenTransferCheckedSigned_exec_ok {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 449)
    (seedSpan : inAccMem seed 32) (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ t, CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
      TransferPost src dst amount s t := by
  obtain ⟨⟨⟩, t, exec, debit, credit⟩ := tokenTransferCheckedSigned_succeeds input room seedSpan callerLen pda offCurve
  exact ⟨t, exec.run, ⟨debit, credit, exec.mem⟩⟩

theorem tokenTransferCheckedSigned_exec_ok_general
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ t,
      CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
      TransferPost src dst amount s t := by
  obtain ⟨⟨⟩, t, exec, debit, credit⟩ :=
    tokenTransferCheckedSigned_succeeds_general input room seedSpan callerLen pda offCurve
  exact ⟨t, exec.run, ⟨debit, credit, exec.mem⟩⟩

theorem tokenTransferCheckedSigned_exec_ok_nonCanonical
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ t,
      CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
      TransferPost src dst amount s t :=
  tokenTransferCheckedSigned_exec_ok_general input room seedSpan callerLen pda offCurve

theorem tokenTransferChecked_exec_ok {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 377)
    (signer : SplTokenSpecs.accCallerSigner s auth = true) :
    ∃ t, CPI.tokenTransferChecked token src mint dst auth amount dec s = .ok () t ∧
      TransferPost src dst amount s t := by
  obtain ⟨⟨⟩, t, exec, debit, credit⟩ := tokenTransferChecked_succeeds input room signer
  exact ⟨t, exec.run, ⟨debit, credit, exec.mem⟩⟩

section Primitives

/-- Read a little-endian signed 64-bit value. -/
@[inline] def loadI64 (base off : Ptr) : SolanaM Int64 := do
  let bits ← loadU64 base off
  pure bits.toInt64

/-- Check the serialized account owner against the pubkey at `owner`. -/
@[svm_fwd_rule]
theorem loadI64_exec (p off : Ptr) (s : SvmState) :
    TxExecState (fun _ => False) (loadI64 p off) s (s.readI64 (p + off)) s :=
  fwd_of_eq rfl

@[svm_fwd_rule]
theorem storeI64_exec (p off : Ptr) (v : Int64) (s : SvmState)
    (nowrap : (p + off).toNat + 8 ≤ 2 ^ 64) :
    TxExecState (inSpan (p + off) 8) (StructUpdateAuto.storeI64 p off v) s ()
      (s.writeU64 (p + off) v.toUInt64) :=
  fwd_storeU64 p off v.toUInt64 s nowrap

private theorem memsetClock (dst val len : Ptr) (n : Nat) (s : SvmState) :
    SameClockStack s (sysMemset.loop dst val len n s) := by
  induction n generalizing s with
  | zero =>
    rw [sysMemset.loop.eq_1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    rw [sysMemset.loop.eq_2]
    exact SameClockStack.trans ⟨rfl, rfl, rfl, rfl⟩ (ih _)

@[svm_fwd_rule]
theorem zeroBytes_exec (p len : Ptr) (s : SvmState) (nowrap : p.toNat + len.toNat ≤ 2 ^ 64)
    (valid : p ≠ 0 ∨ len = 0) :
    TxExecution (inSpan p len) (StructUpdateAuto.zeroBytes p len) s (fun _ t =>
      ∀ i, i < len.toNat → t.mem (p + UInt64.ofNat i) = 0) := by
  let t := sysMemset.loop p 0 len len.toNat s
  have run : StructUpdateAuto.zeroBytes p len s = .ok () t := by
    rcases valid with hn | hz
    · simp [StructUpdateAuto.zeroBytes, memset, sysMemset_eq_loop, beq_false_of_ne hn, t]
    · subst len
      simp [StructUpdateAuto.zeroBytes, memset, sysMemset_eq_loop, sysMemset.loop, t]
  have clock := memsetClock p 0 len len.toNat s
  have writes := StructUpdateAuto.zeroBytes_writesWithin nowrap s () t run
  exact ⟨(), t, ⟨run, fun x h => writes x (fun hx => h (.inr hx)),
    Nat.le_of_eq (congrArg UInt64.toNat clock.1), clock.2.1, clock.2.2.1, clock.2.2.2⟩,
    (StructUpdateAuto.zeroBytes_step run).byte nowrap⟩

@[svm_fwd_rule]
theorem requireOwner_exec (a : AccountView) (owner err : UInt64) (s : SvmState)
    (h : accOwner s a = readPubkey s owner) :
    TxExecState (fun _ => False) (requireOwner a owner err) s () s :=
  fwd_requireKeyEq _ _ _ _ h

@[svm_fwd_rule]
theorem requireDataLen_exec (a : AccountView) (size err : UInt64) (s : SvmState)
    (h : s.readU64 (a + ABI.accDataLenOffset) = size) :
    TxExecState (fun _ => False) (requireDataLen a size err) s () s :=
  fwd_of_eq (bind_step (fwd_dataLen a s).run (require_succeeds _ _ _ (beq_iff_eq.mpr h)))

@[svm_fwd_rule]
theorem mulDiv64Ceil_exec (a b d : UInt64) (s : SvmState)
    (nonzero : d ≠ 0) (fits : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    TxExecution (fun _ => False) (Math.mulDiv64Ceil a b d) s
      (fun r _ => r.toNat = ceilMulDiv a.toNat b.toNat d.toNat) := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64Ceil_succeeds_full a b d s nonzero fits room
  exact ⟨r, t, TxExecState.of_meta run (MemStackOr.of_stack_writes _ frame) step.2
    (mulDiv64Ceil_preservesMeta a b d), val⟩

end Primitives

/-- Execute registered actions, then try the memory, Agave and typed-record closers. -/
syntax "svm_fwd_run" (" using " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| svm_fwd_run) =>
    `(tactic| (svm_fwd; all_goals try solve
      | svm_frame_close
      | svm_agave_close
      | svm_struct_update))
  | `(tactic| svm_fwd_run using [$rules,*]) =>
    `(tactic| (svm_fwd using [$rules,*]; all_goals try solve
      | svm_frame_close
      | svm_agave_close
      | svm_struct_update))

namespace SelfTest

open Lean Elab Tactic in
local elab "check_forward_budget " label:str limit:num proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ limit.getNat * 1000 then
    throwError "{label.getString} used {used / 1000} heartbeats (limit {limit.getNat})"
  logInfo m!"{label.getString}: {used / 1000} heartbeats"

private def balanceHandler (owner : AccountView) (p : Ptr) : SolanaM UInt64 := do
  requireSigner owner
  let current ← loadU64 p 0
  let next ← checkedAdd64 current 1
  storeU64 p 0 next
  let _ ← loadU64 p 8
  let _ ← loadU64 p 16
  let _ ← loadU64 p 24
  let _ ← loadU64 p 32
  let _ ← loadU64 p 40
  let _ ← loadU64 p 48
  let _ ← loadU64 p 56
  let _ ← loadU64 p 64
  let _ ← loadU64 p 72
  let _ ← loadU64 p 80
  let _ ← loadU64 p 88
  let _ ← loadU64 p 96
  let _ ← loadU64 p 104
  let _ ← loadU64 p 112
  let _ ← loadU64 p 120
  let _ ← loadU64 p 128
  let _ ← loadU64 p 136
  let _ ← loadU64 p 144
  let _ ← loadU64 p 152
  let _ ← loadU64 p 160
  loadU64 p 0

private theorem twentyFiveActions (owner : AccountView) (p : Ptr) (s : SvmState)
    (signer : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0)
    (fits : (s.readU64 (p + 0)).toNat + (1 : UInt64).toNat < 2 ^ 64)
    (span : (p + 0).toNat + 8 ≤ 2 ^ 64) :
    ∃ t, balanceHandler owner p s = .ok (s.readU64 (p + 0) + 1) t ∧
      t.readU64 p = s.readU64 (p + 0) + 1 := by
  check_forward_budget "25-action constructive handler" 15000
    svm_fwd_run

private def signedTransferHandler (token src mint dst auth : AccountView)
    (amount : UInt64) (dec : UInt8) (tag : UInt32) (seed : Ptr) (bump : UInt8) : SvmProgram := fun _ => do
  requireWritable src
  requireWritable dst
  let _ ← loadU64 src.dataPtr 0
  let _ ← loadU64 src.dataPtr 8
  let _ ← loadU64 src.dataPtr 16
  let _ ← loadU64 dst.dataPtr 0
  let _ ← loadU64 dst.dataPtr 8
  let _ ← loadU64 dst.dataPtr 16
  let _ ← loadU64 mint.dataPtr 0
  let _ ← loadU64 mint.dataPtr 8
  let _ ← loadU64 mint.dataPtr 16
  let _ ← loadU8 src.dataPtr 100
  let _ ← loadU8 src.dataPtr 101
  let _ ← loadU8 src.dataPtr 102
  let _ ← loadU8 src.dataPtr 103
  let _ ← loadU8 dst.dataPtr 100
  let _ ← loadU8 dst.dataPtr 101
  let _ ← loadU8 dst.dataPtr 102
  let actual ← loadU8 mint.dataPtr 44
  SolanaM.require (actual == dec) Err.invalidAccountData
  CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump

private theorem signedTransferRun {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    {token src mint dst auth : AccountView} {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputs (serializeTx c metas [] ix pid) token src mint dst auth amount dec)
    (wSrc : (serializeTx c metas [] ix pid).readU8 (src + ABI.accIsWritableOffset) ≠ 0)
    (wDst : (serializeTx c metas [] ix pid).readU8 (dst + ABI.accIsWritableOffset) ≠ 0)
    (room : StackRoom (serializeTx c metas [] ix pid) 449) (seedSpan : inAccMem seed 32)
    (callerLen : (serializeTx c metas [] ix pid).callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey (serializeTx c metas [] ix pid) seed) bump)
      (serializeTx c metas [] ix pid).callerProgramId =
      pubkeyToBytes (accKey (serializeTx c metas [] ix pid) auth))
    (offCurve : ConcreteIsOffCurvePda (accKey (serializeTx c metas [] ix pid) auth)) :
    ∃ t, signedTransferHandler token src mint dst auth amount dec tag seed bump ACC_MEM_LO
        (serializeTx c metas [] ix pid) = .ok () t ∧
      splBalance t dst = splBalance (serializeTx c metas [] ix pid) dst + amount := by
  check_forward_budget "20 handler actions and a signed SPL CPI" 20000
    have mintDecimals : ((serializeTx c metas [] ix pid).readU8 (mint.dataPtr + 44) == dec) = true :=
      beq_iff_eq.mpr input.mintDecimals
    have run : ∃ t, signedTransferHandler token src mint dst auth amount dec tag seed bump ACC_MEM_LO
        (serializeTx c metas [] ix pid) = .ok () t ∧
        splBalance t dst = splBalance (serializeTx c metas [] ix pid) dst + amount := by
      svm_fwd_run
    exact run

/-- Positive regression (Grok R109 High): `auth` equal to the `src` view is a legal SPL shape,
because the authority is not size-checked, so the general success theorem still applies and
`authCanonical` confirms the alias really is the same view. Arbitrary trailing accounts are
extra state slots outside the fixed four-account CPI, so they cannot enter the premises. -/
private theorem signedTransferGeneral_srcAuthAlias
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (alias : auth = src) (trailers : List AccountView)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ t,
      CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
      TransferPost src dst amount s t := by
  have _ : auth = src := input.authCanonical.1 (congrArg (accKey s) alias)
  have _ := trailers
  exact tokenTransferCheckedSigned_exec_ok_general input room seedSpan callerLen pda offCurve

/-- Negative regression (Grok R109 High): `TransferInputsGeneral` rejects a `src`/`mint` key
alias. The alias cannot serve as the structure's own `srcMintDistinct` witness, and the field
refutes the aliased configuration outright. -/
example {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (input : TransferInputsGeneral s token src mint dst auth amount decimals)
    (alias : accKey s src = accKey s mint) : False := by
  fail_if_success
    have rebuilt : TransferInputsGeneral s token src mint dst auth amount decimals :=
      { input with srcMintDistinct := alias }
  exact input.srcMintDistinct alias

/-- Negative regression (Grok R109 Medium): an overlapping `mint = src + 8` is rejected. The
overlap equation cannot serve as the structure's `srcMintDisjoint` witness, and the
disjointness field refutes the overlap arithmetically (the `src` slot fits without wrapping). -/
example {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (input : TransferInputsGeneral s token src mint dst auth amount decimals)
    (hOvl : mint = src + 8) : False := by
  fail_if_success
    have rebuilt : TransferInputsGeneral s token src mint dst auth amount decimals :=
      { input with srcMintDisjoint := hOvl }
  have hd := input.srcMintDisjoint
  rw [hOvl] at hd
  simp only [spansDisjoint] at hd
  have noWrap : (src + 8).toNat = src.toNat + 8 :=
    u64_add_toNat_noWrap (by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hSpan := input.sourceSpan.2
      omega)
  rw [noWrap] at hd
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  rw [h253, h170] at hd
  have contra : False := by
    rcases hd with hLeft | hRight
    · omega
    · omega
  exact contra

example {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (_alias : accKey s src = accKey s mint) (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) : True := by
  have _ := input
  have _ := room
  have _ := seedSpan
  have _ := callerLen
  have _ := pda
  have _ := offCurve
  fail_if_success
    have : ∃ t,
        CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
        TransferPost src dst amount s t := by
      exact tokenTransferCheckedSigned_exec_ok input room seedSpan callerLen pda offCurve
  trivial

end SelfTest

end LeanSVM.Verify.ConstructiveAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ConstructiveAuto."
