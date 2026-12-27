import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Compiler.CpiClear

/-!
# What a call made by `invokeSigned` reads, and that the run asks the handler about nothing else (`lean-svm#173`)

`invoke_unread`: after `marshal`, everything the decoded call points to is in the reserved buffer, in the account
input or in the instruction data, so outside any `priv` that avoids those. `invokeSigned_guard`: under the guarded
handler the run is the same, if the call it builds is clear.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CpiInvokeClear

open LeanSVM MathSpecs AccountFrameAuto DispatchAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Compiler.CpiClear LeanSVM.Compiler.StackHostFree
open LeanSVM.Compiler.RuntimeCpiPrivacy

/-- The run does not read the handler and does not replace it. -/
def Blind {α : Type} (act : SolanaM α) : Prop :=
  ∀ (g : Handler) (s : SvmState), act { s with cpiHandler := g } = setHandler g (act s)

theorem Blind.pure {α : Type} (a : α) : Blind (Pure.pure a : SolanaM α) := fun _ _ => rfl

theorem Blind.bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} (first : Blind act)
    (rest : ∀ a, Blind (next a)) : Blind (act >>= next) := by
  intro g s
  change SolanaM.bind act next { s with cpiHandler := g } = setHandler g (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [first g s]
  cases act s with
  | ok a t => exact rest a g t
  | err c t => rfl

theorem Blind.kept {α : Type} {act : SolanaM α} (blind : Blind act) {s t : SvmState} {a : α}
    (run : act s = .ok a t) : t.cpiHandler = s.cpiHandler := by
  have h := blind s.cpiHandler s
  rw [show ({ s with cpiHandler := s.cpiHandler } : SvmState) = s from rfl, run] at h
  have same := congrArg SvmState.cpiHandler (SvmStep.ok.inj h).2
  exact same

private theorem writeU8_cpi (s : SvmState) (g : Handler) (p : UInt64) (v : UInt8) :
    ({ s with cpiHandler := g } : SvmState).writeU8 p v = { s.writeU8 p v with cpiHandler := g } := rfl

private theorem writeU64_cpi (s : SvmState) (g : Handler) (p v : UInt64) :
    ({ s with cpiHandler := g } : SvmState).writeU64 p v = { s.writeU64 p v with cpiHandler := g } := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, writeU8_cpi]

theorem storeU8_blind (p o : UInt64) (v : UInt8) : Blind (storeU8 p o v) := fun g s => by
  unfold storeU8 rawStoreU8
  rw [writeU8_cpi]
  rfl

theorem storeU64_blind (p o v : UInt64) : Blind (storeU64 p o v) := fun g s => by
  unfold storeU64 rawStoreU64
  rw [writeU64_cpi]
  rfl

theorem loadU8_blind (p : UInt64) : Blind (rawLoadU8 p) := fun _ _ => rfl

theorem dataLen_blind (a : AccountView) : Blind (AccountView.dataLen a) := fun _ _ => rfl

theorem writeAccountInfo_blind (p : Ptr) (a : AccountView) : Blind (CPI.writeAccountInfo p a) := by
  unfold CPI.writeAccountInfo
  refine (dataLen_blind a).bind fun _ => (loadU8_blind _).bind fun _ => (loadU8_blind _).bind fun _ =>
    (loadU8_blind _).bind fun _ => ?_
  refine (storeU64_blind _ _ _).bind fun _ => (storeU64_blind _ _ _).bind fun _ => (storeU64_blind _ _ _).bind fun _ =>
    (storeU64_blind _ _ _).bind fun _ => (storeU64_blind _ _ _).bind fun _ => (storeU64_blind _ _ _).bind fun _ => ?_
  exact (storeU8_blind _ _ _).bind fun _ => (storeU8_blind _ _ _).bind fun _ => storeU8_blind _ _ _

theorem requireNotProgram_blind (a : AccountView) (w : UInt8) : Blind (CPI.requireNotProgram a w) := by
  unfold CPI.requireNotProgram
  split
  · exact Blind.pure ()
  · exact (loadU8_blind _).bind fun x => fun _ _ => by unfold SolanaM.require; split <;> rfl

theorem writeMeta_blind (p : Ptr) (a : AccountView) (w sg : UInt8) : Blind (CPI.writeMeta p a w sg) := by
  unfold CPI.writeMeta
  exact (requireNotProgram_blind _ _).bind fun _ => (storeU64_blind _ _ _).bind fun _ =>
    (storeU8_blind _ _ _).bind fun _ => storeU8_blind _ _ _

theorem writeInstruction_blind (p pk mp nm dp dl : UInt64) : Blind (CPI.writeInstruction p pk mp nm dp dl) := by
  unfold CPI.writeInstruction
  exact (storeU64_blind _ _ _).bind fun _ => (storeU64_blind _ _ _).bind fun _ => (storeU64_blind _ _ _).bind fun _ =>
    (storeU64_blind _ _ _).bind fun _ => storeU64_blind _ _ _

theorem writeInfosList_blind (views : List AccountView) : ∀ p, Blind (writeInfosList p views) := by
  induction views with
  | nil => exact fun _ => Blind.pure ()
  | cons a rest ih => exact fun p => (writeAccountInfo_blind p a).bind fun _ => ih (p + 56)

theorem writeMetasList_blind (entries : List MetaEntry) : ∀ p, Blind (writeMetasList p entries) := by
  induction entries with
  | nil => exact fun _ => Blind.pure ()
  | cons e rest ih => exact fun p => (writeMeta_blind p _ _ _).bind fun _ => ih (p + 16)

theorem marshal_blind (call : CpiCallArgs) (program : AccountView) (ix : ByteSlice) (entries : List MetaEntry)
    (views : List AccountView) : Blind (marshal call program ix entries views) :=
  (writeInfosList_blind views _).bind fun _ => (writeMetasList_blind entries _).bind fun _ =>
    writeInstruction_blind _ _ _ _ _ _

theorem stackAlloc_blind (size : UInt64) : Blind (stackAlloc size) := by
  intro g s
  unfold stackAlloc rawStackAlloc
  rfl

variable [GuardCode] in
/-- **Under the guarded handler `invokeSigned` runs the same**, if the call it builds is clear. -/
theorem invokeSigned_guard {C : Clear} (reserve : UInt64) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) (groups count : Ptr) (s : SvmState)
    (clear : ∀ buf t u, stackAlloc reserve s = .ok buf t →
      marshal (callArgs buf entries views groups count) program ix entries views t = .ok () u →
      C u.mem ((callArgs buf entries views groups count).inv u)) :
    invokeSigned reserve program ix entries views groups count
        { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler) (invokeSigned reserve program ix entries views groups count s) := by
  unfold invokeSigned
  change SolanaM.bind _ _ _ = setHandler _ (SolanaM.bind _ _ s)
  unfold SolanaM.bind
  rw [stackAlloc_blind reserve _ s]
  cases alloc : stackAlloc reserve s with
  | err c t => rfl
  | ok buf t =>
    dsimp only
    change SolanaM.bind _ _ _ = setHandler _ (SolanaM.bind _ _ t)
    unfold SolanaM.bind
    rw [marshal_blind _ _ _ _ _ _ t]
    cases wrote : marshal (callArgs buf entries views groups count) program ix entries views t with
    | err c u => rfl
    | ok a u =>
      dsimp only
      have kept : u.cpiHandler = s.cpiHandler :=
        ((marshal_blind _ _ _ _ _).kept wrote).trans ((stackAlloc_blind reserve).kept alloc)
      have same := invoke_same buf (callArgs buf entries views groups count).infosPtr
        (callArgs buf entries views groups count).infosLen groups count (guardHandler C s.cpiHandler) u (by
          rw [kept]
          exact ite_eq_left (clear buf t u alloc wrote))
      change SolanaM.bind _ _ _ = setHandler _ (SolanaM.bind _ _ u)
      unfold SolanaM.bind
      rw [same]
      cases sysInvokeSignedC buf (callArgs buf entries views groups count).infosPtr
          (callArgs buf entries views groups count).infosLen groups count u with
      | err c w => rfl
      | ok rc w =>
        simp only [setHandler, SolanaM.require]
        split <;> rfl

/-- A span of account input is outside a `priv` that lies below the input. -/
theorem input_vis {priv : Ptr → Prop} (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {p : UInt64} {n : Nat}
    (lo : ACC_MEM_LO.toNat ≤ p.toNat) (hi : p.toNat + n ≤ 2 ^ 64) : SpanVis priv p n := by
  intro off h hp
  have eq : (p + UInt64.ofNat off).toNat = p.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
  have := low _ hp
  omega

/-! ## What the built call reads -/

theorem metas_keys (entries : List MetaEntry) :
    ∀ m ∈ expectedCpiMetasList entries, ∃ e ∈ entries, m.pubkeyPtr = AccountView.keyPtr e.1 := by
  induction entries with
  | nil => exact fun _ h => nomatch h
  | cons e rest ih =>
    intro m h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨e, List.mem_cons_self, rfl⟩
    · obtain ⟨f, inside, eq⟩ := ih m h
      exact ⟨f, List.mem_cons_of_mem _ inside, eq⟩

theorem infos_at (s : SvmState) (views : List AccountView) :
    ∀ (p : Ptr) info, info ∈ expectedCpiInfosList s p views →
      ∃ a ∈ views, ∃ i < views.length, info = expectedCpiInfo s (p + UInt64.ofNat (56 * i)) a := by
  induction views with
  | nil => exact fun _ _ h => nomatch h
  | cons a rest ih =>
    intro p info h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, List.mem_cons_self, 0, Nat.zero_lt_succ _, by simp⟩
    · obtain ⟨b, inside, i, small, eq⟩ := ih (p + 56) info h
      refine ⟨b, List.mem_cons_of_mem _ inside, i + 1, Nat.succ_lt_succ small, ?_⟩
      rw [eq, show p + 56 + UInt64.ofNat (56 * i) = p + UInt64.ofNat (56 * (i + 1)) from by
        rw [UInt64.add_assoc, Nat.mul_add, Nat.add_comm (56 * i), UInt64.ofNat_add]
        rfl]

/-- A part of a shown span is shown. -/
private theorem sub_vis {priv : Ptr → Prop} {p : UInt64} {n : Nat} (h : SpanVis priv p n) (k len : Nat)
    (fits : k + len ≤ n) : SpanVis priv (p + UInt64.ofNat k) len := by
  intro off small
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  exact h (k + off) (by omega)

/-- **The call that `invokeSigned` builds reads nothing private**, if `priv` avoids the reserved buffer, lies below
    the account input and avoids the instruction data. `slots` is about the accounts the runtime serialized, not
    about what the program builds. -/
theorem invoke_unread {priv : Ptr → Prop} {s u : SvmState} {reserve : UInt64} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (prep : marshal (callArgs (s.stackSp - reserve) entries views groups count) program ix entries views
      { s with stackSp := s.stackSp - reserve } = .ok () u)
    (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat)
    (buffer : SpanVis priv (s.stackSp - reserve) reserve.toNat)
    (data : SpanVis priv ix.ptr ix.len.toNat)
    (programAt : ACC_MEM_LO.toNat ≤ program.toNat ∧ program.toNat + 88 ≤ 2 ^ 64)
    (entriesAt : ∀ e ∈ entries, ACC_MEM_LO.toNat ≤ e.1.toNat ∧ e.1.toNat + 88 ≤ 2 ^ 64)
    (viewsAt : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64)
    (slots : ∀ cs ∈ ((callArgs (s.stackSp - reserve) entries views groups count).inv u).callerSlots,
      SpanVis priv cs.info.keyPtr 32 ∧ SpanVis priv cs.info.ownerPtr 32 ∧ SpanVis priv cs.info.lamportsPtr 8 ∧
      SpanVis priv cs.info.dataPtr cs.info.dataLen.toNat) :
    Unread priv u.mem ((callArgs (s.stackSp - reserve) entries views groups count).inv u) := by
  have spLt := s.stackSp.toNat_lt
  have top : (s.stackSp - reserve).toNat = s.stackSp.toNat - reserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 room.1)
  have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have spec := (marshal_spec (gap := 0) (s := s) (u := u) (buf := s.stackSp - reserve) (groups := groups)
    (count := count) (program := program) (ix := ix) (entries := entries) (views := views)
    (by have := room.1; omega) room.2 (fun a h => ⟨(viewsAt a h).1, by have := (viewsAt a h).2; omega⟩) prep).1
  simp only [Nat.add_zero] at spec
  change CpiInvokeSpec s u (callArgs (s.stackSp - reserve) entries views groups count) program ix entries views at spec
  have header : u.readU64 (s.stackSp - reserve + 8) = s.stackSp - reserve + 40 ∧
      u.readU64 (s.stackSp - reserve + 16) = UInt64.ofNat entries.length := by
    obtain ⟨⟨⟩, v, _, run⟩ := (bind_ok_iff ..).mp prep
    obtain ⟨⟨⟩, w, _, instr⟩ := (bind_ok_iff ..).mp run
    have := room.2
    obtain ⟨_, _, _, _, _, mp, num, _⟩ := LeanSVM.Verify.writeInstruction_ok_spec _ _ _ _ _ _ w u (by
      have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
      change (s.stackSp - reserve).toNat + 40 ≤ 2 ^ 64
      rw [top]
      omega) instr
    exact ⟨mp, num⟩
  have input : ∀ (p : UInt64) (n : Nat), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + n ≤ 2 ^ 64 → SpanVis priv p n :=
    fun p n lo hi => input_vis low lo hi
  have field : ∀ (a : UInt64) (k n : Nat), ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + (k + n) ≤ 2 ^ 64 →
      SpanVis priv (a + UInt64.ofNat k) n := by
    intro a k n lo hi off small
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact input a (k + n) lo hi (k + off) (by omega)
  have key : ∀ a : AccountView, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 ≤ 2 ^ 64 →
      SpanVis priv (AccountView.keyPtr a) 32 := fun a lo hi => field a 8 32 lo (by omega)
  have metasLen : (UInt64.ofNat entries.length).toNat = entries.length :=
    Nat.mod_eq_of_lt (by have := reserve.toNat_lt; omega)
  have metasPtr : ((callArgs (s.stackSp - reserve) entries views groups count).inv u).metasPtr =
      s.stackSp - reserve + 40 := header.1
  have metasNum : ((callArgs (s.stackSp - reserve) entries views groups count).inv u).metasLen =
      UInt64.ofNat entries.length := header.2
  have metaKeys : ∀ m ∈ decodeCpiMetas u.mem
      ((callArgs (s.stackSp - reserve) entries views groups count).inv u).metasPtr
      ((callArgs (s.stackSp - reserve) entries views groups count).inv u).metasLen.toNat,
      SpanVis priv m.pubkeyPtr 32 := by
    intro m h
    rw [spec.metas] at h
    obtain ⟨e, inside, eq⟩ := metas_keys entries m h
    exact eq ▸ key e.1 (entriesAt e inside).1 (entriesAt e inside).2
  have infos : ∀ info ∈ ((callArgs (s.stackSp - reserve) entries views groups count).inv u).infos,
      SpanVis priv info.keyPtr 32 ∧ SpanVis priv info.ownerPtr 32 ∧ SpanVis priv info.lamportsPtr 8 ∧
      SpanVis priv info.dataPtr info.dataLen.toNat ∧ SpanVis priv info.infoPtr 56 := by
    intro info h
    rw [spec.infos] at h
    obtain ⟨a, inside, i, small, rfl⟩ := infos_at s views _ info h
    obtain ⟨lo, hi⟩ := viewsAt a inside
    refine ⟨key a lo (by omega), field a 40 32 lo (by omega), field a 72 8 lo (by omega),
      field a 88 _ lo (by change a.toNat + (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) ≤ _; omega), ?_⟩
    change SpanVis priv (s.stackSp - reserve + UInt64.ofNat (40 + 16 * entries.length) + UInt64.ofNat (56 * i)) 56
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact sub_vis buffer _ 56 (by omega)
  refine ⟨⟨?_, ?_, ?_, metaKeys, fun idx info h => ?_, fun cs h => ?_⟩, fun info h => (infos info h).2.2.2.2⟩
  · rw [spec.programPtr]
    exact key program programAt.1 programAt.2
  · rw [spec.dataPtr, spec.dataLen]
    exact data
  · rw [metasPtr, metasNum, metasLen]
    exact sub_vis buffer 40 _ (by omega)
  · obtain ⟨k, o, l, d, _⟩ := infos info h
    exact ⟨rfl, rfl, k, o, l, d⟩
  · obtain ⟨k, o, l, d⟩ := slots cs h
    exact ⟨k, fun _ _ => ⟨fun _ _ => ⟨rfl, rfl⟩, o, l, d⟩⟩

variable [GuardCode] in
/-- **The one lemma for a program's call**: under the handler that fails every call reading anything private,
    `invokeSigned` runs as without it. The premises are about where the buffer, the input and the data lie. -/
theorem invokeSigned_private {priv : Ptr → Prop} {s : SvmState} {reserve : UInt64} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat)
    (buffer : SpanVis priv (s.stackSp - reserve) reserve.toNat)
    (data : SpanVis priv ix.ptr ix.len.toNat)
    (programAt : ACC_MEM_LO.toNat ≤ program.toNat ∧ program.toNat + 88 ≤ 2 ^ 64)
    (entriesAt : ∀ e ∈ entries, ACC_MEM_LO.toNat ≤ e.1.toNat ∧ e.1.toNat + 88 ≤ 2 ^ 64)
    (viewsAt : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64)
    (slots : ∀ u, marshal (callArgs (s.stackSp - reserve) entries views groups count) program ix entries views
        { s with stackSp := s.stackSp - reserve } = .ok () u →
      ∀ cs ∈ ((callArgs (s.stackSp - reserve) entries views groups count).inv u).callerSlots,
        SpanVis priv cs.info.keyPtr 32 ∧ SpanVis priv cs.info.ownerPtr 32 ∧ SpanVis priv cs.info.lamportsPtr 8 ∧
        SpanVis priv cs.info.dataPtr cs.info.dataLen.toNat) :
    invokeSigned reserve program ix entries views groups count
        { s with cpiHandler := guardHandler (Unread priv) s.cpiHandler } =
      setHandler (guardHandler (Unread priv) s.cpiHandler)
        (invokeSigned reserve program ix entries views groups count s) := by
  refine invokeSigned_guard reserve program ix entries views groups count s fun buf t u alloc wrote => ?_
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  obtain rfl : buf = s.stackSp - reserve := by
    have := (stackAlloc_ok_iff ..).mp alloc
    exact this.1.trans (by rw [aligned])
  exact invoke_unread fit room wrote low buffer data programAt entriesAt viewsAt (slots u wrote)

end LeanSVM.Verify.CpiInvokeClear
