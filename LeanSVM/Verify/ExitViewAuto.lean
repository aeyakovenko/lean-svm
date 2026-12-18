import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Compiler.SourceSimulation
import LeanSVM.Verify.ConstructiveExitAuto
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.MonadPres
import LeanSVM.Verify.SymExec

/-!
Typed readback and checked stack use for local transactions. A stack-only check composes with
another by adding their budgets. Clock and division rules also provide the exact post-state.
-/
namespace LeanSVM.Verify.ExitViewAuto

open LeanSVM LeanSVM.Verify MathSpecs TxForward SymExec
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Compiler.SourceSimulation (stepState)

/-- A module's own clock read `g` (it runs wherever the SDK's `getClockSlot` does, see `fwd_clock_of`) as an exact
    certificate on its `stepState`, with the stack pointer it leaves. -/
theorem fwd_clock {g : SolanaM UInt64} (hg : ∀ s t, LeanSVM.getClockSlot s = .ok s.slot t → g s = .ok s.slot t)
    (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    TxExecState (fun _ => False) g s s.slot (stepState (g s)) ∧ (stepState (g s)).stackSp = s.stackSp - 40 := by
  obtain ⟨_, t, st, rfl, sp⟩ := fwd_getClockSlot s room align
  have ok := hg s t st.run
  have e : stepState (g s) = t := by
    rw [ok]
    rfl
  exact e ▸ ⟨{ st with run := ok }, sp⟩

/-- `fwd_clock` for a module whose own clock read `g` is `stackAlloc`, `sysGetClock`, a return-code check and
    the slot load. -/
scoped macro "fwd_clock_of " g:ident : term => `(fwd_clock (g := $g) (fun _ _ run => by
  unfold LeanSVM.getClockSlot LeanSVM.getClock at run
  unfold $g
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using run))

/-- `mulDiv64` as an exact certificate: the floor quotient, the clock, and the stack it leaves (at most one word
    lower, still aligned). -/
theorem fwd_md (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64)
    (room : StackRoom s 8) :
    TxExecState (fun _ => False) (Math.mulDiv64 a b d) s (UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat))
        (stepState (Math.mulDiv64 a b d s)) ∧
      (stepState (Math.mulDiv64 a b d s)).slot = s.slot ∧
      (∀ k, StackRoom s (k + 8) → StackRoom (stepState (Math.mulDiv64 a b d s)) k) ∧
      (s.stackSp.toNat % 8 = 0 → (stepState (Math.mulDiv64 a b d s)).stackSp.toNat % 8 = 0) := by
  obtain ⟨q, t, st, val, sp⟩ := fwd_mulDiv64 a b d s hd hq room
  have e : stepState (Math.mulDiv64 a b d s) = t := by
    rw [st.run]
    rfl
  have hq' : q = UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat) := by
    rw [← val, UInt64.ofNat_toNat]
  have lo := room.1
  have sub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  refine e ▸ hq' ▸ ⟨st, st.slotEq, fun k r => ?_, fun align => ?_⟩
  · have lo' := r.1
    have hi' := r.2
    rw [StackRoom]
    rcases sp with sp | sp
    all_goals
      rw [sp]
      omega
  · rcases sp with sp | sp
    all_goals
      rw [sp]
      omega

/-- **Exit-cap payout**: the pro-rata share `floor(a * b / d)` with the `b = 0` shortcut the handlers take. -/
theorem fwd_payout (a b d : UInt64) (s : SvmState) (hd : d ≠ 0)
    (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    TxExecution (fun _ => False) (if b == 0 then pure 0 else Math.mulDiv64 a b d) s (fun q t =>
      q = UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat) ∧ t.slot = s.slot ∧
        ∀ k, StackRoom s (k + 8) → StackRoom t k) := by
  by_cases h : (b == 0) = true
  · rw [ite_eq_left h, beq_iff_eq.mp h]
    refine ⟨0, s, fwd_pure s 0, ?_, rfl, fun k r => r.mono (Nat.le_add_right _ _)⟩
    simp [floorMulDiv]
  · rw [ite_eq_right h]
    have md := fwd_md a b d s hd hq room
    exact ⟨_, _, md.1, rfl, md.2.1, md.2.2.1⟩

/-- Only the stack below the entry pointer may change. Sequential checks add stack bounds. -/
structure StackCheck (s t : SvmState) (n : Nat) : Prop where
  fr : SymFrame (fun _ => False) s t
  step : StackStep s t n
  unix : t.unixTimestamp = s.unixTimestamp
  epoch : t.epoch = s.epoch
theorem StackCheck.refl (s : SvmState) (n : Nat) : StackCheck s s n :=
  ⟨.refl _ _, .refl _ _, rfl, rfl⟩
theorem StackCheck.trans {s u t : SvmState} {n k : Nat} (a : StackCheck s u n) (b : StackCheck u t k) :
    StackCheck s t (n + k) :=
  ⟨a.fr.trans_same b.fr, a.step.trans b.step, b.unix.trans a.unix, b.epoch.trans a.epoch⟩
theorem StackCheck.of_meta {s t : SvmState} {α : Type} {m : SolanaM α} {v : α} {n : Nat}
    (h : m s = .ok v t) (fr : SymFrame (fun _ => False) s t ∧ StackStep s t n)
    (pm : SvmMetaPres m) : StackCheck s t n :=
  ⟨fr.1, fr.2, (pm _ _ _ h).2.2.2.2.1, (pm _ _ _ h).2.2.1⟩

/-- A store below `STACK_MEM_HI` has an empty account footprint. -/
theorem fwd_stackStore (p off v : UInt64) (s : SvmState) (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    TxForward.TxExecState (fun _ => False) (storeU64 p off v) s () (s.writeU64 (p + off) v) :=
  let c := TxForward.fwd_storeU64 p off v s (Nat.le_trans h (by decide))
  { c with mem := WireAuto.MemStackOr.weaken_stack (fun _ hx => .inl (Nat.lt_of_lt_of_le hx.2 h)) c.mem }

/-- Record equation of one raw word write into a typed view (`rd`, `sz`), keyed by the handler's own offset
    accessor `off` and proved from the view's generated field setter. -/
scoped macro "view_write " n:ident rd:ident sz:ident off:ident fld:ident setter:ident : command =>
  `(theorem $n {s : SvmState} {p v : UInt64} (span : SpanValid p $sz) :
      $rd (s.writeU64 (p + $off) v) p = { $rd s p with $fld:ident := v } := by
    obtain ⟨_, run, post, -⟩ := $setter p v s span
    cases run
    exact post)

/-- A decidable guard on a serialized read, from the read's chain value. -/
theorem dec_of {α : Type} {x a : α} {p : α → Prop} [DecidablePred p] (e : x = a) (h : p a) : decide (p x) = true :=
  decide_eq_true (e ▸ h)

variable {P : AgavePolicy} {pid : Pubkey} {prog : SvmProgram} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
  {ix : ByteArray} {α : Type}

/-- The serialized data length of a slot is at least any width its account data covers. -/
theorem len_ge {n k : Nat} {hk : k < n} {b : TxSlotBundle c ms sg ix pid n}
    (f : SlotFacts b k hk) {w : UInt64} (fit : w.toNat ≤ (b.acct ⟨k, hk⟩).data.size) :
    decide (b.sPre.readU64 (b.slotPtr k + ABI.accDataLenOffset) ≥ w) = true := by
  have lt := f.fits
  refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
  rw [f.dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact fit

/-- A checked slot length suffices to decode a record after installing a runtime with the same memory. -/
theorem readSized {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {st : SvmState} {j : Fin n}
    (codec : TypedStructCodec α)
    (same : st.mem = b.sPre.mem) (unique : b.nonDup j = true)
    (size : st.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = codec.size) :
    codec.read st (b.dataPtr j.val) = codec.readBytes (b.acct j).data := by
  have pre : b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = codec.size := by
    exact (readU64_eq_of_mem_eq (fun _ _ => congrFun same.symm _)).trans size
  have len := (b.slot_info unique).2.2.2.2.2.2.1
  have fit : codec.size.toNat ≤ (b.acct j).data.size := by
    rw [← pre, len, UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  exact (codec.read_local (b.slot_dataSpanValid_of_eq unique pre) (fun x _ => congrFun same.symm x)).trans
    (TxBuilderAuto.readStruct b unique codec fit)

/-- **Serialized typed view**: slot `i`'s data decodes, in the pre-state, to the typed view of account `key`. -/
theorem pre_view (S : LocalTxSetup c ms sg ix pid) (i : Fin ms.length) (key : Pubkey) (codec : TypedStructCodec α)
    (fit : codec.size.toNat ≤ (c.acctOrEmpty key).data.size) (hk : S.slots.key i = key := by rfl) :
    codec.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr i)) = codec.readBytes (c.acctOrEmpty key).data := by
  subst hk
  exact (S.facts i.val i.isLt).readStruct codec fit

/-- **Committed typed view**: after an `ExitStep`, account `key` of a writable slot `i` decodes to what the
    post-state holds at that slot. -/
theorem post_view {S : LocalTxSetup c ms sg ix pid} {dirty : List (Fin ms.length)} {t : SvmState}
    (p : ExitStep P pid prog S dirty t) (i : Fin ms.length) (key : Pubkey) (codec : TypedStructCodec α)
    (fit : codec.size.toNat ≤ (c.acctOrEmpty key).data.size) (hk : S.slots.key i = key := by rfl)
    (hw : (ms[i.val]'i.isLt).isWritable = true := by rfl) :
    codec.readBytes ((commitTx c ms sg t).acctOrEmpty key).data =
      codec.read t (AccountView.dataPtr (S.slots.slotPtr i)) := by
  subst hk
  exact (p.readback (S.metaWritable i hw)).readStruct codec fit

/-- Eliminate a checked read before any continuation, without unfolding the continuation. -/
theorem checked {α : Type} {s : SvmState} {test : SolanaM Bool} {ok : Bool} {err : UInt64} {next : Unit → SolanaM α}
    (read : TxExecState (fun _ => False) test s ok s) (guard : ok = true) :
    (test >>= fun b => SolanaM.require b err >>= next) s = next () s :=
  by simp only [Bind.bind, SolanaM.bind, read.run, require_succeeds _ _ _ guard]

theorem sameKey {α : Type} {s : SvmState} {x₁ x₂ : Ptr} {err : UInt64} {next : Unit → SolanaM α}
    (eq : readPubkey s x₁ = readPubkey s x₂) :
    (pubkeyEq x₁ x₂ >>= fun b => SolanaM.require b err >>= next) s = next () s :=
  checked (fwd_pubkeyEq _ _ _) (decide_eq_true eq)

theorem distinct {α : Type} {s : SvmState} {x₁ x₂ : Ptr} {err : UInt64} {next : Unit → SolanaM α}
    (ne : readPubkey s x₁ ≠ readPubkey s x₂) :
    (pubkeyEq x₁ x₂ >>= fun flag => SolanaM.require (!flag) err >>= next) s = next () s :=
  by
    simp only [Bind.bind, SolanaM.bind, (fwd_pubkeyEq_false _ _ _ ne).run]
    rfl


section Funded
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A data-only transaction needs every writable account to survive zero-lamport deletion. -/
def Funded (chain : Chain) (metas : List TxAccMeta) : Prop :=
  ∀ i : Fin metas.length, metaIsWritable metas metas[i].key = true → (chain.acctOrEmpty metas[i].key).lamports ≠ 0

/-- Data-only commits preserve lamports even for a later transaction with different metas. -/
theorem Funded.after {P : AgavePolicy} {prog : SvmProgram} {S : LocalTxSetup c ms sg ix pid}
    {dirty : List (Fin ms.length)} {post : SvmState} {next : List TxAccMeta}
    (live : Funded c next) (step : LocalStepPost P pid prog S dirty post) : Funded (commitTx c ms sg post) next := by
  intro i hw
  have keep (key : Pubkey) :
      ((commitTx c ms sg post).acctOrEmpty key).lamports = (c.acctOrEmpty key).lamports := by
    by_cases h : key ∈ dirty.map S.slots.key
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact step.lamports_eq (step.writable j hj)
    · rw [step.view key h]
  rw [keep]
  exact live i hw

/-- Existing writable accounts survive a data-only commit. Missing accounts may be initialized. -/
def ExistingFunded (chain : Chain) (metas : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable metas k = true → ∀ a, chain.accts k = some a → a.lamports ≠ 0

theorem Funded.existing (live : Funded c ms) : ExistingFunded c ms := by
  intro k hw a old
  obtain ⟨m, mem, eq⟩ := List.any_eq_true.mp hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have key : ms[i].key = k := eq_of_beq (Bool.and_eq_true_iff.mp eq).1
  subst k
  have pos : (c.acctOrEmpty ms[i].key).lamports ≠ 0 := live ⟨i, hi⟩ hw
  simpa only [Chain.acctOrEmpty, old] using pos

theorem ExistingFunded.nil (chain : Chain) : ExistingFunded chain [] :=
  fun _ h => Bool.noConfusion h

variable {n : Nat}

/-- A native SPL token balance excludes the rent reserve. This leaves a positive lamport balance
    even if the entire token balance is withdrawn. -/
structure TransferFunds (chain : Chain) (metas : List TxAccMeta) : Prop where
  existing : ExistingFunded chain metas
  reserve : ∀ k, metaIsWritable metas k = true → ∀ a, chain.accts k = some a →
    a.owner = splTokenProgId → a.data.size = 165 → a.splIsNative ≠ 0 → a.splAmount < a.lamports

theorem ExistingFunded.slot (live : ExistingFunded c ms) {b : TxSlotBundle c ms sg ix pid n}
    {i : Fin n} {a : ChainAcct} (wr : metaIsWritable ms (b.key i) = true) (h : c.accts (b.key i) = some a) :
    (b.acct i).lamports ≠ 0 := by
  have eq : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup h
  exact eq.symm ▸ live _ wr a h

theorem slotLamports {b : TxSlotBundle c ms sg ix pid n} {i : Fin n} (nd : b.nonDup i = true)
    {t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre t (b.inDirtyDataSlots dirty)) :
    t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = (b.acct i).lamports := by
  have valid := FrameAuto.slot_spanValid (SlotFrameAuto.slotPrefix nd (w := 88) (by decide)) nd
  have hdr := b.hdr_unchanged_of_inDirtyDataSlots pre nd
  exact (hdr.readU64 valid (by decide)).symm.trans (b.slot_info nd).2.2.2.2.2.1
open AgaveAuto
variable {sPost : SvmState}

/-- Only the dirty keys and explicitly preserved credit recipients can have lamport writes. -/
theorem ExistingFunded.frameOfWrites {b : TxSlotBundle c ms sg ix pid n} {W : Ptr → Prop}
    {D : Pubkey → Prop} {slots : List Nat} (funded : ExistingFunded c ms)
    (frame : MemStackOr b.sPre sPost W) (avoid : SlotsAvoid c ms sg D W)
    (cover : ∀ x, W x → b.inDirtySlots slots x)
    (keys : ∀ i : Fin n, i.val ∈ slots → D (b.key i) ∨ (commitTx c ms sg sPost).accts (b.key i) ≠ none) :
    AccountFrame c (commitTx c ms sg sPost) D := by
  refine accountFrame_of_avoid b.hB rfl frame avoid ?_
  intro k a clean ha wr j hj eq nd zero
  have gone := commitTx_slot_reaped c ms sg sPost wr hj eq nd zero
  have unchanged := b.commitTx_untouched_of_memStackOr rfl (frame.weaken cover)
    (key := k) (fun i _ hi mem => (keys i mem).elim (hi ▸ clean) fun alive => alive (hi ▸ gone))
    (fun missing => nomatch ha.symm.trans missing) (funded k)
  exact nomatch gone.symm.trans (unchanged.trans ha)

/-- A CPI may write entire slots while the enclosing handler writes only account data elsewhere. -/
theorem ExistingFunded.mixedFrame {b : TxSlotBundle c ms sg ix pid n} {whole data : List Nat} {D : Pubkey → Prop}
    (funded : ExistingFunded c ms)
    (frame : MemStackOr b.sPre sPost fun x => b.inDirtySlots whole x ∨ b.inDirtyDataSlots data x)
    (full : ∀ i : Fin n, i.val ∈ whole → D (b.key i)) (partialKeys : ∀ i : Fin n, i.val ∈ data → D (b.key i)) :
    AccountFrame c (commitTx c ms sg sPost) D := by
  refine funded.frameOfWrites (b := b) (slots := whole ++ data) frame
    ((SlotsAvoid.of_dirtySlots full).union (SlotsAvoid.of_dirtyDataSlots partialKeys)) ?_
    (fun i hi => .inl ((List.mem_append.mp hi).elim (full i) (partialKeys i)))
  rintro x (h | h)
  · obtain ⟨i, mem, nd, hit⟩ := h
    exact ⟨i, List.mem_append_left _ mem, nd, hit⟩
  · obtain ⟨i, mem, nd, hit⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
    exact ⟨i, List.mem_append_right _ mem, nd, hit⟩

theorem ExistingFunded.dataFrame {b : TxSlotBundle c ms sg ix pid n} {slots : List Nat} {D : Pubkey → Prop}
    (funded : ExistingFunded c ms) (frame : MemStackOr b.sPre sPost (b.inDirtyDataSlots slots))
    (keys : ∀ i : Fin n, i.val ∈ slots → D (b.key i)) : AccountFrame c (commitTx c ms sg sPost) D :=
  ExistingFunded.frameOfWrites (b := b) funded frame (SlotsAvoid.of_dirtyDataSlots keys)
    (fun _ => b.inDirtyDataSlots_sub_inDirtySlots) (fun i h => Or.inl (keys i h))

end Funded
end LeanSVM.Verify.ExitViewAuto
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ExitViewAuto."
