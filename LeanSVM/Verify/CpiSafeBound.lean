import LeanSVM.Compiler.CpiSafe
import LeanSVM.Compiler.CpiPriv
import LeanSVM.Verify.CpiInvokeClear
import LeanSVM.Verify.CpiSafeSeeds
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.Hygiene

/-!
# A declared call (`BoundCpiSpecExt`) runs the same under the guard (`lean-svm#173`)

Proved once for every specification, handler and state: under the handler that fails each call showing more than
what `Seen` allows, `toAfter` and `toAfterSigned` run as without it. A program adds no text: the premises on the
specification are numbers, and those on the state are about where the accounts lie.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeBound

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.CpiSafeSeeds

/-- The run from `s` is the same under the guard. -/
def Same [GuardCode] (C : Clear) {α : Type} (act : SolanaM α) (s : SvmState) : Prop :=
  act { s with cpiHandler := guardHandler C s.cpiHandler } = setHandler (guardHandler C s.cpiHandler) (act s)

/-- An account of the input as a call reads it, by the runtime's record of it: the input has room for it and for
what it may grow by, and its length now is at most that. -/
structure InputAccount (s : SvmState) (a : AccountView) : Prop where
  low : ACC_MEM_LO.toNat ≤ a.toNat
  recorded : ∃ cs, cpiSlotAt s.callerSlots (a + ABI.accLamportsOffset) = some cs ∧
    a.toNat + 88 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64 ∧
    (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat

/-- The key and the owner of a recorded account lie in the input. -/
theorem InputAccount.keys {s : SvmState} {a : AccountView} (account : InputAccount s a) :
    KeyShown (AccountView.keyPtr a) ∧ KeyShown (AccountView.ownerPtr a) := by
  obtain ⟨cs, _, room, _⟩ := account.recorded
  have low := account.low
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have key : (AccountView.keyPtr a).toNat = a.toNat + 8 := by
    change (a + 8).toNat = _
    rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have owner : (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
    change (a + 40).toNat = _
    rw [UInt64.toNat_add, show (40 : UInt64).toNat = 40 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold KeyShown
  omega

/-- The account `a`'s length word is outside what a call may write of the account `b`. -/
def Apart (s : SvmState) (a b : AccountView) : Prop :=
  ∀ cs, cpiSlotAt s.callerSlots (b + ABI.accLamportsOffset) = some cs →
    a.toNat + 88 ≤ b.toNat ∨
      b.toNat + 88 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ a.toNat + 80

/-- What the state must be at a declared call. `stack`: the model's stack starts at the cell the lowering may differ
on and grows down. `room`: the buffers of the call fit in the stack. `recorded`: the runtime's record of the
accounts. -/
structure Ready {ι : Type} (p : Query.Cursor ι) (entries : BoundEntries ι) (program : ι) (need : Nat)
    (s : SvmState) : Prop where
  stack : s.stackSp.toNat ≤ stackCell.toNat
  room : AllocBound.frameTop callDepthCpi + need ≤ s.stackSp.toNat
  recorded : ∀ cs ∈ s.callerSlots, Slot cs
  program : InputAccount s (p.slot program)
  accounts : ∀ e ∈ entries.list, InputAccount s (p.slot e.1)

/-- The stack bytes a declared call takes at most: the instruction data, a signer and the tables. -/
def need {ι α β : Type} (spec : BoundCpiSpecExt ι α β) : Nat := spec.ixReserve.toNat + 160 + spec.reserve.toNat

/-- The numbers of a specification, at the values of one call: the buffers hold what is written into them. -/
structure Sized {ι α β : Type} (spec : BoundCpiSpecExt ι α β) (v : α) (slot : UInt64) (new : β) : Prop where
  declared : spec.passed = none
  dataAligned : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve
  dataFits : (spec.data v slot new).byteLen ≤ spec.ixReserve.toNat
  aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve
  fits : 40 + 72 * (spec.entries v slot new).list.length ≤ spec.reserve.toNat

/-! ## Steps that neither look at the handler nor change the runtime's record -/

/-- The step with the handler and the record of its state replaced. -/
def patch {α : Type} (g : LeanSVM.Compiler.StackHostFree.Handler) (slots : List CpiCallerSlot) : SvmStep α → SvmStep α
  | .ok a t => .ok a { t with cpiHandler := g, callerSlots := slots }
  | .err c t => .err c { t with cpiHandler := g, callerSlots := slots }

/-- The run reads neither the handler nor the record of the accounts, and replaces neither. -/
def Quiet {α : Type} (act : SolanaM α) : Prop :=
  ∀ (g : LeanSVM.Compiler.StackHostFree.Handler) (slots : List CpiCallerSlot) (s : SvmState),
    act { s with cpiHandler := g, callerSlots := slots } = patch g slots (act s)

theorem Quiet.pure {α : Type} (a : α) : Quiet (Pure.pure a : SolanaM α) := fun _ _ _ => rfl

theorem Quiet.bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} (first : Quiet act)
    (rest : ∀ a, Quiet (next a)) : Quiet (act >>= next) := by
  intro g slots s
  change SolanaM.bind act next _ = patch g slots (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [first g slots s]
  cases act s with
  | ok a t => exact rest a g slots t
  | err c t => rfl

theorem Quiet.kept {α : Type} {act : SolanaM α} (quiet : Quiet act) {s t : SvmState} {a : α}
    (run : act s = .ok a t) : t.cpiHandler = s.cpiHandler ∧ t.callerSlots = s.callerSlots := by
  have h := quiet s.cpiHandler s.callerSlots s
  rw [show ({ s with cpiHandler := s.cpiHandler, callerSlots := s.callerSlots } : SvmState) = s from rfl, run] at h
  have same := (SvmStep.ok.inj h).2
  have handler := congrArg SvmState.cpiHandler same
  have slots := congrArg SvmState.callerSlots same
  exact ⟨handler, slots⟩

private theorem writeU8_patch (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot) (p : UInt64) (v : UInt8) :
    ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU8 p v =
      { s.writeU8 p v with cpiHandler := g, callerSlots := c } := rfl

theorem storeU8_quiet (p o : UInt64) (v : UInt8) : Quiet (storeU8 p o v) := fun g c s => by
  unfold storeU8 rawStoreU8
  rw [writeU8_patch]
  rfl

theorem storeU16_quiet (p o : UInt64) (v : UInt16) : Quiet (storeU16 p o v) := fun g c s => by
  unfold storeU16 rawStoreU16
  simp only [SvmState.writeU16, writeU8_patch]
  rfl

theorem storeU32_quiet (p o : UInt64) (v : UInt32) : Quiet (storeU32 p o v) := fun g c s => by
  unfold storeU32 rawStoreU32
  simp only [SvmState.writeU32, SvmState.writeU16, writeU8_patch]
  rfl

theorem storeU64_quiet (p o v : UInt64) : Quiet (storeU64 p o v) := fun g c s => by
  unfold storeU64 rawStoreU64
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, writeU8_patch]
  rfl

theorem loadU64_quiet (p : UInt64) : Quiet (rawLoadU64 p) := fun _ _ _ => rfl

theorem stackAlloc_quiet (size : UInt64) : Quiet (stackAlloc size) := by
  intro g c s
  unfold stackAlloc rawStackAlloc
  rfl

theorem require_quiet (b : Bool) (code : UInt64) : Quiet (SolanaM.require b code) := by
  intro g c s
  cases b <;> rfl

local macro "quiet_steps" : tactic =>
  `(tactic| repeat' (first
    | exact Quiet.pure _
    | exact storeU8_quiet _ _ _
    | exact storeU16_quiet _ _ _
    | exact storeU32_quiet _ _ _
    | exact storeU64_quiet _ _ _
    | exact loadU64_quiet _
    | exact stackAlloc_quiet _
    | exact require_quiet _ _
    | (refine Quiet.bind ?_ (fun _ => ?_))
    | split))

theorem pubkeyEq_quiet (a b : Ptr) : Quiet (pubkeyEq a b) := by
  unfold pubkeyEq
  quiet_steps

theorem requireProgTarget_quiet {ι : Type} (program : AccountView) (target : TargetKey ι) (p : Query.Cursor ι)
    (err : UInt64) : Quiet (requireProgTarget program target p err) := by
  cases target with
  | const pk =>
    unfold requireProgTarget requirePubkeyEq loadU64
    quiet_steps
  | key k =>
    unfold requireProgTarget
    exact (pubkeyEq_quiet _ _).bind fun _ => require_quiet _ _

theorem pdaSeeds_write_quiet {ι : Type} (spec : PdaSpecN ι) (p : Query.Cursor ι) : Quiet (spec.write p) := by
  unfold PdaSpecN.write
  split <;>
    simp only [CPI.writePdaSigner2, CPI.writePdaSigner3, CPI.writePdaSigner4] <;> quiet_steps

theorem signer_write_quiet {ι : Type} (signer : CallSigner ι) (p : Query.Cursor ι) : Quiet (signer.write p) := by
  cases signer with
  | seeds pda => exact pdaSeeds_write_quiet pda p
  | checked signer =>
    change Quiet (signer.write p)
    unfold PdaSigner.write PdaSeeds.writeTable
    quiet_steps

/-! ## The data of the instruction -/

private theorem bind_done (a : SolanaM Unit) (b : Unit → SolanaM Unit) (c : SolanaM Unit) :
    ((a >>= b) >>= fun _ => c) = (a >>= fun x => b x >>= fun _ => c) := by
  funext s
  change SolanaM.bind (SolanaM.bind a b) _ s = SolanaM.bind a (fun x => SolanaM.bind (b x) _) s
  unfold SolanaM.bind
  cases a s <;> rfl

private theorem writeIxAtoms_then (buf : Ptr) (atoms : List IxAtom) (done : SolanaM Unit) :
    ∀ off, writeIxAtoms buf off atoms done = (writeIxAtoms buf off atoms (Pure.pure ()) >>= fun _ => done) := by
  induction atoms with
  | nil => exact fun _ => rfl
  | cons a rest ih =>
    intro off
    simp only [writeIxAtoms]
    rw [bind_done, ih]

private theorem writeIxAtoms_quiet (buf : Ptr) (atoms : List IxAtom) :
    ∀ off, Quiet (writeIxAtoms buf off atoms (Pure.pure ())) := by
  induction atoms with
  | nil => exact fun _ => Quiet.pure ()
  | cons a rest ih =>
    intro off
    refine Quiet.bind ?_ fun _ => ih _
    cases a <;> unfold IxAtom.write <;> quiet_steps

/-! ## One call -/

variable [GuardCode] {ι α β : Type} {C : Clear}

/-- A quiet step before a guarded call. -/
private theorem step {γ δ : Type} {act : SolanaM γ} {next : γ → SolanaM δ} (quiet : Quiet act) (s : SvmState)
    (rest : ∀ a t, act s = .ok a t → next a { t with cpiHandler := guardHandler C t.cpiHandler } =
      setHandler (guardHandler C t.cpiHandler) (next a t)) :
    (act >>= next) { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler) ((act >>= next) s) := by
  change SolanaM.bind act next _ = setHandler _ (SolanaM.bind act next s)
  unfold SolanaM.bind
  have run : act { s with cpiHandler := guardHandler C s.cpiHandler } =
      patch (guardHandler C s.cpiHandler) s.callerSlots (act s) := quiet _ _ s
  rw [run]
  cases result : act s with
  | err c t =>
    have h := quiet s.cpiHandler s.callerSlots s
    rw [show ({ s with cpiHandler := s.cpiHandler, callerSlots := s.callerSlots } : SvmState) = s from rfl,
      result] at h
    have slots := congrArg SvmState.callerSlots (SvmStep.err.inj h).2
    change t.callerSlots = s.callerSlots at slots
    change SvmStep.err c _ = SvmStep.err c _
    rw [← slots]
  | ok a t =>
    have kept := quiet.kept result
    have after := rest a t result
    rw [kept.1] at after
    change next a { t with cpiHandler := guardHandler C s.cpiHandler, callerSlots := s.callerSlots } =
      setHandler (guardHandler C s.cpiHandler) (next a t)
    rw [← kept.2]
    exact after

omit [GuardCode] in
private theorem account_of_built {s : SvmState} {a : AccountView} (at_ : InputAccount s a) (infoPtr : Ptr) :
    Account (expectedCpiInfo s infoPtr a) := by
  obtain ⟨cs, _, high, length⟩ := at_.recorded
  have low := at_.low
  have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have n8 : ABI.accKeyOffset.toNat = 8 := rfl
  have n40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have n88 : ABI.accDataOffset.toNat = 88 := rfl
  have small : a.toNat + 88 ≤ 2 ^ 64 := by omega
  have lamports : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by
    rw [UInt64.toNat_add, n72]
    exact Nat.mod_eq_of_lt (by omega)
  have back : ∀ off more : UInt64, off + more = ABI.accLamportsOffset →
      a + off = a + ABI.accLamportsOffset - more := fun off more h => by
    rw [← h, ← UInt64.add_assoc, UInt64.add_sub_cancel]
  refine ⟨?_, ?_, back _ _ (by decide), back _ _ (by decide), ?_⟩
  · change _ ≤ (a + ABI.accLamportsOffset).toNat
    omega
  · change (a + ABI.accLamportsOffset).toNat + 16 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ _
    omega
  · change a + ABI.accDataOffset = a + ABI.accLamportsOffset + 16
    rw [UInt64.add_assoc]
    rfl

omit [GuardCode] in
/-- **A call built on the stack shows nothing private**, whatever order its tables were written in: `wire` says what
the syscall decodes. -/
theorem seen_of_spec {priv : Ptr → Prop} (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {s u : SvmState}
    {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) {metasPtr : Ptr}
    (metasAt : (call.inv u).metasPtr = metasPtr) (metasNum : (call.inv u).metasLen = UInt64.ofNat entries.length)
    (few : entries.length < 2 ^ 64) (metas : SpanVis priv metasPtr (entries.length * 16))
    (data : SpanVis priv ix.ptr ix.len.toNat) (programAt : InputAccount s program)
    (entriesAt : ∀ e ∈ entries, InputAccount s e.1) (viewsAt : ∀ a ∈ views, InputAccount s a)
    (recorded : ∀ cs ∈ s.callerSlots, Slot cs)
    (seeds : SeedsSeen priv u.mem (call.inv u).seedsPtr (call.inv u).seedsLen) : Seen priv u.mem (call.inv u) := by
  have slotsAt : (call.inv u).callerSlots = s.callerSlots := wire.origDataLens
  have key : ∀ a : AccountView, InputAccount s a → SpanVis priv (AccountView.keyPtr a) 32 := fun a at_ => by
    obtain ⟨cs, _, high, _⟩ := at_.recorded
    have lo := at_.low
    have eq : (AccountView.keyPtr a).toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact input_vis low (by omega) (by omega)
  refine ⟨?_, ?_, ?_, fun m h => ?_, fun info h => ?_, fun info h => ?_, fun cs h => ?_, seeds⟩
  · rw [wire.programPtr]
    exact key program programAt
  · rw [wire.dataPtr, wire.dataLen]
    exact data
  · rw [metasAt, metasNum, show (UInt64.ofNat entries.length).toNat = entries.length from Nat.mod_eq_of_lt few]
    exact metas
  · rw [wire.metas] at h
    obtain ⟨e, inside, eq⟩ := metas_keys entries m h
    exact eq ▸ key e.1 (entriesAt e inside)
  · obtain ⟨a, inside, i, _, rfl⟩ := infos_at s views _ info (Eq.mp (congrArg (info ∈ ·) wire.infos) h)
    exact account_of_built (viewsAt a inside) _
  · obtain ⟨a, inside, i, _, rfl⟩ := infos_at s views _ info (Eq.mp (congrArg (info ∈ ·) wire.infos) h)
    obtain ⟨cs, found, _⟩ := (viewsAt a inside).recorded
    rw [slotsAt]
    exact ⟨cs, found⟩
  · rw [slotsAt] at h
    exact recorded cs h

private theorem call_guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β} {s w : SvmState}
    (sized : Sized spec v slot new) (ready : Ready p (spec.entries v slot new) spec.progSlot (need spec) s)
    (buf groups count : Ptr) (bufAt : buf.toNat + spec.ixReserve.toNat = s.stackSp.toNat)
    (below : w.stackSp.toNat + spec.ixReserve.toNat ≤ s.stackSp.toNat)
    (slotsKept : w.callerSlots = s.callerSlots)
    (input : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = s.mem a)
    (spare : AllocBound.frameTop callDepthCpi + spec.reserve.toNat ≤ w.stackSp.toNat)
    (seeds : SeedsKept w.stackSp w.mem groups count) :
    Handler.callBody spec p v slot new buf groups count { w with cpiHandler := guardHandler C w.cpiHandler } =
      setHandler (guardHandler C w.cpiHandler) (Handler.callBody spec p v slot new buf groups count w) := by
  have shape : Handler.callBody spec p v slot new buf groups count =
      invokeSigned spec.reserve (p.slot spec.progSlot) ⟨buf, (spec.data v slot new).len⟩
        (toMetaEntries p (spec.entries v slot new).list) (toAccountViews p (spec.entries v slot new).list)
        groups count := by
    unfold Handler.callBody
    rw [sized.declared]
  rw [shape]
  refine invokeSigned_guard _ _ _ _ _ _ _ w fun tables t u alloc wrote => covers _ _ ?_
  have eq := (stackAlloc_ok_iff ..).mp alloc
  obtain rfl : t = { w with stackSp := tables } := eq.2
  obtain rfl : tables = w.stackSp - spec.reserve := eq.1.trans (by rw [sized.aligned])
  have cellTop : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  have cellAcc : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have sStack := ready.stack
  have wTop : w.stackSp.toNat ≤ stackCell.toNat := by omega
  have room : StackRoom w spec.reserve.toNat := ⟨by omega, by omega⟩
  have low : ∀ a : Ptr, cpiPriv a → a.toNat < ACC_MEM_LO.toNat := cpiPriv_below_acc
  have floorLow : STACK_MEM_LO.toNat ≤ AllocBound.frameTop callDepthCpi := by decide
  have stackVis : ∀ (q : Ptr) (n : Nat), AllocBound.frameTop callDepthCpi ≤ q.toNat → q.toNat + n ≤ stackCell.toNat →
      SpanVis cpiPriv q n := by
    intro q n high small off h no
    have : (q + UInt64.ofNat off).toNat = q.toNat + off :=
      u64_add_ofNat_toNat_noWrap (by have := stackCell.toNat_lt; omega)
    rcases no with frames | cell
    · omega
    · have := cell.2.1
      omega
  have tablesNat : (w.stackSp - spec.reserve).toNat = w.stackSp.toNat - spec.reserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
  have dataLen : (spec.data v slot new).len.toNat = (spec.data v slot new).byteLen := by
    have := sized.dataFits
    have := spec.ixReserve.toNat_lt
    rw [(spec.data v slot new).lenEq]
    exact Nat.mod_eq_of_lt (by change (spec.data v slot new).byteLen < 2 ^ 64; omega)
  have same : ∀ a : AccountView, InputAccount s a →
      w.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
    intro a at_
    obtain ⟨_, _, recorded, _⟩ := at_.recorded
    have hlow := at_.low
    have field : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    refine LeanSVM.Verify.MemBytes.readU64_congr fun k small => input _ ?_
    have : (a + ABI.accDataLenOffset + UInt64.ofNat k).toNat = a.toNat + 80 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), field]
    omega
  have inW : ∀ a : AccountView, InputAccount s a → InputAccount w a := fun a at_ => by
    obtain ⟨cs, found, high, length⟩ := at_.recorded
    exact ⟨at_.low, cs, slotsKept ▸ found, high, by rw [same a at_]; exact length⟩
  have views : ∀ a ∈ toAccountViews p (spec.entries v slot new).list, InputAccount w a := by
    intro a h
    obtain ⟨e, inside, rfl⟩ := List.mem_map.1 h
    exact inW _ (ready.accounts e inside)
  have metas : ∀ e ∈ toMetaEntries p (spec.entries v slot new).list, InputAccount w e.1 := by
    intro m h
    obtain ⟨e, inside, rfl⟩ := List.mem_map.1 h
    exact inW _ (ready.accounts e inside)
  have fit : 40 + 16 * (toMetaEntries p (spec.entries v slot new).list).length +
      56 * (toAccountViews p (spec.entries v slot new).list).length ≤ spec.reserve.toNat := by
    have := sized.fits
    simp only [toMetaEntries, toAccountViews, List.length_map]
    omega
  have spec' := (marshal_spec (gap := 0) (s := w) (u := u) (buf := w.stackSp - spec.reserve) (groups := groups)
    (count := count) (program := p.slot spec.progSlot) (ix := ⟨buf, (spec.data v slot new).len⟩)
    (entries := toMetaEntries p (spec.entries v slot new).list)
    (views := toAccountViews p (spec.entries v slot new).list)
    (by omega) room.2 (fun a h => by
      obtain ⟨cs, _, high, _⟩ := (views a h).recorded
      exact ⟨(views a h).low, by omega⟩) wrote).1
  simp only [Nat.add_zero] at spec'
  have header : u.readU64 (w.stackSp - spec.reserve + 8) = w.stackSp - spec.reserve + 40 ∧
      u.readU64 (w.stackSp - spec.reserve + 16) =
        UInt64.ofNat (toMetaEntries p (spec.entries v slot new).list).length := by
    obtain ⟨⟨⟩, v', _, run⟩ := (bind_ok_iff ..).mp wrote
    obtain ⟨⟨⟩, w', _, instr⟩ := (bind_ok_iff ..).mp run
    have := room.2
    obtain ⟨_, _, _, _, _, mp, num, _⟩ := LeanSVM.Verify.writeInstruction_ok_spec _ _ _ _ _ _ w' u (by
      have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
      change (w.stackSp - spec.reserve).toNat + 40 ≤ 2 ^ 64
      omega) instr
    exact ⟨mp, num⟩
  have reserveLt := spec.reserve.toNat_lt
  refine seen_of_spec (s := w) low spec' (metasPtr := w.stackSp - spec.reserve + 40) header.1 header.2 (by omega)
    (stackVis _ _ ?_ ?_) (stackVis _ _ ?_ ?_) (inW _ ready.program) metas views (fun cs h => ?_)
    (seeds u.mem fun a high _ => spec'.above a high)
  · have at40 : (w.stackSp - spec.reserve + 40).toNat = (w.stackSp - spec.reserve).toNat + 40 := by
      have := w.stackSp.toNat_lt
      exact u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    omega
  · have at40 : (w.stackSp - spec.reserve + 40).toNat = (w.stackSp - spec.reserve).toNat + 40 := by
      have := w.stackSp.toNat_lt
      exact u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    omega
  · change AllocBound.frameTop callDepthCpi ≤ buf.toNat
    omega
  · change buf.toNat + (spec.data v slot new).len.toNat ≤ _
    have := sized.dataFits
    omega
  · exact ready.recorded cs (slotsKept ▸ h)

theorem guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β} {s : SvmState}
    (sized : Sized spec v slot new) (ready : Ready p (spec.entries v slot new) spec.progSlot (need spec) s)
    (signer : Option (CallSigner ι)) (shown : SignerShown p signer) :
    (requireProgTarget (p.slot spec.progSlot) spec.target p spec.err >>= fun _ =>
        stackAlloc spec.ixReserve >>= fun buf => (spec.data v slot new).emit buf 0
          (CallSigner.withOpt signer p fun groups count => Handler.callBody spec p v slot new buf groups count))
        { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler)
        ((requireProgTarget (p.slot spec.progSlot) spec.target p spec.err >>= fun _ =>
          stackAlloc spec.ixReserve >>= fun buf => (spec.data v slot new).emit buf 0
            (CallSigner.withOpt signer p fun groups count => Handler.callBody spec p v slot new buf groups count)) s) := by
  refine step (requireProgTarget_quiet _ _ _ _) s fun _ t checked => ?_
  have tSame : t = s := by
    cases target : spec.target with
    | const pk =>
      rw [target] at checked
      exact ((requireProgTarget_ok_iff ..).mp checked).1
    | key k =>
      rw [target] at checked
      exact ((requireProgTarget_ok_iff ..).mp checked).1
  subst t
  refine step (stackAlloc_quiet _) s fun buf t alloc => ?_
  have eq := (stackAlloc_ok_iff ..).mp alloc
  obtain rfl : t = { s with stackSp := buf } := eq.2
  obtain rfl : buf = s.stackSp - spec.ixReserve := eq.1.trans (by rw [sized.dataAligned])
  have room := ready.room
  unfold need at room
  have sStack := ready.stack
  have cellTop : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  have cellAcc : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have bufNat : (s.stackSp - spec.ixReserve).toNat = s.stackSp.toNat - spec.ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
  obtain ⟨buf, bufEq⟩ : ∃ b : UInt64, b = s.stackSp - spec.ixReserve := ⟨_, rfl⟩
  rw [← bufEq]
  rw [← bufEq] at bufNat
  have emitted : ∀ done, (spec.data v slot new).emit buf 0 done =
      (writeIxAtoms buf 0 (spec.data v slot new).atoms (Pure.pure ()) >>= fun _ => done) := fun done => by
    rw [(spec.data v slot new).valid, writeIxAtoms_then]
  rw [emitted]
  refine step (writeIxAtoms_quiet _ _ _) _ fun _ t wrote => ?_
  have fits := sized.dataFits
  have zero : buf + 0 = buf := by simp
  have written := writeIxAtoms_spec buf 0 (spec.data v slot new).atoms (Pure.pure ()) { s with stackSp := buf }
    (by rw [zero]; change buf.toNat + (spec.data v slot new).byteLen < 2 ^ 64
        have := s.stackSp.toNat_lt; have := stackCell.toNat_lt
        have : stackCell.toNat + 1 < 2 ^ 64 := by decide
        omega)
    (by change (0 : UInt64).toNat + (spec.data v slot new).byteLen < 2 ^ 64
        have := spec.ixReserve.toNat_lt
        have : (0 : UInt64).toNat = 0 := rfl
        have : stackCell.toNat + 1 < 2 ^ 64 := by decide
        omega)
  obtain ⟨t', run, _, frame, sp, _, _, _, _, _, _, _, slots, _⟩ := written
  rw [run] at wrote
  obtain rfl : t' = t := (SvmStep.ok.inj wrote).2
  have tInput : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t'.mem a = s.mem a := fun a h => by
    refine frame a (Or.inr ?_)
    rw [zero]
    change buf.toNat + (spec.data v slot new).byteLen ≤ a.toNat
    omega
  cases signer with
  | none =>
    refine call_guarded covers sized ready buf 0 0 (by omega) ?_ slots tInput ?_ (SeedsKept.none _ _ _)
    · rw [sp]
      change buf.toNat + _ ≤ _
      omega
    · rw [sp]
      change _ ≤ buf.toNat
      omega
  | some signer =>
    refine step (signer_write_quiet _ _) t' fun group u signed => ?_
    have small : signer.reserve.toNat ≤ 160 := by
      cases signer with
      | seeds pda =>
        change pda.reserve.toNat ≤ 160
        unfold PdaSpecN.reserve
        split <;> decide
      | checked _ => exact Nat.le_refl _
    have tSp : t'.stackSp.toNat = buf.toNat := congrArg UInt64.toNat sp
    have floorLow : STACK_MEM_LO.toNat ≤ AllocBound.frameTop callDepthCpi := by decide
    have stackRoom : STACK_MEM_LO.toNat + signer.reserve.toNat ≤ t'.stackSp.toNat ∧
        t'.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    obtain ⟨_, u', run', uSp, above, _⟩ := signer.write_spec p t' stackRoom
    rw [run'] at signed
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj signed
    have uNat : u'.stackSp.toNat = buf.toNat - signer.reserve.toNat := by
      rw [uSp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), tSp]
    have kept := signer_kept signer p (s := t') (t := u') (by omega) (by omega) shown run'
    refine call_guarded covers sized ready buf _ 1 (by omega) (by omega)
      ((signer_write_quiet _ _).kept run' |>.2.trans slots) (fun a h => ?_) (by omega) kept
    exact (above a (by omega)).trans (tInput a h)

theorem toAfter_guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β} {s : SvmState}
    (sized : Sized spec v slot new) (ready : Ready p (spec.entries v slot new) spec.progSlot (need spec) s)
    (shown : SignerShown p (CallSigner.ofSeeds (spec.signer v slot new))) :
    spec.toAfter v slot new p { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler) (spec.toAfter v slot new p s) := by
  rw [Handler.toAfter_body_seeds spec p v slot new (by
    intro max h; rw [sized.declared] at h; cases h)]
  exact guarded covers sized ready _ shown

theorem toAfterSigned_guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {signer : PdaSigner ι} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β}
    {s : SvmState} (sized : Sized spec v slot new)
    (ready : Ready p (spec.entries v slot new) spec.progSlot (need spec) s)
    (shown : signer.toPdaSeeds.ptrsAbove p ACC_MEM_LO) :
    spec.toAfterSigned signer v slot new p { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler) (spec.toAfterSigned signer v slot new p s) := by
  rw [Handler.toAfterSigned_body spec signer p v slot new (by
    intro max h; rw [sized.declared] at h; cases h)]
  exact guarded covers sized ready _ shown

end LeanSVM.Verify.CpiSafeBound

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeBound."
