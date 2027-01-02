import LeanSVM.Verify.CpiSafeEntry
import LeanSVM.Verify.CpiSafeRaw
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPdaAlso
import LeanSVM.Verify.DslPdaGivenBump

/-!
# A signed entry runs the same under the guard (`lean-svm#173`)

The steps between the parse of the accounts and the handler: the check of the address (`PdaCheck`, or with a stored
bump, or two of them) and the clock. None of them looks at the CPI handler, and the handler then starts with the
accounts of the input.
`entryPda_runsSame` and `bound_entryPda_runsSame` are `Handler.entryPda`, `signedEntry_runsSame`,
`signedEntryWith_runsSame` and `signedClosesEntry_runsSame` the forms that declare their call next to the handler; a
creation (`CpiSafeCreate`) starts in the same way.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LeanSVM.Verify.CpiSafePda

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.LowerSemantics LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw
open LeanSVM.Verify.CpiSafeSeeds LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.Query LeanSVM.Verify.Handler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs

/-! ## Steps under the guard -/

variable [GuardCode] {C : Clear}

theorem same_blind {α : Type} {act : SolanaM α} (blind : Blind act) (s : SvmState) : Same C act s := blind _ s

theorem same_bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} {s : SvmState} (first : Same C act s)
    (rest : ∀ a t, act s = .ok a t → t.cpiHandler = s.cpiHandler ∧ Same C (next a) t) : Same C (act >>= next) s := by
  change SolanaM.bind act next _ = setHandler _ (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [first]
  cases run : act s with
  | err c t => rfl
  | ok a t =>
    obtain ⟨kept, same⟩ := rest a t run
    unfold Same at same
    rw [kept] at same
    exact same

theorem quiet_blind {α : Type} {act : SolanaM α} (quiet : CpiSafeBound.Quiet act) : Blind act := by
  intro g s
  have here := quiet s.cpiHandler s.callerSlots s
  have there := quiet g s.callerSlots s
  change act s = patch s.cpiHandler s.callerSlots (act s) at here
  change act { s with cpiHandler := g } = patch g s.callerSlots (act s) at there
  rw [there]
  cases run : act s with
  | ok a t =>
    rw [run] at here
    have same := congrArg SvmState.callerSlots (SvmStep.ok.inj here).2
    change t.callerSlots = s.callerSlots at same
    change SvmStep.ok a { t with cpiHandler := g, callerSlots := s.callerSlots } =
      SvmStep.ok a { t with cpiHandler := g }
    rw [← same]
  | err c t =>
    rw [run] at here
    have same := congrArg SvmState.callerSlots (SvmStep.err.inj here).2
    change t.callerSlots = s.callerSlots at same
    change SvmStep.err c { t with cpiHandler := g, callerSlots := s.callerSlots } =
      SvmStep.err c { t with cpiHandler := g }
    rw [← same]

/-- A step that does not look at the handler or the record. -/
theorem quiet_bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} {s : SvmState}
    (quiet : CpiSafeBound.Quiet act)
    (rest : ∀ a t, act s = .ok a t → t.callerSlots = s.callerSlots → Same C (next a) t) :
    Same C (act >>= next) s :=
  same_bind (same_blind (quiet_blind quiet) s) fun a t run =>
    ⟨(quiet.kept run).1, rest a t run (quiet.kept run).2⟩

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
    | exact pubkeyEq_quiet _ _
    | exact fun _ _ _ => rfl
    | (refine CpiSafeBound.Quiet.bind ?_ (fun _ => ?_))
    | split))

theorem writeBytes_patch (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot) :
    ∀ (l : List UInt8) (s : SvmState) (p : UInt64),
      ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeBytes p l =
        { s.writeBytes p l with cpiHandler := g, callerSlots := c } := by
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons b rest ih =>
    intro s p
    change ((({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU8 p b).writeBytes (p + 1) rest) = _
    exact ih (s.writeU8 p b) (p + 1)

theorem outside_stack {s t : SvmState} (frame : MemStackOr s t (fun _ => False)) :
    ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a := fun a high =>
  frame a fun h => by
    have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    rcases h with below | no
    · omega
    · exact no

theorem add_toNat {p k : UInt64} (fits : p.toNat + k.toNat < 2 ^ 64) : (p + k).toNat = p.toNat + k.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt fits

/-! ## The seeds are in the input -/

/-- What a parsed account's address is, and how far its data reaches. -/
structure Placed (specs : List SerializedAccSpec) (ixLen : UInt64) (s : SvmState) (n : Nat) : Prop where
  slot : ∀ i : Fin n, ACC_MEM_LO.toNat ≤ ((parsedCursor specs ixLen n).slot i).toNat ∧
    ((parsedCursor specs ixLen n).slot i).toNat + 88 + ((parsedInputs s specs ixLen n).acct i).data.size < 2 ^ 64
  ix : ACC_MEM_LO.toNat ≤ (parsedCursor specs ixLen n).ix.ptr.toNat ∧
    (parsedCursor specs ixLen n).ix.ptr.toNat + (parsedInputs s specs ixLen n).ix.size + 32 ≤ 2 ^ 64 ∧
    (parsedCursor specs ixLen n).pid = (parsedCursor specs ixLen n).ix.ptr + ixLen ∧
    (parsedInputs s specs ixLen n).ix.size = ixLen.toNat

theorem placed {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState} {n : Nat}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs) (count : n ≤ specs.length)
    (fresh : ∀ i : Fin n, dupAt specs i.val = false) : Placed specs ixLen s n := by
  have noWrap := valid.noWrap
  have afterAt := valid.accPtr_toNat (k := specs.length) (Nat.le_refl _)
  have total : accOffsetNat specs specs.length = totalAccsBytes specs := by
    unfold totalAccsBytes
    rfl
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have ixAt : (ixPtrOf specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 := by
    unfold ixPtrOf afterAccsPtr
    rw [UInt64.toNat_add, afterAt, total]
    exact Nat.mod_eq_of_lt (by change _ + 8 < _; omega)
  have size : (parsedInputs s specs ixLen n).ix.size = ixLen.toNat := bytes_size _ _ _
  refine ⟨fun i => ?_, ?_⟩
  · have here : i.val < specs.length := by omega
    have at_ := valid.accPtr_toNat (Nat.le_of_lt here)
    have width := accOffsetNat_add_stride_le_total here
    obtain ⟨-, length, wide⟩ := parsed_account valid here (fresh i) slots
    have data : ((parsedInputs s specs ixLen n).acct i).data.size = (specs[i.val]'here).dataLen.toNat := by
      change (bytes s _ _).size = _
      rw [bytes_size, length]
    change ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs i.val).toNat ∧
      (accPtr ACC_MEM_LO specs i.val).toNat + 88 + _ < _
    rw [data]
    omega
  · change ACC_MEM_LO.toNat ≤ (ixPtrOf specs).toNat ∧ _
    refine ⟨by omega, ?_, rfl, size⟩
    change (ixPtrOf specs).toNat + _ + 32 ≤ _
    rw [size]
    omega

/-- The seeds of an address lie in the account input, above the stack. -/
private theorem at_offset {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState} {n : Nat}
    (at_ : Placed specs ixLen s n) {sp : Ptr} (below : sp.toNat ≤ ACC_MEM_LO.toNat) (i : Fin n) (off : UInt64) (w : Nat)
    (wide : 0 < w) (fits : Query.Fits (parsedInputs s specs ixLen n) i off w) :
    sp.toNat ≤ (AccountView.dataPtr ((parsedCursor specs ixLen n).slot i) + off).toNat ∧
      (AccountView.dataPtr ((parsedCursor specs ixLen n).slot i) + off).toNat + w ≤ 2 ^ 64 := by
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have within : ∀ (i : Fin n) (off : UInt64) (w : Nat),
      Query.Fits (parsedInputs s specs ixLen n) i off w →
      off.toNat + w ≤ ((parsedInputs s specs ixLen n).acct i).data.size := fun i off w fits => by
    unfold Query.Fits at fits
    have small : ((parsedInputs s specs ixLen n).acct i).data.size < 2 ^ 64 := by
      have := (at_.slot i).2
      omega
    have eq : (UInt64.ofNat ((parsedInputs s specs ixLen n).acct i).data.size).toNat =
        ((parsedInputs s specs ixLen n).acct i).data.size := Nat.mod_eq_of_lt small
    rw [eq] at fits
    exact fits
  have header : ∀ (i : Fin n) (k : UInt64), k.toNat ≤ 88 →
      (((parsedCursor specs ixLen n).slot i) + k).toNat = ((parsedCursor specs ixLen n).slot i).toNat + k.toNat :=
    fun i k le => add_toNat (by have := (at_.slot i).2; have := k.toNat_lt; omega)
  have len := within i off w fits
  have room := (at_.slot i).2
  have lo := (at_.slot i).1
  have h88 := header i 88 (by decide)
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have eq : (AccountView.dataPtr ((parsedCursor specs ixLen n).slot i) + off).toNat =
      ((parsedCursor specs ixLen n).slot i).toNat + 88 + off.toNat := by
    change ((((parsedCursor specs ixLen n).slot i) + 88) + off).toNat = _
    rw [add_toNat (by omega), h88, n88]
  rw [eq]
  omega

private theorem key_above {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState} {n : Nat}
    (at_ : Placed specs ixLen s n) {sp : Ptr} (below : sp.toNat ≤ ACC_MEM_LO.toNat) (k : Query.Key (Fin n))
    (fits : k.fits (parsedInputs s specs ixLen n)) :
    sp.toNat ≤ (k.ptr (parsedCursor specs ixLen n)).toNat ∧
      (k.ptr (parsedCursor specs ixLen n)).toNat + 32 ≤ 2 ^ 64 := by
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have header : ∀ (i : Fin n) (k : UInt64), k.toNat ≤ 88 →
      (((parsedCursor specs ixLen n).slot i) + k).toNat = ((parsedCursor specs ixLen n).slot i).toNat + k.toNat :=
    fun i k le => add_toNat (by have := (at_.slot i).2; have := k.toNat_lt; omega)
  cases k with
  | program =>
    obtain ⟨lo, room, pid, size⟩ := at_.ix
    change sp.toNat ≤ (parsedCursor specs ixLen n).pid.toNat ∧ (parsedCursor specs ixLen n).pid.toNat + 32 ≤ _
    rw [pid, add_toNat (by omega)]
    omega
  | account i =>
    have lo := (at_.slot i).1
    have room := (at_.slot i).2
    have h8 := header i 8 (by decide)
    have n8 : (8 : UInt64).toNat = 8 := rfl
    change sp.toNat ≤ (((parsedCursor specs ixLen n).slot i) + 8).toNat ∧ _ + 32 ≤ _
    change _ ∧ ((((parsedCursor specs ixLen n).slot i) + 8).toNat) + 32 ≤ _
    omega
  | owner i =>
    have lo := (at_.slot i).1
    have room := (at_.slot i).2
    have h40 := header i 40 (by decide)
    have n40 : (40 : UInt64).toNat = 40 := rfl
    change sp.toNat ≤ (((parsedCursor specs ixLen n).slot i) + 40).toNat ∧ _
    change _ ∧ ((((parsedCursor specs ixLen n).slot i) + 40).toNat) + 32 ≤ _
    omega
  | field i off => exact at_offset at_ below i off 32 (by omega) fits

private theorem item_above {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState} {n : Nat}
    (at_ : Placed specs ixLen s n) {sp : Ptr} (below : sp.toNat ≤ ACC_MEM_LO.toNat) (seed : PdaSeedItem (Fin n))
    (fits : seed.fits (parsedInputs s specs ixLen n)) : seed.ptrAbove (parsedCursor specs ixLen n) sp := by
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  cases seed with
  | none => trivial
  | u64Const _ => trivial
  | key k => exact key_above at_ below k fits
  | u64Ix off =>
    obtain ⟨lo, room, -, size⟩ := at_.ix
    change off.toNat + 8 ≤ (UInt64.ofNat (parsedInputs s specs ixLen n).ix.size).toNat at fits
    have eq : (UInt64.ofNat (parsedInputs s specs ixLen n).ix.size).toNat = (parsedInputs s specs ixLen n).ix.size :=
      Nat.mod_eq_of_lt (by omega)
    change sp.toNat ≤ ((parsedCursor specs ixLen n).ix.ptr + off).toNat ∧ _
    change _ ∧ (((parsedCursor specs ixLen n).ix.ptr + off).toNat) + 8 ≤ _
    rw [add_toNat (by omega)]
    omega
  | u64Field i off => exact at_offset at_ below i off 8 (by omega) fits

/-! ## The check of the address -/

private theorem readBytes_patch (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (s : SvmState) (p : UInt64) (n : Nat) :
    ({ s with cpiHandler := g, callerSlots := c } : SvmState).readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ r ih =>
    unfold SvmState.readBytes
    rw [ih]
    rfl

private theorem writeByte_patch (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (s : SvmState) (p : UInt64) (v : UInt8) : ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU8 p v =
      { s.writeU8 p v with cpiHandler := g, callerSlots := c } := rfl

theorem find_quiet (a b c d e : UInt64) : CpiSafeBound.Quiet (tryFindProgramAddress a b c d e) := by
  intro g slots s
  change sysTryFindProgramAddress a b c d e { s with cpiHandler := g, callerSlots := slots } =
    patch g slots (sysTryFindProgramAddress a b c d e s)
  have same : ({ s with cpiHandler := g, callerSlots := slots } : SvmState).mem = s.mem := rfl
  unfold sysTryFindProgramAddress
  rw [same]
  split
  · rfl
  cases decodeSignerSeedGroup s.mem a b.toNat with
  | none => rfl
  | some bytes_ =>
    dsimp only
    split
    · rfl
    unfold tryFindPdaDecoded
    dsimp only
    rw [readBytes_patch]
    cases tryFindPda bytes_ (s.readBytes c 32) with
    | none => rfl
    | some found =>
      obtain ⟨digest, bump⟩ := found
      unfold applyPdaResult
      dsimp only
      split
      · rfl
      rw [writeByte_patch, writeBytes_patch]
      rfl

theorem keyFits_quiet {ι : Type} (k : Query.Key ι) (p : Query.Cursor ι) (err : UInt64) :
    CpiSafeBound.Quiet (requireKeyFits k p err) := by
  have length : ∀ a, CpiSafeBound.Quiet (AccountView.dataLen a) := fun a _ _ _ => rfl
  cases k with
  | field i off =>
    unfold requireKeyFits
    exact (length _).bind fun _ => require_quiet _ _
  | program => exact Quiet.pure _
  | account _ => exact Quiet.pure _
  | owner _ => exact Quiet.pure _

theorem seedsFit_quiet {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (err : UInt64) :
    CpiSafeBound.Quiet (seeds.requireFits p err) := by
  have length : ∀ a, CpiSafeBound.Quiet (AccountView.dataLen a) := fun a _ _ _ => rfl
  have item : ∀ seed : PdaSeedItem ι, CpiSafeBound.Quiet (seed.requireFits p err) := by
    intro seed
    cases seed with
    | none => exact Quiet.pure _
    | u64Const _ => exact Quiet.pure _
    | key k => exact keyFits_quiet k p err
    | u64Ix off => exact require_quiet _ _
    | u64Field i off =>
      unfold PdaSeedItem.requireFits
      exact (length _).bind fun _ => require_quiet _ _
  unfold PdaSeeds.requireFits
  exact (keyFits_quiet _ _ _).bind fun _ => (item _).bind fun _ => (item _).bind fun _ => item _

theorem table_quiet {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (bumpPtr : Ptr → Ptr) (bump : UInt8) :
    CpiSafeBound.Quiet (seeds.writeTable p bumpPtr bump) := by
  unfold PdaSeeds.writeTable
  have s64 := storeU64_quiet
  refine (stackAlloc_quiet _).bind fun buf => ?_
  exact (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ =>
    (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ =>
    (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (storeU32_quiet _ _ _).bind fun _ =>
    (storeU8_quiet _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ =>
    (s64 _ _ _).bind fun _ => Quiet.pure _

theorem check_quiet {ι : Type} (chk : PdaCheck ι) (p : Query.Cursor ι) : CpiSafeBound.Quiet (chk.run p) := by
  have find : CpiSafeBound.Quiet (chk.toPdaSeeds.findUnchecked p chk.err) := by
    unfold PdaSeeds.findUnchecked
    exact (table_quiet _ _ _ _).bind fun _ => (find_quiet _ _ _ _ _).bind fun _ => (require_quiet _ _).bind fun _ =>
      Quiet.pure _
  unfold PdaCheck.run
  refine (seedsFit_quiet _ _ _).bind fun _ => find.bind fun _ => (pubkeyEq_quiet _ _).bind fun _ =>
    (require_quiet _ _).bind fun _ => ?_
  exact fun _ _ _ => rfl

/-! ## What a check of an address owes -/

/-- A check of an address that looks at neither the handler nor the record, and whose seeds and key lie above the
stack in a parsed input. -/
structure GateSafe {n : Nat} (check : PdaGate (Fin n)) : Prop where
  quiet : ∀ p, CpiSafeBound.Quiet (check.run p)
  above : ∀ (specs : List SerializedAccSpec) (ixLen : UInt64) (s : SvmState), Placed specs ixLen s n →
    check.bounded (parsedInputs s specs ixLen n) → ∀ sp : Ptr, sp.toNat ≤ ACC_MEM_LO.toNat →
    check.ptrsAbove (parsedCursor specs ixLen n) sp
  /-- The seeds lie in the account input, for the signer that signs with them. -/
  seedsAbove : ∀ (specs : List SerializedAccSpec) (ixLen : UInt64) (s : SvmState), Placed specs ixLen s n →
    check.bounded (parsedInputs s specs ixLen n) → check.seeds.ptrsAbove (parsedCursor specs ixLen n) ACC_MEM_LO

theorem gateSafe_check {n : Nat} (chk : PdaCheck (Fin n)) : GateSafe chk.gate := by
  refine ⟨fun p => check_quiet chk p, fun specs ixLen s at_ bounded sp below => ?_,
    fun specs ixLen s at_ bounded => ?seeds⟩
  case seeds =>
    obtain ⟨prog, one, two, three⟩ := bounded
    have below := Nat.le_refl ACC_MEM_LO.toNat
    exact ⟨key_above at_ below _ prog, item_above at_ below _ one, item_above at_ below _ two,
      item_above at_ below _ three⟩
  obtain ⟨prog, one, two, three⟩ := bounded
  have account := key_above at_ below (.account chk.account) trivial
  exact ⟨⟨key_above at_ below _ prog, item_above at_ below _ one, item_above at_ below _ two,
    item_above at_ below _ three⟩, account.1, account.2⟩

private theorem withBump_quiet {ι : Type} (chk : VerifiedPdaCheckExt ι) (p : Query.Cursor ι) :
    CpiSafeBound.Quiet (chk.gate.run p) := by
  have length : ∀ a, CpiSafeBound.Quiet (AccountView.dataLen a) := fun a _ _ _ => rfl
  have byte : ∀ a off, CpiSafeBound.Quiet (loadU8 a off) := fun _ _ _ _ _ => rfl
  have create : ∀ a b c d, CpiSafeBound.Quiet (LeanSVM.createProgramAddress a b c d) := fun a b c d g slots s => by
    change sysCreateProgramAddress a b c d { s with cpiHandler := g, callerSlots := slots } =
      CpiSafeBound.patch g slots (sysCreateProgramAddress a b c d s)
    have same : ({ s with cpiHandler := g, callerSlots := slots } : SvmState).mem = s.mem := rfl
    unfold sysCreateProgramAddress
    rw [same]
    split
    · rfl
    split
    · rfl
    cases decodeSignerSeedGroup s.mem a b.toNat with
    | none => rfl
    | some found =>
      dsimp only
      rw [readBytes_patch]
      split
      · split
        · rfl
        rw [writeBytes_patch]
        rfl
      · rfl
  have bumpRead : CpiSafeBound.Quiet (chk.spec.bump.read p) := by
    cases chk.spec.bump with
    | const _ => exact Quiet.pure _
    | field _ _ => exact byte _ _
  have main : CpiSafeBound.Quiet (chk.run p) := by
    unfold VerifiedPdaCheckExt.run requirePdaMatchesExt
    refine (seedsFit_quiet _ _ _).bind fun _ => ?_
    refine CpiSafeBound.Quiet.bind ?_ fun _ => (keyFits_quiet _ _ _).bind fun _ =>
      (table_quiet _ _ _ _).bind fun _ => (create _ _ _ _).bind fun _ => (require_quiet _ _).bind fun _ =>
      (pubkeyEq_quiet _ _).bind fun _ => require_quiet _ _
    cases chk.spec.bump with
    | const _ => exact Quiet.pure _
    | field _ _ => exact (length _).bind fun _ => require_quiet _ _
  exact main.bind fun _ => bumpRead

theorem gateSafe_storedBump {n : Nat} (chk : PdaCheck (Fin n)) (holder : Fin n) (off : UInt64) :
    GateSafe (chk.storedBump holder off) := by
  refine ⟨fun p => ?_, fun specs ixLen s at_ bounded sp below => ?_, fun specs ixLen s at_ bounded => ?seeds⟩
  case seeds =>
    obtain ⟨⟨prog, one, two, three, -⟩, -⟩ := bounded
    have below := Nat.le_refl ACC_MEM_LO.toNat
    exact ⟨key_above at_ below _ prog, item_above at_ below _ one, item_above at_ below _ two,
      item_above at_ below _ three⟩
  · change CpiSafeBound.Quiet (chk.runStoredBump holder off p)
    unfold PdaCheck.runStoredBump
    exact (withBump_quiet _ p).bind fun _ => (pubkeyEq_quiet _ _).bind fun _ => (require_quiet _ _).bind fun _ =>
      Quiet.pure _
  · obtain ⟨⟨prog, one, two, three, bump⟩, expected⟩ := bounded
    have account := key_above at_ below (.account chk.account) trivial
    have byte := at_offset at_ below holder off 1 (by omega) bump
    exact ⟨⟨⟨key_above at_ below _ prog, item_above at_ below _ one, item_above at_ below _ two,
      item_above at_ below _ three, byte⟩, account.1, account.2⟩,
      key_above at_ below (.owner holder) trivial, key_above at_ below .program trivial⟩

theorem gateSafe_also {n : Nat} (chk other : PdaCheck (Fin n)) (apart : chk.account ≠ other.account)
    (err : other.err = chk.err) : GateSafe (chk.also other apart err) := by
  refine ⟨fun p => ?_, fun specs ixLen s at_ bounded sp below =>
    ⟨(gateSafe_check chk).above specs ixLen s at_ bounded.1 sp below,
      (gateSafe_check other).above specs ixLen s at_ bounded.2 sp below⟩,
    fun specs ixLen s at_ bounded => (gateSafe_check chk).seedsAbove specs ixLen s at_ bounded.1⟩
  have search : ∀ (c : PdaCheck (Fin n)) (buf : Ptr), CpiSafeBound.Quiet (c.searchAt p buf) := fun c buf => by
    unfold PdaCheck.searchAt PdaSeeds.writeTableAt
    have s64 := storeU64_quiet
    refine CpiSafeBound.Quiet.bind ?_ fun _ => (find_quiet _ _ _ _ _).bind fun _ =>
      (pubkeyEq_quiet _ _).bind fun _ => Quiet.pure _
    exact (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ =>
      (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ =>
      (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (storeU32_quiet _ _ _).bind fun _ =>
      (storeU8_quiet _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => s64 _ _ _
  change CpiSafeBound.Quiet (chk.runAlso other p)
  unfold PdaCheck.runAlso
  refine (seedsFit_quiet _ _ _).bind fun _ => (seedsFit_quiet _ _ _).bind fun _ => (stackAlloc_quiet _).bind fun _ =>
    (search _ _).bind fun _ => CpiSafeBound.Quiet.bind ?_ fun _ => (search _ _).bind fun _ =>
    (require_quiet _ _).bind fun _ => (require_quiet _ _).bind fun _ => (require_quiet _ _).bind fun _ =>
    (require_quiet _ _).bind fun _ => Quiet.pure _
  exact fun _ _ _ => rfl

/-! ## Behind the check -/

/-- **What every entry with a signer does before the handler**: the accounts, the check of the address and the clock.
Then the handler runs with the stack at `STACK_MEM_HI - 184`. -/
theorem signed_same {n : Nat} (check : PdaGate (Fin n)) (safe : GateSafe check) (owned : check.seeds.prog = .program)
    (body : PdaSigner (Fin n) → UInt64 → Query.Cursor (Fin n) → SolanaM Unit) (small : n < 2 ^ 64) (dupErr : UInt64)
    {x : Input} {s : SvmState} (contract : RuntimeInputContract x s)
    (rest : ∀ (specs : List SerializedAccSpec) (ixLen : UInt64) (w : SvmState)
      (_ : ValidSerializedInput w ACC_MEM_LO specs ixLen)
      (_ : w.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs) (_ : w.stackSp = STACK_MEM_HI - 184)
      (_ : n ≤ specs.length) (_ : ∀ i : Fin n, dupAt specs i.val = false) (_ : w.cpiHandler = s.cpiHandler)
      (signer : PdaSigner (Fin n)) (now : UInt64)
      (_ : signer.toPdaSeeds.ptrsAbove (parsedCursor specs ixLen n) ACC_MEM_LO),
      Same C (body signer now (parsedCursor specs ixLen n)) w) :
    Same C (withPrefixTrailing n ACC_MEM_LO dupErr fun cur => runWithSigner check (fun signer p => slotNow >>= fun now =>
      body signer now p) cur owned) s := by
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  rw [contract.ptrEq] at valid records
  have slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg SvmMeta.callerSlots contract.inputRep.2.symm).trans records
  rcases parsed valid n small dupErr with fails | ⟨count, fresh, goes⟩
  · unfold Same
    rw [fails { s with cpiHandler := guardHandler C s.cpiHandler } rfl, fails s rfl]
    rfl
  unfold Same
  rw [goes { s with cpiHandler := guardHandler C s.cpiHandler } rfl, goes s rfl]
  change Same C (runWithSigner check (fun signer p => slotNow >>= fun now => body signer now p)
    (parsedCursor specs ixLen n) owned) s
  unfold runWithSigner runWithPda
  have at_ := placed valid slots count fresh
  have longZero : (0 : Nat) ≤ ixLen.toNat := Nat.zero_le _
  have dec : Query.Decodes 0 (parsedInputs s specs ixLen n) (parsedCursor specs ixLen n) s :=
    decodes valid count longZero
  have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : s.stackSp = STACK_MEM_HI := contract.modelStackStart
  by_cases inBounds : check.bounded (parsedInputs s specs ixLen n)
  case neg =>
    have decG : Query.Decodes 0 (parsedInputs s specs ixLen n) (parsedCursor specs ixLen n)
        { s with cpiHandler := guardHandler C s.cpiHandler } :=
      decodes (s := { s with cpiHandler := guardHandler C s.cpiHandler })
        (ValidSerializedInput.of_mem_eq (s1 := s) rfl valid) count longZero
    have failed := check.oob_rejects dec inBounds
    have failedG := check.oob_rejects decG inBounds
    unfold Same
    change SolanaM.bind (check.run _) _ _ = setHandler _ (SolanaM.bind (check.run _) _ s)
    unfold SolanaM.bind
    rw [failed, failedG]
    rfl
  refine quiet_bind (safe.quiet _) fun bump s1 checked slots1 => ?_
  have above := safe.above specs ixLen s at_ inBounds s.stackSp (by rw [top]; exact gap)
  obtain ⟨s', ran, frame, -, sp1, -⟩ := check.exec dec inBounds
    (by rw [top]; decide) (by rw [top]; decide) above
  have s1Is : s1 = s' := by
    have same := ran.symm.trans checked
    split at same
    · exact (SvmStep.ok.inj same).2.symm
    · cases same
  subst s1Is
  have sp144 : s1.stackSp = STACK_MEM_HI - 144 := by rw [sp1, top]
  refine quiet_bind (show CpiSafeBound.Quiet slotNow by unfold slotNow; exact clock_quiet) fun now w clocked slots2 => ?_
  have kept : w.cpiHandler = s1.cpiHandler :=
    ((show CpiSafeBound.Quiet slotNow by unfold slotNow; exact clock_quiet).kept clocked).1
  obtain ⟨now', w', clock, sp2, mem2⟩ := clock_run sp144 (by decide) (by decide) (by decide)
  have same : SvmStep.ok now' w' = SvmStep.ok now w := by
    rw [← clock]
    unfold slotNow at clocked
    exact clocked
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj same
  have input : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → w'.mem a = s.mem a := fun a high =>
    (mem2 a high).trans (outside_stack frame a high)
  refine rest specs ixLen w' (valid_above input valid) (slots2.trans (slots1.trans slots)) ?_ count fresh
    (kept.trans (((safe.quiet _).kept checked).1)) _ _ (safe.seedsAbove specs ixLen s at_ inBounds)
  rw [sp2]
  decide

/-! ## `entryPda` -/

/-- **A signed entry runs the same under the guard**, for a handler whose `after` does. -/
theorem entryPda_runsSame (C : Input → Clear) {k n : Nat} {len : UInt64} {α β : Type} (check : PdaGate (Fin n))
    (gate : GateSafe check) (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) (small : n < 2 ^ 64)
    (safe : ∀ signer now, (h signer now).toUpdateN.Safe) (bounded : ∀ signer now, (h signer now).toUpdateN.Bounded)
    (after : ∀ (x : Input) [GuardCode] signer now a slot new p, signer.toPdaSeeds.ptrsAbove p ACC_MEM_LO →
      GuardedAfter (C x) (STACK_MEM_HI - 184) p ((h signer now).after a slot new p))
    (dupErr : UInt64) (owned : check.seeds.prog = .program) :
    RunsSameGuarded C (Handler.entryPda check h dupErr owned) := by
  intro x s contract _ _
  change Same (C x) (Handler.entryPda check h dupErr owned ACC_MEM_LO) s
  unfold Handler.entryPda
  refine signed_same check gate owned (fun signer now p => (h signer now).run (Pure.pure now) p) small dupErr contract
    fun specs ixLen w valid slots stack count fresh _ signer now seedsIn => ?_
  exact run_runsSame (C := C x) (top := STACK_MEM_HI - 184) (g := guardHandler (C x) w.cpiHandler) (h signer now)
    (safe signer now) (bounded signer now) valid slots stack count fresh rfl now
    fun a new => after x signer now a now new _ seedsIn

/-- **A signed entry whose calls are of one `BoundCpiSpecExt`.** -/
theorem bound_entryPda_runsSame (C : Input → Clear)
    (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (check : PdaGate (Fin n)) (gate : GateSafe check)
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) (spec : BoundCpiSpecExt (Fin n) α β)
    (declared : ∀ signer now, Declares (h signer now) spec (some signer)) (sized : ∀ a slot new, Sized spec a slot new)
    (shown : ∀ a slot new (p : Query.Cursor (Fin n)), SignerShown p (CallSigner.ofSeeds (spec.signer a slot new)))
    (small : n < 2 ^ 64) (stack : AllocBound.frameTop callDepthCpi + need spec + 184 ≤ STACK_MEM_HI.toNat)
    (safe : ∀ signer now, (h signer now).toUpdateN.Safe) (bounded : ∀ signer now, (h signer now).toUpdateN.Bounded)
    (dupErr : UInt64) (owned : check.seeds.prog = .program) :
    RunsSameGuarded C (Handler.entryPda check h dupErr owned) := by
  have cell : (STACK_MEM_HI - 184).toNat ≤ stackCell.toNat := by decide
  have top : (STACK_MEM_HI - 184).toNat + 184 = STACK_MEM_HI.toNat := by decide
  exact entryPda_runsSame C check gate h small safe bounded
    (fun x _ signer now a slot new p seedsIn => declared_guarded (covers x) (declared signer now) sized cell (by omega)
      a slot new p (shown a slot new p) (fun _ h => Option.some.inj h ▸ seedsIn)) dupErr owned

/-- **A signed entry whose call is declared next to the handler.** The handler `h` makes no call, so `safe` and
`bounded` are asked of it alone, and the call is asked only for its sizes. The signer is the one of the check. -/
theorem signedEntryWith_runsSame (C : Input → Clear) (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n)) (gate : GateSafe authority)
    (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β)
    (when_ : α → UInt64 → β → Bool) (small : n < 2 ^ 64)
    (stack : AllocBound.frameTop callDepthCpi + need call ≤ (STACK_MEM_HI - 184).toNat)
    (safe : ∀ signer now, (h signer now).toUpdateN.Safe) (bounded : ∀ signer now, (h signer now).toUpdateN.Bounded)
    (sized : ∀ a slot new, Sized call a slot new) (dupErr : UInt64) (owned : authority.seeds.prog = .program)
    (unsigned : ∀ a slot new, call.signer a slot new = none) :
    RunsSameGuarded C (Handler.signedEntryWith authority h call when_ dupErr owned unsigned) := by
  unfold Handler.signedEntryWith
  refine entryPda_runsSame C authority gate _ small safe bounded (fun x _ signer now a slot new p seedsIn => ?_) _ _
  dsimp only
  split
  · exact toAfterSigned_guardedAfter (covers x) (sized a slot new) (by decide) stack p seedsIn
  · exact guardedAfter_pure

/-- `signedEntryWith_runsSame` for a handler that does not look at the signer. -/
theorem signedEntry_runsSame (C : Input → Clear) (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n)) (gate : GateSafe authority)
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β)
    (when_ : α → UInt64 → β → Bool) (small : n < 2 ^ 64)
    (stack : AllocBound.frameTop callDepthCpi + need call ≤ (STACK_MEM_HI - 184).toNat)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded)
    (sized : ∀ a slot new, Sized call a slot new) (dupErr : UInt64) (owned : authority.seeds.prog = .program)
    (unsigned : ∀ a slot new, call.signer a slot new = none) :
    RunsSameGuarded C (Handler.signedEntry authority h call when_ dupErr owned unsigned) := by
  rw [Handler.signedEntry_with]
  exact signedEntryWith_runsSame C covers authority gate _ call when_ small stack (fun _ => safe) (fun _ => bounded)
    sized dupErr owned unsigned

/-! ## A close behind the calls -/

/-- `closeTo`, the step that `Handler.closes` adds behind `after`, makes no call. -/
theorem closeTo_blind (target dest : AccountView) : Blind (closeTo target dest) := by
  have lamports : ∀ a, Blind (AccountView.lamports a) := fun _ _ _ => rfl
  have setLamports : ∀ a v, Blind (AccountView.setLamports a v) := fun a v => by
    have same : AccountView.setLamports a v = storeU64 (a + ABI.accLamportsOffset) 0 v := by
      unfold storeU64
      rw [UInt64.add_zero]
      rfl
    rw [same]
    exact quiet_blind (storeU64_quiet _ _ _)
  have add : ∀ a b, Blind (checkedAdd64 a b) := fun a b => by
    unfold checkedAdd64
    exact quiet_blind ((require_quiet _ _).bind fun _ => Quiet.pure _)
  have store : ∀ p off v, Blind (storeU64 p off v) := fun p off v => quiet_blind (storeU64_quiet p off v)
  have pubkey : ∀ p off v, Blind (storePubkeyAt p off v) := fun p off v => by
    unfold storePubkeyAt
    exact Blind.bind (store _ _ _) fun _ => Blind.bind (store _ _ _) fun _ =>
      Blind.bind (store _ _ _) fun _ => store _ _ _
  unfold closeTo
  refine Blind.bind (lamports _) fun lam => ?_
  refine Blind.bind (lamports _) fun held => ?_
  refine Blind.bind (add held lam) fun total => ?_
  refine Blind.bind (setLamports _ _) fun _ => ?_
  refine Blind.bind (setLamports _ _) fun _ => ?_
  refine Blind.bind (store _ _ _) fun _ => ?_
  exact pubkey _ _ _

/-- `signedEntry_runsSame` with the close of a written account behind the call. -/
theorem signedClosesEntry_runsSame (C : Input → Clear) (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n)) (gate : GateSafe authority)
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (target : Fin k) (dest : Fin n)
    (call : BoundCpiSpecExt (Fin n) α β) (when_ : α → UInt64 → β → Bool) (small : n < 2 ^ 64)
    (stack : AllocBound.frameTop callDepthCpi + need call ≤ (STACK_MEM_HI - 184).toNat)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded)
    (sized : ∀ a slot new, Sized call a slot new) (dupErr : UInt64) (owned : authority.seeds.prog = .program)
    (unsigned : ∀ a slot new, call.signer a slot new = none) :
    RunsSameGuarded C (Handler.signedClosesEntry authority h target dest call when_ dupErr owned unsigned) := by
  unfold Handler.signedClosesEntry
  refine entryPda_runsSame C authority gate _ small (fun _ => safe) (fun _ => bounded)
    (fun x _ signer now a slot new p seedsIn => guardedAfter_then ?_ (closeTo_blind _ _)) _ _
  dsimp only
  split
  · exact toAfterSigned_guardedAfter (covers x) (sized a slot new) (by decide) stack p seedsIn
  · exact guardedAfter_pure

end LeanSVM.Verify.CpiSafePda

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafePda."
