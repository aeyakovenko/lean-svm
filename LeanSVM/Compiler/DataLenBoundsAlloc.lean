/-
  LeanSVM.Compiler.DataLenBoundsAlloc (lean-svm#265): the count of `alloc`'s bytes along a run of cursors.

  `Counted` says that what is taken and what the function may still take fit. Every step keeps it, if nothing but
  `alloc` changes the count; the read-bounds check shows that of each statement it accepts (`DataLenBoundsSound`).
  Then the address an `alloc` returns is a buffer of its size below the cell (`Counted.alloc`).
-/
import LeanSVM.Compiler.AllocBound
import LeanSVM.Compiler.LowerIRBridge

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.Compiler AllocBound
open Proofs LowerProofs LowerObservation LowerIRBridge ProgramRefinement CompileProofs

/-- What may be taken after the cursor's block, which was entered with the registers `start`. -/
def takenAfter (cert : AllocCert) (need : Array Nat) (loops : Loops) (start : VReg → UInt64) (c : IRCursor) : Nat :=
  match findBlock? c.func.blocks.toList c.bid with
  | some b => needAt loops need c.bid start - stmtsBytes cert b.stmts.toList
  | none => 0

/-- The function of `c` is in the table, and what is taken when it returns fits. The registers are followed from
`start`, at the head of the block, because the turns left of a loop are counted in them. -/
structure Counted (p : Program) (cert : AllocCert) (bound : Nat) (need : Array Nat) (loops : Loops)
    (start : VReg → UInt64) (c : IRCursor) : Prop where
  table : Table p cert c.func need loops
  ok : c.stmts.all (stmtOk p) = true
  finite : needAt loops need c.bid start < 2 ^ 64
  sound : ∀ b, findBlock? c.func.blocks.toList c.bid = some b →
    SoundFrom p cert start ((startOf (atBlock loops c.bid).ranges).run b.stmts.toList) c.st.vregs c.stmts
  fits : taken c.st.mem + stmtsBytes cert c.stmts + takenAfter cert need loops start c ≤ bound

section
variable {p : Program} {cert : AllocCert} {bound : Nat} {need : Array Nat} {loops : Loops} {start : VReg → UInt64}
  {c : IRCursor}

/-- At the head of a block. -/
theorem Counted.ofBlock {blk : Block} (table : Table p cert c.func need loops) (small : bound < 2 ^ 64)
    (find : findBlock? c.func.blocks.toList c.bid = some blk) (stmts : c.stmts = blk.stmts.toList)
    (fits : taken c.st.mem + needAt loops need c.bid c.st.vregs ≤ bound) :
    Counted p cert bound need loops c.st.vregs c := by
  have finite : needAt loops need c.bid c.st.vregs < 2 ^ 64 := by omega
  obtain ⟨ok, le, sound⟩ := table_block table find finite
  refine ⟨table, stmts ▸ ok, finite, fun b eq => ?_, ?_⟩
  · cases find.symm.trans eq
    exact stmts ▸ sound
  · simp only [takenAfter, find, stmts]
    omega

/-- After a statement that took at most its bytes. -/
theorem Counted.next {s : Stmt} {rest : List Stmt} {st : IRState} {env : SvmMeta}
    (h : Counted p cert bound need loops start c) (eq : c.stmts = s :: rest)
    (regs : ∀ last, SoundFrom p cert start last c.st.vregs (s :: rest) → SoundFrom p cert start last st.vregs rest)
    (le : taken st.mem ≤ taken c.st.mem + stmtBytes cert s) :
    Counted p cert bound need loops start { c with stmts := rest, st := st, env := env } := by
  have ok := h.ok
  have fits := h.fits
  rw [eq, List.all_cons, Bool.and_eq_true] at ok
  simp only [takenAfter, eq, stmtsBytes] at fits
  refine ⟨h.table, ok.2, h.finite, fun b find => regs _ (eq ▸ h.sound b find), ?_⟩
  simp only [takenAfter]
  omega

/-- The next statement is well formed and its bytes fit. -/
theorem Counted.head {s : Stmt} {rest : List Stmt} (h : Counted p cert bound need loops start c)
    (eq : c.stmts = s :: rest) : stmtOk p s = true ∧ taken c.st.mem + stmtBytes cert s ≤ bound := by
  have ok := h.ok
  have fits := h.fits
  rw [eq, List.all_cons, Bool.and_eq_true] at ok
  simp only [eq, stmtsBytes] at fits
  exact ⟨ok.1, by omega⟩

/-- An `alloc` returns a buffer of `size` bytes that ends at or below the cell and starts above every frame. -/
theorem Counted.alloc {depth : Nat} {dst : VReg} {size : Int32} {rest : List Stmt} {st : IRState}
    (h : Counted p cert (room depth) need loops start c) (top : floorTop depth ≤ 0x20003FFF8)
    (eq : c.stmts = .alloc dst size :: rest) (run : evalIRStmt (.alloc dst size) c.st = some st) :
    0 ≤ size.toInt ∧ floorTop depth ≤ (st.vregs dst).toNat ∧
      (st.vregs dst).toNat + size.toInt.toNat ≤ stackCell.toNat := by
  obtain ⟨ok, fits⟩ := h.head eq
  have nonneg : 0 ≤ size.toInt := by simpa [stmtOk] using ok
  simp only [stmtBytes, taken, room] at fits
  simp only [evalIRStmt, Option.some.injEq] at run
  subst run
  have cell : stackCell.toNat = 0x20003FFF8 := by decide
  have sum : (evalBinImm .add64 (loadBytes c.st.mem stackCell .b8) size).toNat =
      (loadBytes c.st.mem stackCell .b8).toNat + size.toInt.toNat := by
    have add : evalBinImm .add64 (loadBytes c.st.mem stackCell .b8) size =
        loadBytes c.st.mem stackCell .b8 + signExt32 size := rfl
    have := signExt32_add_toNat (a := loadBytes c.st.mem stackCell .b8) (imm := size) (by omega) (by omega)
    rw [add]
    omega
  rw [IRState.setVReg_same, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), sum, cell]
  exact ⟨nonneg, by omega, by omega⟩

end

/-- What the read-bounds check knows of the count at the cursor `c`, whose function may take it up to `most`. A program
without `alloc` has no count to follow. -/
def CountHolds (p : Program) (most : Nat) (c : IRCursor) : Prop :=
  c.func ∈ p.entry :: p.helpers.toList ∧ (p.allocates = true → most ≤ room 32 ∧
    checkAllocBound p 32 = true ∧ ∃ need loops start,
      Counted p (computeAllocCert p 32) most need loops start c)

section
variable {p : Program} {most : Nat} {c : IRCursor} {s : Stmt} {rest : List Stmt}

private theorem room_small : room 32 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)

private theorem CountHolds.next {st : IRState} {env : SvmMeta} (h : CountHolds p most c) (eq : c.stmts = s :: rest)
    (regs : ∀ cert start last, SoundFrom p cert start last c.st.vregs (s :: rest) →
      SoundFrom p cert start last st.vregs rest)
    (le : ∀ cert, stmtOk p s = true → taken c.st.mem + stmtBytes cert s ≤ room 32 →
      taken st.mem ≤ taken c.st.mem + stmtBytes cert s) :
    CountHolds p most { c with stmts := rest, st := st, env := env } :=
  ⟨h.1, fun allocates =>
    have ⟨small, checked, _, _, _, counted⟩ := h.2 allocates
    have ⟨ok, fits⟩ := counted.head eq
    ⟨small, checked, _, _, _, counted.next eq (regs _ _) (le _ ok (Nat.le_trans fits small))⟩⟩

/-- After a statement that is neither a call nor a host call. -/
theorem CountHolds.plain {st : IRState} (h : CountHolds p most c) (eq : c.stmts = s :: rest)
    (run : evalIRStmt s c.st = some st)
    (kept : (∀ dst n, s ≠ .alloc dst n) → loadBytes st.mem stackCell .b8 = loadBytes c.st.mem stackCell .b8) :
    CountHolds p most { c with stmts := rest, st := st } :=
  h.next eq (fun _ _ _ sound => sound.plain run) fun _ ok fits => plain_taken (fun notAlloc _ => kept notAlloc) ok run fits room_small

/-- The result of a host call or of a helper leaves every other register alone. -/
theorem host_other (st : IRState) (dst : Option VReg) (rv : UInt64) (mem : UInt64 → UInt8) :
    ∀ r, r ∉ dst.toList → (hostResult st dst rv mem).vregs r = st.vregs r := by
  intro r out
  cases dst with
  | none => rfl
  | some d =>
    simp only [Option.toList_some, List.mem_singleton] at out
    exact IRState.setVReg_ne _ _ _ _ out

/-- After a host call, which leaves the count alone. -/
theorem CountHolds.host {dst : Option VReg} {sym : String} {args : Array VReg} {rv : UInt64} {mem : UInt64 → UInt8}
    {env : SvmMeta} (h : CountHolds p most c) (eq : c.stmts = .syscall dst sym args :: rest)
    (kept : loadBytes mem stackCell .b8 = loadBytes c.st.mem stackCell .b8) :
    CountHolds p most { c with stmts := rest, st := hostResult c.st dst rv mem, env := env } := by
  refine h.next eq (fun _ _ _ sound => sound.step (host_other c.st dst rv mem) (fun _ _ _ _ eq => nomatch eq)
    (fun _ eq => nomatch eq)) fun _ _ _ => ?_
  have same : (hostResult c.st dst rv mem).mem = mem := by
    cases dst
    all_goals rfl
  rw [same]
  exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat kept)) (Nat.le_add_right _ _)

/-- To the next block. -/
theorem CountHolds.jump {blk tb : Block} {tgt : BlockId} {args : Array VReg} (h : CountHolds p most c)
    (done : c.stmts = []) (find : findBlock? c.func.blocks.toList c.bid = some blk)
    (jump : evalIRTerm blk.term c.st = .jump tgt args) (to : findBlock? c.func.blocks.toList tgt = some tb)
    (arity : (args.size == tb.params.size) = true) :
    CountHolds p most
      { c with bid := tgt, stmts := tb.stmts.toList, st := bindBlockParams tb.params args c.st } := by
  refine ⟨h.1, fun allocates => ?_⟩
  obtain ⟨small, checked, _, _, _, counted⟩ := h.2 allocates
  refine ⟨small, checked, _, _, _, Counted.ofBlock counted.table (Nat.lt_of_le_of_lt small room_small) to rfl ?_⟩
  have fits := counted.fits
  obtain ⟨v, k, holds, _, _, heads, last⟩ := counted.sound blk find
  rw [done] at last
  have := table_leave counted.table find counted.finite (last ▸ holds) heads jump to (by simpa using arity)
  simp only [takenAfter, find, done, stmtsBytes] at fits
  simp only [bound_taken]
  omega

/-- What is taken when the call `s` from `c` returns, at most. -/
def takenByCall (p : Program) (c : IRCursor) (s : Stmt) : Nat :=
  taken c.st.mem + stmtBytes (computeAllocCert p 32) s

/-- Into a helper, and back from it in a state `e` with the memory of `st`. -/
theorem CountHolds.call {lbl : String} {args : Array VReg} {hf : Func} {mine blk : Block} {sp rb : UInt64}
    {rd : ByteArray} (h : CountHolds p most c) (eq : c.stmts = s :: rest) (call : Calls lbl args s)
    (here : findBlock? c.func.blocks.toList c.bid = some mine)
    (find : findHelper? p.helpers.toList lbl = some hf) (arity : args.size = hf.params.size)
    (head : findBlock? hf.blocks.toList 0 = some blk) :
    CountHolds p (takenByCall p c s)
        { func := hf, bid := 0, stmts := blk.stmts.toList,
          st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem sp rb rd, env := c.env } ∧
      ∀ (e : IRCursor) (st : IRState) (env : SvmMeta), CountHolds p (takenByCall p c s) e → st.mem = e.st.mem →
        (∀ r, r ∉ s.defRegs → st.vregs r = c.st.vregs r) →
        CountHolds p most { c with stmts := rest, st := st, env := env } := by
  obtain ⟨mem, label⟩ := helper_of_find find
  have bytes : ∀ cert, stmtBytes cert s = cert.whole lbl := fun _ => by cases call <;> rfl
  refine ⟨⟨List.mem_cons_of_mem _ mem, fun allocates => ?_⟩,
    fun e st env inside same other => ⟨h.1, fun allocates => ?_⟩⟩
  all_goals obtain ⟨small, checked, _, _, _, counted⟩ := h.2 allocates
  · have sound := (counted.sound _ here).sound
    have fits := Nat.le_trans (counted.head eq).2 small
    have table := (verify_parts checked).2.2.2 hf mem
    refine ⟨fits, checked, _, _, _,
      Counted.ofBlock table (Nat.lt_of_le_of_lt fits room_small) head rfl ?_⟩
    simp only [init_taken]
    rw [table_call table arity find label ((eq ▸ sound).atCalls call)]
    exact Nat.le_of_eq (congrArg _ (bytes _).symm)
  · obtain ⟨_, _, _, _, _, there⟩ := inside.2 allocates
    have fits := there.fits
    refine ⟨small, checked, _, _, _, counted.next eq (fun _ sound => sound.call call other) ?_⟩
    rw [same]
    unfold takenByCall at fits
    omega

/-- The room for buffers bounds every function. -/
theorem CountHolds.toRoom (h : CountHolds p most c) : CountHolds p (room 32) c :=
  ⟨h.1, fun allocates =>
    have ⟨small, checked, _, _, _, counted⟩ := h.2 allocates
    ⟨Nat.le_refl _, checked, _, _, _, { counted with fits := Nat.le_trans counted.fits small }⟩⟩

/-- A buffer of `alloc` ends at or below the count. -/
theorem CountHolds.buffer {blk : Block} {st : IRState} {dst : VReg} {size : Int32} (h : CountHolds p most c)
    (find : findBlock? c.func.blocks.toList c.bid = some blk) (within : ∀ s ∈ c.stmts, s ∈ blk.stmts.toList)
    (eq : c.stmts = .alloc dst size :: rest) (run : evalIRStmt (.alloc dst size) c.st = some st) :
    (st.vregs dst).toNat + size.toInt.toNat ≤ stackCell.toNat := by
  have allocates : p.allocates = true :=
    List.any_eq_true.mpr ⟨_, h.1, List.any_eq_true.mpr ⟨blk, List.mem_of_find?_eq_some find,
      List.any_eq_true.mpr ⟨_, within _ (eq ▸ List.mem_cons_self), rfl⟩⟩⟩
  obtain ⟨_, _, _, _, _, counted⟩ := h.toRoom.2 allocates
  exact (counted.alloc (by decide) eq run).2.2

end

/-- The entry starts with the count at zero. -/
theorem CountHolds.entry {p : Program} {blk : Block} {args : List UInt64} {mem : UInt64 → UInt8} {sp rb : UInt64}
    {rd : ByteArray} {env : SvmMeta} (checked : (!p.allocates || checkAllocBound p 32) = true)
    (head : findBlock? p.entry.blocks.toList 0 = some blk) (zero : loadBytes mem stackCell .b8 = 0) :
    CountHolds p (room 32)
      { func := p.entry, bid := 0, stmts := blk.stmts.toList,
        st := initFuncIRState p.entry args mem sp rb rd, env := env } := by
  refine ⟨List.mem_cons_self, fun allocates => ⟨Nat.le_refl _, ?_⟩⟩
  rw [allocates, Bool.not_true, Bool.false_or] at checked
  obtain ⟨_, table, fits, _⟩ := verify_parts checked
  refine ⟨checked, _, _, _, Counted.ofBlock table room_small head rfl ?_⟩
  have none : taken mem = 0 := congrArg UInt64.toNat zero
  simp only [init_taken, none, Nat.zero_add]
  exact fits _

end LeanSVM.Compiler.DataLenBounds
