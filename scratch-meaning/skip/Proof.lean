import A
import LeanSVM.Compiler.MeaningLib

set_option autoImplicit false

/-! A program with the account walk, whose count is read from the input: `svm_safe_exec` refuses
this one. Everything here is what a generator would print. -/

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning LeanSVM.Compiler.LowerReachEndToEnd LeanSVM.Compiler.SourceSimExec
open LeanSVM.Verify SkipA

def entryDecl : MonoDecl :=
  { name := `SkipA.entry,
    params := [0],
    body := MonoCode.letBind
              1
              (MonoRhs.atom (MonoAtom.erased))
              (MonoCode.letBind
                2
                (MonoRhs.app
                  `LeanSVM.rawLoadU64
                  [MonoAtom.var 0, MonoAtom.var 1])
                (MonoCode.cases
                  2
                  [(0,
                    [3, 4],
                    MonoCode.letBind
                      5
                      (MonoRhs.atom
                        (MonoAtom.lit (MonoLit.uint64 8)))
                      (MonoCode.letBind
                        6
                        (MonoRhs.app
                          `UInt64.add
                          [MonoAtom.var 0, MonoAtom.var 5])
                        (MonoCode.letBind
                          7
                          (MonoRhs.app
                            `LeanSVM.Input.skipAccounts
                            [MonoAtom.var 6,
                             MonoAtom.var 3,
                             MonoAtom.var 4])
                          (MonoCode.cases
                            7
                            [(0,
                              [8, 9],
                              MonoCode.letBind
                                10
                                (MonoRhs.app
                                  `LeanSVM.rawLoadU64
                                  [MonoAtom.var 8,
                                   MonoAtom.var 9])
                                (MonoCode.cases
                                  10
                                  [(0,
                                    [11, 12],
                                    MonoCode.letBind
                                      13
                                      (MonoRhs.atom
                                        (MonoAtom.lit
                                          (MonoLit.uint64 24)))
                                      (MonoCode.letBind
                                        14
                                        (MonoRhs.app
                                          `UInt64.add
                                          [MonoAtom.var 0,
                                           MonoAtom.var 13])
                                        (MonoCode.letBind
                                          15
                                          (MonoRhs.app
                                            `LeanSVM.rawStoreU64
                                            [MonoAtom.var 14,
                                             MonoAtom.var 11,
                                             MonoAtom.var 12])
                                          (MonoCode.ret 15)))),
                                   (1, [11, 12], MonoCode.unreach)]
                                  none)),
                             (1,
                              [8, 9],
                              MonoCode.letBind
                                10
                                (MonoRhs.ctor
                                  1
                                  [MonoAtom.var 8,
                                   MonoAtom.var 9])
                                (MonoCode.ret 10))]
                            none)))),
                   (1, [3, 4], MonoCode.unreach)]
                  none)) }

def prog : MonoProgram := ⟨`SkipA.entry, [entryDecl, skipDecl, nextDecl]⟩

theorem prims : Prims prog := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def gentry (input : Ptr) : Guarded Unit :=
  Guarded.bind (gload input) fun n =>
  Guarded.bind (gskip (input + 8) n) fun after =>
  Guarded.bind (gload after) fun len =>
  fun s => some (rawStoreU64 (input + 24) len s)

def T : Calls := fun n args mc =>
  if n = `LeanSVM.AccountView.nextCursor then
    match args with
    | [.scalar c, .erased] => liftG .scalar (gnext c) mc
    | _ => none
  else if n = `LeanSVM.Input.skipAccounts then
    match args with
    | [.scalar c, .scalar r, .erased] => liftG .scalar (gskip c r) mc
    | _ => none
  else if n = `SkipA.entry then
    match args with
    | [.scalar p] => liftG (fun _ => .erased) (gentry p) mc
    | _ => none
  else none

def μ (n : Lean.Name) (args : List MonoVal) : Nat :=
  if n = `LeanSVM.Input.skipAccounts then
    match args with
    | [_, .scalar r, _] => r.toNat + 1
    | _ => 0
  else if n = `SkipA.entry then 2 ^ 65 else 0

theorem call_next (b : Nat) (h : 0 < b) (c : UInt64) :
    applyFn prog [] (below T μ b) ``LeanSVM.AccountView.nextCursor [.scalar c, .erased]
      = liftG .scalar (gnext c) := by
  refine (apply_call prog [] (below T μ b) rfl rfl rfl).trans ?_
  funext mc
  have : μ ``LeanSVM.AccountView.nextCursor [.scalar c, .erased] = 0 := rfl
  simp only [below, this, h, ↓reduceIte]
  rfl

theorem call_skip (b : Nat) (c r : UInt64) (h : r.toNat + 1 < b) :
    applyFn prog [] (below T μ b) ``LeanSVM.Input.skipAccounts [.scalar c, .scalar r, .erased]
      = liftG .scalar (gskip c r) := by
  refine (apply_call prog [] (below T μ b) rfl rfl rfl).trans ?_
  funext mc
  have : μ ``LeanSVM.Input.skipAccounts [.scalar c, .scalar r, .erased] = r.toNat + 1 := rfl
  simp only [below, this, h, ↓reduceIte]
  rfl

theorem sub_lt (k : UInt64) (h : k ≠ 0) : (k - 1).toNat + 1 < k.toNat + 1 := by
  have : k.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have : (k - 1).toNat = k.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
  omega

theorem eq_entry (p : UInt64) (mc : MonoMach) :
    denote prog [] (below T μ (2 ^ 65)) entryDecl.body [(0, .scalar p)] [] mc
      = liftG (fun _ => .erased) (gentry p) mc := by
  have hstore : ∀ a v, applyFn prog [] (below T μ (2 ^ 65)) ``rawStoreU64 [.scalar a, .scalar v, .erased]
      = liftG (fun _ => .erased) (fun s => some (rawStoreU64 a v s)) := fun a v =>
    (apply_storeU64 prog [] _ rfl).trans (liftG_some _ (rawStoreU64 a v)).symm
  have hsk : ∀ c r : UInt64, applyFn prog [] (below T μ (2 ^ 65)) ``LeanSVM.Input.skipAccounts
      [.scalar c, .scalar r, .erased] = liftG .scalar (gskip c r) := fun c r =>
    call_skip _ c r (by have := r.toNat_lt; omega)
  unfold gentry
  dsimp only [entryDecl]
  repeat (any_goals (first
    | (with_reducible_and_instances refine bind_liftG_total ?total (fun _ _ => ?_)
       case total => first | exact noErr_load _ | exact fun _ _ _ h => by cases h)
    | with_reducible_and_instances refine bind_liftG (fun _ _ => ?_) (fun _ _ => ?_)
    | simp only [denote, denoteDflt, scrutinee, bindL, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms,
        atom, look, apply_loadU64 prog [] _ prims.load64, apply_add prog [] _ prims.add, hsk, hstore,
        litVal, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, rhs_ctor, liftG_pure,
        bind_some, bind_ret]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem hT : ∀ n d args l mc r, findDecl prog n = some d → bindL [] d.params args = some l →
    T n args mc = some r → denote prog [] (below T μ (μ n args)) d.body l [] mc = some r := by
  intro n d args l mc r hd hl hr
  unfold T at hr
  split at hr
  · rename_i hn
    subst hn
    split at hr
    · rename_i c
      cases (show some d = some nextDecl from hd.symm.trans rfl)
      cases (show some l = some [(1, .erased), (0, .scalar c)] from hl.symm.trans rfl)
      rw [next_eq prog [] prims]
      exact hr
    · cases hr
  · split at hr
    · rename_i hn
      subst hn
      split at hr
      · rename_i c k
        cases (show some d = some skipDecl from hd.symm.trans rfl)
        cases (show some l = some [(2, .erased), (1, .scalar k), (0, .scalar c)] from hl.symm.trans rfl)
        rw [show μ `LeanSVM.Input.skipAccounts [.scalar c, .scalar k, .erased] = k.toNat + 1 from rfl,
          skip_eq prog [] prims _ c k mc (call_next _ (by omega))
            (fun h c' => call_skip _ c' _ (sub_lt k h))]
        exact hr
      · cases hr
    · split at hr
      · rename_i hn
        subst hn
        split at hr
        · rename_i p
          cases (show some d = some entryDecl from hd.symm.trans rfl)
          cases (show some l = some [(0, .scalar p)] from hl.symm.trans rfl)
          rw [show μ `SkipA.entry [.scalar p] = 2 ^ 65 from rfl, eq_entry]
          exact hr
        · cases hr
      · cases hr

/-! ## The loads, under the input layout -/

def Adm (s : SvmState) : Prop := ∃ accs ixLen, ValidSerializedInput s ACC_MEM_LO accs ixLen

theorem safe_entry (s : SvmState) (h : Adm s) : gentry ACC_MEM_LO s = some (entry ACC_MEM_LO s) := by
  obtain ⟨accs, ixLen, hv⟩ := h
  have hn : s.readU64 ACC_MEM_LO = UInt64.ofNat accs.length := hv.numAccsEq
  have h8 : ACC_MEM_LO + 8 = accPtr ACC_MEM_LO accs 0 := by
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    unfold accPtr
    rw [this]
    rfl
  have hwalk := gskip_eq hv accs.length 0 (by omega)
  have hsrc := hv.skipAccounts_valid 0 (by omega)
  rw [Nat.sub_zero] at hsrc
  have hafter : BytesInAccountMem (afterAccsPtr ACC_MEM_LO accs) 8 := by
    have hp := hv.accPtr_toNat (Nat.le_refl accs.length)
    have hno := hv.noWrap
    have htot : accOffsetNat accs accs.length = totalAccsBytes accs := rfl
    unfold afterAccsPtr
    exact ⟨by omega, by omega⟩
  have h0 : BytesInAccountMem ACC_MEM_LO 8 := by decide
  unfold gentry entry
  simp only [Guarded.bind, gload, h0, ite_true, rawLoadU64, hn, h8, hwalk, hafter, bind, SolanaM.bind,
    Input.numAccounts, Input.firstAccount, hsrc]

theorem table_ok : CallsOk prog [] T := sound prog [] T μ hT

theorem source_safeEntry : SafeEntry prog [] 0 entryDecl.body Adm entry :=
  safeEntry prog [] T table_ok entry 0 entryDecl.body rfl rfl Adm (fun s h => by
    have e : liftG (fun _ => .erased) (gentry ACC_MEM_LO) (machOf s)
        = liftStep (fun _ => .erased) (entry ACC_MEM_LO) (machOf s) := by
      have hm : SvmState.ofMemMeta (machOf s).mem (machOf s).host = s := SvmState.ofMemMeta_toMeta s
      unfold liftG liftStep
      rw [hm, safe_entry s h]
      cases entry ACC_MEM_LO s <;> rfl
    exact e)
#print axioms source_safeEntry
