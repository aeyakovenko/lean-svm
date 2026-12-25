import LeanSVM.Compiler.Meaning
import LeanSVM.Verify.Layout

set_option autoImplicit false

/-!
The account walk, once for all programs (lean-svm#173, spike): what the lowered `skipAccounts` and
`nextCursor` compute, and that under the input layout all their loads are in account memory.
-/

namespace LeanSVM.Compiler.Meaning

open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM.Verify

/-! ## The lowered declarations

A program's table is checked against these by `rfl`. -/

def skipDecl : MonoDecl :=
  { name := `LeanSVM.Input.skipAccounts, params := [0, 1, 2], body := MonoCode.letBind 3 (MonoRhs.atom (MonoAtom.lit
  (MonoLit.uint64 0))) (MonoCode.letBind 4 (MonoRhs.app `UInt64.decEq [MonoAtom.var 1, MonoAtom.var 3])
  (MonoCode.cases 4 [(0, [], MonoCode.letBind 5 (MonoRhs.app `LeanSVM.AccountView.nextCursor [MonoAtom.var 0,
  MonoAtom.var 2]) (MonoCode.cases 5 [(0, [6, 7], MonoCode.letBind 8 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 1)))
  (MonoCode.letBind 9 (MonoRhs.app `UInt64.sub [MonoAtom.var 1, MonoAtom.var 8]) (MonoCode.letBind 10 (MonoRhs.app
  `LeanSVM.Input.skipAccounts [MonoAtom.var 6, MonoAtom.var 9, MonoAtom.var 7]) (MonoCode.ret 10)))), (1, [6, 7],
  MonoCode.ret 5)] none)), (1, [], MonoCode.letBind 5 (MonoRhs.ctor 0 [MonoAtom.var 0, MonoAtom.var 2]) (MonoCode.ret
  5))] none)) }

def nextDecl : MonoDecl :=
  { name := `LeanSVM.AccountView.nextCursor, params := [0, 1], body := MonoCode.letBind 2 (MonoRhs.app
  `LeanSVM.rawLoadU8 [MonoAtom.var 0, MonoAtom.var 1]) (MonoCode.cases 2 [(0, [3, 4], MonoCode.letBind 5 (MonoRhs.atom
  (MonoAtom.lit (MonoLit.uint8 255))) (MonoCode.letBind 6 (MonoRhs.app `UInt8.decEq [MonoAtom.var 3, MonoAtom.var 5])
  (MonoCode.cases 6 [(0, [], MonoCode.letBind 7 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 8))) (MonoCode.letBind 8
  (MonoRhs.app `UInt64.add [MonoAtom.var 0, MonoAtom.var 7]) (MonoCode.letBind 9 (MonoRhs.ctor 0 [MonoAtom.var 8,
  MonoAtom.var 4]) (MonoCode.ret 9)))), (1, [], MonoCode.letBind 7 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 80)))
  (MonoCode.letBind 8 (MonoRhs.app `UInt64.add [MonoAtom.var 0, MonoAtom.var 7]) (MonoCode.letBind 9 (MonoRhs.app
  `LeanSVM.rawLoadU64 [MonoAtom.var 8, MonoAtom.var 4]) (MonoCode.cases 9 [(0, [10, 11], MonoCode.letBind 12
  (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 10343))) (MonoCode.letBind 13 (MonoRhs.app `UInt64.add [MonoAtom.var 10,
  MonoAtom.var 12]) (MonoCode.letBind 14 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 18446744073709551608)))
  (MonoCode.letBind 15 (MonoRhs.app `UInt64.land [MonoAtom.var 13, MonoAtom.var 14]) (MonoCode.letBind 16 (MonoRhs.app
  `UInt64.add [MonoAtom.var 0, MonoAtom.var 15]) (MonoCode.letBind 17 (MonoRhs.ctor 0 [MonoAtom.var 16, MonoAtom.var
  11]) (MonoCode.ret 17))))))), (1, [10, 11], MonoCode.unreach)] none))))] none))), (1, [3, 4], MonoCode.unreach)]
  none) }

/-! ## The guarded source -/

def gpure {α : Type} (a : α) : Guarded α := fun s => some (.ok a s)

def gload8 (a : Ptr) : Guarded UInt8 := fun s =>
  if BytesInAccountMem a 1 then some (rawLoadU8 a s) else none

def gnext (acc : Ptr) : Guarded Ptr :=
  Guarded.bind (gload8 acc) fun dup =>
    if dup = ABI.nonDupMarker then
      Guarded.bind (gload (acc + ABI.accDataLenOffset)) fun dlen =>
        gpure (acc + ((dlen + ABI.accStrideRoundAdd) &&& ABI.align8Mask))
    else gpure (acc + 8)

def gskip (cursor : Ptr) (remaining : UInt64) : Guarded Ptr :=
  if h : remaining = 0 then gpure cursor
  else Guarded.bind (gnext cursor) fun next => gskip next (remaining - 1)
termination_by remaining.toNat
decreasing_by
  have : remaining.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have : (remaining - 1).toNat = remaining.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
  omega

/-! ## Errors -/

def NoErr {α : Type} (g : Guarded α) : Prop := ∀ s c s', g s ≠ some (.err c s')

theorem noErr_load (a : UInt64) : NoErr (gload a) := by
  intro s c s' h
  unfold gload at h
  split at h <;> cases h

theorem noErr_load8 (a : UInt64) : NoErr (gload8 a) := by
  intro s c s' h
  unfold gload8 at h
  split at h <;> cases h

/-! ## Binding in the lowered code -/

theorem bind_liftG {α β : Type} {enc : α → MonoVal} {enc' : β → MonoVal} {g : Guarded α}
    {f : α → Guarded β} {K : MonoVal → M} {mc : MonoMach}
    (hok : ∀ a mc', K (.ctor 0 [enc a, .erased]) mc' = liftG enc' (f a) mc')
    (herr : ∀ c mc', K (.ctor 1 [.scalar c, .erased]) mc'
      = some (.ctor 1 [.scalar c, .erased], mc')) :
    M.bind (liftG enc g) K mc = liftG enc' (Guarded.bind g f) mc := by
  unfold M.bind liftG Guarded.bind
  cases h : g (SvmState.ofMemMeta mc.mem mc.host) with
  | none => rfl
  | some r =>
    cases r with
    | ok a s =>
      simp only [hok, liftG]
      rw [SvmState.ofMemMeta_toMeta]
    | err c s => simp only [herr]

/-- A load or a store: the compiler knows it never fails, and drops the error arm. -/
theorem bind_liftG_total {α β : Type} {enc : α → MonoVal} {enc' : β → MonoVal} {g : Guarded α}
    {f : α → Guarded β} {K : MonoVal → M} {mc : MonoMach} (h : NoErr g)
    (hok : ∀ a mc', K (.ctor 0 [enc a, .erased]) mc' = liftG enc' (f a) mc') :
    M.bind (liftG enc g) K mc = liftG enc' (Guarded.bind g f) mc := by
  unfold M.bind liftG Guarded.bind
  cases e : g (SvmState.ofMemMeta mc.mem mc.host) with
  | none => rfl
  | some r =>
    cases r with
    | ok a s =>
      simp only [hok, liftG]
      rw [SvmState.ofMemMeta_toMeta]
    | err c s => exact absurd e (h _ _ _)

theorem liftG_pure {α : Type} (enc : α → MonoVal) (a : α) (mc : MonoMach) :
    liftG enc (gpure a) mc = some (.ctor 0 [enc a, .erased], mc) :=
  (congrFun (liftG_some enc (pure a)) mc).trans (liftStep_pure enc a mc)

/-! ## The equations -/

section

variable (m : MonoProgram) (ro : MonoRodata)

theorem apply_loadU8 (call : Calls) {a : UInt64} (hd : findDecl m ``rawLoadU8 = none) :
    applyFn m ro call ``rawLoadU8 [.scalar a, .erased]
      = liftG (fun x : UInt8 => .scalar x.toUInt64) (gload8 a) := by
  funext mc
  have h : evalPrim ro ``rawLoadU8 [.scalar a, .erased] mc =
      .val (okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b1))) mc := rfl
  have hr : ((SvmState.ofMemMeta mc.mem mc.host).readU8 a).toUInt64 =
      LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b1 :=
    CompileProofs.svmState_readU8_eq_loadBytes _ _
  have hl : loadOk ``rawLoadU8 [.scalar a, .erased] = decide (BytesInAccountMem a 1) := rfl
  by_cases hg : BytesInAccountMem a 1
  · simp only [applyFn, hl, hg, decide_true, Bool.true_eq_false, ite_false, hd, h, liftG, gload8,
      ite_true, rawLoadU8, hr]
    cases mc
    rfl
  · simp only [applyFn, hl, hg, decide_false, ite_true, liftG, gload8, ite_false]

theorem apply_decEq8 (call : Calls) {a b : UInt8} (hd : findDecl m `UInt8.decEq = none) :
    applyFn m ro call `UInt8.decEq [.scalar a.toUInt64, .scalar b.toUInt64]
      = fun mc => some (.scalar (boolW (decide (a = b))), mc) := by
  rw [apply_binop m ro call
    (f := fun x y => boolW ((x &&& 0xFF) == (y &&& 0xFF))) hd rfl rfl]
  have h : ∀ c : UInt8, c.toUInt64 &&& 0xFF = c.toUInt64 := by
    intro c
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toUInt64]
    exact Nat.mod_eq_of_lt c.toNat_lt
  have e : (a.toUInt64 == b.toUInt64) = decide (a = b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun p => UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat p), fun p => p ▸ rfl⟩
  simp only [h, e]

/-- Names that must not be declarations of the program. Generated, by `rfl`. -/
structure Prims : Prop where
  load8 : findDecl m ``rawLoadU8 = none
  load64 : findDecl m ``rawLoadU64 = none
  decEq8 : findDecl m `UInt8.decEq = none
  decEq64 : findDecl m `UInt64.decEq = none
  add : findDecl m `UInt64.add = none
  sub : findDecl m `UInt64.sub = none
  land : findDecl m `UInt64.land = none

theorem next_eq (hp : Prims m) (call : Calls) (acc : UInt64) (mc : MonoMach) :
    denote m ro call nextDecl.body [(1, .erased), (0, .scalar acc)] [] mc
      = liftG .scalar (gnext acc) mc := by
  have h255 : (UInt64.ofNat 255) = (ABI.nonDupMarker).toUInt64 := rfl
  unfold gnext
  dsimp only [nextDecl]
  repeat (any_goals (first
    | (with_reducible_and_instances refine bind_liftG_total ?total (fun _ _ => ?_)
       case total => first | exact noErr_load _ | exact noErr_load8 _)
    | simp only [denote, denoteDflt, scrutinee, bindL, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms,
        atom, look, apply_loadU8 m ro call hp.load8, apply_loadU64 m ro call hp.load64, apply_decEq8 m ro call
      hp.decEq8,
        apply_add m ro call hp.add, apply_land m ro call hp.land, litVal, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, rhs_ctor, liftG_pure, bind_some,
        decide_eq_true_eq]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

/-- One round of the loop. The recursive call is over variables, and asked for only when the count
    is not zero. -/
theorem skip_eq (hp : Prims m) (call : Calls) (cursor rem : UInt64) (mc : MonoMach)
    (hnext : ∀ c, applyFn m ro call ``LeanSVM.AccountView.nextCursor [.scalar c, .erased]
      = liftG .scalar (gnext c))
    (hrec : rem ≠ 0 → ∀ c,
      applyFn m ro call ``LeanSVM.Input.skipAccounts [.scalar c, .scalar (rem - 1), .erased]
        = liftG .scalar (gskip c (rem - 1))) :
    denote m ro call skipDecl.body [(2, .erased), (1, .scalar rem), (0, .scalar cursor)] [] mc
      = liftG .scalar (gskip cursor rem) mc := by
  rw [gskip]
  dsimp only [skipDecl]
  repeat (any_goals (first
    | with_reducible_and_instances refine bind_liftG (fun _ _ => ?_) (fun _ _ => ?_)
    | simp (disch := assumption) only [denote, denoteDflt, scrutinee, bindL, lookupJ, rhs_app,
        rhs_lit, rhs_erased, atoms, atom, look, apply_decEq m ro call hp.decEq64,
        apply_sub m ro call hp.sub, hnext, hrec, litVal, ↓reduceIte, ↓reduceDIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, rhs_ctor, liftG_pure, bind_some,
        bind_ret, decide_eq_true_eq, dite_eq_left, dite_eq_right]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

end

/-! ## The load facts, once -/

theorem gnext_eq (c : Ptr) (s : SvmState) (h1 : BytesInAccountMem c 1)
    (h2 : s.readU8 c = ABI.nonDupMarker → BytesInAccountMem (c + ABI.accDataLenOffset) 8) :
    gnext c s = some (AccountView.nextCursor c s) := by
  unfold gnext Guarded.bind gload8 AccountView.nextCursor
  simp only [h1, ite_true, rawLoadU8, Bind.bind, SolanaM.bind]
  by_cases hm : s.readU8 c = ABI.nonDupMarker
  · simp only [hm, ite_true, beq_self_eq_true, gload, h2 hm, rawLoadU64, SolanaM.bind]
    rfl
  · have : (s.readU8 c == ABI.nonDupMarker) = false := beq_false_of_ne hm
    simp only [hm, ite_false, this, Bool.false_eq_true]
    rfl

private theorem mask_split (y : BitVec 64) :
    (y &&& 0xFFFFFFFFFFFFFFF8#64) + (y &&& 7#64) = y := by
  have hm : (0xFFFFFFFFFFFFFFF8#64 &&& 7#64 : BitVec 64) = 0#64 := by decide
  have h : (y &&& 0xFFFFFFFFFFFFFFF8#64) &&& (y &&& 7#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hb := congrArg (fun v => v.getLsbD i) hm
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb ⊢
    revert hb
    cases (0xFFFFFFFFFFFFFFF8#64).getLsbD i <;> cases (7#64).getLsbD i <;> cases y.getLsbD i <;> simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h, ← BitVec.and_or_distrib_left]
  have ho : (0xFFFFFFFFFFFFFFF8#64 ||| 7#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [ho, BitVec.and_allOnes]

theorem gskip_eq {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) :
    ∀ rem k, k + rem = accs.length →
      gskip (accPtr input accs k) (UInt64.ofNat rem) s = some (.ok (afterAccsPtr input accs) s) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk
    have hkl : k = accs.length := by omega
    subst hkl
    rw [gskip]
    rfl
  | succ r ih =>
    intro k hk
    have hlt : k < accs.length := by omega
    have hlt64 : r + 1 < 2 ^ 64 := by have := hv.lenLt64; omega
    have hne : UInt64.ofNat (r + 1) ≠ 0 := fun h0 => by
      have ht := congrArg UInt64.toNat h0
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64] at ht
      simp at ht
    have hsub : UInt64.ofNat (r + 1) - 1 = UInt64.ofNat r := by
      apply UInt64.toNat_inj.mp
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h1]
      · omega
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64, h1]; omega
    have hp := hv.accPtr_toNat (Nat.le_of_lt hlt)
    have hlo := hv.aboveAccLo
    have hno := hv.noWrap
    have htot := accOffsetNat_add_stride_le_total hlt
    have hslot := hv.slotsValid k hlt
    have h1 : BytesInAccountMem (accPtr input accs k) 1 := ⟨by omega, by omega⟩
    have h2 : s.readU8 (accPtr input accs k) = ABI.nonDupMarker →
        BytesInAccountMem (accPtr input accs k + ABI.accDataLenOffset) 8 := by
      intro hm
      unfold ValidAccSlot at hslot
      cases hdup : (accs[k]'hlt).isDup with
      | true =>
        simp only [hdup, ↓reduceIte] at hslot
        exact absurd (hslot.1.symm.trans hm) hslot.2
      | false =>
        simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hslot
        have hb := hslot.2.2.2.2.2.2.2.2
        have hst : 88 ≤ (accs[k]'hlt).stride.toNat := by
          have : (accs[k]'hlt).stride = ((accs[k]'hlt).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
            simp [SerializedAccSpec.stride, hdup]
          rw [this]
          have hr : ABI.accStrideRoundAdd.toNat = 10343 := rfl
          have ha : ((accs[k]'hlt).dataLen + ABI.accStrideRoundAdd).toNat
              = (accs[k]'hlt).dataLen.toNat + 10343 := by
            rw [u64_add_toNat_noWrap hb, hr]
          have hmask : ∀ x : UInt64, x.toNat - 7 ≤ (x &&& ABI.align8Mask).toNat := by
            intro x
            have e : (x &&& ABI.align8Mask) + (x &&& 7) = x := by
              unfold ABI.align8Mask
              apply UInt64.toBitVec_inj.mp
              simp only [UInt64.toBitVec_add, UInt64.toBitVec_and]
              change (x.toBitVec &&& 0xFFFFFFFFFFFFFFF8#64) + (x.toBitVec &&& 7#64) = x.toBitVec
              exact mask_split _
            have h7 : (x &&& 7).toNat ≤ 7 := by
              rw [UInt64.toNat_and]; exact Nat.and_le_right
            have := congrArg UInt64.toNat e
            rw [UInt64.toNat_add] at this
            have := Nat.mod_le ((x &&& ABI.align8Mask).toNat + (x &&& 7).toNat) (2 ^ 64)
            omega
          have := hmask ((accs[k]'hlt).dataLen + ABI.accStrideRoundAdd)
          omega
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have : (accPtr input accs k + ABI.accDataLenOffset).toNat
            = (accPtr input accs k).toNat + 80 := by
          rw [u64_add_toNat_noWrap (by omega), h80]
        exact ⟨by omega, by omega⟩
    rw [gskip]
    simp only [hne, ↓reduceDIte, Guarded.bind, gnext_eq _ _ h1 h2, hv.nextCursor_at hlt, hsub]
    exact ih (k + 1) (by omega)

/-! ## Syscalls

One rule for every syscall that is a source action: where the source refuses, the meaning has
none, as for a load. -/

/-- The action where it succeeds. -/
def gok {α : Type} (act : SolanaM α) : Guarded α := fun s =>
  match act s with
  | .ok a s' => some (.ok a s')
  | .err _ _ => none

theorem noErr_ok {α : Type} (act : SolanaM α) : NoErr (gok act) := by
  intro s c s' h
  unfold gok at h
  split at h <;> cases h

/-- A syscall leaves its status in the word, not an `SvmStep`. -/
def liftSys (g : Guarded Unit) : M := fun mc =>
  match g (SvmState.ofMemMeta mc.mem mc.host) with
  | some (.ok _ s) => some (.scalar 0, ⟨s.mem, s.toMeta, mc.sp⟩)
  | _ => none

theorem apply_syscall (m : MonoProgram) (ro : MonoRodata) (call : Calls) (sym : String)
    (hx : externOk sym = true) (l : Vars) (args : List MonoAtom) (xs : List MonoVal)
    (ha : atoms l args = some xs) (t : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (ht : sysArgs xs = some t) (act : SolanaM Unit)
    (hc : ∀ mem md, CompileProofs.solanaSyscallSem.call sym t mem md
      = match act (SvmState.ofMemMeta mem md) with
        | .ok () s => some (0, s.mem, s.toMeta)
        | .err _ _ => none) :
    denoteRhs m ro call l (.externCall sym args) = liftSys (gok act) := by
  funext mc
  have h : evalAtoms ⟨look l, []⟩ args = some xs :=
    (atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args).trans ha
  simp only [denoteRhs, hx, Bool.true_eq_false, ite_false, evalRhs, h, ht, hc, liftSys, gok]
  cases act (SvmState.ofMemMeta mc.mem mc.host) <;> rfl

theorem bind_liftSys {β : Type} {enc : β → MonoVal} {g : Guarded Unit} {f : Unit → Guarded β}
    {K : MonoVal → M} {mc : MonoMach} (h : NoErr g)
    (hok : ∀ mc', K (.scalar 0) mc' = liftG enc (f ()) mc') :
    M.bind (liftSys g) K mc = liftG enc (Guarded.bind g f) mc := by
  unfold M.bind liftSys liftG Guarded.bind
  cases e : g (SvmState.ofMemMeta mc.mem mc.host) with
  | none => rfl
  | some r =>
    cases r with
    | ok a s =>
      simp only [hok, liftG]
      rw [SvmState.ofMemMeta_toMeta]
    | err c s => exact absurd e (h _ _ _)

theorem log64_call (a b c d e : UInt64) (mem : UInt64 → UInt8) (md : CompileProofs.SvmMeta) :
    CompileProofs.solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) mem md
      = match sysLog64 a b c d e (SvmState.ofMemMeta mem md) with
        | .ok () s => some (0, s.mem, s.toMeta)
        | .err _ _ => none := rfl

theorem memcpy_call (a b c d e : UInt64) (mem : UInt64 → UInt8) (md : CompileProofs.SvmMeta) :
    CompileProofs.solanaSyscallSem.call "sol_memcpy_" (a, b, c, d, e) mem md
      = match sysMemcpy a b c (SvmState.ofMemMeta mem md) with
        | .ok () s => some (0, s.mem, s.toMeta)
        | .err _ _ => none := rfl

theorem memset_call (a b c d e : UInt64) (mem : UInt64 → UInt8) (md : CompileProofs.SvmMeta) :
    CompileProofs.solanaSyscallSem.call "sol_memset_" (a, b, c, d, e) mem md
      = match sysMemset a b c (SvmState.ofMemMeta mem md) with
        | .ok () s => some (0, s.mem, s.toMeta)
        | .err _ _ => none := rfl

/-! ## One lemma per node

A proof by these looks at the head of the code only, so its cost is the number of nodes. -/

section Nodes

variable {m : MonoProgram} {ro : MonoRodata} {call : Calls} {α : Type} {enc : α → MonoVal}
variable {l : Vars} {J : Jps} {mc : MonoMach} {B B0 B1 : MonoCode}

/-- A load and the match on its result, whose error arm the compiler dropped. -/
theorem node_load64 (hd : findDecl m ``rawLoadU64 = none) {v a st x y : MonoVar} {p : UInt64}
    {f : UInt64 → Guarded α} (ha : look l a = some (.scalar p)) (hs : look l st = some .erased)
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, .scalar w) :: (v, .ctor 0 [.scalar w, .erased]) :: l) J mc'
        = liftG enc (f w) mc') :
    denote m ro call (.letBind v (.app ``rawLoadU64 [.var a, .var st])
        (.cases v [(0, [x, y], B), (1, [x, y], .unreach)] none)) l J mc
      = liftG enc (Guarded.bind (gload p) f) mc := by
  have hr : denoteRhs m ro call l (.app ``rawLoadU64 [.var a, .var st])
      = liftG .scalar (gload p) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hs]
    exact apply_loadU64 m ro call hd
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr]
  refine bind_liftG_total (noErr_load p) (fun w mc' => ?_)
  simp only [hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
  exact h w mc'

theorem node_lit {v : MonoVar} {c : MonoLit} {g : M} (h : denote m ro call B ((v, litVal c) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.atom (.lit c)) B) l J mc = g mc := by
  simp only [denote, rhs_lit, M.bind]
  exact h

theorem node_ctor {v : MonoVar} {tag : Nat} {args : List MonoAtom} {xs : List MonoVal} {g : M}
    (ha : atoms l args = some xs) (h : denote m ro call B ((v, .ctor tag xs) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.ctor tag args) B) l J mc = g mc := by
  simp only [denote, rhs_ctor, ha, M.bind]
  exact h

theorem node_add (hd : findDecl m `UInt64.add = none) {v a b : MonoVar} {x y : UInt64} {g : M}
    (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (h : denote m ro call B ((v, .scalar (x + y)) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.app `UInt64.add [.var a, .var b]) B) l J mc = g mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.add [.var a, .var b])
      = fun mc => some (.scalar (x + y), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_add m ro call hd
  simp only [denote, hr, M.bind]
  exact h

/-- A word comparison and the match on it. -/
theorem node_ifEq (hd : findDecl m `UInt64.decEq = none) {v a b : MonoVar} {x y : UInt64}
    {g1 g0 : Guarded α} (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (h1 : x = y → denote m ro call B1 ((v, .scalar (boolW true)) :: l) J mc = liftG enc g1 mc)
    (h0 : x ≠ y → denote m ro call B0 ((v, .scalar (boolW false)) :: l) J mc = liftG enc g0 mc) :
    denote m ro call (.letBind v (.app `UInt64.decEq [.var a, .var b])
        (.cases v [(0, [], B0), (1, [], B1)] none)) l J mc
      = liftG enc (if x = y then g1 else g0) mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.decEq [.var a, .var b])
      = fun mc => some (.scalar (boolW (decide (x = y))), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_decEq m ro call hd
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr, M.bind, hk, scrutinee, alts_bool]
  by_cases e : x = y
  · simp only [e, decide_true, ↓reduceIte]
    subst e
    exact h1 rfl
  · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact h0 e

/-- `decEq` as the function's last value. -/
theorem node_retEq (hd : findDecl m `UInt64.decEq = none) {v w a b st : MonoVar} {x y : UInt64}
    (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (hs : look ((v, .scalar (boolW (decide (x = y)))) :: l) st = some .erased)
    (hv : look ((v, .scalar (boolW (decide (x = y)))) :: l) v
      = some (.scalar (boolW (decide (x = y))))) :
    denote m ro call (.letBind v (.app `UInt64.decEq [.var a, .var b])
        (.letBind w (.ctor 0 [.var v, .var st]) (.ret w))) l J mc
      = liftG id (gpure (.scalar (boolW (decide (x = y))))) mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.decEq [.var a, .var b])
      = fun mc => some (.scalar (boolW (decide (x = y))), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_decEq m ro call hd
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((w, z) :: u) w = some z := fun z u => by simp [look]
  simp only [denote, hr, M.bind, rhs_ctor, atoms, atom, hv, hs, hk, liftG_pure, id]

/-- A constant result already in scope. -/
theorem node_retCtor {w a st : MonoVar} {x : MonoVal} (ha : look l a = some x)
    (hs : look l st = some .erased) :
    denote m ro call (.letBind w (.ctor 0 [.var a, .var st]) (.ret w)) l J mc
      = liftG id (gpure x) mc := by
  have hk : ∀ z : MonoVal, look ((w, z) :: l) w = some z := fun z => by simp [look]
  simp only [denote, M.bind, rhs_ctor, atoms, atom, ha, hs, hk, liftG_pure, id]

end Nodes

/-! ## `pubkeyEq`

The lowered code writes `false` in two ways, so the function's value is the encoded word, and what
it means is said by what a `cases` does with it. -/

def pubkeyEqDecl : MonoDecl :=
  { name := `LeanSVM.pubkeyEq, params := [0, 1, 2], body := MonoCode.letBind 3 (MonoRhs.app `LeanSVM.rawLoadU64
  [MonoAtom.var 0, MonoAtom.var 2]) (MonoCode.cases 3 [(0, [4, 5], MonoCode.letBind 6 (MonoRhs.app `LeanSVM.rawLoadU64
  [MonoAtom.var 1, MonoAtom.var 5]) (MonoCode.cases 6 [(0, [7, 8], MonoCode.letBind 9 (MonoRhs.app `UInt64.decEq
  [MonoAtom.var 4, MonoAtom.var 7]) (MonoCode.cases 9 [(0, [], MonoCode.letBind 10 (MonoRhs.ctor 0 [MonoAtom.var 9,
  MonoAtom.var 8]) (MonoCode.ret 10)), (1, [], MonoCode.letBind 10 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 8)))
  (MonoCode.letBind 11 (MonoRhs.app `UInt64.add [MonoAtom.var 0, MonoAtom.var 10]) (MonoCode.letBind 12 (MonoRhs.app
  `LeanSVM.rawLoadU64 [MonoAtom.var 11, MonoAtom.var 8]) (MonoCode.cases 12 [(0, [13, 14], MonoCode.letBind 15
  (MonoRhs.app `UInt64.add [MonoAtom.var 1, MonoAtom.var 10]) (MonoCode.letBind 16 (MonoRhs.app `LeanSVM.rawLoadU64
  [MonoAtom.var 15, MonoAtom.var 14]) (MonoCode.cases 16 [(0, [17, 18], MonoCode.letBind 19 (MonoRhs.ctor 0 [])
  (MonoCode.letBind 20 (MonoRhs.app `UInt64.decEq [MonoAtom.var 13, MonoAtom.var 17]) (MonoCode.cases 20 [(0, [],
  MonoCode.letBind 21 (MonoRhs.ctor 0 [MonoAtom.var 19, MonoAtom.var 18]) (MonoCode.ret 21)), (1, [], MonoCode.letBind
  21 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 16))) (MonoCode.letBind 22 (MonoRhs.app `UInt64.add [MonoAtom.var 0,
  MonoAtom.var 21]) (MonoCode.letBind 23 (MonoRhs.app `LeanSVM.rawLoadU64 [MonoAtom.var 22, MonoAtom.var 18])
  (MonoCode.cases 23 [(0, [24, 25], MonoCode.letBind 26 (MonoRhs.app `UInt64.add [MonoAtom.var 1, MonoAtom.var 21])
  (MonoCode.letBind 27 (MonoRhs.app `LeanSVM.rawLoadU64 [MonoAtom.var 26, MonoAtom.var 25]) (MonoCode.cases 27 [(0,
  [28, 29], MonoCode.letBind 30 (MonoRhs.app `UInt64.decEq [MonoAtom.var 24, MonoAtom.var 28]) (MonoCode.cases 30 [(0,
  [], MonoCode.letBind 31 (MonoRhs.ctor 0 [MonoAtom.var 19, MonoAtom.var 29]) (MonoCode.ret 31)), (1, [],
  MonoCode.letBind 31 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 24))) (MonoCode.letBind 32 (MonoRhs.app `UInt64.add
  [MonoAtom.var 0, MonoAtom.var 31]) (MonoCode.letBind 33 (MonoRhs.app `LeanSVM.rawLoadU64 [MonoAtom.var 32,
  MonoAtom.var 29]) (MonoCode.cases 33 [(0, [34, 35], MonoCode.letBind 36 (MonoRhs.app `UInt64.add [MonoAtom.var 1,
  MonoAtom.var 31]) (MonoCode.letBind 37 (MonoRhs.app `LeanSVM.rawLoadU64 [MonoAtom.var 36, MonoAtom.var 35])
  (MonoCode.cases 37 [(0, [38, 39], MonoCode.letBind 40 (MonoRhs.app `UInt64.decEq [MonoAtom.var 34, MonoAtom.var 38])
  (MonoCode.letBind 41 (MonoRhs.ctor 0 [MonoAtom.var 40, MonoAtom.var 39]) (MonoCode.ret 41))), (1, [38, 39],
  MonoCode.unreach)] none))), (1, [34, 35], MonoCode.unreach)] none))))] none)), (1, [28, 29], MonoCode.unreach)]
  none))), (1, [24, 25], MonoCode.unreach)] none))))] none))), (1, [17, 18], MonoCode.unreach)] none))), (1, [13, 14],
  MonoCode.unreach)] none))))] none)), (1, [7, 8], MonoCode.unreach)] none)), (1, [4, 5], MonoCode.unreach)] none) }

def gpubkeyEq (p q : Ptr) : Guarded MonoVal :=
  Guarded.bind (gload p) fun a0 =>
  Guarded.bind (gload q) fun b0 =>
  if a0 = b0 then
    Guarded.bind (gload (p + 8)) fun a1 =>
    Guarded.bind (gload (q + 8)) fun b1 =>
    if a1 = b1 then
      Guarded.bind (gload (p + 16)) fun a2 =>
      Guarded.bind (gload (q + 16)) fun b2 =>
      if a2 = b2 then
        Guarded.bind (gload (p + 24)) fun a3 =>
        Guarded.bind (gload (q + 24)) fun b3 =>
        gpure (.scalar (boolW (decide (a3 = b3))))
      else gpure (.ctor 0 [])
    else gpure (.ctor 0 [])
  else gpure (.scalar (boolW false))

theorem pubkeyEq_eq (m : MonoProgram) (ro : MonoRodata) (hp : Prims m) (call : Calls)
    (p q : UInt64) (mc : MonoMach) :
    denote m ro call pubkeyEqDecl.body [(2, .erased), (1, .scalar q), (0, .scalar p)] [] mc
      = liftG id (gpubkeyEq p q) mc := by
  unfold gpubkeyEq
  dsimp only [pubkeyEqDecl]
  repeat (any_goals (first
    | refine node_load64 hp.load64 rfl rfl (fun _ _ => ?_)
    | refine node_ifEq hp.decEq64 rfl rfl (fun _ => ?_) (fun _ => ?_)
    | exact node_retEq hp.decEq64 rfl rfl rfl rfl
    | exact node_retCtor rfl rfl
    | refine node_add hp.add rfl rfl ?_
    | refine node_lit ?_
    | refine node_ctor rfl ?_))

/-- What `cases` does with the encoded value. -/
def BoolVal (v : MonoVal) (b : Bool) : Prop := scrutinee v = some (b.toNat, [])

/-- Under the load facts the two keys are read, the source returns, and the value is its `Bool`. -/
theorem gpubkeyEq_safe (p q : Ptr) (s : SvmState)
    (hp : ∀ o : UInt64, o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 → BytesInAccountMem (p + o) 8)
    (hq : ∀ o : UInt64, o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 → BytesInAccountMem (q + o) 8) :
    ∃ v b, gpubkeyEq p q s = some (.ok v s) ∧ pubkeyEq p q s = .ok b s ∧ BoolVal v b := by
  have h0 : ∀ x : UInt64, x + 0 = x := fun x => by
    apply UInt64.toBitVec_inj.mp
    simp
  have p0 := h0 p ▸ hp 0 (.inl rfl)
  have q0 := h0 q ▸ hq 0 (.inl rfl)
  have p1 := hp 8 (.inr (.inl rfl))
  have q1 := hq 8 (.inr (.inl rfl))
  have p2 := hp 16 (.inr (.inr (.inl rfl)))
  have q2 := hq 16 (.inr (.inr (.inl rfl)))
  have p3 := hp 24 (.inr (.inr (.inr rfl)))
  have q3 := hq 24 (.inr (.inr (.inr rfl)))
  have go : ∀ {β : Type} (a : UInt64) (f : UInt64 → Guarded β), BytesInAccountMem a 8 →
      Guarded.bind (gload a) f s = f (s.readU64 a) s := fun a f h => by
    simp only [Guarded.bind, gload, h, ite_true, rawLoadU64]
  have src : ∀ b, (pubkeyEq p q s = .ok b s) =
      ((if s.readU64 p = s.readU64 q then
          if s.readU64 (p + 8) = s.readU64 (q + 8) then
            if s.readU64 (p + 16) = s.readU64 (q + 16) then
              SvmStep.ok (s.readU64 (p + 24) == s.readU64 (q + 24)) s
            else .ok false s
          else .ok false s
        else .ok false s) = .ok b s) := by
    intro b
    congr 1
    unfold pubkeyEq
    by_cases e0 : s.readU64 p = s.readU64 q <;>
    by_cases e1 : s.readU64 (p + 8) = s.readU64 (q + 8) <;>
    by_cases e2 : s.readU64 (p + 16) = s.readU64 (q + 16) <;>
    simp [rawLoadU64, bind, SolanaM.bind, pure, SolanaM.pure, e0, e1, e2]
  unfold gpubkeyEq
  simp only [src, go p _ p0, go q _ q0]
  by_cases e0 : s.readU64 p = s.readU64 q
  · rw [if_pos e0, if_pos e0, go _ _ p1, go _ _ q1]
    by_cases e1 : s.readU64 (p + 8) = s.readU64 (q + 8)
    · rw [if_pos e1, if_pos e1, go _ _ p2, go _ _ q2]
      by_cases e2 : s.readU64 (p + 16) = s.readU64 (q + 16)
      · rw [if_pos e2, if_pos e2, go _ _ p3, go _ _ q3]
        refine ⟨_, _, rfl, rfl, ?_⟩
        unfold BoolVal scrutinee boolW
        by_cases e3 : s.readU64 (p + 24) = s.readU64 (q + 24)
        · simp [e3]
        · simp [e3, beq_false_of_ne e3]
      · rw [ite_eq_right e2, ite_eq_right e2]
        exact ⟨_, _, rfl, rfl, rfl⟩
    · rw [ite_eq_right e1, ite_eq_right e1]
      exact ⟨_, _, rfl, rfl, rfl⟩
  · rw [ite_eq_right e0, ite_eq_right e0]
    exact ⟨_, _, rfl, rfl, rfl⟩

end LeanSVM.Compiler.Meaning
