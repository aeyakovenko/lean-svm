/- LeanSVM.Compiler.SpillTransfer (M11a, `#169` / `lean-svm#73`): abstract-interpretation transfer,
   join, block-entry, call, and return soundness over `SpillSafe` / `SpillSafeProofs`. -/
import LeanSVM.Compiler.AllInOrder
import LeanSVM.Compiler.DataLenBoundsMem
import LeanSVM.Compiler.NatTrie
import LeanSVM.Compiler.SpillSafeProofs
import LeanSVM.Compiler.LowerProofs
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Compiler.ProgramBlockRefinement
import LeanSVM.Compiler.CompileProofs
import LeanSVM.Verify.Hygiene
namespace LeanSVM.Compiler.SpillTransfer
open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.SpillSafeProofs
open LeanSVM.Verify (accPtr SerializedAccSpec accOffsetNat_le_total accOffsetNat_add_stride_le_total
  ValidAccSlot accStride_bounds)
/-! ## 1. Abstract Environment and Lattice Ordering -/
inductive AffRel where
  | lin (dst src : VReg) (scale add : Nat)
  | sum (a b : VReg) (scale total : Nat)
  | ptrUpper (r : VReg) (hi : Nat)
  | addEq (dst l r : VReg)
  | leReg (lo hi : VReg)
  | subEq (dst a b : VReg)
  | accSpan (base : VReg) (off? : Option VReg) (rem : VReg) (pad : Nat)
  deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited
def AffRel.Models (st : IRState) : AffRel → Prop
  | .lin dst src scale add => (st.vregs dst).toNat = (st.vregs src).toNat * scale + add
  | .sum a b scale total => (st.vregs a).toNat + (st.vregs b).toNat * scale ≤ total
  | .ptrUpper r hi => 0x400000000 ≤ (st.vregs r).toNat ∧ (st.vregs r).toNat ≤ 0x400000000 + hi
  | .addEq dst l r => st.vregs dst = st.vregs l + st.vregs r
  | .leReg lo hi => (st.vregs lo).toNat ≤ (st.vregs hi).toNat
  | .subEq dst a b => (st.vregs dst).toNat + (st.vregs b).toNat = (st.vregs a).toNat
  | .accSpan base off? rem pad =>
      0x400000000 ≤ (st.vregs base).toNat ∧
      (st.vregs base).toNat + (off?.elim 0 fun o => (st.vregs o).toNat) + (st.vregs rem).toNat + pad < 2 ^ 64
def AffRel.touches (r : VReg) : AffRel → Bool
  | .lin dst src _ _ => dst == r || src == r
  | .sum a b _ _ => a == r || b == r
  | .ptrUpper p _ => p == r
  | .addEq d l x => d == r || l == r || x == r
  | .leReg a b => a == r || b == r
  | .subEq d a b => d == r || a == r || b == r
  | .accSpan b o? m _ => b == r || (o?.map (· == r) |>.getD false) || m == r
private theorem affRel_models_of_vregs_eq {rel : AffRel} {st st' : IRState}
    (hEq : ∀ r, rel.touches r = true → st'.vregs r = st.vregs r)
    (hM : rel.Models st) : rel.Models st' := by
  cases rel with
  | lin d s sc ad =>
    simp only [AffRel.Models] at hM ⊢
    rw [hEq d (by simp [AffRel.touches]), hEq s (by simp [AffRel.touches])]
    exact hM
  | sum a b sc tot =>
    simp only [AffRel.Models] at hM ⊢
    rw [hEq a (by simp [AffRel.touches]), hEq b (by simp [AffRel.touches])]
    exact hM
  | ptrUpper p hi =>
    simp only [AffRel.Models] at hM ⊢
    rw [hEq p (by simp [AffRel.touches])]
    exact hM
  | addEq d l r =>
    simp only [AffRel.Models] at hM ⊢
    rw [hEq d (by simp [AffRel.touches]), hEq l (by simp [AffRel.touches]), hEq r (by simp [AffRel.touches])]
    exact hM
  | leReg a b =>
    simp only [AffRel.Models] at hM ⊢
    rw [hEq a (by simp [AffRel.touches]), hEq b (by simp [AffRel.touches])]
    exact hM
  | subEq d a b =>
    simp only [AffRel.Models] at hM ⊢
    rw [hEq d (by simp [AffRel.touches]), hEq a (by simp [AffRel.touches]), hEq b (by simp [AffRel.touches])]
    exact hM
  | accSpan b o? m pad =>
    simp only [AffRel.Models] at hM ⊢
    rw [hEq b (by simp [AffRel.touches]), hEq m (by simp [AffRel.touches])]
    cases o? with
    | none => exact hM
    | some o =>
      dsimp only [Option.elim] at hM ⊢
      rw [hEq o (by simp [AffRel.touches])]
      exact hM
structure SpillEnv where
  entries    : List (VReg × SpillVal)
  affRels    : List AffRel := []
  stackSlots : List (Int × SpillVal) := []
  boxSlots   : List (VReg × Int × SpillVal) := []
  deriving Repr, BEq, Inhabited
def SpillEnv.getList : List (VReg × SpillVal) → VReg → SpillVal
  | [], _ => .unknown
  | (k, v) :: rest, r => if k == r then v else SpillEnv.getList rest r
def SpillEnv.get (env : SpillEnv) (r : VReg) : SpillVal := SpillEnv.getList env.entries r
def SpillEnv.set (env : SpillEnv) (r : VReg) (v : SpillVal) : SpillEnv :=
  ⟨(r, v) :: env.entries, env.affRels.filter (!·.touches r), env.stackSlots,
   env.boxSlots.filter (·.1 != r)⟩
def SpillEnv.setValOnly (env : SpillEnv) (r : VReg) (v : SpillVal) : SpillEnv :=
  ⟨(r, v) :: env.entries, env.affRels, env.stackSlots, env.boxSlots⟩
def SpillEnv.hasWalk (env : SpillEnv) : Bool := env.entries.any fun p => (env.get p.1).isWalk
def SpillEnv.scrubWalk (env : SpillEnv) : SpillEnv :=
  ⟨env.entries.map fun p => (p.1, if p.2.isWalk then .unknown else p.2), env.affRels,
   env.stackSlots.filter fun sl => !sl.2.isWalk,
   env.boxSlots.filter fun bs => !bs.2.2.isWalk⟩
def StackSlotModels (sp frameLo : Int) (ws : SpillWalkSpec) (st : IRState) (off : Int) (sv : SpillVal) : Prop :=
  0x200000000 ≤ sp + off ∧ sp + off + 8 ≤ 0x400000000 ∧ sv.isWalkIdxFree = true ∧
  sv.ModelsWalk ws 0 sp frameLo (loadBytes st.mem (UInt64.ofNat (sp + off).toNat) .b8)
/-- The word at `off` behind the pointer in `r` is a word of a calling frame or of a buffer of `alloc`. -/
def BoxSlotModels (sp frameLo : Int) (ws : SpillWalkSpec) (st : IRState)
    (r : VReg) (off : Int) (sv : SpillVal) : Prop :=
  0 ≤ off ∧ 0x200000000 ≤ ((st.vregs r).toNat : Int) + off ∧
  (((st.vregs r).toNat : Int) + off + 8 ≤ sp - 4096 ∨
    (framesEnd ≤ ((st.vregs r).toNat : Int) + off ∧ ((st.vregs r).toNat : Int) + off + 8 ≤ 0x20003FFF8)) ∧
  ((st.vregs r).toNat : Int) + off + 8 ≤ 0x400000000 ∧ sv.isWalkIdxFree = true ∧
  sv.ModelsWalk ws 0 sp frameLo (loadBytes st.mem (st.vregs r + UInt64.ofNat off.toNat) .b8)
def SpillEnvExtra (sp frameLo : Int) (env : SpillEnv) (st : IRState) (ws : SpillWalkSpec) : Prop :=
  (∀ rel ∈ env.affRels, rel.Models st) ∧
  (∀ sl ∈ env.stackSlots, StackSlotModels sp frameLo ws st sl.1 sl.2) ∧
  (∀ bs ∈ env.boxSlots, BoxSlotModels sp frameLo ws st bs.1 bs.2.1 bs.2.2)
/-- Concrete `IRState` models abstract `SpillEnv` at stack frame `(sp, frameLo)`,
    optionally backed by a validated serialized-input walk invariant (`walk?`).
    When `accClean = true`, account-walk header metadata bytes still equal `ws.initMem`. -/
def SpillEnvModels (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (walk? : Option SpillWalkSpec := none) (accClean : Bool := true)
    (k? : Option Nat := none) : Prop :=
  (st.stackPtr.toNat : Int) = sp ∧
  match walk? with
  | none => ∀ r : VReg, (env.get r).Models sp frameLo (st.vregs r)
  | some ws =>
    (accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a) ∧
    SpillEnvExtra sp frameLo env st ws ∧
    ∃ k : Nat, (match k? with | none => True | some k0 => k = k0) ∧ k ≤ ws.accs.length ∧
      ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)
def _root_.LeanSVM.Compiler.SpillVal.isCallerBox : SpillVal → Bool
  | .callerBox .. => true
  | _ => false

def isNonDupBodySpan (kind : WalkKind) (off : Int) (n : Nat) : Bool :=
  (match kind with | .nonDup | .fixed _ _ true | .someAcc true => true | _ => false) &&
  decide ((1 ≤ off ∧ off + (n : Int) ≤ 80) ∨ (88 ≤ off ∧ off + (n : Int) ≤ 10336))
def isAcc0BodySpan (l h : Int) (n : Nat) : Bool :=
  decide (l ≤ h ∧ ((9 ≤ l ∧ h + (n : Int) ≤ 88) ∨ (96 ≤ l ∧ h + (n : Int) ≤ 10344)))
/-- Decidable partial order on `SpillVal`. -/
def SpillVal.le (a b : SpillVal) : Bool :=
  if a == .bot || b == .unknown || a == b then true
  else match a, b with
  | .accWalk false k1, .accWalk false k2 => k1.le k2
  | .accWalkOff k1 o1, .accWalkOff k2 o2 => o1 == o2 && k1.le k2 && decide (o1 < k2.maxOff)
  | .accWalkOff k1 o1, .accWalk false (.accRead r2) => decide (0 ≤ o1 ∧ o1 + (r2 : Int) ≤ k1.maxOff)
  | a, .accWalk false (.accRead r2) => match spillAddr a with
      | .inputPtr l h => decide (0 ≤ l ∧ l ≤ h ∧ 0x400000000 + h + (r2 : Int) < 2 ^ 64)
      | _ => false
  | .callerBox c1 m z1, .callerBox c2 n z2 => (!c2 || c1) && z1.le z2 && decide (n ≤ m)
  | .accWalk false k1, .callerBox _ n z => z == .any && decide (0 < n ∧ (n : Int) ≤ k1.maxOff)
  | .accWalkOff k1 o1, .callerBox _ n z =>
      decide (0 < n) &&
        ((z == .any && decide (0 ≤ o1 ∧ o1 + (n : Int) ≤ k1.maxOff)) ||
         (z == .hdrSafe && isNonDupBodySpan k1 o1 n))
  | a, .callerBox _ n z => match spillAddr a with
      | .inputPtr l h => z == .any && decide (0 < n ∧ 0 ≤ l ∧ l ≤ h ∧ 0x400000000 + h + (n : Int) < 2 ^ 64)
      | _ => false
  | .accCountGe m1 h1, .accCountGe m2 h2 => decide (m2 ≤ m1 ∧ h1 ≤ h2)
  | .accCountGe .., .accCount => true
  | .accRem i1 h1, .accRem i2 h2 => decide (i1 = i2 ∧ h1 ≤ h2)
  | .acc0 (.fixedDataLen i1 m1), .acc0 (.fixedDataLen i2 m2) => decide (i1 = i2 ∧ m2 ≤ m1)
  | .acc0 (.fixedDataBound i1 s1 b1), .acc0 (.fixedDataBound i2 s2 b2) => decide (i1 = i2 ∧ s2 ≤ s1 ∧ b1 ≤ b2)
  | a, .noFrame f r => match asNoFrame a with
    | some (f', r') => decide (f ≤ f' ∧ r ≤ r')
    | none => false
  | .accIdx d1 false b1, .accIdx d2 false b2 => d1.le d2 && (!b2 || b1)
  | .ixBound b1 s1 l1 h1, .ixBound b2 s2 l2 h2 => decide (0 ≤ l2 ∧ b2 ≤ b1 ∧ s2 ≤ s1 ∧ l2 ≤ l1 ∧ h1 ≤ h2)
  | .ixBound _ _ l h, .range x y => decide (x ≤ l ∧ h ≤ y)
  | .accDupByte, .range x y | .acc0 .dupByte, .range x y | .acc0 (.fixedDup _), .range x y =>
      decide (x ≤ 0 ∧ 255 ≤ y)
  | _, _ => match spillAddr a, spillAddr b with
    | .inputPtr l h, .inputPtr x y => decide (x ≤ l ∧ h ≤ y)
    | .stackPtr bl bh l h, .stackPtr cl ch x y => bl == cl && bh == ch && decide (cl ≤ x ∧ x ≤ l ∧ h ≤ y ∧ y ≤ ch)
    | .regionPtr bl bh l h, .regionPtr cl ch x y => bl == cl && bh == ch && decide (cl ≤ x ∧ x ≤ l ∧ h ≤ y ∧ y ≤ ch)
    | .purePtrBox m, .purePtrBox n => decide (n ≤ m)
    | .numAccs l h, .numAccs x y => decide (x ≤ l ∧ h ≤ y)
    | .const c, .range x y => decide (x ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ y)
    | .range l h, .range x y | .header _ _ l h, .range x y
    | .header _ _ l h, .header _ _ x y | .bits l h _ _, .range x y => decide (x ≤ l ∧ h ≤ y)
    | .bits l h m v, .bits x y n u => decide (x ≤ l ∧ h ≤ y) && m == n && v == u
    | .modRange n1 h1, .modRange n2 h2 => decide (n1 ≤ n2 ∧ h1 ≤ h2 ∧ n2 + h2 < 2 ^ 64)
    | .range l h, .modRange n2 h2 => decide (0 ≤ l ∧ h ≤ (h2 : Int) ∧ n2 + h2 < 2 ^ 64)
    | .const c, .modRange n2 h2 => decide (n2 + h2 < 2 ^ 64 ∧ (c.toNat ≤ h2 ∨ 2 ^ 64 - n2 ≤ c.toNat))
    | _, _ => false
def affRelImplied (env : SpillEnv) (rel : AffRel) : Bool :=
  env.affRels.contains rel || match rel with
    | .sum a b scale total => match env.get a, env.get b with
      | .const c1, .const c2 => decide (c1.toNat + c2.toNat * scale ≤ total)
      | .const c1, .range _ h2 => decide (0 ≤ h2 ∧ c1.toNat + h2.toNat * scale ≤ total)
      | .range _ h1, .range _ h2 => decide (h1.toNat + h2.toNat * scale ≤ total)
      | _, _ => false
    | .ptrUpper r hi => env.affRels.any fun rel2 => match rel2 with
      | .ptrUpper r2 hi2 => r2 == r && decide (hi2 ≤ hi)
      | _ => false
    | .accSpan b o? m pad => env.affRels.any fun rel2 => match rel2 with
      | .accSpan b2 o2? m2 pad2 =>
        b2 == b && m2 == m && decide (pad ≤ pad2) &&
          (o2? == o? || match o2?, o? with
            | none, some o => match env.get o with
              | .const c => decide (c.toNat + pad ≤ pad2)
              | _ => false
            | _, _ => false)
      | _ => false
    | _ => false
def stackSlotsLe (a b : List (Int × SpillVal)) : Bool :=
  b.all fun sl => !sl.2.isCallerBox && a.any fun asl => asl.1 == sl.1 && SpillVal.le asl.2 sl.2
def boxSlotsLe (a b : List (VReg × Int × SpillVal)) : Bool :=
  b.all fun bs => !bs.2.2.isCallerBox &&
    a.any fun abs => abs.1 == bs.1 && abs.2.1 == bs.2.1 && SpillVal.le abs.2.2 bs.2.2
/-! The kernel finds a register of an environment by its number in a table: a list makes the comparison of two
environments quadratic in their length, and they hold some hundreds of registers. The relations `b` expects are
looked for in the order `a` has them (`allInOrder`). Compiled code keeps the list lookups. -/

/-- The table of `entries`; the first entry of a register wins, as in `SpillEnv.getList`. -/
def spillTrie (l : List (VReg × SpillVal)) : OptimizeProofs.NatTrie SpillVal :=
  .ofList (·.1) (·.2) l

theorem spillTrie_get (r : VReg) (l : List (VReg × SpillVal)) :
    ((spillTrie l).get r).getD .unknown = SpillEnv.getList l r := by
  rw [spillTrie, OptimizeProofs.NatTrie.get_ofList]
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    rw [List.find?_cons]
    by_cases h : r = k
    · subst h
      simp [SpillEnv.getList]
    · have hne : ¬k = r := Ne.symm h
      simpa [SpillEnv.getList, h, hne, beq_false_of_ne hne] using ih

/-- Every register of `l` holds in `ta` a value below the one in `tb`. -/
def entriesLe (valLe : SpillVal → SpillVal → Bool) (ta tb : OptimizeProofs.NatTrie SpillVal) (l : List (VReg × SpillVal)) : Bool :=
  l.all fun p => valLe ((ta.get p.1).getD .unknown) ((tb.get p.1).getD .unknown)

def SpillEnv.leWith (valLe : SpillVal → SpillVal → Bool) (a b : SpillEnv) : Bool :=
  entriesLe valLe (spillTrie a.entries) (spillTrie b.entries) b.entries &&
  allInOrder (affRelImplied a) a.affRels b.affRels &&
  stackSlotsLe a.stackSlots b.stackSlots &&
  boxSlotsLe a.boxSlots b.boxSlots

theorem affRelImplied_of_mem (env : SpillEnv) (rel : AffRel) (h : rel ∈ env.affRels) :
    affRelImplied env rel = true := by
  unfold affRelImplied
  simp [List.contains_eq_mem, h]

/-- `SpillEnv.leWith` with the list lookups. -/
def SpillEnv.leWithList (valLe : SpillVal → SpillVal → Bool) (a b : SpillEnv) : Bool :=
  b.entries.all (fun p => valLe (a.get p.1) (b.get p.1)) &&
  b.affRels.all (affRelImplied a) &&
  stackSlotsLe a.stackSlots b.stackSlots &&
  boxSlotsLe a.boxSlots b.boxSlots

@[csimp] theorem SpillEnv.leWith_eq_leWithList : @SpillEnv.leWith = @SpillEnv.leWithList := by
  funext valLe a b
  simp only [SpillEnv.leWith, SpillEnv.leWithList, entriesLe, spillTrie_get, SpillEnv.get,
    allInOrder_eq (affRelImplied a) b.affRels a.affRels (affRelImplied_of_mem a)]

theorem SpillEnv.leWith_eq (valLe : SpillVal → SpillVal → Bool) (a b : SpillEnv) :
    a.leWith valLe b = (b.entries.all (fun p => valLe (a.get p.1) (b.get p.1)) &&
      b.affRels.all (affRelImplied a) && stackSlotsLe a.stackSlots b.stackSlots &&
      boxSlotsLe a.boxSlots b.boxSlots) := by
  rw [SpillEnv.leWith_eq_leWithList]
  rfl
def SpillEnv.le (a b : SpillEnv) : Bool := a.leWith SpillVal.le b
theorem spillVal_le_sound (sp frameLo : Int) (a b : SpillVal) (w : UInt64)
    (hLe : SpillVal.le a b = true) (hMod : a.Models sp frameLo w) : b.Models sp frameLo w := by
  by_cases hb : ∃ f r, b = .noFrame f r
  · obtain ⟨f, r, rfl⟩ := hb
    by_cases hab : a = .noFrame f r
    · exact hab ▸ hMod
    by_cases ha0 : a = .bot
    · subst ha0; exact False.elim hMod
    have hc : (a == .bot || SpillVal.noFrame f r == .unknown || a == .noFrame f r) = false := by
      simp [ha0, hab]
    unfold SpillVal.le at hLe
    rw [hc] at hLe
    cases a
    all_goals try simp only [Bool.false_eq_true, ite_false] at hLe
    all_goals (
      split at hLe
      case h_2 => exact Bool.noConfusion hLe
      rename_i f' r' hA
      simp only [decide_eq_true_eq] at hLe
      exact noFrame_mono sp frameLo w hLe.1 hLe.2 (asNoFrame_models sp frameLo _ w _ _ hA hMod))
  replace hb : ∀ f r, b ≠ .noFrame f r := fun f r h => hb ⟨f, r, h⟩
  unfold SpillVal.le at hLe
  split at hLe
  · rename_i hT
    simp only [Bool.or_eq_true, beq_iff_eq] at hT
    rcases hT with (rfl | rfl) | rfl
    · exact False.elim hMod
    · exact trivial
    · exact hMod
  · split at hLe
    case h_14 => exact absurd rfl (hb _ _)
    · rename_i k1 k2 _
      cases k1 with
      | accRead r1 =>
        cases k2 with
        | accRead r2 =>
          simp only [WalkKind.le, decide_eq_true_eq] at hLe
          simp only [SpillVal.Models, spillAddr] at hMod ⊢
          omega
        | _ => simp [WalkKind.le] at hLe
      | _ => exact False.elim hMod
    · rename_i k1 o1 k2 o2 _
      cases k1 with
      | accRead r1 =>
        cases k2 with
        | accRead r2 =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
          simp only [WalkKind.le, WalkKind.maxOff, decide_eq_true_eq] at hLe
          simp only [SpillVal.Models, spillAddr] at hMod ⊢
          rcases hMod with ⟨h0, hHi, hLo, hNW⟩
          omega
        | _ => simp [WalkKind.le] at hLe
      | _ => exact False.elim hMod
    · rename_i k1 o1 r2 _
      cases k1 with
      | accRead r1 =>
        simp only [decide_eq_true_eq] at hLe
        simp only [WalkKind.maxOff] at hLe
        simp only [SpillVal.Models, spillAddr] at hMod ⊢
        rcases hMod with ⟨h0, hHi, hLo, hNW⟩
        omega
      | _ => exact False.elim hMod
    all_goals try (
      unfold SpillVal.Models at hMod ⊢
      split at hLe
      · rename_i l h ha
        rw [ha] at hMod
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
        simp only [spillAddr]
        first
        | omega
        | exact ⟨by omega, by omega, by omega, fun hF => by
            simp [hLe.1] at hF⟩
      · exact Bool.noConfusion hLe)
    · rename_i c1 m z1 c2 n z2 _
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hLe
      simp only [SpillVal.Models, spillAddr] at hMod ⊢
      refine ⟨by omega, by omega, by omega, fun h => ?_⟩
      subst h
      have hZ1 : z1 = .belowAcc := by
        cases z1
        all_goals simp [BoxZone.le] at hLe
        rfl
      have := hMod.2.2.2 hZ1
      omega
    · rename_i k1 _ _ z _
      cases k1 with
      | accRead r1 =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
        have hLe' := hLe.2.2
        simp only [WalkKind.maxOff] at hLe'
        simp only [SpillVal.Models, spillAddr] at hMod ⊢
        refine ⟨by omega, by omega, by omega, fun h => by simp [hLe.1] at h⟩
      | _ => exact False.elim hMod
    · rename_i k1 _ _ _ z _
      cases k1 with
      | accRead r1 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
          isNonDupBodySpan, Bool.false_and] at hLe
        rcases hLe.2 with ⟨hZ, hLe1, hLe2⟩ | ⟨_, hF⟩
        · simp only [WalkKind.maxOff] at hLe2
          simp only [SpillVal.Models, spillAddr] at hMod ⊢
          refine ⟨by omega, by omega, by omega, fun h => by simp [hZ] at h⟩
        · exact Bool.noConfusion hF
      | _ => exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · exact False.elim hMod
    · unfold SpillVal.Models at hMod ⊢
      split at hLe
      all_goals try exact Bool.noConfusion hLe
      all_goals rename_i ha hb
      all_goals rw [ha] at hMod
      all_goals rw [hb]
      all_goals simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
      all_goals try omega
      all_goals try (rcases hMod with rfl
                     omega)
      all_goals try (rcases hMod with ⟨_, _, _, _, _⟩
                     rcases hLe with ⟨⟨rfl, rfl⟩, _⟩
                     omega)
      all_goals try (rcases hMod with ⟨_, _, h3⟩
                     rcases hLe with ⟨⟨⟨_, _⟩, rfl⟩, rfl⟩
                     exact ⟨by omega, by omega, h3⟩)
      all_goals try (rcases hMod with ⟨_, hOr⟩
                     refine ⟨hLe.2.2, ?_⟩
                     rcases hOr with h1 | h2
                     · exact Or.inl (by omega)
                     · exact Or.inr (by omega))
      all_goals try exact ⟨hLe.2.2, Or.inl (by omega)⟩
private theorem isWalk_false_of_spillAddr_eq {b x : SpillVal}
    (h : spillAddr b = x) (hx : x.isWalk = false) : b.isWalk = false := by
  subst h
  cases b
  all_goals first | rfl | exact hx
private theorem isWalkIdxFree_of_isWalk_false {b : SpillVal} (h : b.isWalk = false) :
    b.isWalkIdxFree = true := by
  cases b
  all_goals simp_all [SpillVal.isWalkIdxFree, SpillVal.isWalk, SpillVal.isWalkStep]
private theorem walkKind_le_accRead {k1 : WalkKind} {r2 : Nat}
    (h : k1.le (.accRead r2) = true) : (r2 : Int) ≤ k1.maxOff := by
  cases k1
  all_goals dsimp only [WalkKind.le] at h
  all_goals simp only [decide_eq_true_eq] at h
  all_goals simp only [WalkKind.maxOff] at h ⊢
  all_goals omega
private theorem u8_ofNat_range_models {sp frameLo : Int} {x y : Int} {b : UInt8}
    (hLe : x ≤ 0 ∧ 255 ≤ y) :
    (SpillVal.range x y).Models sp frameLo (UInt64.ofNat b.toNat) := by
  have h8 := UInt8.toNat_lt b
  have hBd : (UInt64.ofNat b.toNat).toNat < 256 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h8 (by decide : 256 < 2 ^ 64))]
    exact h8
  simp only [SpillVal.Models, spillAddr]
  omega
private theorem accWalkOff_models_off_bounds {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {kind : WalkKind} {off : Int} {w : UInt64}
    (hMod : (SpillVal.accWalkOff kind off).ModelsWalk ws k sp frameLo w) :
    0 ≤ off ∧ off < kind.maxOff := by
  cases kind with
  | atEnd => exact ⟨hMod.1, hMod.2.1⟩
  | atEndIx m => exact ⟨hMod.2.1, hMod.2.2.1⟩
  | fixed idx m nd => exact ⟨hMod.2.2.2.1, hMod.2.2.2.2.1⟩
  | someAcc _ | nonDupOr _ => exact ⟨hMod.1, hMod.2.1⟩
  | progId => exact ⟨hMod.1, hMod.2.1⟩
  | ixSpan rem => exact ⟨hMod.1, hMod.2.1⟩
  | accRead rem => exact ⟨hMod.1, hMod.2.1⟩
  | any | inBounds | nonDup | dup => exact ⟨hMod.2.1, hMod.2.2.1⟩
private theorem accWalkOff_nonDupBody_not_walkHeader {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {kind : WalkKind} {doff : Int} {w : UInt64} {n : Nat}
    (hSh : (SpillVal.accWalkOff kind doff).ModelsWalk ws k sp frameLo w)
    (hSpan : isNonDupBodySpan kind doff n = true) :
    ∀ j < n, ¬ IsWalkHeaderByte ws (w + UInt64.ofNat j) := by
  intro j hj ha
  have hNW := ws.valid.noWrap
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  simp only [isNonDupBodySpan, Bool.and_eq_true, decide_eq_true_eq] at hSpan
  obtain ⟨hKind, hRange⟩ := hSpan
  have hPtr : ∃ idx, ∃ hIdx : idx < ws.accs.length, (ws.accs[idx]'hIdx).isDup = false ∧
      0 ≤ doff ∧ w = accPtr ACC_MEM_LO ws.accs idx + UInt64.ofNat doff.toNat := by
    cases kind with
    | nonDup => exact ⟨k, hSh.1.1, hSh.1.2, hSh.2.1, hSh.2.2.2⟩
    | fixed idx m nd =>
      cases nd with
      | false => exact Bool.noConfusion hKind
      | true =>
        obtain ⟨hIdx, hNd⟩ := hSh.2.2.1 rfl
        exact ⟨idx, hIdx, hNd, hSh.2.2.2.1, hSh.2.2.2.2.2⟩
    | someAcc nd =>
      cases nd with
      | false => exact Bool.noConfusion hKind
      | true =>
        obtain ⟨hD0, _, idx, hIdx, hNd, hEqW⟩ := hSh
        exact ⟨idx, hIdx, hNd rfl, hD0, hEqW⟩
    | _ => exact Bool.noConfusion hKind
  obtain ⟨idx, hIdx, hNd, hD0, hEqW⟩ := hPtr
  have hpk := ws.valid.accPtr_toNat (Nat.le_of_lt hIdx)
  have hRoom := accOffsetNat_nonDup_dataLen_room hIdx hNd
  have hW : w.toNat = (accPtr ACC_MEM_LO ws.accs idx).toNat + doff.toNat := by
    rw [hEqW, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hA : (w + UInt64.ofNat j).toNat = (accPtr ACC_MEM_LO ws.accs idx).toNat + doff.toNat + j := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', hW,
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have hBodyP :
      ((accPtr ACC_MEM_LO ws.accs idx).toNat + 1 ≤ (w + UInt64.ofNat j).toNat ∧
        (w + UInt64.ofNat j).toNat < (accPtr ACC_MEM_LO ws.accs idx).toNat + 80) ∨
      ((accPtr ACC_MEM_LO ws.accs idx).toNat + 88 ≤ (w + UInt64.ofNat j).toNat ∧
        (w + UInt64.ofNat j).toNat < (accPtr ACC_MEM_LO ws.accs idx).toNat + 10336) := by
    rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact nonDupBody_not_walkHeader hIdx hNd hBodyP ha
private theorem inputPtr_acc0Body_not_walkHeader {ws : SpillWalkSpec} {l h : Int} {w : UInt64} {n : Nat}
    (hk0 : 0 < ws.accs.length) (hNd0 : (ws.accs[0]'hk0).isDup = false)
    (hLo : 0x400000000 + l ≤ (w.toNat : Int)) (hHi : (w.toNat : Int) ≤ 0x400000000 + h)
    (hSpan : isAcc0BodySpan l h n = true) :
    ∀ j < n, ¬ IsWalkHeaderByte ws (w + UInt64.ofNat j) := by
  intro j hj ha
  simp only [isAcc0BodySpan, decide_eq_true_eq] at hSpan
  obtain ⟨_, hRange⟩ := hSpan
  have hp0 : (accPtr ACC_MEM_LO ws.accs 0).toNat = 0x400000000 + 8 := by
    rw [accWalk_zero]
    decide
  have hA : (w + UInt64.ofNat j).toNat = w.toNat + j := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have hBodyP :
      ((accPtr ACC_MEM_LO ws.accs 0).toNat + 1 ≤ (w + UInt64.ofNat j).toNat ∧
        (w + UInt64.ofNat j).toNat < (accPtr ACC_MEM_LO ws.accs 0).toNat + 80) ∨
      ((accPtr ACC_MEM_LO ws.accs 0).toNat + 88 ≤ (w + UInt64.ofNat j).toNat ∧
        (w + UInt64.ofNat j).toNat < (accPtr ACC_MEM_LO ws.accs 0).toNat + 10336) := by
    rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact nonDupBody_not_walkHeader hk0 hNd0 hBodyP ha
theorem isNonDupBodySpan_bounds {kind : WalkKind} {off : Int} {n : Nat}
    (hSpan : isNonDupBodySpan kind off n = true) :
    0 ≤ off ∧ off + (n : Int) ≤ kind.maxOff := by
  simp only [isNonDupBodySpan, Bool.and_eq_true, decide_eq_true_eq] at hSpan
  cases kind with
  | nonDup =>
    simp only [WalkKind.maxOff]
    omega
  | fixed _ _ nd =>
    cases nd
    · exact Bool.noConfusion hSpan.1
    · simp only [WalkKind.maxOff, ↓reduceIte]
      omega
  | someAcc nd =>
    cases nd
    · exact Bool.noConfusion hSpan.1
    · simp only [WalkKind.maxOff, ↓reduceIte]
      omega
  | _ => exact Bool.noConfusion hSpan.1
theorem models_of_modelsWalk_not_walk {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64} (hNW : v.isWalk = false) (hM : v.ModelsWalk ws k sp frameLo w) :
    v.Models sp frameLo w := by
  cases v with
  | callerBox cl n z =>
    cases z
    all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
  | _ => simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
def isAccBasePtr : SpillVal → Bool
  | .accWalk false _ | .accWalkOff _ _ => true
  | v => match spillAddr v with
    | .inputPtr l _ => decide (0 ≤ l)
    | _ => false
private theorem isAccBasePtr_ge_accLo {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64} (hBase : isAccBasePtr v = true)
    (hMod : v.ModelsWalk ws k sp frameLo w) : 0x400000000 ≤ w.toNat := by
  cases v with
  | accWalk next kind =>
    cases next with
    | true => exact Bool.noConfusion hBase
    | false =>
      have h0 : (0 : Int) ≤ kind.maxOff := by
        cases kind
        all_goals simp only [WalkKind.maxOff]
        all_goals try split
        all_goals omega
      exact (accWalk_accRead_of_kind (r := 0) hMod h0).1
  | accWalkOff kind off =>
    have hOB := accWalkOff_models_off_bounds hMod
    exact (accWalkOff_bounds (n := 1) (by omega) hMod ⟨hOB.1, by omega⟩).2
  | _ =>
    dsimp only [isAccBasePtr] at hBase
    cases hA : spillAddr _ with
    | inputPtr l h =>
      rw [hA] at hBase
      have hL0 := of_decide_eq_true hBase
      have hNW := isWalk_false_of_spillAddr_eq hA rfl
      have hM := models_of_modelsWalk_not_walk hNW hMod
      unfold SpillVal.Models at hM
      rw [hA] at hM
      omega
    | _ =>
      rw [hA] at hBase
      exact Bool.noConfusion hBase
private theorem asNoFrame_modelsWalk {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {a : SpillVal} {w : UInt64} {f : Int} {r : Nat}
    (hA : asNoFrame a = some (f, r)) (hMod : a.ModelsWalk ws k sp frameLo w) :
    (SpillVal.noFrame f r).Models sp frameLo w := by
  by_cases ha : a.isWalk = false
  · exact SpillSafeProofs.asNoFrame_models sp frameLo a w f r hA (models_of_modelsWalk_not_walk ha hMod)
  cases a
  case accWalk next kind =>
    cases next
    case true => simp [asNoFrame, spillAddr] at hA
    case false =>
      simp only [asNoFrame, Option.some.injEq, Prod.mk.injEq] at hA
      obtain ⟨_, rfl⟩ := hA
      exact SpillSafeProofs.noFrame_of_input sp frameLo w _ _ (isAccBasePtr_ge_accLo rfl hMod) (Nat.le_refl _)
  case accWalkOff kind off =>
    simp only [asNoFrame, Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨_, rfl⟩ := hA
    exact SpillSafeProofs.noFrame_of_input sp frameLo w _ _ (isAccBasePtr_ge_accLo rfl hMod) (Nat.le_refl _)
  all_goals simp [SpillVal.isWalk, SpillVal.isWalkStep, asNoFrame, spillAddr] at ha hA
theorem spillVal_le_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (a b : SpillVal) (w : UInt64)
    (hLe : SpillVal.le a b = true) (hMod : a.ModelsWalk ws k sp frameLo w) :
    b.ModelsWalk ws k sp frameLo w := by
  by_cases hb : ∃ f r, b = .noFrame f r
  · obtain ⟨f, r, rfl⟩ := hb
    change (SpillVal.noFrame f r).Models sp frameLo w
    by_cases hab : a = .noFrame f r
    · subst hab; exact hMod
    by_cases ha0 : a = .bot
    · subst ha0; exact False.elim hMod
    have hc : (a == .bot || SpillVal.noFrame f r == .unknown || a == .noFrame f r) = false := by
      simp [ha0, hab]
    unfold SpillVal.le at hLe
    rw [hc] at hLe
    cases a
    all_goals try simp only [Bool.false_eq_true, ite_false] at hLe
    all_goals (
      split at hLe
      case h_2 => exact Bool.noConfusion hLe
      rename_i f' r' hA
      simp only [decide_eq_true_eq] at hLe
      exact SpillSafeProofs.noFrame_mono sp frameLo w hLe.1 hLe.2 (asNoFrame_modelsWalk hA hMod))
  replace hb : ∀ f r, b ≠ .noFrame f r := fun f r h => hb ⟨f, r, h⟩
  by_cases ha : a.isWalk = false
  · have hb : b.isWalk = false ∨ b = .unknown ∨ (∃ r2, b = .accWalk false (.accRead r2)) ∨
        (∃ cl n, b = .callerBox cl n .hdrSafe) := by
      unfold SpillVal.le at hLe
      split at hLe
      · rename_i hT
        simp only [Bool.or_eq_true, beq_iff_eq] at hT
        rcases hT with (rfl | rfl) | rfl
        · exact False.elim hMod
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ha
      · split at hLe
        case h_14 => exact absurd rfl (hb _ _)
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
        · rename_i _ _ _ _ _ z2 _
          cases z2 with
          | hdrSafe => exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))
          | any | belowAcc => exact Or.inl rfl
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · cases ‹BoxZone› with
          | hdrSafe => exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))
          | any | belowAcc => exact Or.inl rfl
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · split at hLe
          all_goals try exact Bool.noConfusion hLe
          all_goals rename_i _ hbEq
          all_goals exact Or.inl (isWalk_false_of_spillAddr_eq hbEq rfl)
    have haM : a.Models sp frameLo w := models_of_modelsWalk_not_walk ha hMod
    rcases hb with hb | rfl | ⟨r2, rfl⟩ | ⟨cl, n, rfl⟩
    · exact modelsWalk_of_models hb (spillVal_le_sound sp frameLo a b w hLe haM)
    · exact trivial
    · exact spillVal_le_sound sp frameLo a (.accWalk false (.accRead r2)) w hLe haM
    · have hBM := spillVal_le_sound sp frameLo a (.callerBox cl n .hdrSafe) w hLe haM
      refine ⟨hBM, ?_⟩
      cases a with
      | callerBox c1 m z1 =>
        unfold SpillVal.le at hLe
        split at hLe
        · rename_i hEq
          simp only [Bool.or_eq_true, beq_iff_eq] at hEq
          rcases hEq with (h1 | h2) | h3
          · exact SpillVal.noConfusion h1
          · exact SpillVal.noConfusion h2
          · cases h3
            simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hLe
          cases z1 with
          | belowAcc =>
            exact belowAcc_not_walkHeader (by
              have := haM.2.2.2 rfl
              omega)
          | hdrSafe => simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
          | any => simp [BoxZone.le] at hLe
      | bot => exact False.elim hMod
      | accWalk _ _ | accWalkOff _ _ | accCount | accCountGe _ _ | accRem _ _ | accIxLen | acc0 _
        | ixBound _ _ _ _ | accIdx _ _ _ | accDupByte | accWalkDataLen | accWalkStride _ =>
        simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
      | _ =>
        unfold SpillVal.le at hLe
        simp only [beq_iff_eq, Bool.or_eq_true, reduceCtorEq, or_false,
          ↓reduceIte, spillAddr] at hLe
        all_goals exact Bool.noConfusion hLe
  · unfold SpillVal.le at hLe
    split at hLe
    · rename_i hT
      simp only [Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with (rfl | rfl) | rfl
      · exact False.elim hMod
      · exact trivial
      · exact hMod
    · split at hLe
      case h_14 => exact absurd rfl (hb _ _)
      · rename_i k1 k2 _
        by_cases hAR : ∃ r2, k2 = .accRead r2
        · rcases hAR with ⟨r2, rfl⟩
          exact accWalk_accRead_of_kind hMod (walkKind_le_accRead hLe)
        · cases k1 with
          | atEnd =>
            cases k2 with
            | atEnd => exact hMod
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | atEndIx m1 =>
            cases k2 with
            | atEnd => exact hMod.2
            | atEndIx m2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hLe
              exact ⟨Nat.le_trans hLe hMod.1, hMod.2⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | fixed i1 m1 nd1 =>
            cases k2 with
            | fixed i2 m2 nd2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hLe
              exact ⟨hLe.1 ▸ hMod.1, Nat.le_trans hLe.2.1 hMod.2.1,
                fun hNd2 => hLe.1 ▸ hMod.2.2.1 (hLe.2.2 hNd2), hLe.1 ▸ hMod.2.2.2⟩
            | someAcc nd2 =>
              cases nd1 with
              | false => simp [WalkKind.le] at hLe
              | true =>
                obtain ⟨hk, hIsNd⟩ := hMod.2.2.1 rfl
                exact ⟨i1, hk, fun _ => hIsNd, hMod.2.2.2⟩
            | nonDupOr i2 =>
              cases nd1 with
              | false =>
                simp only [WalkKind.le, decide_eq_true_eq] at hLe
                exact Or.inr ⟨hLe ▸ hMod.1, hLe ▸ hMod.2.2.2⟩
              | true =>
                obtain ⟨hk, hIsNd⟩ := hMod.2.2.1 rfl
                exact Or.inl ⟨i1, hk, hIsNd, hMod.2.2.2⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | someAcc nd1 =>
            cases k2 with
            | someAcc nd2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hLe
              obtain ⟨idx, hk, hNd, hW⟩ := hMod
              exact ⟨idx, hk, fun h2 => hNd (hLe h2), hW⟩
            | nonDupOr _ =>
              cases nd1 with
              | false => simp [WalkKind.le] at hLe
              | true =>
                obtain ⟨idx, hk, hNd, hW⟩ := hMod
                exact Or.inl ⟨idx, hk, hNd rfl, hW⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | nonDupOr i1 =>
            cases k2 with
            | nonDupOr i2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hLe
              exact hLe ▸ hMod
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | progId =>
            cases k2 with
            | progId => exact hMod
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | ixSpan r1 =>
            cases k2 with
            | ixSpan r2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hLe
              rcases hMod with ⟨bOff, hbOff, rfl⟩
              exact ⟨bOff, by omega, rfl⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | accRead _ =>
            cases k2 with
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | any =>
            cases k2 with
            | any => exact ⟨walkKind_le_sound hLe hMod.1, hMod.2⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | inBounds =>
            cases k2 with
            | any | inBounds => exact ⟨walkKind_le_sound hLe hMod.1, hMod.2⟩
            | someAcc nd2 =>
              cases nd2 with
              | false => exact ⟨k, hMod.1, fun h => Bool.noConfusion h, hMod.2⟩
              | true => simp [WalkKind.le] at hLe
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | dup =>
            cases k2 with
            | any | inBounds | dup => exact ⟨walkKind_le_sound hLe hMod.1, hMod.2⟩
            | someAcc nd2 =>
              cases nd2 with
              | false => exact ⟨k, hMod.1.1, fun h => Bool.noConfusion h, hMod.2⟩
              | true => simp [WalkKind.le] at hLe
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
          | nonDup =>
            cases k2 with
            | any | inBounds | nonDup => exact ⟨walkKind_le_sound hLe hMod.1, hMod.2⟩
            | someAcc _ => exact ⟨k, hMod.1.1, fun _ => hMod.1.2, hMod.2⟩
            | nonDupOr _ => exact Or.inl ⟨k, hMod.1.1, hMod.1.2, hMod.2⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hLe
      · rename_i k1 o1 k2 o2 _
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
        rcases hLe with ⟨⟨rfl, hK⟩, hLt⟩
        by_cases hAR : ∃ r2, k2 = .accRead r2
        · rcases hAR with ⟨r2, rfl⟩
          have hMax := walkKind_le_accRead hK
          have hOB := accWalkOff_models_off_bounds hMod
          simp only [WalkKind.maxOff] at hLt
          have hBd := accWalkOff_bounds (n := r2 - o1.toNat) (by omega) hMod ⟨hOB.1, by omega⟩
          exact ⟨hOB.1, hLt, hBd.2, hBd.1⟩
        · cases k1 with
          | atEnd =>
            cases k2 with
            | atEnd => exact hMod
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | atEndIx m1 =>
            cases k2 with
            | atEnd =>
              simp only [SpillVal.ModelsWalk] at hMod ⊢
              simp only [WalkKind.maxOff] at hLt
              exact ⟨hMod.2.1, hLt, hMod.2.2.2⟩
            | atEndIx m2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hK
              simp only [WalkKind.maxOff] at hLt
              exact ⟨Nat.le_trans hK hMod.1, hMod.2.1, hLt, hMod.2.2.2⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | fixed i1 m1 nd1 =>
            cases k2 with
            | fixed i2 m2 nd2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hK
              rcases hK with ⟨rfl, hM, hNd⟩
              exact ⟨hMod.1, Nat.le_trans hM hMod.2.1, fun h2 => hMod.2.2.1 (hNd h2),
                hMod.2.2.2.1, hLt, hMod.2.2.2.2.2⟩
            | someAcc nd2 =>
              cases nd1 with
              | false => simp [WalkKind.le] at hK
              | true =>
                obtain ⟨hk, hIsNd⟩ := hMod.2.2.1 rfl
                exact ⟨hMod.2.2.2.1, hLt, i1, hk, fun _ => hIsNd, hMod.2.2.2.2.2⟩
            | nonDupOr i2 =>
              simp only [WalkKind.maxOff] at hLt
              cases nd1 with
              | false =>
                simp only [WalkKind.le, decide_eq_true_eq] at hK
                exact ⟨hMod.2.2.2.1, hLt, Or.inr ⟨hK ▸ hMod.1, hK ▸ hMod.2.2.2.2.2⟩⟩
              | true =>
                obtain ⟨hk, hIsNd⟩ := hMod.2.2.1 rfl
                exact ⟨hMod.2.2.2.1, hLt, Or.inl ⟨i1, hk, hIsNd, hMod.2.2.2.2.2⟩⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | someAcc nd1 =>
            cases k2 with
            | someAcc nd2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hK
              obtain ⟨h0, _, idx, hk, hNd, hW⟩ := hMod
              exact ⟨h0, hLt, idx, hk, fun h2 => hNd (hK h2), hW⟩
            | nonDupOr _ =>
              simp only [WalkKind.maxOff] at hLt
              cases nd1 with
              | false => simp [WalkKind.le] at hK
              | true =>
                obtain ⟨h0, _, idx, hk, hNd, hW⟩ := hMod
                exact ⟨h0, hLt, Or.inl ⟨idx, hk, hNd rfl, hW⟩⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | nonDupOr i1 =>
            cases k2 with
            | nonDupOr i2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hK
              exact hK ▸ hMod
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | progId =>
            cases k2 with
            | progId => exact hMod
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | ixSpan r1 =>
            cases k2 with
            | ixSpan r2 =>
              simp only [WalkKind.le, decide_eq_true_eq] at hK
              simp only [WalkKind.maxOff] at hLt
              rcases hMod with ⟨h0, hHi, tOff, hTot, rfl⟩
              exact ⟨h0, hLt, tOff, by omega, rfl⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | accRead _ =>
            cases k2 with
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | any =>
            cases k2 with
            | any => exact ⟨walkKind_le_sound hK hMod.1, hMod.2.1, hLt, hMod.2.2.2⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | inBounds =>
            cases k2 with
            | any | inBounds => exact ⟨walkKind_le_sound hK hMod.1, hMod.2.1, hLt, hMod.2.2.2⟩
            | someAcc nd2 =>
              cases nd2 with
              | false => exact ⟨hMod.2.1, hLt, k, hMod.1, fun h => Bool.noConfusion h, hMod.2.2.2⟩
              | true => simp [WalkKind.le] at hK
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | dup =>
            cases k2 with
            | any | inBounds | dup => exact ⟨walkKind_le_sound hK hMod.1, hMod.2.1, hLt, hMod.2.2.2⟩
            | someAcc nd2 =>
              cases nd2 with
              | false => exact ⟨hMod.2.1, hLt, k, hMod.1.1, fun h => Bool.noConfusion h, hMod.2.2.2⟩
              | true => simp [WalkKind.le] at hK
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
          | nonDup =>
            cases k2 with
            | any | inBounds | nonDup => exact ⟨walkKind_le_sound hK hMod.1, hMod.2.1, hLt, hMod.2.2.2⟩
            | someAcc _ => exact ⟨hMod.2.1, hLt, k, hMod.1.1, fun _ => hMod.1.2, hMod.2.2.2⟩
            | nonDupOr _ =>
              simp only [WalkKind.maxOff] at hLt
              exact ⟨hMod.2.1, hLt, Or.inl ⟨k, hMod.1.1, hMod.1.2, hMod.2.2.2⟩⟩
            | accRead r2 => exact absurd ⟨r2, rfl⟩ hAR
            | _ => simp [WalkKind.le] at hK
      · rename_i k1 o1 r2 _
        simp only [decide_eq_true_eq] at hLe
        by_cases hr2 : 0 < r2
        · have hBd := accWalkOff_bounds hr2 hMod hLe
          exact ⟨hBd.2, hBd.1⟩
        · have hOB := accWalkOff_models_off_bounds hMod
          have hBd := accWalkOff_bounds (n := 1) (by omega) hMod ⟨hOB.1, by omega⟩
          have hLt := w.toNat_lt
          exact ⟨hBd.2, by omega⟩
      all_goals try (
        split at hLe
        · rename_i _ _ hAddrA
          exact absurd (isWalk_false_of_spillAddr_eq hAddrA rfl) ha
        · exact Bool.noConfusion hLe)
      · rename_i c1 m z1 c2 n z2 _
        cases z1 with
        | hdrSafe =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hLe
          obtain ⟨hM, hHdr⟩ := hMod
          cases z2 with
          | any =>
            simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM ⊢
            exact ⟨by omega, by omega, by omega, fun h => BoxZone.noConfusion h⟩
          | hdrSafe =>
            refine ⟨?_, fun j hj => hHdr j (Nat.lt_of_lt_of_le hj hLe.2)⟩
            simp only [SpillVal.Models, spillAddr] at hM ⊢
            exact ⟨by omega, by omega, by omega, fun h => BoxZone.noConfusion h⟩
          | belowAcc => simp [BoxZone.le] at hLe
        | any | belowAcc => simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
      · rename_i k1 _ n z _
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
        rcases hLe with ⟨rfl, _, hMax⟩
        have hAR := accWalk_accRead_of_kind hMod hMax
        simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hAR ⊢
        refine ⟨by omega, by omega, by omega, fun h => BoxZone.noConfusion h⟩
      · rename_i k1 o1 _ n z _
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
        rcases hLe.2 with ⟨rfl, hO1, hHi⟩ | ⟨rfl, hSpan⟩
        · have hBd := accWalkOff_bounds hLe.1 hMod ⟨hO1, hHi⟩
          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
          exact ⟨by omega, by omega, by omega, fun h => BoxZone.noConfusion h⟩
        · have hBd := accWalkOff_bounds hLe.1 hMod (isNonDupBodySpan_bounds hSpan)
          refine ⟨⟨by omega, by omega, by omega, fun h => BoxZone.noConfusion h⟩,
            accWalkOff_nonDupBody_not_walkHeader hMod hSpan⟩
      · simp only [decide_eq_true_eq] at hLe
        exact ⟨Nat.le_trans hLe.1 hMod.1, hMod.2.1, Nat.le_trans hMod.2.2 hLe.2⟩
      · exact hMod.2.1
      · simp only [decide_eq_true_eq] at hLe
        exact ⟨hLe.1 ▸ hMod.1, hLe.1 ▸ hMod.2.1, Nat.le_trans hMod.2.2 hLe.2⟩
      · simp only [decide_eq_true_eq] at hLe
        rcases hLe with ⟨rfl, hm⟩
        rcases hMod with ⟨hk, hNd, hMin, rfl⟩
        exact ⟨hk, hNd, Nat.le_trans hm hMin, rfl⟩
      · simp only [decide_eq_true_eq] at hLe
        rcases hLe with ⟨rfl, hs⟩
        rcases hMod with ⟨hk, hNd, hBound⟩
        exact ⟨hk, hNd, by omega⟩
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hLe
        rcases hLe with ⟨dir, hb2⟩
        simp only [SpillVal.ModelsWalk] at hMod ⊢
        refine ⟨⟨hMod.1.1, fun hb => ?_⟩, WalkDir.le_sound dir hMod.2⟩
        cases hb2 with
        | inl h => simp [h] at hb
        | inr h => exact hMod.1.2 h
      · simp only [decide_eq_true_eq] at hLe
        rcases hMod with ⟨h0, hLH, hLo, hHi, hIx⟩
        have hMul : w.toNat * _ ≤ w.toNat * _ := Nat.mul_le_mul_left w.toNat hLe.2.2.1
        exact ⟨hLe.1, by omega, by omega, by omega, by omega⟩
      · simp only [decide_eq_true_eq] at hLe
        rcases hMod with ⟨_, _, hLo, hHi, _⟩
        simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
        omega
      · rcases hMod with ⟨_, rfl⟩
        exact u8_ofNat_range_models (sp := sp) (frameLo := frameLo) (of_decide_eq_true hLe)
      · rcases hMod with ⟨_, rfl⟩
        exact u8_ofNat_range_models (sp := sp) (frameLo := frameLo) (of_decide_eq_true hLe)
      · rcases hMod with ⟨_, rfl⟩
        exact u8_ofNat_range_models (sp := sp) (frameLo := frameLo) (of_decide_eq_true hLe)
      · split at hLe
        all_goals try exact Bool.noConfusion hLe
        all_goals rename_i hAddrA _
        all_goals exfalso
        all_goals exact ha (by
          cases a
          all_goals first
            | rfl
            | (simp only [spillAddr] at hAddrA
               contradiction))
theorem getList_none (r : VReg) :
    ∀ xs : List (VReg × SpillVal), (∀ v, (r, v) ∉ xs) → SpillEnv.getList xs r = .unknown
  | [], _ => rfl
  | (k, v) :: rest, hNot => by
    have hbeq : (k == r) = false := beq_false_of_ne (fun hk => hNot v (hk ▸ List.mem_cons_self))
    simp only [SpillEnv.getList, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact getList_none r rest (fun v' hm => hNot v' (List.mem_cons_of_mem _ hm))
theorem SpillEnv.scrubWalk_get (env : SpillEnv) (r : VReg) :
    env.scrubWalk.get r = if (env.get r).isWalk then .unknown else env.get r := by
  have go : ∀ xs : List (VReg × SpillVal),
      SpillEnv.getList (xs.map fun p => (p.1, if p.2.isWalk then .unknown else p.2)) r =
        if (SpillEnv.getList xs r).isWalk then .unknown else SpillEnv.getList xs r := by
    intro xs
    induction xs with
    | nil => rfl
    | cons kv rest ih =>
      simp only [List.map_cons, SpillEnv.getList]
      by_cases hEq : (kv.1 == r) = true
      · simp [hEq]
      · simp [hEq, ih]
  exact go env.entries
theorem SpillEnv.hasWalk_of_get_isWalk {env : SpillEnv} {r : VReg}
    (h : (env.get r).isWalk = true) : env.hasWalk = true := by
  by_cases hMem : ∃ v, (r, v) ∈ env.entries
  · rcases hMem with ⟨v, hv⟩
    exact List.any_eq_true.mpr ⟨(r, v), hv, h⟩
  · have hUnk : env.get r = .unknown := getList_none r env.entries (fun v hv => hMem ⟨v, hv⟩)
    rw [hUnk] at h
    exact Bool.noConfusion h
theorem SpillEnv.scrubWalk_hasWalk (env : SpillEnv) : env.scrubWalk.hasWalk = false := by
  cases h : env.scrubWalk.hasWalk
  · rfl
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    rw [env.scrubWalk_get p.1] at hp
    cases hw : (env.get p.1).isWalk
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hp
    · simp only [hw, ↓reduceIte] at hp
      exact Bool.noConfusion hp
theorem SpillEnv.hasWalk_set_false {env : SpillEnv} (hEnv : env.hasWalk = false)
    {d : VReg} {av : SpillVal} (hAv : av.isWalk = false) : (env.set d av).hasWalk = false := by
  cases h : (env.set d av).hasWalk
  · rfl
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    by_cases hpd : p.1 = d
    · subst hpd
      simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, hAv] at hp
    · have hGet : (env.set d av).get p.1 = env.get p.1 := by
        simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hpd)]
      rw [hGet] at hp
      exact absurd (SpillEnv.hasWalk_of_get_isWalk hp) (by simp [hEnv])
private theorem spillVal_le_walkIdxFree {ws : SpillWalkSpec} {sp frameLo : Int} {w : UInt64}
    {a b : SpillVal} (hLe : SpillVal.le a b = true) (hA : a.isWalkIdxFree = true)
    (hMod : a.ModelsWalk ws 0 sp frameLo w) : b.isWalkIdxFree = true := by
  by_cases hb : ∃ f r, b = .noFrame f r
  · obtain ⟨f, r, rfl⟩ := hb
    rfl
  replace hb : ∀ f r, b ≠ .noFrame f r := fun f r h => hb ⟨f, r, h⟩
  unfold SpillVal.le at hLe
  split at hLe
  · rename_i hT
    simp only [Bool.or_eq_true, beq_iff_eq] at hT
    rcases hT with (rfl | rfl) | rfl
    · exact False.elim hMod
    · rfl
    · exact hA
  · split at hLe
    case h_14 => exact absurd rfl (hb _ _)
    · rename_i k1 k2 _
      cases k1
      all_goals cases k2
      all_goals simp_all [WalkKind.le, SpillVal.isWalkIdxFree, SpillVal.isWalk, SpillVal.isWalkStep]
    · rename_i k1 o1 k2 o2 _
      simp only [Bool.and_eq_true, beq_iff_eq] at hLe
      cases k1
      all_goals cases k2
      all_goals simp_all [WalkKind.le, SpillVal.isWalkIdxFree, SpillVal.isWalk, SpillVal.isWalkStep]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [SpillVal.isWalkIdxFree, SpillVal.isWalk, SpillVal.isWalkStep] at hA
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · split at hLe
      all_goals try exact Bool.noConfusion hLe
      all_goals rename_i _ hbEq
      all_goals exact isWalkIdxFree_of_isWalk_false (isWalk_false_of_spillAddr_eq hbEq rfl)
private theorem stackSlotsLe_sound {ws : SpillWalkSpec} {sp frameLo : Int} {st : IRState}
    {a b : List (Int × SpillVal)} (hLe : stackSlotsLe a b = true)
    (hA : ∀ sl ∈ a, StackSlotModels sp frameLo ws st sl.1 sl.2) :
    ∀ sl ∈ b, StackSlotModels sp frameLo ws st sl.1 sl.2 := by
  intro sl hSl
  have hSlOk := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hLe sl hSl)
  obtain ⟨asl, hAslMem, hAsl⟩ := List.any_eq_true.mp hSlOk.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hAsl
  rcases hA asl hAslMem with ⟨hLo, hHi, hFree, hM⟩
  refine ⟨hAsl.1 ▸ hLo, hAsl.1 ▸ hHi, spillVal_le_walkIdxFree hAsl.2 hFree hM, ?_⟩
  rw [← hAsl.1]
  exact spillVal_le_sound_walk ws 0 sp frameLo asl.2 sl.2 _ hAsl.2 hM
private theorem boxSlotsLe_sound {ws : SpillWalkSpec} {sp frameLo : Int} {st : IRState}
    {a b : List (VReg × Int × SpillVal)} (hLe : boxSlotsLe a b = true)
    (hA : ∀ bs ∈ a, BoxSlotModels sp frameLo ws st bs.1 bs.2.1 bs.2.2) :
    ∀ bs ∈ b, BoxSlotModels sp frameLo ws st bs.1 bs.2.1 bs.2.2 := by
  intro bs hBs
  have hBsOk := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hLe bs hBs)
  obtain ⟨abs, hAbsMem, hAbs⟩ := List.any_eq_true.mp hBsOk.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hAbs
  rcases hA abs hAbsMem with ⟨hO, hLo, hSpB, hAccB, hFree, hM⟩
  refine ⟨hAbs.1.2 ▸ hO, hAbs.1.1 ▸ hAbs.1.2 ▸ hLo, hAbs.1.1 ▸ hAbs.1.2 ▸ hSpB,
    hAbs.1.1 ▸ hAbs.1.2 ▸ hAccB, spillVal_le_walkIdxFree hAbs.2 hFree hM, ?_⟩
  rw [← hAbs.1.1, ← hAbs.1.2]
  exact spillVal_le_sound_walk ws 0 sp frameLo abs.2.2 bs.2.2 _ hAbs.2 hM
private theorem stackSlotsLe_noCallerBox {a b : List (Int × SpillVal)}
    (hLe : stackSlotsLe a b = true) : ∀ sl ∈ b, sl.2.isCallerBox = false :=
  fun sl hSl => (Bool.not_eq_true' _).mp (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hLe sl hSl)).1
private theorem boxSlotsLe_noCallerBox {a b : List (VReg × Int × SpillVal)}
    (hLe : boxSlotsLe a b = true) : ∀ bs ∈ b, bs.2.2.isCallerBox = false :=
  fun bs hBs => (Bool.not_eq_true' _).mp (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hLe bs hBs)).1
theorem spillEnv_leWith_sound_walk (sp frameLo : Int) (valLe : SpillVal → SpillVal → Bool)
    (a b : SpillEnv) (st : IRState)
    (walk? : Option SpillWalkSpec := none) (accClean : Bool := true) (k? : Option Nat := none)
    (hValM : walk? = none → ∀ av bv w, valLe av bv = true → av.Models sp frameLo w → bv.Models sp frameLo w)
    (hValW : ∀ ws, walk? = some ws → ∀ k av bv w, valLe av bv = true → av.ModelsWalk ws k sp frameLo w →
      bv.ModelsWalk ws k sp frameLo w)
    (hLe : a.leWith valLe b = true) (hMod : SpillEnvModels sp frameLo a st walk? accClean k?) :
    SpillEnvModels sp frameLo b st walk? accClean k? := by
  simp only [SpillEnv.leWith_eq, Bool.and_eq_true] at hLe
  cases walk? with
  | none =>
    refine ⟨hMod.1, fun r => ?_⟩
    by_cases hMem : ∃ v, (r, v) ∈ b.entries
    · rcases hMem with ⟨v, hv⟩
      exact hValM rfl (a.get r) (b.get r) (st.vregs r)
        (List.all_eq_true.mp hLe.1.1.1 (r, v) hv) (hMod.2 r)
    · simp [SpillEnv.get, getList_none r b.entries (fun v hv => hMem ⟨v, hv⟩), SpillVal.Models, spillAddr]
  | some ws =>
    obtain ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hKEq, hk, hRegs⟩ := hMod
    refine ⟨hSp, hMem, ⟨?_, ?_, ?_⟩, k, hKEq, hk, fun r => ?_⟩
    · intro rel hRel
      have hImp := List.all_eq_true.mp hLe.1.1.2 rel hRel
      simp only [affRelImplied, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hImp
      rcases hImp with hIn | hConst
      · exact hAff rel hIn
      · cases rel with
        | lin _ _ _ _ | addEq _ _ _ | leReg _ _ | subEq _ _ _ => exact Bool.noConfusion hConst
        | ptrUpper r hi =>
          obtain ⟨rel2, hRel2Mem, hRel2Ok⟩ := List.any_eq_true.mp hConst
          cases rel2 with
          | ptrUpper r2 hi2 =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hRel2Ok
            have h0 := hAff (.ptrUpper r2 hi2) hRel2Mem
            simp only [AffRel.Models, hRel2Ok.1] at h0 ⊢
            omega
          | _ => exact Bool.noConfusion hRel2Ok
        | accSpan b o? m pad =>
          obtain ⟨rel2, hRel2Mem, hRel2Ok⟩ := List.any_eq_true.mp hConst
          cases rel2 with
          | accSpan b2 o2? m2 pad2 =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hRel2Ok
            obtain ⟨⟨⟨rfl, rfl⟩, hPad⟩, hO⟩ := hRel2Ok
            have h0 := hAff (.accSpan b2 o2? m2 pad2) hRel2Mem
            simp only [AffRel.Models] at h0 ⊢
            rcases hO with rfl | hNC
            · exact ⟨h0.1, by omega⟩
            · cases o2? with
              | some _ => cases hNC
              | none =>
                cases o? with
                | none => cases hNC
                | some o =>
                  cases hGO : a.get o with
                  | const c =>
                    simp only [hGO, decide_eq_true_eq] at hNC
                    have hMo := hRegs o
                    rw [hGO] at hMo
                    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hMo
                    simp only [Option.elim, hMo] at h0 ⊢
                    omega
                  | _ => simp [hGO] at hNC
          | _ => exact Bool.noConfusion hRel2Ok
        | sum r1 r2 sc tot =>
          dsimp only at hConst
          cases h1 : a.get r1
          all_goals cases h2 : a.get r2
          all_goals simp only [h1, h2] at hConst
          all_goals try exact Bool.noConfusion hConst
          all_goals have hm1 := hRegs r1
          all_goals have hm2 := hRegs r2
          all_goals rw [h1] at hm1
          all_goals rw [h2] at hm2
          all_goals simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hm1 hm2
          · simp only [AffRel.Models, hm1, hm2]
            exact of_decide_eq_true hConst
          · rename_i c1 l2 r2Hi
            have ⟨h0, hSum⟩ := of_decide_eq_true hConst
            simp only [AffRel.Models, hm1]
            have hLe2 : (st.vregs r2).toNat ≤ r2Hi.toNat := by omega
            exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right sc hLe2) _) hSum
          · rename_i l1 h1Hi l2 h2Hi
            simp only [AffRel.Models]
            have hLe1 : (st.vregs r1).toNat ≤ h1Hi.toNat := by omega
            have hLe2 : (st.vregs r2).toNat ≤ h2Hi.toNat := by omega
            exact Nat.le_trans (Nat.add_le_add hLe1 (Nat.mul_le_mul_right sc hLe2)) (of_decide_eq_true hConst)
    · exact stackSlotsLe_sound hLe.1.2 hSlots
    · exact boxSlotsLe_sound hLe.2 hBoxes
    · by_cases hMemB : ∃ v, (r, v) ∈ b.entries
      · rcases hMemB with ⟨v, hv⟩
        exact hValW ws rfl k (a.get r) (b.get r) (st.vregs r)
          (List.all_eq_true.mp hLe.1.1.1 (r, v) hv) (hRegs r)
      · simp [SpillEnv.get, getList_none r b.entries (fun v hv => hMemB ⟨v, hv⟩),
          SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
theorem spillEnv_le_sound_walk (sp frameLo : Int) (a b : SpillEnv) (st : IRState)
    (walk? : Option SpillWalkSpec := none) (accClean : Bool := true) (k? : Option Nat := none)
    (hLe : a.le b = true) (hMod : SpillEnvModels sp frameLo a st walk? accClean k?) :
    SpillEnvModels sp frameLo b st walk? accClean k? :=
  spillEnv_leWith_sound_walk sp frameLo SpillVal.le a b st walk? accClean k?
    (fun _ => spillVal_le_sound sp frameLo) (fun ws _ k => spillVal_le_sound_walk ws k sp frameLo) hLe hMod
theorem spillEnvModels_scrubWalk (sp frameLo : Int) (env : SpillEnv) (st st' : IRState)
    (dst? : Option VReg) (walk? : Option SpillWalkSpec := none) (accClean : Bool := true)
    (k? : Option Nat := none)
    (hSp : st'.stackPtr = st.stackPtr)
    (hRegsEq : ∀ r, dst? ≠ some r → st'.vregs r = st.vregs r)
    (hMod : SpillEnvModels sp frameLo env st walk? accClean k?) :
    SpillEnvModels sp frameLo
      (let base := match dst? with | some d => env.set d .unknown | none => env
       ⟨base.entries, base.affRels, [], []⟩) st' walk?
      (if walk?.isSome then false else accClean) k? := by
  let baseEnv := match dst? with | some d => env.set d .unknown | none => env
  have hBaseGet : ∀ r, (dst? ≠ some r → baseEnv.get r = env.get r) ∧
      (dst? = some r → baseEnv.get r = .unknown) := fun r => by
    cases dst? with
    | none => exact ⟨fun _ => rfl, fun h => by cases h⟩
    | some d =>
      constructor
      · intro hNe
        have hrd : d ≠ r := fun h => hNe (congrArg some h)
        simp [baseEnv, SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne hrd]
      · intro hEq
        cases hEq
        simp [baseEnv, SpillEnv.set, SpillEnv.get, SpillEnv.getList]
  cases walk? with
  | none =>
    refine ⟨hSp ▸ hMod.1, fun r => ?_⟩
    by_cases hd : dst? = some r
    · change baseEnv.get r |>.Models sp frameLo (st'.vregs r)
      rw [(hBaseGet r).2 hd]
      exact trivial
    · change baseEnv.get r |>.Models sp frameLo (st'.vregs r)
      rw [(hBaseGet r).1 hd, hRegsEq r hd]
      exact hMod.2 r
  | some ws =>
    obtain ⟨hSp0, _, ⟨hAff, _, _⟩, k, hKEq, hk, hRegs⟩ := hMod
    refine ⟨hSp ▸ hSp0, fun hF => Bool.noConfusion hF, ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      k, hKEq, hk, fun r => ?_⟩
    · intro rel hRel
      cases dst? with
      | none =>
        exact affRel_models_of_vregs_eq (fun r _ => hRegsEq r (by simp)) (hAff rel hRel)
      | some d =>
        simp only [SpillEnv.set, List.mem_filter, Bool.not_eq_true'] at hRel
        exact affRel_models_of_vregs_eq (fun r hr =>
          hRegsEq r (fun hEq => by
            have hdr : r = d := (Option.some.inj hEq).symm
            subst hdr
            rw [hRel.2] at hr
            exact Bool.noConfusion hr)) (hAff rel hRel.1)
    · by_cases hd : dst? = some r
      · change (baseEnv.get r).ModelsWalk ws k sp frameLo (st'.vregs r)
        rw [(hBaseGet r).2 hd]
        exact trivial
      · change (baseEnv.get r).ModelsWalk ws k sp frameLo (st'.vregs r)
        rw [(hBaseGet r).1 hd, hRegsEq r hd]
        exact hRegs r
theorem spillEnv_le_sound (sp frameLo : Int) (a b : SpillEnv) (st : IRState)
    (hLe : a.le b = true) (hMod : SpillEnvModels sp frameLo a st) : SpillEnvModels sp frameLo b st :=
  spillEnv_le_sound_walk sp frameLo a b st none true none hLe hMod
/-! ## 2. Join Soundness (`spillJoin_sound`) -/
def spillValJoin (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  match spillAddr a, spillAddr b with
  | .numAccs l h, .numAccs x y => .numAccs (min l x) (max h y)
  | .inputPtr l h, .inputPtr x y => if !widen || l == h then .inputPtr (min l x) (max h y)
      else if l ≤ x && y ≤ h then .inputPtr l h else .unknown
  | .stackPtr bl bh l h, .stackPtr cl ch x y => if bl == cl && bh == ch && bl ≤ min l x && max h y ≤ bh then
      .stackPtr bl bh (min l x) (max h y) else .unknown
  | .regionPtr bl bh l h, .regionPtr cl ch x y => if bl == cl && bh == ch && bl ≤ min l x && max h y ≤ bh then
      .regionPtr bl bh (min l x) (max h y) else .unknown
  | .purePtrBox m, .purePtrBox n => .purePtrBox (min m n)
  | .callerBox c1 m z1, .callerBox c2 n z2 => .callerBox (c1 && c2) (min m n) (z1.join z2)
  | .const _, .const _ | .range .., .const _ | .const _, .range .. | .range .., .range .. =>
      .range (if widen && (spillRange b).1 < (spillRange a).1 then 0 else min (spillRange a).1 (spillRange b).1)
        (if widen && (spillRange b).2 > (spillRange a).2 then 2 ^ 64 - 1 else max (spillRange a).2 (spillRange b).2)
  | _, _ => .unknown
def SpillEnv.join (a b : SpillEnv) (widen : Bool := false) : SpillEnv :=
  { entries := a.entries.map (fun p => (p.1, spillValJoin (a.get p.1) (b.get p.1) widen)) }
private theorem boxZone_join_belowAcc {z1 z2 : BoxZone} (h : z1.join z2 = .belowAcc) :
    z1 = .belowAcc ∧ z2 = .belowAcc := by
  cases z1
  all_goals cases z2
  all_goals simp [BoxZone.join] at h
  exact ⟨rfl, rfl⟩
theorem spillVal_join_sound (sp frameLo : Int) (a b : SpillVal) (w : UInt64) (widen : Bool := false)
    (hBranch : a.Models sp frameLo w ∨ b.Models sp frameLo w) : (spillValJoin a b widen).Models sp frameLo w := by
  have _ := w.toNat_lt
  unfold spillValJoin
  split
  · rename_i hB
    rw [beq_iff_eq.mp hB] at hBranch
    exact hBranch.elim False.elim id
  · split
    · rename_i hT
      simp only [Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with rfl | rfl
      · exact hBranch.elim id False.elim
      · exact hBranch.elim id id
    · split
      all_goals try exact trivial
      all_goals rename_i ha hb
      all_goals try (split
                     all_goals try exact trivial
                     all_goals try split
                     all_goals try exact trivial)
      all_goals try (simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
                     try rcases ‹(_ ∧ _) ∧ _› with ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩
                     unfold SpillVal.Models at hBranch ⊢
                     rw [ha, hb] at hBranch
                     simp only [spillAddr] at hBranch ⊢
                     first
                     | omega
                     | exact ⟨by omega, by omega, by omega, fun hZ => by
                         obtain ⟨hB1, hB2⟩ := boxZone_join_belowAcc hZ
                         rcases hBranch with hL | hR
                         · have := hL.2.2.2 hB1
                           omega
                         · have := hR.2.2.2 hB2
                           omega⟩)
      all_goals (rcases hBranch with hMod | hMod
                 all_goals have _ := spillRange_models sp frameLo _ w hMod
                 all_goals simp only [SpillVal.Models, spillAddr]
                 all_goals try split
                 all_goals try split
                 all_goals omega)
private theorem getList_map_or (f : VReg → SpillVal) (r : VReg) :
    ∀ xs : List (VReg × SpillVal), SpillEnv.getList (xs.map fun p => (p.1, f p.1)) r = f r ∨
      SpillEnv.getList (xs.map fun p => (p.1, f p.1)) r = .unknown
  | [] => Or.inr rfl
  | (k, _) :: rest => by
    simp only [List.map_cons, SpillEnv.getList]
    by_cases hkr : k = r
    · exact Or.inl (by simp [hkr])
    · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte]
      exact getList_map_or f r rest
/-- Pointwise join soundness lifted to `SpillEnv`: both left and right branches model `a.join b`. -/
theorem spillJoin_sound (sp frameLo : Int) (a b : SpillEnv) (st : IRState) (widen : Bool := false)
    (hBranch : SpillEnvModels sp frameLo a st ∨ SpillEnvModels sp frameLo b st) :
    SpillEnvModels sp frameLo (a.join b widen) st := by
  refine ⟨hBranch.elim And.left And.left, fun r => ?_⟩
  rcases getList_map_or (fun k => spillValJoin (a.get k) (b.get k) widen) r a.entries with hEq | hUnk
  · rw [SpillEnv.get, SpillEnv.join, hEq]
    exact spillVal_join_sound sp frameLo (a.get r) (b.get r) (st.vregs r) widen (hBranch.imp (·.2 r) (·.2 r))
  · rw [SpillEnv.get, SpillEnv.join, hUnk]
    exact trivial
/-! ## 3. Statement Transfer and Write Safety (`checkSpillStmt`, `spillTransfer_sound`) -/
private theorem toNat_add_signExt16 (w : UInt64) (off : Int16)
    (hLo : 0 ≤ (w.toNat : Int) + off.toInt) (hHi : (w.toNat : Int) + off.toInt < 2 ^ 64) :
    ((w + signExt16 off).toNat : Int) = (w.toNat : Int) + off.toInt := by
  have hExt : (signExt16 off).toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt16, Int64.ofInt, UInt64.toNat]
  have ⟨_, _⟩ := And.intro off.le_toInt off.toInt_lt
  rw [UInt64.toNat_add, hExt]
  by_cases hN : 0 ≤ off.toInt
  · rw [Int.emod_eq_of_lt hN (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hM : off.toInt % (2 ^ 64 : Int) = 2 ^ 64 + off.toInt := by
      rw [← Int.add_emod_right off.toInt (2 ^ 64), Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hS : w.toNat + ((2 ^ 64 : Int) + off.toInt).toNat = 2 ^ 64 + ((w.toNat : Int) + off.toInt).toNat := by omega
    rw [hM, hS, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
def spillShiftAddrRangeCore (spLo spHi : Int) (p : SpillVal) (off : Int16) : SpillVal :=
  match p with
  | .accWalk false kind =>
    let d := off.toInt
    if 0 ≤ d && d < kind.maxOff then .accWalkOff kind d else .unknown
  | .accWalkOff kind baseOff =>
    let d := baseOff + off.toInt
    if 0 ≤ off.toInt && 0 ≤ baseOff && d < kind.maxOff then .accWalkOff kind d else .unknown
  | _ => match spillAddr p with
    | .inputPtr l h => if 0 ≤ 0x400000000 + l + off.toInt && 0x400000000 + h + off.toInt < 2 ^ 64 then
        .inputPtr (l + off.toInt) (h + off.toInt) else .unknown
    | .stackPtr bl bh l h => if bl ≤ l + off.toInt && h + off.toInt ≤ bh && 0 ≤ spLo + l + off.toInt &&
        spHi + h + off.toInt < 2 ^ 64 then .stackPtr bl bh (l + off.toInt) (h + off.toInt) else .unknown
    | .regionPtr bl bh l h => if bl ≤ l + off.toInt && h + off.toInt ≤ bh && 0 ≤ 0x200001000 + l + off.toInt &&
        0x200001000 + h + off.toInt < 2 ^ 64 then .regionPtr bl bh (l + off.toInt) (h + off.toInt) else .unknown
    | .callerBox clean n ba => if 0 ≤ off.toInt && off.toInt < (n : Int) then
        .callerBox clean (n - off.toInt.toNat) ba else .unknown
    | _ => .unknown

def spillShiftAddrRange (spLo spHi : Int) (p : SpillVal) (off : Int16) : SpillVal :=
  match spillShiftAddrRangeCore spLo spHi p off with
  | .unknown => match asNoFrame p with
    | some (f, r) =>
        if 0 ≤ off.toInt && off.toInt.toNat ≤ r then .noFrame f (r - off.toInt.toNat) else .unknown
    | none => .unknown
  | v => v
def spillShiftAddr (sp : Int) (p : SpillVal) (off : Int16) : SpillVal := spillShiftAddrRange sp sp p off

private theorem signExt16_of_nonneg (off : Int16) (h : 0 ≤ off.toInt) :
    signExt16 off = UInt64.ofNat off.toInt.toNat := by
  apply UInt64.toNat_inj.mp
  have := toNat_add_signExt16 0 off (by simpa using h) (by have := off.toInt_lt; simp; omega)
  have h2 := off.toInt_lt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp at this
  omega
private theorem accRead_shift_models {sp frameLo : Int} {rem : Nat} {baseOff : Int} {w : UInt64}
    {off : Int16} (hBase : 0 ≤ baseOff) (hBaseHi : baseOff ≤ (rem : Int))
    (hLo : 0x400000000 ≤ w.toNat) (hHi : w.toNat + (rem - baseOff.toNat) < 2 ^ 64)
    (hOff0 : 0 ≤ off.toInt) (hOffHi : baseOff + off.toInt < (rem : Int)) :
    (SpillVal.accWalkOff (.accRead rem) (baseOff + off.toInt)).Models sp frameLo
      (w + signExt16 off) := by
  have hSE := toNat_add_signExt16 w off (by omega) (by omega)
  simp only [SpillVal.Models, spillAddr]
  omega
theorem spillShiftAddrRangeCore_sound (sp spLo spHi frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo w) :
    (spillShiftAddrRangeCore spLo spHi p off).Models sp frameLo (w + signExt16 off) := by
  cases p with
  | accWalk next kind =>
    cases next with
    | false =>
      cases kind with
      | accRead rem =>
        simp only [SpillVal.Models, spillAddr] at hMod
        dsimp only [spillShiftAddrRangeCore]
        split
        · rename_i hOk
          simp only [Bool.and_eq_true, WalkKind.maxOff] at hOk
          have hOff0 := of_decide_eq_true hOk.1
          have hOffHi := of_decide_eq_true hOk.2
          simpa using accRead_shift_models (sp := sp) (frameLo := frameLo) (baseOff := 0) (off := off)
            (Int.le_refl _) (Int.natCast_nonneg rem) hMod.1 (by simpa using hMod.2) hOff0 (by omega)
        · exact trivial
      | _ => exact False.elim hMod
    | true => exact False.elim hMod
  | accWalkOff kind baseOff =>
    cases kind with
    | accRead rem =>
      simp only [SpillVal.Models, spillAddr] at hMod
      dsimp only [spillShiftAddrRangeCore]
      split
      · rename_i hOk
        simp only [Bool.and_eq_true, WalkKind.maxOff] at hOk
        exact accRead_shift_models (sp := sp) (frameLo := frameLo) hMod.1 (Int.le_of_lt hMod.2.1)
          hMod.2.2.1 hMod.2.2.2 (of_decide_eq_true hOk.1.1) (of_decide_eq_true hOk.2)
      · exact trivial
    | _ => exact False.elim hMod
  | _ =>
    dsimp only [spillShiftAddrRangeCore]
    unfold SpillVal.Models at hMod
    split
    all_goals try exact trivial
    all_goals rename_i hp
    all_goals rw [hp] at hMod
    all_goals split
    all_goals try exact trivial
    all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    all_goals have _ := toNat_add_signExt16 w off (by omega) (by omega)
    all_goals simp only [SpillVal.Models, spillAddr]
    all_goals try omega
    all_goals exact ⟨by omega, by omega, by omega, fun hBa => by
      have := hMod.2.2.2 hBa
      omega⟩

theorem spillShiftAddrRange_sound (sp spLo spHi frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo w) :
    (spillShiftAddrRange spLo spHi p off).Models sp frameLo (w + signExt16 off) := by
  have hCore := spillShiftAddrRangeCore_sound sp spLo spHi frameLo p w off hLo hHi hMod
  unfold spillShiftAddrRange
  split
  case h_2 => exact hCore
  split
  case h_2 => exact trivial
  rename_i f r hA
  split
  case isFalse => exact trivial
  rename_i hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  rw [signExt16_of_nonneg off hC.1]
  exact SpillSafeProofs.noFrame_add sp frameLo w f r _ hC.2 (SpillSafeProofs.asNoFrame_models sp frameLo p w f r hA hMod)
private theorem spillShiftAddrRangeCore_isWalk (spLo spHi : Int) (p : SpillVal) (off : Int16)
    (hw : p.isWalk = false) : (spillShiftAddrRangeCore spLo spHi p off).isWalk = false := by
  cases p
  case callerBox cl n z =>
    cases z
    all_goals simp only [SpillVal.isWalk, SpillVal.isWalkStep, Bool.false_or] at hw
    all_goals try exact Bool.noConfusion hw
    all_goals dsimp only [spillShiftAddrRangeCore, spillAddr]
    all_goals split
    all_goals rfl
  all_goals simp only [SpillVal.isWalk, SpillVal.isWalkStep, Bool.true_or] at hw
  all_goals try exact Bool.noConfusion hw
  all_goals dsimp only [spillShiftAddrRangeCore, spillAddr]
  all_goals try split
  all_goals rfl

private theorem spillShiftAddrRange_isWalk (spLo spHi : Int) (p : SpillVal) (off : Int16)
    (hw : p.isWalk = false) : (spillShiftAddrRange spLo spHi p off).isWalk = false := by
  have hCore := spillShiftAddrRangeCore_isWalk spLo spHi p off hw
  unfold spillShiftAddrRange
  split
  case h_2 => exact hCore
  split
  case h_2 => rfl
  split
  all_goals rfl
private theorem accWalk_add_signExt16 {ws : SpillWalkSpec} {k : Nat} {kind : WalkKind}
    {off : Int16} {n : Nat} (hn : 0 < n) (hSat : kind.Satisfies ws k)
    (h0 : 0 ≤ off.toInt) (hHi : off.toInt + (n : Int) ≤ kind.maxOff)
    (hNotPI : kind ≠ .progId) (hNotIx : ∀ r, kind ≠ .ixSpan r) (hNotAR : ∀ r, kind ≠ .accRead r)
    (hNotSA : ∀ nd, kind ≠ .someAcc nd) (hNotNDO : ∀ i, kind ≠ .nonDupOr i) :
    let base := accPtr ACC_MEM_LO ws.accs k
    (base + signExt16 off).toNat + n < 2 ^ 64 ∧ 0x400000000 ≤ (base + signExt16 off).toNat ∧
    base + signExt16 off = base + UInt64.ofNat off.toInt.toNat := by
  have h0Lim : (0 : Int) < kind.maxOff := by
    cases kind
    case ixSpan r => exact absurd rfl (hNotIx r)
    case accRead r => exact absurd rfl (hNotAR r)
    all_goals simp only [WalkKind.maxOff]
    all_goals try split
    all_goals omega
  have hBd := accWalkOff_bounds (ws := ws) (k := k) (sp := 0) (frameLo := 0) (kind := kind)
    (off := 0) (w := accPtr ACC_MEM_LO ws.accs k) (n := off.toInt.toNat + n) (by omega)
    (by
      cases kind
      all_goals simp only [SpillVal.ModelsWalk]
      · exact ⟨hSat, Int.le_refl _, h0Lim, by simp⟩
      · exact ⟨hSat, Int.le_refl _, h0Lim, by simp⟩
      · exact ⟨hSat, Int.le_refl _, h0Lim, by simp⟩
      · exact ⟨hSat, Int.le_refl _, h0Lim, by simp⟩
      · exact ⟨Int.le_refl _, by omega, by
          rw [hSat]
          simp⟩
      · exact ⟨hSat.2, Int.le_refl _, by omega, by
          rw [hSat.1]
          simp⟩
      · exact ⟨hSat.2.1, hSat.2.2.1, hSat.2.2.2, Int.le_refl _, h0Lim, by
          rw [hSat.1]
          simp⟩
      · exact absurd rfl (hNotSA _)
      · exact absurd rfl (hNotNDO _)
      · exact absurd rfl hNotPI
      · exact absurd rfl (hNotIx _)
      · exact absurd rfl (hNotAR _)) ⟨Int.le_refl _, by omega⟩
  have hOffNat : (off.toInt.toNat : Int) = off.toInt := Int.toNat_of_nonneg h0
  have hSE : ((accPtr ACC_MEM_LO ws.accs k + signExt16 off).toNat : Int) =
      ((accPtr ACC_MEM_LO ws.accs k).toNat : Int) + off.toInt :=
    toNat_add_signExt16 _ off (by omega) (by omega)
  have hOfN : (accPtr ACC_MEM_LO ws.accs k + UInt64.ofNat off.toInt.toNat).toNat =
      (accPtr ACC_MEM_LO ws.accs k).toNat + off.toInt.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show off.toInt.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, UInt64.toNat_inj.mp (by omega)⟩

private theorem u64_add_signExt16_eq_ofNat {w : UInt64} {off : Int16}
    (h0 : 0 ≤ off.toInt) (hNW : (w.toNat : Int) + off.toInt < 2 ^ 64) :
    w + signExt16 off = w + UInt64.ofNat off.toInt.toNat := by
  have hSE := toNat_add_signExt16 w off (by omega) (by omega)
  have hOfN : (w + UInt64.ofNat off.toInt.toNat).toNat = w.toNat + off.toInt.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show off.toInt.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  exact UInt64.toNat_inj.mp (by omega)

private theorem accWalkOff_add_ofNat_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {kind : WalkKind} {baseOff : Int} {w : UInt64} {c : Nat}
    (hMod : (SpillVal.accWalkOff kind baseOff).ModelsWalk ws k sp frameLo w)
    (hB0 : 0 ≤ baseOff) (hHi : baseOff + (c : Int) < kind.maxOff) :
    (SpillVal.accWalkOff kind (baseOff + c)).ModelsWalk ws k sp frameLo (w + UInt64.ofNat c) := by
  have hToNat : (baseOff + (c : Int)).toNat = baseOff.toNat + c := by omega
  have hAddU : UInt64.ofNat baseOff.toNat + UInt64.ofNat c = UInt64.ofNat (baseOff + c).toNat := by
    rw [hToNat, UInt64.ofNat_add]
  cases kind with
  | atEnd =>
    rcases hMod with ⟨_, _, rfl⟩
    exact ⟨by omega, hHi, by rw [UInt64.add_assoc, hAddU]⟩
  | atEndIx m =>
    rcases hMod with ⟨hm, _, _, rfl⟩
    exact ⟨hm, by omega, hHi, by rw [UInt64.add_assoc, hAddU]⟩
  | fixed idx m nd =>
    rcases hMod with ⟨hIdx, hm, hNd, _, _, rfl⟩
    exact ⟨hIdx, hm, hNd, by omega, hHi, by rw [UInt64.add_assoc, hAddU]⟩
  | someAcc nd =>
    rcases hMod with ⟨_, _, idx, hk, hNd, rfl⟩
    exact ⟨by omega, hHi, idx, hk, hNd, by rw [UInt64.add_assoc, hAddU]⟩
  | nonDupOr idx =>
    simp only [WalkKind.maxOff] at hHi
    rcases hMod with ⟨_, _, ⟨j, hj, hNd, rfl⟩ | ⟨hIdx, rfl⟩⟩
    · exact ⟨by omega, hHi, Or.inl ⟨j, hj, hNd, by rw [UInt64.add_assoc, hAddU]⟩⟩
    · exact ⟨by omega, hHi, Or.inr ⟨hIdx, by rw [UInt64.add_assoc, hAddU]⟩⟩
  | progId =>
    rcases hMod with ⟨_, _, rfl⟩
    exact ⟨by omega, hHi, by rw [UInt64.add_assoc, hAddU]⟩
  | ixSpan rem =>
    rcases hMod with ⟨_, _, tOff, hTot, rfl⟩
    refine ⟨by omega, hHi, tOff + c, ?_, by rw [UInt64.add_assoc, UInt64.ofNat_add]⟩
    simp only [WalkKind.maxOff] at hHi
    omega
  | accRead rem =>
    rcases hMod with ⟨_, _, hLo, hHiW⟩
    simp only [WalkKind.maxOff] at hHi
    have hAdd : (w + UInt64.ofNat c).toNat = w.toNat + c := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, hHi, by omega, by omega⟩
  | any | inBounds | nonDup | dup =>
    rcases hMod with ⟨hSat, _, _, rfl⟩
    exact ⟨hSat, by omega, hHi, by rw [UInt64.add_assoc, hAddU]⟩

theorem spillShiftAddrRangeCore_sound_walk (ws : SpillWalkSpec) (k : Nat)
    (sp spLo spHi frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : p.ModelsWalk ws k sp frameLo w) :
    (spillShiftAddrRangeCore spLo spHi p off).ModelsWalk ws k sp frameLo (w + signExt16 off) := by
  cases p
  case accWalk next kind =>
    cases next
    · by_cases hOk : (0 ≤ off.toInt && off.toInt < kind.maxOff) = true
      · simp only [spillShiftAddrRangeCore, hOk, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
        have hOff1 : off.toInt + ((1 : Nat) : Int) ≤ kind.maxOff := by omega
        cases kind with
        | atEnd =>
          exact ⟨hOk.1, hOk.2,
            hMod.symm ▸ (accWalk_add_signExt16 (k := ws.accs.length) (kind := .atEnd)
              (by decide) rfl hOk.1 hOff1 (fun h => WalkKind.noConfusion h)
              (fun _ h => WalkKind.noConfusion h) (fun _ h => WalkKind.noConfusion h)
              (fun _ h => WalkKind.noConfusion h) (fun _ h => WalkKind.noConfusion h)).2.2⟩
        | atEndIx m =>
          rcases hMod with ⟨hm, rfl⟩
          exact ⟨hm, hOk.1, hOk.2,
            (accWalk_add_signExt16 (k := ws.accs.length) (kind := .atEndIx m)
              (by decide) ⟨rfl, hm⟩ hOk.1 hOff1 (fun h => WalkKind.noConfusion h)
              (fun _ h => WalkKind.noConfusion h) (fun _ h => WalkKind.noConfusion h)
              (fun _ h => WalkKind.noConfusion h) (fun _ h => WalkKind.noConfusion h)).2.2⟩
        | fixed idx m nd =>
          rcases hMod with ⟨hIdx, hm, hNd, rfl⟩
          exact ⟨hIdx, hm, hNd, hOk.1, hOk.2,
            (accWalk_add_signExt16 (k := idx) (kind := .fixed idx m nd)
              (by decide) ⟨rfl, hIdx, hm, hNd⟩ hOk.1 hOff1 (fun h => WalkKind.noConfusion h)
              (fun _ h => WalkKind.noConfusion h) (fun _ h => WalkKind.noConfusion h)
              (fun _ h => WalkKind.noConfusion h) (fun _ h => WalkKind.noConfusion h)).2.2⟩
        | someAcc nd =>
          rcases hMod with ⟨idx, hk, hNd, rfl⟩
          have hPos : (0 : Int) < WalkKind.maxOff (.someAcc nd) := by
            cases nd
            all_goals simp [WalkKind.maxOff]
          have hBd := accWalkOff_bounds (ws := ws) (k := k) (sp := sp) (frameLo := frameLo)
            (kind := .someAcc nd) (off := 0) (w := accPtr ACC_MEM_LO ws.accs idx)
            (n := off.toInt.toNat + 1) (by omega)
            ⟨Int.le_refl _, hPos, idx, hk, hNd, by simp⟩ ⟨Int.le_refl _, by omega⟩
          exact ⟨hOk.1, hOk.2, idx, hk, hNd, u64_add_signExt16_eq_ofNat hOk.1 (by omega)⟩
        | nonDupOr idx =>
          simp only [WalkKind.maxOff] at hOk
          have hBd := accWalk_accRead_of_kind (r := off.toInt.toNat + 1) hMod (by
            simp only [WalkKind.maxOff]
            omega)
          rcases hMod with ⟨j, hj, hNd, rfl⟩ | ⟨hIdx, rfl⟩
          · exact ⟨hOk.1, hOk.2, Or.inl ⟨j, hj, hNd, u64_add_signExt16_eq_ofNat hOk.1 (by omega)⟩⟩
          · exact ⟨hOk.1, hOk.2, Or.inr ⟨hIdx, u64_add_signExt16_eq_ofNat hOk.1 (by omega)⟩⟩
        | progId =>
          rcases hMod with rfl
          have hBd := accWalkOff_bounds (ws := ws) (k := k) (sp := sp) (frameLo := frameLo)
            (kind := .progId) (off := 0)
            (w := accPtr ACC_MEM_LO ws.accs ws.accs.length + 8 + ws.ixLen)
            (n := off.toInt.toNat + 1) (by omega)
            ⟨Int.le_refl _, by omega, by simp⟩ ⟨Int.le_refl _, by
              simp only [WalkKind.maxOff] at hOk ⊢
              omega⟩
          exact ⟨hOk.1, hOk.2, u64_add_signExt16_eq_ofNat hOk.1 (by omega)⟩
        | ixSpan rem =>
          rcases hMod with ⟨bOff, hbOff, rfl⟩
          have hBd := accWalkOff_bounds (ws := ws) (k := k) (sp := sp) (frameLo := frameLo)
            (kind := .ixSpan rem) (off := 0) (n := off.toInt.toNat + 1) (by omega)
            ⟨Int.le_refl _, by
              simp only [WalkKind.maxOff] at hOk
              omega, bOff, by omega, rfl⟩ ⟨Int.le_refl _, by
              simp only [WalkKind.maxOff] at hOk ⊢
              omega⟩
          refine ⟨hOk.1, hOk.2, bOff + off.toInt.toNat, ?_, ?_⟩
          · simp only [WalkKind.maxOff] at hOk
            omega
          · rw [u64_add_signExt16_eq_ofNat hOk.1 (by omega), UInt64.add_assoc, UInt64.ofNat_add]
        | accRead rem =>
          rcases hMod with ⟨hLo, hHiW⟩
          simp only [WalkKind.maxOff] at hOk
          have hAdd : (w + signExt16 off).toNat = w.toNat + off.toInt.toNat := by
            have hSE := toNat_add_signExt16 w off (by omega) (by omega)
            omega
          exact ⟨hOk.1, hOk.2, by omega, by omega⟩
        | any | inBounds | nonDup | dup =>
          rcases hMod with ⟨hSat, rfl⟩
          exact ⟨hSat, hOk.1, hOk.2,
            (accWalk_add_signExt16 (by decide) hSat hOk.1 hOff1 (fun h => WalkKind.noConfusion h)
              (fun _ h => WalkKind.noConfusion h) (fun _ h => WalkKind.noConfusion h)
              (fun _ h => WalkKind.noConfusion h) (fun _ h => WalkKind.noConfusion h)).2.2⟩
      · simp only [spillShiftAddrRangeCore, hOk, Bool.false_eq_true, ↓reduceIte]
        exact trivial
    · exact trivial
  case accWalkOff kind baseOff =>
    by_cases hOk : (0 ≤ off.toInt && 0 ≤ baseOff && baseOff + off.toInt < kind.maxOff) = true
    · simp only [spillShiftAddrRangeCore, hOk, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      have hBd := accWalkOff_bounds (ws := ws) (k := k) (sp := sp) (frameLo := frameLo)
        (kind := kind) (off := baseOff) (n := off.toInt.toNat + 1) (by omega) hMod
        ⟨hOk.1.2, by omega⟩
      rw [u64_add_signExt16_eq_ofNat hOk.1.1 (by omega)]
      have hRes := accWalkOff_add_ofNat_sound hMod hOk.1.2 (c := off.toInt.toNat) (by omega)
      have hEq : baseOff + (off.toInt.toNat : Int) = baseOff + off.toInt := by omega
      rwa [hEq] at hRes
    · simp only [spillShiftAddrRangeCore, hOk, Bool.false_eq_true, ↓reduceIte]
      exact trivial
  case callerBox cl n z =>
    cases z with
    | hdrSafe =>
      dsimp only [spillShiftAddrRangeCore, spillAddr]
      split
      · rename_i hOk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
        obtain ⟨hM, hHdr⟩ := hMod
        have hSM := spillShiftAddrRangeCore_sound sp spLo spHi frameLo (.callerBox cl n .hdrSafe) w off hLo hHi hM
        simp only [spillShiftAddrRangeCore, spillAddr, hOk.1, hOk.2, decide_true, Bool.and_true, ↓reduceIte] at hSM
        simp only [SpillVal.Models, spillAddr] at hM
        refine ⟨hSM, fun j hj => ?_⟩
        have hEq := u64_add_signExt16_eq_ofNat (w := w) hOk.1 (by omega)
        rw [hEq, UInt64.add_assoc, ← UInt64.ofNat_add]
        exact hHdr (off.toInt.toNat + j) (by omega)
      · exact trivial
    | any | belowAcc =>
      exact modelsWalk_of_models (spillShiftAddrRangeCore_isWalk spLo spHi _ off rfl)
        (spillShiftAddrRangeCore_sound sp spLo spHi frameLo _ w off hLo hHi hMod)
  case bot => exact False.elim hMod
  case accCount | accCountGe _ _ | accRem _ _ | accIxLen | acc0 _ | ixBound _ _ _ _ | accIdx _ _ _
    | accDupByte | accWalkDataLen | accWalkStride _ =>
    dsimp only [spillShiftAddrRangeCore, spillAddr]
    exact trivial
  all_goals
    exact modelsWalk_of_models (spillShiftAddrRangeCore_isWalk spLo spHi _ off rfl)
      (spillShiftAddrRangeCore_sound sp spLo spHi frameLo _ w off hLo hHi hMod)
theorem spillShiftAddrRange_sound_walk (ws : SpillWalkSpec) (k : Nat)
    (sp spLo spHi frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : p.ModelsWalk ws k sp frameLo w) :
    (spillShiftAddrRange spLo spHi p off).ModelsWalk ws k sp frameLo (w + signExt16 off) := by
  have hCore := spillShiftAddrRangeCore_sound_walk ws k sp spLo spHi frameLo p w off hLo hHi hMod
  unfold spillShiftAddrRange
  split
  case h_2 => exact hCore
  split
  case h_2 => exact trivial
  rename_i f r hA
  split
  case isFalse => exact trivial
  rename_i hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  rw [signExt16_of_nonneg off hC.1]
  exact SpillSafeProofs.noFrame_add sp frameLo w f r _ hC.2 (asNoFrame_modelsWalk hA hMod)
theorem spillShiftAddr_sound (sp frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hMod : p.Models sp frameLo w) : (spillShiftAddr sp p off).Models sp frameLo (w + signExt16 off) :=
  spillShiftAddrRange_sound sp sp sp frameLo p w off (Int.le_refl _) (Int.le_refl _) hMod
private theorem u64_lsh64_toNat_noWrap {w z : UInt64}
    (hz : z.toNat < 64) (hNW : w.toNat * 2 ^ z.toNat < 2 ^ 64) :
    (evalBinOp .lsh64 w z).toNat = w.toNat * 2 ^ z.toNat := by
  have hMod : (z &&& 63).toNat = z.toNat := by
    rw [UInt64.toNat_and]
    have h63 : (63 : UInt64).toNat = 2 ^ 6 - 1 := rfl
    rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hShift : (w <<< (z &&& 63)).toNat = (w.toNat <<< ((z &&& 63).toNat % 64)) % 2 ^ 64 := by
    simp [UInt64.toNat_shiftLeft]
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
  rw [hShift, hMod, Nat.mod_eq_of_lt hz, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hNW]
private theorem u64_add_neg_toNat {w c : UInt64}
    (hPos : 0 < 2 ^ 64 - c.toNat) (hGe : 2 ^ 64 - c.toNat ≤ w.toNat) :
    (w + c).toNat = w.toNat - (2 ^ 64 - c.toNat) := by
  have hw := w.toNat_lt
  have hc := c.toNat_lt
  have hSum : w.toNat + c.toNat = 2 ^ 64 + (w.toNat - (2 ^ 64 - c.toNat)) := by omega
  rw [UInt64.toNat_add, hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
private def spillBinTransferPure (op : BinOp) (a b : SpillVal) : SpillVal :=
  match op, spillAddr a, spillAddr b with
  | .add64, .inputPtr l h, .const c | .add64, .const c, .inputPtr l h =>
      if 0 ≤ 0x400000000 + l && 0x400000000 + h + c.toNat < 2 ^ 64 then
        .inputPtr (l + c.toNat) (h + c.toNat) else .unknown
  | .add64, .inputPtr l1 h1, .range l2 h2 | .add64, .range l2 h2, .inputPtr l1 h1 =>
      if 0 ≤ l2 && 0 ≤ 0x400000000 + l1 && 0x400000000 + h1 + h2 < 2 ^ 64 then
        .inputPtr (l1 + l2) (h1 + h2) else .unknown
  | .add64, .callerBox clean n z, .const c | .add64, .const c, .callerBox clean n z =>
      if z != .hdrSafe && c.toNat < n then .callerBox clean (n - c.toNat) z else .unknown
  | .add64, .callerBox clean n z, .range l h | .add64, .range l h, .callerBox clean n z =>
      if z != .hdrSafe && 0 ≤ l && l ≤ h && h < (n : Int) then .callerBox clean (n - h.toNat) z else .unknown
  | .add64, .range l1 h1, .range l2 h2 =>
      if 0 ≤ l1 && 0 ≤ l2 && h1 + h2 < 2 ^ 64 then .range (l1 + l2) (h1 + h2) else .unknown
  | .add64, .range l h, .const c | .add64, .const c, .range l h =>
      if 0 ≤ l && l ≤ h && h + c.toNat < 2 ^ 64 then .range (l + c.toNat) (h + c.toNat)
      else if 0 < 2 ^ 64 - c.toNat && (2 ^ 64 - c.toNat : Int) ≤ l && h < 2 ^ 64 then
        .range (l - (2 ^ 64 - c.toNat)) (h - (2 ^ 64 - c.toNat))
      else if 0 ≤ l && l ≤ h && 0 < 2 ^ 64 - c.toNat && (2 ^ 64 - c.toNat : Int) + h < 2 ^ 64 then
        let k := 2 ^ 64 - c.toNat
        .modRange k (if k ≤ h.toNat then h.toNat - k else 0)
      else .unknown
  | .add64, .modRange neg hi, .const c | .add64, .const c, .modRange neg hi =>
      if neg ≤ c.toNat && hi + c.toNat < 2 ^ 64 then .range (c.toNat - neg) (hi + c.toNat) else .unknown
  | .mul64, .modRange neg hi, .const c | .mul64, .const c, .modRange neg hi =>
      if neg * c.toNat + hi * c.toNat < 2 ^ 64 then .modRange (neg * c.toNat) (hi * c.toNat) else .unknown
  | .mod64, .unknown, .range l2 h2 | .mod64, .range _ _, .range l2 h2
  | .mod64, .modRange _ _, .range l2 h2 | .mod64, .const _, .range l2 h2 =>
      if 1 ≤ l2 && l2 ≤ h2 && h2 < 2 ^ 64 then .range 0 (h2 - 1) else .unknown
  | .sub64, .inputPtr l h, .const c => if (c.toNat : Int) ≤ 0x400000000 + l && 0x400000000 + h < 2 ^ 64 then
      .inputPtr (l - c.toNat) (h - c.toNat) else .unknown
  | .sub64, .range l h, .const c => if (c.toNat : Int) ≤ l && h < 2 ^ 64 then
      .range (l - c.toNat) (h - c.toNat) else .unknown
  | .mul64, .range l h, .const c | .mul64, .const c, .range l h =>
      if 0 ≤ l && l ≤ h && h * c.toNat < 2 ^ 64 then .range (l * c.toNat) (h * c.toNat) else .unknown
  | .lsh64, .range l h, .const c =>
      if 0 ≤ l && l ≤ h && c.toNat < 64 && h * (2 ^ c.toNat : Nat) < 2 ^ 64 then
        .range (l * (2 ^ c.toNat : Nat)) (h * (2 ^ c.toNat : Nat)) else .unknown
  | .and64, .range _ h, .const _ => .range 0 h
  -- A field or an element of an `alloc` buffer.
  | .add64, .regionPtr bl bh l h, .const c | .add64, .const c, .regionPtr bl bh l h =>
      if bl ≤ l && h + c.toNat < bh && 0 ≤ 0x200001000 + l && 0x200001000 + h + c.toNat < 2 ^ 64 then .regionPtr bl bh (l + c.toNat) (h + c.toNat) else .unknown
  | .add64, .regionPtr bl bh l h, .range x y | .add64, .range x y, .regionPtr bl bh l h =>
      if 0 ≤ x && x ≤ y && bl ≤ l && h + y < bh && 0 ≤ 0x200001000 + l && 0x200001000 + h + y < 2 ^ 64 then .regionPtr bl bh (l + x) (h + y) else .unknown
  | _, _, _ => .unknown
private theorem spillBinTransferPure_isWalk (op : BinOp) (a b : SpillVal) :
    (spillBinTransferPure op a b).isWalk = false := by
  dsimp only [spillBinTransferPure]
  split
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals try rfl
  all_goals rename_i hCond
  all_goals simp only [Bool.and_eq_true, bne_iff_ne] at hCond
  all_goals cases ‹BoxZone›
  all_goals first | rfl | exact absurd rfl hCond.1 | exact absurd rfl hCond.1.1.1
private theorem binOp_beq_eq {a b : BinOp} (h : (a == b) = true) : a = b := by
  cases a
  all_goals cases b
  all_goals first | rfl | exact Bool.noConfusion h
/-- The number that a count of the account walk is, for the rules that know numbers only. -/
def countRange : SpillVal → SpillVal
  | .accCountGe _ h | .accRem _ h | .accIdx (.up _ h) _ _ => .range 0 h
  | v => v
private theorem countRange_spillRange (v : SpillVal) : spillRange (countRange v) = spillRange v := by
  unfold countRange
  split
  all_goals rfl
private theorem countRange_callerBox {v : SpillVal} {clean : Bool} {n : Nat} {z : BoxZone}
    (h : countRange v = .callerBox clean n z) : v = .callerBox clean n z := by
  unfold countRange at h
  split at h
  all_goals first | exact SpillVal.noConfusion h | exact h
private theorem countRange_models {sp frameLo : Int} {v : SpillVal} {w : UInt64} (h : v.Models sp frameLo w) :
    (countRange v).Models sp frameLo w := by
  unfold countRange
  split
  all_goals first | exact False.elim h | exact h
private theorem countRange_modelsWalk {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {v : SpillVal} {w : UInt64}
    (h : v.ModelsWalk ws k sp frameLo w) : (countRange v).ModelsWalk ws k sp frameLo w := by
  have range := spillRange_modelsWalk sp frameLo v w h
  unfold countRange
  split
  all_goals first | exact range | exact h
def spillBinTransferCore (op : BinOp) (a b : SpillVal) : SpillVal :=
  match a, b with
  | .const x, .const y => (op.evalConst x y).map SpillVal.const |>.getD .unknown
  | .callerBox clean n .hdrSafe, .const c | .const c, .callerBox clean n .hdrSafe =>
      if op == .add64 && c.toNat < n then .callerBox clean (n - c.toNat) .hdrSafe else .unknown
  | .callerBox clean n .hdrSafe, .range l h | .range l h, .callerBox clean n .hdrSafe =>
      if op == .add64 && 0 ≤ l && l ≤ h && h < (n : Int) then .callerBox clean (n - h.toNat) .hdrSafe else .unknown
  | .callerBox clean n .hdrSafe, .ixBound _ _ l h | .ixBound _ _ l h, .callerBox clean n .hdrSafe =>
      if op == .add64 && 0 ≤ l && l ≤ h && h < (n : Int) then .callerBox clean (n - h.toNat) .hdrSafe else .unknown
  | .accWalk false .dup, .const 8 => if op == .add64 then .accWalk true .any else .unknown
  | .accWalk false .nonDup, .accWalkStride true
  | .accWalkStride true, .accWalk false .nonDup =>
      if op == .add64 then .accWalk true .any else .unknown
  | .accWalk false kind, .const c =>
      if op == .add64 && (c.toNat : Int) < kind.maxOff then .accWalkOff kind c.toNat else .unknown
  | .accWalkOff kind baseOff, .const c =>
      if op == .add64 && 0 ≤ baseOff && baseOff + (c.toNat : Int) < kind.maxOff then
        .accWalkOff kind (baseOff + c.toNat) else .unknown
  | .accWalk false kind, .range lo hi | .range lo hi, .accWalk false kind =>
      if op == .add64 && 0 ≤ lo && lo ≤ hi && hi < kind.maxOff then
        .accWalkOff (.accRead kind.maxOff.toNat) hi else .unknown
  | .accWalkOff kind baseOff, .range lo hi | .range lo hi, .accWalkOff kind baseOff =>
      if op == .add64 && 0 ≤ lo && lo ≤ hi && 0 ≤ baseOff && baseOff + hi < kind.maxOff then
        .accWalkOff (.accRead kind.maxOff.toNat) (baseOff + hi) else .unknown
  | .accWalkOff (.fixed idx _ true) baseOff, .acc0 (.fixedDataBound idx2 _ _)
  | .acc0 (.fixedDataBound idx2 _ _), .accWalkOff (.fixed idx _ true) baseOff =>
      if op == .add64 && idx == idx2 && 0 ≤ baseOff && baseOff ≤ 88 then
        .accWalk false (.accRead 10248) else .unknown
  | .acc0 (.fixedDataBound idx slack below), .const c | .const c, .acc0 (.fixedDataBound idx slack below) =>
      if op == .add64 && c.toNat ≤ slack then
        .acc0 (.fixedDataBound idx (slack - c.toNat) (min (below + c.toNat) 18446744073709551615)) else .unknown
  | .acc0 (.fixedDataLen idx m), .const c =>
      if op == .add64 && c == 10343 then .acc0 (.stride idx false)
      else if op == .add64 && 0 < 2 ^ 64 - c.toNat && 2 ^ 64 - c.toNat ≤ m then
        .acc0 (.fixedDataBound idx (2 ^ 64 - c.toNat))
      else if op == .sub64 && c.toNat ≤ m then .acc0 (.fixedDataBound idx c.toNat) else .unknown
  | .accWalkOff .atEnd 8, .accIxLen | .accWalkOff (.atEndIx _) 8, .accIxLen
  | .accIxLen, .accWalkOff .atEnd 8 | .accIxLen, .accWalkOff (.atEndIx _) 8 =>
      if op == .add64 then .accWalk false .progId else .unknown
  | .accWalkOff .atEnd baseOff, .ixBound bd 1 _ _
  | .accWalkOff (.atEndIx _) baseOff, .ixBound bd 1 _ _ =>
      if op == .add64 && 0 ≤ baseOff && baseOff < 8 + (bd : Int) then
        .accWalkOff (.ixSpan (8 + bd - baseOff.toNat)) 0 else .unknown
  | .ixBound bd 1 _ _, .accWalkOff .atEnd baseOff
  | .ixBound bd 1 _ _, .accWalkOff (.atEndIx _) baseOff =>
      if op == .add64 && 0 ≤ baseOff && baseOff < 8 + (bd : Int) then
        .accWalkOff (.ixSpan (8 + bd - baseOff.toNat)) 0 else .unknown
  | .accCountGe m h, .const c =>
      if op == .add64 && 0 < 2 ^ 64 - c.toNat && 2 ^ 64 - c.toNat ≤ m then
        .accRem (2 ^ 64 - c.toNat) (h - (2 ^ 64 - c.toNat))
      else if op == .sub64 && c.toNat ≤ m then .accRem c.toNat (h - c.toNat)
      else spillBinTransferPure op (.range 0 h) (.const c)
  | .ixBound bd st l h, .const c =>
      if op == .mul64 && 0 < c.toNat && st % c.toNat == 0 && h * c.toNat < 2 ^ 64 then
        .ixBound bd (st / c.toNat) (l * c.toNat) (h * c.toNat)
      else if op == .lsh64 && c.toNat < 64 && st % (2 ^ c.toNat) == 0 &&
          h * (2 ^ c.toNat : Nat) < 2 ^ 64 then
        .ixBound bd (st / (2 ^ c.toNat)) (l * (2 ^ c.toNat : Nat)) (h * (2 ^ c.toNat : Nat))
      else spillBinTransferPure op (.range l h) (.const c)
  | .ixBound _ _ l h, _ => spillBinTransferPure op (.range l h) b
  | _, .ixBound _ _ l h => spillBinTransferPure op a (.range l h)
  | .accWalkDataLen, .const 10343 => if op == .add64 then .accWalkStride false else .unknown
  | .accWalkStride false, .const 0xfffffffffffffff8 =>
      if op == .and64 then .accWalkStride true else .unknown
  | .acc0 .dataLen, .const 10343 => if op == .add64 then .acc0 (.stride 0 false) else .unknown
  | .acc0 (.stride idx false), .const 0xfffffffffffffff8 =>
      if op == .and64 then .acc0 (.stride idx true) else .unknown
  | .accIdx (.up base h) false true, .const 1 =>
      if op == .add64 then .accIdx (.up base (min (h + 1) 18446744073709551615)) true false
      else spillBinTransferPure op (.range 0 h) (.const 1)
  | .accIdx .down false true, .const 1 => if op == .sub64 then .accIdx .down true false else .unknown
  | .accIdx .down false true, .const 0xffffffffffffffff => if op == .add64 then .accIdx .down true false else .unknown
  | _, _ => spillBinTransferPure op (countRange a) (countRange b)
/-- A number known to be below `2^32`. -/
def smallRange (v : SpillVal) : Option (Int × Int) :=
  let (l, h) := spillRange v
  if 0 ≤ l && l ≤ h && h < 4294967296 then some (l, h) else none
private def pow2Above (h : Int) : Int := ((2 ^ (h.toNat.log2 + 1) : Nat) : Int)
/-- The coarse rules, used only where `spillBinTransferCore` knows nothing. -/
def spillBinCoarse (op : BinOp) (a b : SpillVal) : SpillVal :=
  let num (l h : Int) : SpillVal := if h < 4294967296 then .range l h else .unknown
  let ptr (p q : SpillVal) : Option SpillVal :=
    match asNoFrame p, smallRange q with
    | some (f, r), some (_, k) => if k.toNat ≤ r then some (.noFrame f (r - k.toNat)) else none
    | _, _ => none
  match op with
  | .add64 =>
      if let some v := ptr a b then v else if let some v := ptr b a then v
      else match smallRange a, smallRange b with
        | some (l1, h1), some (l2, h2) => num (l1 + l2) (h1 + h2)
        | _, _ => .unknown
  | .mul64 => match smallRange a, smallRange b with
      | some (l1, h1), some (l2, h2) => num (l1 * l2) (h1 * h2)
      | _, _ => .unknown
  | .or64 | .xor64 => match smallRange a, smallRange b with
      | some (_, h1), some (_, h2) => num 0 (pow2Above (max h1 h2))
      | _, _ => .unknown
  | .lsh64 => match smallRange a, smallRange b with
      | some (l1, h1), some (l2, h2) =>
          if l2 == h2 && h2 < 32 then num (l1 * 2 ^ h2.toNat) (h1 * 2 ^ h2.toNat) else .unknown
      | _, _ => .unknown
  | _ => .unknown
def spillBinTransfer (op : BinOp) (a b : SpillVal) : SpillVal :=
  match spillBinTransferCore op a b with
  | .unknown => spillBinCoarse op a b
  | v => v
private theorem u64_add_range_modRange {w c : UInt64} {l h : Int}
    (hW : l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h)
    (hL0 : 0 ≤ l) (hLH : l ≤ h)
    (hKPos : 0 < 2 ^ 64 - c.toNat) (hKH : (2 ^ 64 - c.toNat : Int) + h < 2 ^ 64) :
    let k := 2 ^ 64 - c.toNat
    let hi := if k ≤ h.toNat then h.toNat - k else 0
    k + hi < 2 ^ 64 ∧ ((w + c).toNat ≤ hi ∨ 2 ^ 64 - k ≤ (w + c).toNat) := by
  have hw := w.toNat_lt
  have hc := c.toNat_lt
  dsimp only
  have hKInt : ((2 ^ 64 - c.toNat : Nat) : Int) = (2 ^ 64 : Int) - (c.toNat : Int) := by omega
  refine ⟨?_, ?_⟩
  · by_cases hH : 2 ^ 64 - c.toNat ≤ h.toNat
    · simp only [hH, ↓reduceIte]
      omega
    · simp only [hH, ↓reduceIte]
      omega
  · by_cases hGe : 2 ^ 64 - c.toNat ≤ w.toNat
    · left
      rw [u64_add_neg_toNat (by omega) hGe]
      by_cases hH : 2 ^ 64 - c.toNat ≤ h.toNat
      · simp only [hH, ↓reduceIte]
        omega
      · simp only [hH, ↓reduceIte]
        omega
    · right
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
private theorem u64_add_modRange_const {w c : UInt64} {neg hi : Nat}
    (hW : neg + hi < 2 ^ 64 ∧ (w.toNat ≤ hi ∨ 2 ^ 64 - neg ≤ w.toNat))
    (hNeg : neg ≤ c.toNat) (hHi : hi + c.toNat < 2 ^ 64) :
    (c.toNat : Int) - (neg : Int) ≤ ((w + c).toNat : Int) ∧
      ((w + c).toNat : Int) ≤ (hi : Int) + (c.toNat : Int) := by
  have hw := w.toNat_lt
  rcases hW.2 with hLo | hNegW
  · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hSum : w.toNat + c.toNat = 2 ^ 64 + (w.toNat + c.toNat - 2 ^ 64) := by omega
    rw [UInt64.toNat_add, hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
private theorem u64_mul_modRange_const {w c : UInt64} {neg hi : Nat}
    (hW : neg + hi < 2 ^ 64 ∧ (w.toNat ≤ hi ∨ 2 ^ 64 - neg ≤ w.toNat))
    (hBound : neg * c.toNat + hi * c.toNat < 2 ^ 64) :
    neg * c.toNat + hi * c.toNat < 2 ^ 64 ∧
      ((w * c).toNat ≤ hi * c.toNat ∨ 2 ^ 64 - neg * c.toNat ≤ (w * c).toNat) := by
  refine ⟨hBound, ?_⟩
  have hw := w.toNat_lt
  rcases hW.2 with hLo | hNegW
  · left
    have hMul : w.toNat * c.toNat ≤ hi * c.toNat := Nat.mul_le_mul_right c.toNat hLo
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    exact hMul
  · cases hC0 : c.toNat with
    | zero =>
      left
      simp [UInt64.toNat_mul, hC0]
    | succ c' =>
      right
      let d := 2 ^ 64 - w.toNat
      have hd1 : 1 ≤ d := by omega
      have hdLe : d ≤ neg := by omega
      have hdc : d * c.toNat ≤ neg * c.toNat := Nat.mul_le_mul_right c.toNat hdLe
      have hdcPos : 1 ≤ d * c.toNat := by
        rw [hC0]
        exact Nat.mul_le_mul hd1 (Nat.succ_le_succ (Nat.zero_le _))
      have hEq : w.toNat * c.toNat + d * c.toNat = 2 ^ 64 * c.toNat := by
        rw [← Nat.add_mul]
        have : w.toNat + d = 2 ^ 64 := by omega
        rw [this]
      have hModEq : w.toNat * c.toNat = 2 ^ 64 * c' + (2 ^ 64 - d * c.toNat) := by
        have hSc : 2 ^ 64 * c.toNat = 2 ^ 64 * c' + 2 ^ 64 := by
          rw [hC0, Nat.mul_succ]
        omega
      have hNegBound : d * c.toNat ≤ neg * c.toNat := hdc
      have hNegC : neg * (c' + 1) = neg * c.toNat := by rw [hC0]
      rw [UInt64.toNat_mul, hModEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
private theorem spillBinTransferPure_sound (sp frameLo : Int) (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.Models sp frameLo w) (hB : b.Models sp frameLo z) :
    (spillBinTransferPure op a b).Models sp frameLo (evalBinOp op w z) := by
  unfold spillBinTransferPure
  unfold SpillVal.Models at hA hB
  split
  all_goals try exact trivial
  all_goals rename_i ha hb
  all_goals rw [ha] at hA
  all_goals rw [hb] at hB
  all_goals dsimp only at hA hB
  all_goals try (
    simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
      Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and]
    have hAnd : (w.toNat &&& z.toNat) ≤ w.toNat := Nat.and_le_left
    omega)
  all_goals split
  all_goals try exact trivial
  all_goals try (
    rename_i hCond
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    first
    | (subst hB
       have hL := u64_lsh64_toNat_noWrap (w := w) (z := z) hCond.1.2 (by
         have : (w.toNat : Int) * (2 ^ z.toNat : Nat) ≤ _ * (2 ^ z.toNat : Nat) :=
           Int.mul_le_mul_of_nonneg_right hA.2 (Int.natCast_nonneg _)
         omega)
       have hLo : _ * (2 ^ z.toNat : Nat) ≤ (w.toNat : Int) * (2 ^ z.toNat : Nat) :=
         Int.mul_le_mul_of_nonneg_right hA.1 (Int.natCast_nonneg _)
       have hHi : (w.toNat : Int) * (2 ^ z.toNat : Nat) ≤ _ * (2 ^ z.toNat : Nat) :=
         Int.mul_le_mul_of_nonneg_right hA.2 (Int.natCast_nonneg _)
       simp only [SpillVal.Models, spillAddr, hL, Int.natCast_mul]
       omega)
    | (subst hB
       have hLo : _ * (z.toNat : Int) ≤ (w.toNat : Int) * (z.toNat : Int) :=
         Int.mul_le_mul_of_nonneg_right hA.1 (Int.natCast_nonneg _)
       have hHi : (w.toNat : Int) * (z.toNat : Int) ≤ _ * (z.toNat : Int) :=
         Int.mul_le_mul_of_nonneg_right hA.2 (Int.natCast_nonneg _)
       simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega), Int.natCast_mul]
       omega)
    | (subst hA
       have hLo : _ * (w.toNat : Int) ≤ (z.toNat : Int) * (w.toNat : Int) :=
         Int.mul_le_mul_of_nonneg_right hB.1 (Int.natCast_nonneg _)
       have hHi : (z.toNat : Int) * (w.toNat : Int) ≤ _ * (w.toNat : Int) :=
         Int.mul_le_mul_of_nonneg_right hB.2 (Int.natCast_nonneg _)
       simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       rw [UInt64.toNat_mul, Nat.mul_comm, Nat.mod_eq_of_lt (by omega), Int.natCast_mul]
       omega)
    | (simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       try subst hB
       try subst hA
       rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
       first
       | omega
       | exact ⟨by omega, by omega, by omega, fun hBa => by
           have := hA.2.2.2 hBa
           omega⟩
       | exact ⟨by omega, by omega, by omega, fun hBa => by
           have := hB.2.2.2 hBa
           omega⟩)
    | (subst hB
       simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       rw [UInt64.toNat_sub_of_le w z (UInt64.le_iff_toNat_le.mpr (by omega))]
       omega)
    | (subst hB
       simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       exact u64_add_modRange_const hA hCond.1 hCond.2)
    | (subst hA
       simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       rw [UInt64.add_comm]
       exact u64_add_modRange_const hB hCond.1 hCond.2)
    | (subst hB
       simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       exact u64_mul_modRange_const hA hCond)
    | (subst hA
       simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       rw [UInt64.mul_comm]
       exact u64_mul_modRange_const hB hCond)
    | (simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
         Bool.false_eq_true, ↓reduceIte]
       have hzNe : (z == 0) = false := beq_false_of_ne (fun h => by
         subst h
         change _ ≤ (0 : Int) ∧ _ at hB
         omega)
       have hzPos : 0 < z.toNat := by omega
       simp only [hzNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_mod]
       have hModLt := Nat.mod_lt w.toNat hzPos
       omega))
  all_goals try (
    split
    all_goals try exact trivial
    rename_i _ hCond2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond2
    simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
      Bool.false_eq_true, ↓reduceIte]
    first
    | (subst hB
       rw [u64_add_neg_toNat (by omega) (by omega)]
       omega)
    | (subst hA
       rw [UInt64.add_comm, u64_add_neg_toNat (by omega) (by omega)]
       omega))
  all_goals try (
    split
    all_goals try exact trivial
    rename_i _ _ hCond3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond3
    simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
      Bool.false_eq_true, ↓reduceIte]
    first
    | (subst hB
       exact u64_add_range_modRange hA hCond3.1.1.1 hCond3.1.1.2 hCond3.1.2 hCond3.2)
    | (subst hA
       rw [UInt64.add_comm]
       exact u64_add_range_modRange hB hCond3.1.1.1 hCond3.1.1.2 hCond3.1.2 hCond3.2))
private theorem accRead_add_range_models {sp frameLo : Int} {rem : Nat} {baseOff hi : Int}
    {w z : UInt64}
    (hBase : 0 ≤ baseOff) (hOffHi : baseOff + hi < (rem : Int))
    (hWLo : 0x400000000 ≤ w.toNat) (hWHi : w.toNat + (rem - baseOff.toNat) < 2 ^ 64)
    (hZHi : (z.toNat : Int) ≤ hi) :
    (SpillVal.accWalkOff (.accRead rem) (baseOff + hi)).Models sp frameLo (w + z) := by
  have hAdd : (w + z).toNat = w.toNat + z.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega, by omega⟩
private theorem spillBinCoarse_sound (sp frameLo : Int) (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (ra : ∀ l h, smallRange a = some (l, h) → l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h)
    (rb : ∀ l h, smallRange b = some (l, h) → l ≤ (z.toNat : Int) ∧ (z.toNat : Int) ≤ h)
    (na : ∀ f r, asNoFrame a = some (f, r) → (SpillVal.noFrame f r).Models sp frameLo w)
    (nb : ∀ f r, asNoFrame b = some (f, r) → (SpillVal.noFrame f r).Models sp frameLo z) :
    (spillBinCoarse op a b).Models sp frameLo (evalBinOp op w z) := by
  have small : ∀ (v : SpillVal) (l h : Int), smallRange v = some (l, h) → 0 ≤ l ∧ l ≤ h ∧ h < 4294967296 := by
    intro v l h hv
    unfold smallRange at hv
    dsimp only at hv
    split at hv
    case isFalse => cases hv
    rename_i hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    simp only [Option.some.injEq] at hv
    simp only [Prod.mk.injEq] at hv
    obtain ⟨e1, e2⟩ := hv
    rw [e1, e2] at hC
    exact ⟨hC.1.1, hC.1.2, hC.2⟩
  have range : ∀ (l h : Int) (x : UInt64), l ≤ (x.toNat : Int) → (x.toNat : Int) ≤ h →
      (if h < 4294967296 then SpillVal.range l h else .unknown).Models sp frameLo x := by
    intro l h x h1 h2
    split
    · exact ⟨h1, h2⟩
    · exact trivial
  have ptr : ∀ (p q : SpillVal) (x y : UInt64) (v : SpillVal),
      (∀ f r, asNoFrame p = some (f, r) → (SpillVal.noFrame f r).Models sp frameLo x) →
      (∀ l h, smallRange q = some (l, h) → l ≤ (y.toNat : Int) ∧ (y.toNat : Int) ≤ h) →
      (match asNoFrame p, smallRange q with
        | some (f, r), some (_, k) => if k.toNat ≤ r then some (SpillVal.noFrame f (r - k.toNat)) else none
        | _, _ => none) = some v → v.Models sp frameLo (x + y) := by
    intro p q x y v np ry hv
    split at hv
    case h_2 => cases hv
    rename_i f r l k hP hQ
    split at hv
    case isFalse => cases hv
    rename_i hk
    simp only [Option.some.injEq] at hv
    subst hv
    have hy := ry l k hQ
    have hyk : y.toNat ≤ k.toNat := by omega
    have hAdd := SpillSafeProofs.noFrame_add sp frameLo x f r y.toNat (by omega) (np f r hP)
    rw [UInt64.ofNat_toNat] at hAdd
    exact SpillSafeProofs.noFrame_mono sp frameLo _ (Int.le_refl _) (by omega) hAdd
  have pow2 : ∀ h : Int, h.toNat < 2 ^ (h.toNat.log2 + 1) := fun _ => Nat.lt_log2_self
  unfold spillBinCoarse
  dsimp only
  cases op
  case add64 =>
    have hE : evalBinOp .add64 w z = w + z := rfl
    rw [hE]
    dsimp only
    split
    all_goals try (rename_i v hv; exact ptr a b w z v na rb hv)
    all_goals split
    all_goals try (rename_i v hv; rw [UInt64.add_comm]; exact ptr b a z w v nb ra hv)
    all_goals split
    all_goals try exact trivial
    rename_i l1 h1 l2 h2 hA hB
    have x := ra l1 h1 hA
    have y := rb l2 h2 hB
    have sa := small a l1 h1 hA
    have sb := small b l2 h2 hB
    have hSum : (w + z).toNat = w.toNat + z.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact range _ _ _ (by omega) (by omega)
  case mul64 =>
    have hE : evalBinOp .mul64 w z = w * z := rfl
    rw [hE]
    dsimp only
    split
    case h_2 => exact trivial
    rename_i l1 h1 l2 h2 hA hB
    have x := ra l1 h1 hA
    have y := rb l2 h2 hB
    have sa := small a l1 h1 hA
    have sb := small b l2 h2 hB
    split
    case isFalse => exact trivial
    rename_i hLt
    have lo : l1 * l2 ≤ (w.toNat : Int) * (z.toNat : Int) :=
      Int.mul_le_mul x.1 y.1 sb.1 (Int.natCast_nonneg _)
    have hi : (w.toNat : Int) * (z.toNat : Int) ≤ h1 * h2 :=
      Int.mul_le_mul x.2 y.2 (Int.natCast_nonneg _) (by omega)
    have hProd : (w * z).toNat = w.toNat * z.toNat := by
      rw [UInt64.toNat_mul]
      refine Nat.mod_eq_of_lt ?_
      have : ((w.toNat * z.toNat : Nat) : Int) < 2 ^ 64 := by
        rw [Int.natCast_mul]; omega
      omega
    change l1 * l2 ≤ ((w * z).toNat : Int) ∧ ((w * z).toNat : Int) ≤ h1 * h2
    rw [hProd, Int.natCast_mul]
    exact ⟨lo, hi⟩
  case or64 =>
    have hE : evalBinOp .or64 w z = w ||| z := rfl
    rw [hE]
    dsimp only
    split
    case h_2 => exact trivial
    rename_i l1 h1 l2 h2 hA hB
    have x := ra l1 h1 hA
    have y := rb l2 h2 hB
    have bound := pow2 (max h1 h2)
    have hwm : w.toNat ≤ (max h1 h2).toNat := by omega
    have hzm : z.toNat ≤ (max h1 h2).toNat := by omega
    have hw := Nat.or_lt_two_pow (Nat.lt_of_le_of_lt hwm bound) (Nat.lt_of_le_of_lt hzm bound)
    have hle : ((w ||| z).toNat : Int) ≤ pow2Above (max h1 h2) := by
      rw [UInt64.toNat_or]
      unfold pow2Above
      exact Int.ofNat_le.mpr (Nat.le_of_lt hw)
    generalize pow2Above (max h1 h2) = p at hle ⊢
    exact range 0 p (w ||| z) (Int.natCast_nonneg _) hle
  case xor64 =>
    have hE : evalBinOp .xor64 w z = w ^^^ z := rfl
    rw [hE]
    dsimp only
    split
    case h_2 => exact trivial
    rename_i l1 h1 l2 h2 hA hB
    have x := ra l1 h1 hA
    have y := rb l2 h2 hB
    have bound := pow2 (max h1 h2)
    have hwm : w.toNat ≤ (max h1 h2).toNat := by omega
    have hzm : z.toNat ≤ (max h1 h2).toNat := by omega
    have hw := Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt hwm bound) (Nat.lt_of_le_of_lt hzm bound)
    have hle : ((w ^^^ z).toNat : Int) ≤ pow2Above (max h1 h2) := by
      rw [UInt64.toNat_xor]
      unfold pow2Above
      exact Int.ofNat_le.mpr (Nat.le_of_lt hw)
    generalize pow2Above (max h1 h2) = p at hle ⊢
    exact range 0 p (w ^^^ z) (Int.natCast_nonneg _) hle
  case lsh64 =>
    dsimp only
    split
    case h_2 => exact trivial
    rename_i l1 h1 l2 h2 hA hB
    have x := ra l1 h1 hA
    have y := rb l2 h2 hB
    have sa := small a l1 h1 hA
    split
    case isFalse => exact trivial
    rename_i hC
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
    have hz : z.toNat = h2.toNat := by omega
    split
    case isFalse => exact trivial
    rename_i hLt
    have mono : (w.toNat : Int) * 2 ^ h2.toNat ≤ h1 * 2 ^ h2.toNat :=
      Int.mul_le_mul_of_nonneg_right x.2 (Int.le_of_lt (Int.pow_pos (by omega)))
    have lo : l1 * 2 ^ h2.toNat ≤ (w.toNat : Int) * 2 ^ h2.toNat :=
      Int.mul_le_mul_of_nonneg_right x.1 (Int.le_of_lt (Int.pow_pos (by omega)))
    have hNW : w.toNat * 2 ^ z.toNat < 2 ^ 64 := by
      have : ((w.toNat * 2 ^ z.toNat : Nat) : Int) < 2 ^ 64 := by
        rw [Int.natCast_mul, Int.natCast_pow, hz]
        exact Int.lt_of_le_of_lt mono (by omega)
      exact Int.ofNat_lt.mp this
    have hS := u64_lsh64_toNat_noWrap (w := w) (z := z) (by omega) hNW
    change l1 * 2 ^ h2.toNat ≤ ((evalBinOp .lsh64 w z).toNat : Int) ∧
      ((evalBinOp .lsh64 w z).toNat : Int) ≤ h1 * 2 ^ h2.toNat
    rw [hS, Int.natCast_mul, Int.natCast_pow, hz]
    exact ⟨lo, mono⟩
  all_goals exact trivial
theorem spillBinTransferCore_callerBox {op : BinOp} {a b : SpillVal} {clean : Bool} {ba : BoxZone} {n : Nat}
    (h : spillBinTransferCore op a b = .callerBox clean n ba) :
    op = .add64 ∧
      ((∃ m, a = .callerBox clean m ba ∧ 0 ≤ (spillRange b).1 ∧ (spillRange b).1 ≤ (spillRange b).2 ∧
          (spillRange b).2 < (m : Int) ∧ n = m - (spillRange b).2.toNat) ∨
       (∃ m, b = .callerBox clean m ba ∧ 0 ≤ (spillRange a).1 ∧ (spillRange a).1 ≤ (spillRange a).2 ∧
          (spillRange a).2 < (m : Int) ∧ n = m - (spillRange a).2.toNat)) := by
  have hAddrId : ∀ {v w : SpillVal}, (match w with | .inputPtr _ _ => False | _ => True) →
      spillAddr v = w → v = w := fun {v _} hw hv => by
    cases v
    all_goals try exact hv
    all_goals subst hv
    all_goals exact False.elim hw
  have hAEq : ∀ v c m b0, spillAddr v = .callerBox c m b0 → v = .callerBox c m b0 := fun _ _ _ _ => hAddrId trivial
  have hCEq : ∀ v c, spillAddr v = .const c → v = .const c := fun _ _ => hAddrId trivial
  have hREq : ∀ v l h, spillAddr v = .range l h → v = .range l h := fun _ _ _ => hAddrId trivial
  have hPure : ∀ a' b', spillBinTransferPure op a' b' = .callerBox clean n ba →
      op = .add64 ∧
        ((∃ m, a' = .callerBox clean m ba ∧ 0 ≤ (spillRange b').1 ∧ (spillRange b').1 ≤ (spillRange b').2 ∧
            (spillRange b').2 < (m : Int) ∧ n = m - (spillRange b').2.toNat) ∨
         (∃ m, b' = .callerBox clean m ba ∧ 0 ≤ (spillRange a').1 ∧ (spillRange a').1 ≤ (spillRange a').2 ∧
            (spillRange a').2 < (m : Int) ∧ n = m - (spillRange a').2.toNat)) := by
    intro a' b' hp
    unfold spillBinTransferPure at hp
    split at hp
    all_goals try (split at hp
                   all_goals try split at hp
                   all_goals try split at hp
                   all_goals exact SpillVal.noConfusion hp)
    all_goals try exact SpillVal.noConfusion hp
    · rename_i c0 m b0 c h1 h2
      split at hp
      · rename_i hCond
        cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rw [hAEq _ _ _ _ h1, hCEq _ _ h2]
        exact ⟨rfl, Or.inl ⟨m, rfl, Int.natCast_nonneg _, Int.le_refl _,
          Int.ofNat_lt.mpr hCond.2, by simp [spillRange]⟩⟩
      · exact SpillVal.noConfusion hp
    · rename_i c c0 m b0 h1 h2
      split at hp
      · rename_i hCond
        cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rw [hCEq _ _ h1, hAEq _ _ _ _ h2]
        exact ⟨rfl, Or.inr ⟨m, rfl, Int.natCast_nonneg _, Int.le_refl _,
          Int.ofNat_lt.mpr hCond.2, by simp [spillRange]⟩⟩
      · exact SpillVal.noConfusion hp
    · rename_i c0 m b0 l h h1 h2
      split at hp
      · rename_i hCond
        cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rw [hAEq _ _ _ _ h1, hREq _ _ _ h2]
        exact ⟨rfl, Or.inl ⟨m, rfl, hCond.1.1.2, hCond.1.2, hCond.2, rfl⟩⟩
      · exact SpillVal.noConfusion hp
    · rename_i l h c0 m b0 h1 h2
      split at hp
      · rename_i hCond
        cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rw [hREq _ _ _ h1, hAEq _ _ _ _ h2]
        exact ⟨rfl, Or.inr ⟨m, rfl, hCond.1.1.2, hCond.1.2, hCond.2, rfl⟩⟩
      · exact SpillVal.noConfusion hp
  unfold spillBinTransferCore at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try exact SpillVal.noConfusion h
  · cases hM : op.evalConst _ _ with
    | none =>
      rw [hM] at h
      exact SpillVal.noConfusion h
    | some v =>
      rw [hM] at h
      exact SpillVal.noConfusion h
  · rename_i c0 m c hCond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    exact ⟨binOp_beq_eq hCond.1, Or.inl ⟨m, rfl, Int.natCast_nonneg _, Int.le_refl _,
      Int.ofNat_lt.mpr hCond.2, by simp [spillRange]⟩⟩
  · rename_i c c0 m hCond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    exact ⟨binOp_beq_eq hCond.1, Or.inr ⟨m, rfl, Int.natCast_nonneg _, Int.le_refl _,
      Int.ofNat_lt.mpr hCond.2, by simp [spillRange]⟩⟩
  · rename_i c0 m l hh hCond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    exact ⟨binOp_beq_eq hCond.1.1.1, Or.inl ⟨m, rfl, hCond.1.1.2, hCond.1.2, hCond.2, rfl⟩⟩
  · rename_i l hh c0 m hCond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    exact ⟨binOp_beq_eq hCond.1.1.1, Or.inr ⟨m, rfl, hCond.1.1.2, hCond.1.2, hCond.2, rfl⟩⟩
  · rename_i c0 m _ _ l hh hCond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    exact ⟨binOp_beq_eq hCond.1.1.1, Or.inl ⟨m, rfl, hCond.1.1.2, hCond.1.2, hCond.2, rfl⟩⟩
  · rename_i _ _ l hh c0 m hCond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    exact ⟨binOp_beq_eq hCond.1.1.1, Or.inr ⟨m, rfl, hCond.1.1.2, hCond.1.2, hCond.2, rfl⟩⟩
  · obtain ⟨rfl, hOr⟩ := hPure _ _ h
    refine ⟨rfl, hOr.imp (fun ⟨_, hm, _⟩ => SpillVal.noConfusion hm)
      (fun ⟨m, hm, h1, h2, h3, h4⟩ => ⟨m, hm, h1, h2, h3, h4⟩)⟩
  · obtain ⟨rfl, hOr⟩ := hPure _ _ h
    refine ⟨rfl, hOr.imp (fun ⟨_, hm, _⟩ => SpillVal.noConfusion hm)
      (fun ⟨m, hm, h1, h2, h3, h4⟩ => ⟨m, hm, h1, h2, h3, h4⟩)⟩
  · obtain ⟨rfl, hOr⟩ := hPure _ _ h
    refine ⟨rfl, hOr.imp (fun ⟨_, hm, _⟩ => SpillVal.noConfusion hm)
      (fun ⟨m, hm, h1, h2, h3, h4⟩ => ⟨m, hm, h1, h2, h3, h4⟩)⟩
  · obtain ⟨rfl, hOr⟩ := hPure _ _ h
    refine ⟨rfl, hOr.imp (fun ⟨m, hm, h1, h2, h3, h4⟩ => ⟨m, hm, h1, h2, h3, h4⟩)
      (fun ⟨_, hm, _⟩ => SpillVal.noConfusion hm)⟩
  · obtain ⟨rfl, hOr⟩ := hPure _ _ h
    refine ⟨rfl, hOr.imp (fun ⟨_, hm, _⟩ => SpillVal.noConfusion hm)
      (fun ⟨m, hm, h1, h2, h3, h4⟩ => ⟨m, hm, h1, h2, h3, h4⟩)⟩
  · obtain ⟨rfl, hOr⟩ := hPure _ _ h
    simp only [countRange_spillRange] at hOr
    exact ⟨rfl, hOr.imp (fun ⟨m, hm, rest⟩ => ⟨m, countRange_callerBox hm, rest⟩)
      (fun ⟨m, hm, rest⟩ => ⟨m, countRange_callerBox hm, rest⟩)⟩
theorem spillBinTransfer_callerBox {op : BinOp} {a b : SpillVal} {clean : Bool} {ba : BoxZone} {n : Nat}
    (h : spillBinTransfer op a b = .callerBox clean n ba) :
    op = .add64 ∧
      ((∃ m, a = .callerBox clean m ba ∧ 0 ≤ (spillRange b).1 ∧ (spillRange b).1 ≤ (spillRange b).2 ∧
          (spillRange b).2 < (m : Int) ∧ n = m - (spillRange b).2.toNat) ∨
       (∃ m, b = .callerBox clean m ba ∧ 0 ≤ (spillRange a).1 ∧ (spillRange a).1 ≤ (spillRange a).2 ∧
          (spillRange a).2 < (m : Int) ∧ n = m - (spillRange a).2.toNat)) := by
  refine spillBinTransferCore_callerBox (clean := clean) (ba := ba) (n := n) ?_
  unfold spillBinTransfer at h
  split at h
  case h_2 => exact h
  unfold spillBinCoarse at h
  dsimp only at h
  cases op
  all_goals dsimp only at h
  all_goals repeat' split at h
  all_goals try cases h
  all_goals
    rename_i hv
    split at hv
    all_goals try split at hv
    all_goals cases hv
private theorem callerBox_hdrSafe_add_models {sp frameLo : Int} {cl : Bool} {n : Nat} {w z : UInt64}
    {hi : Nat} (hM : (SpillVal.callerBox cl n .hdrSafe).Models sp frameLo w)
    (hZ : z.toNat ≤ hi) (hHi : hi < n) :
    (SpillVal.callerBox cl (n - hi) .hdrSafe).Models sp frameLo (w + z) := by
  simp only [SpillVal.Models, spillAddr] at hM ⊢
  have hAdd : (w + z).toNat = w.toNat + z.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega, fun h => BoxZone.noConfusion h⟩
private theorem callerBox_hdrSafe_add_walk {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {cl : Bool} {n : Nat} {w z : UInt64} {hi : Nat}
    (hM : (SpillVal.callerBox cl n .hdrSafe).ModelsWalk ws k sp frameLo w)
    (hZ : z.toNat ≤ hi) (hHi : hi < n) :
    (SpillVal.callerBox cl (n - hi) .hdrSafe).ModelsWalk ws k sp frameLo (w + z) := by
  refine ⟨callerBox_hdrSafe_add_models hM.1 hZ hHi, fun j hj => ?_⟩
  have hZW : w + z + UInt64.ofNat j = w + UInt64.ofNat (z.toNat + j) := by
    rw [UInt64.add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
  rw [hZW]
  exact hM.2 (z.toNat + j) (by omega)
theorem spillBinTransferCore_sound (sp frameLo : Int) (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.Models sp frameLo w) (hB : b.Models sp frameLo z) :
    (spillBinTransferCore op a b).Models sp frameLo (evalBinOp op w z) := by
  unfold spillBinTransferCore
  split
  · rcases hA, hB with ⟨rfl, rfl⟩
    cases hc : op.evalConst w z with
    | none => exact trivial
    | some r =>
      simp only [Option.map_some, Option.getD_some, SpillVal.Models, spillAddr]
      cases op
      all_goals simp only [BinOp.evalConst, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
        evalAlu32, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      all_goals try split at hc
      all_goals simp_all
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1
      rcases hB with rfl
      simpa [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64] using
        callerBox_hdrSafe_add_models hA (Nat.le_refl _) hCond.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1
      rcases hA with rfl
      simpa [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, UInt64.add_comm] using
        callerBox_hdrSafe_add_models hB (Nat.le_refl _) hCond.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      simp only [SpillVal.Models, spillAddr] at hB
      simpa [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64] using
        callerBox_hdrSafe_add_models hA (by omega) (by omega)
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      simp only [SpillVal.Models, spillAddr] at hA
      have hComm : evalBinOp .add64 w z = z + w := UInt64.add_comm w z
      rw [hComm]
      exact callerBox_hdrSafe_add_models hB (by omega) (by omega)
    · exact trivial
  all_goals try exact False.elim hA
  all_goals try exact False.elim hB
  · rename_i kind c _
    cases kind with
    | accRead rem =>
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, WalkKind.maxOff] at hCond
        cases binOp_beq_eq hCond.1
        rcases hB with rfl
        simp only [SpillVal.Models, spillAddr] at hA
        have hM := accRead_add_range_models (sp := sp) (frameLo := frameLo) (rem := rem) (baseOff := 0)
          (Int.le_refl _) (by
            have := of_decide_eq_true hCond.2
            omega) hA.1 (by simpa using hA.2) (Int.le_refl (z.toNat : Int))
        simpa only [Int.zero_add, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
          Bool.false_eq_true, ↓reduceIte] using hM
      · exact trivial
    | _ => exact False.elim hA
  · rename_i kind baseOff c
    cases kind with
    | accRead rem =>
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, WalkKind.maxOff] at hCond
        cases binOp_beq_eq hCond.1.1
        rcases hB with rfl
        simp only [SpillVal.Models, spillAddr] at hA
        have hM := accRead_add_range_models (sp := sp) (frameLo := frameLo) hA.1
          (of_decide_eq_true hCond.2) hA.2.2.1 hA.2.2.2 (Int.le_refl (z.toNat : Int))
        simpa only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte] using hM
      · exact trivial
    | _ => exact False.elim hA
  · rename_i kind lo hi
    cases kind with
    | accRead rem =>
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, WalkKind.maxOff, decide_eq_true_eq] at hCond
        cases binOp_beq_eq hCond.1.1.1
        have hHiLt : hi < (rem : Int) := of_decide_eq_true hCond.2
        simp only [SpillVal.Models, spillAddr, WalkKind.maxOff, Int.toNat_natCast] at hA hB ⊢
        have hM := accRead_add_range_models (sp := sp) (frameLo := frameLo) (rem := rem) (baseOff := 0)
          (Int.le_refl _) (by omega) hA.1 (by simpa using hA.2) hB.2
        simpa only [Int.zero_add, SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp,
          evalAlu64, Bool.false_eq_true, ↓reduceIte] using hM
      · exact trivial
    | _ => exact False.elim hA
  · rename_i lo hi kind
    cases kind with
    | accRead rem =>
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, WalkKind.maxOff, decide_eq_true_eq] at hCond
        cases binOp_beq_eq hCond.1.1.1
        have hHiLt : hi < (rem : Int) := of_decide_eq_true hCond.2
        simp only [SpillVal.Models, spillAddr, WalkKind.maxOff, Int.toNat_natCast] at hA hB ⊢
        have hM := accRead_add_range_models (sp := sp) (frameLo := frameLo) (rem := rem) (baseOff := 0)
          (Int.le_refl _) (by omega) hB.1 (by simpa using hB.2) hA.2
        simpa only [Int.zero_add, SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp,
          evalAlu64, Bool.false_eq_true, ↓reduceIte, UInt64.add_comm] using hM
      · exact trivial
    | _ => exact False.elim hB
  · rename_i kind baseOff lo hi
    cases kind with
    | accRead rem =>
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, WalkKind.maxOff, decide_eq_true_eq] at hCond
        cases binOp_beq_eq hCond.1.1.1.1
        simp only [SpillVal.Models, spillAddr, WalkKind.maxOff, Int.toNat_natCast] at hA hB ⊢
        have hM := accRead_add_range_models (sp := sp) (frameLo := frameLo)
          hA.1 (of_decide_eq_true hCond.2) hA.2.2.1 hA.2.2.2 hB.2
        simpa only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp,
          evalAlu64, Bool.false_eq_true, ↓reduceIte] using hM
      · exact trivial
    | _ => exact False.elim hA
  · rename_i lo hi kind baseOff
    cases kind with
    | accRead rem =>
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, WalkKind.maxOff, decide_eq_true_eq] at hCond
        cases binOp_beq_eq hCond.1.1.1.1
        simp only [SpillVal.Models, spillAddr, WalkKind.maxOff, Int.toNat_natCast] at hA hB ⊢
        have hM := accRead_add_range_models (sp := sp) (frameLo := frameLo)
          hB.1 (of_decide_eq_true hCond.2) hB.2.2.1 hB.2.2.2 hA.2
        simpa only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
          Bool.false_eq_true, ↓reduceIte, UInt64.add_comm] using hM
      · exact trivial
    | _ => exact False.elim hB
  · exact spillBinTransferPure_sound sp frameLo op _ _ w z (countRange_models hA) (countRange_models hB)
theorem spillBinTransfer_sound (sp frameLo : Int) (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.Models sp frameLo w) (hB : b.Models sp frameLo z) :
    (spillBinTransfer op a b).Models sp frameLo (evalBinOp op w z) := by
  have hCore := spillBinTransferCore_sound sp frameLo op a b w z hA hB
  unfold spillBinTransfer
  split
  case h_2 => exact hCore
  have hR : ∀ (v : SpillVal) (x : UInt64), v.Models sp frameLo x →
      ∀ l h, smallRange v = some (l, h) → l ≤ (x.toNat : Int) ∧ (x.toNat : Int) ≤ h := by
    intro v x m l h hv
    have r := SpillSafeProofs.spillRange_models sp frameLo v x m
    unfold smallRange at hv
    dsimp only at hv
    split at hv
    case isFalse => cases hv
    simp only [Option.some.injEq] at hv
    simp only [Prod.mk.injEq] at hv
    obtain ⟨e1, e2⟩ := hv
    rw [e1, e2] at r
    exact r
  exact spillBinCoarse_sound sp frameLo op a b w z (hR a w hA) (hR b z hB)
    (fun f r h => SpillSafeProofs.asNoFrame_models sp frameLo a w f r h hA)
    (fun f r h => SpillSafeProofs.asNoFrame_models sp frameLo b z f r h hB)
private theorem spillBinTransferPure_unknown_of_isWalk_left {op : BinOp} {a b : SpillVal}
    (ha : a.isWalk = true) : spillBinTransferPure op a b = .unknown := by
  have hS : spillAddr a = a := by
    cases a
    all_goals first | rfl | exact Bool.noConfusion ha
  unfold spillBinTransferPure
  rw [hS]
  cases a
  case callerBox cl n z =>
    cases z
    all_goals try exact Bool.noConfusion ha
    cases op
    all_goals cases spillAddr b
    all_goals rfl
  all_goals first
    | exact Bool.noConfusion ha
    | (cases op
       all_goals rfl)
private theorem spillBinTransferPure_unknown_of_isWalk_right {op : BinOp} {a b : SpillVal}
    (hb : b.isWalk = true) : spillBinTransferPure op a b = .unknown := by
  have hS : spillAddr b = b := by
    cases b
    all_goals first | rfl | exact Bool.noConfusion hb
  unfold spillBinTransferPure
  rw [hS]
  cases b
  case callerBox cl n z =>
    cases z
    all_goals try exact Bool.noConfusion hb
    cases op
    all_goals cases spillAddr a
    all_goals rfl
  all_goals first
    | exact Bool.noConfusion hb
    | (cases op
       all_goals cases spillAddr a
       all_goals rfl)
private theorem spillBin_ixSpan_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {baseOff : Int} {bd : Nat} {w z : UInt64}
    (_hB0 : 0 ≤ baseOff) (hBLt : baseOff < 8 + (bd : Int))
    (hW : w = accPtr ACC_MEM_LO ws.accs ws.accs.length + UInt64.ofNat baseOff.toNat)
    (hIx : bd + z.toNat * 1 ≤ ws.ixLen.toNat) :
    (SpillVal.accWalkOff (.ixSpan (8 + bd - baseOff.toNat)) 0).ModelsWalk ws k sp frameLo (w + z) := by
  refine ⟨Int.le_refl _, by omega, baseOff.toNat + z.toNat, by omega, ?_⟩
  rw [hW, UInt64.add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
private theorem accWalk_add_const_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {kind : WalkKind} {w z : UInt64}
    (hA : (SpillVal.accWalk false kind).ModelsWalk ws k sp frameLo w)
    (hLt : (z.toNat : Int) < kind.maxOff) :
    (SpillVal.accWalkOff kind (z.toNat : Int)).ModelsWalk ws k sp frameLo (w + z) := by
  cases kind with
  | atEnd =>
    rcases hA with rfl
    exact ⟨Int.natCast_nonneg _, hLt, by rw [Int.toNat_natCast, UInt64.ofNat_toNat]⟩
  | atEndIx m =>
    rcases hA with ⟨hm, rfl⟩
    exact ⟨hm, Int.natCast_nonneg _, hLt, by rw [Int.toNat_natCast, UInt64.ofNat_toNat]⟩
  | fixed idx m nd =>
    rcases hA with ⟨hIdx, hm, hNd, rfl⟩
    exact ⟨hIdx, hm, hNd, Int.natCast_nonneg _, hLt, by rw [Int.toNat_natCast, UInt64.ofNat_toNat]⟩
  | someAcc nd =>
    rcases hA with ⟨idx, hk, hNd, rfl⟩
    exact ⟨Int.natCast_nonneg _, hLt, idx, hk, hNd, by rw [Int.toNat_natCast, UInt64.ofNat_toNat]⟩
  | nonDupOr idx =>
    simp only [WalkKind.maxOff] at hLt
    rcases hA with ⟨j, hj, hNd, rfl⟩ | ⟨hIdx, rfl⟩
    · exact ⟨Int.natCast_nonneg _, hLt, Or.inl ⟨j, hj, hNd, by rw [Int.toNat_natCast, UInt64.ofNat_toNat]⟩⟩
    · exact ⟨Int.natCast_nonneg _, hLt, Or.inr ⟨hIdx, by rw [Int.toNat_natCast, UInt64.ofNat_toNat]⟩⟩
  | progId =>
    rcases hA with rfl
    exact ⟨Int.natCast_nonneg _, hLt, by rw [Int.toNat_natCast, UInt64.ofNat_toNat]⟩
  | ixSpan rem =>
    rcases hA with ⟨bOff, hbOff, rfl⟩
    refine ⟨Int.natCast_nonneg _, hLt, bOff + z.toNat, ?_, ?_⟩
    · simp only [WalkKind.maxOff] at hLt
      omega
    · rw [UInt64.add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
  | accRead rem =>
    rcases hA with ⟨hLo, hHiW⟩
    simp only [WalkKind.maxOff] at hLt
    have hAdd : (w + z).toNat = w.toNat + z.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨Int.natCast_nonneg _, hLt, by omega, by
      rw [Int.toNat_natCast, hAdd]
      omega⟩
  | any | inBounds | nonDup | dup =>
    rcases hA with ⟨hSat, rfl⟩
    exact ⟨hSat, Int.natCast_nonneg _, hLt, by rw [Int.toNat_natCast, UInt64.ofNat_toNat]⟩
private theorem fixed_add_dataBound_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {idx m slack below : Nat} {baseOff : Int} {w z : UInt64}
    (hW : (SpillVal.accWalkOff (.fixed idx m true) baseOff).ModelsWalk ws k sp frameLo w)
    (hZ : (SpillVal.acc0 (.fixedDataBound idx slack below)).ModelsWalk ws k sp frameLo z)
    (hB0 : 0 ≤ baseOff) (hB88 : baseOff ≤ 88) :
    (SpillVal.accWalk false (.accRead 10248)).ModelsWalk ws k sp frameLo (w + z) := by
  rcases hW with ⟨hIdx, _, _, _, _, rfl⟩
  rcases hZ with ⟨hk, hNd, hZLe, _⟩
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hpk := ws.valid.accPtr_toNat hIdx
  have hRoom := accOffsetNat_nonDup_dataLen_room hk hNd
  have hNW := ws.valid.noWrap
  have hB : (accPtr ACC_MEM_LO ws.accs idx + UInt64.ofNat baseOff.toNat).toNat =
      (accPtr ACC_MEM_LO ws.accs idx).toNat + baseOff.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hAdd : ((accPtr ACC_MEM_LO ws.accs idx + UInt64.ofNat baseOff.toNat) + z).toNat =
      (accPtr ACC_MEM_LO ws.accs idx).toNat + baseOff.toNat + z.toNat := by
    rw [UInt64.toNat_add, hB, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩
private theorem accWalk_add_range_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {kind : WalkKind} {lo hi : Int} {w z : UInt64}
    (hA : (SpillVal.accWalk false kind).ModelsWalk ws k sp frameLo w)
    (hLo : 0 ≤ lo) (hLH : lo ≤ hi) (hHi : hi < kind.maxOff)
    (hZ : (SpillVal.range lo hi).Models sp frameLo z) :
    (SpillVal.accWalkOff (.accRead kind.maxOff.toNat) hi).ModelsWalk ws k sp frameLo (w + z) := by
  have hBd := accWalk_accRead_of_kind (r := kind.maxOff.toNat) hA (by omega)
  have hM := accRead_add_range_models (sp := sp) (frameLo := frameLo) (rem := kind.maxOff.toNat) (baseOff := 0)
    (Int.le_refl _) (by omega) hBd.1 (by simpa using hBd.2) hZ.2
  rwa [Int.zero_add] at hM
private theorem accWalkOff_add_range_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {kind : WalkKind} {baseOff lo hi : Int} {w z : UInt64}
    (hA : (SpillVal.accWalkOff kind baseOff).ModelsWalk ws k sp frameLo w)
    (hLo : 0 ≤ lo) (hLH : lo ≤ hi) (hB0 : 0 ≤ baseOff) (hHi : baseOff + hi < kind.maxOff)
    (hZ : (SpillVal.range lo hi).Models sp frameLo z) :
    (SpillVal.accWalkOff (.accRead kind.maxOff.toNat) (baseOff + hi)).ModelsWalk ws k sp frameLo (w + z) := by
  have hBd := accWalkOff_bounds (n := kind.maxOff.toNat - baseOff.toNat) (by omega) hA ⟨hB0, by omega⟩
  exact accRead_add_range_models (sp := sp) (frameLo := frameLo)
    hB0 (by omega) hBd.2 hBd.1 hZ.2
theorem spillBinTransferCore_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.ModelsWalk ws k sp frameLo w) (hB : b.ModelsWalk ws k sp frameLo z) :
    (spillBinTransferCore op a b).ModelsWalk ws k sp frameLo (evalBinOp op w z) := by
  unfold spillBinTransferCore
  split
  · rcases hA, hB with ⟨rfl, rfl⟩
    cases hc : op.evalConst w z with
    | none => exact trivial
    | some r =>
      simp only [Option.map_some, Option.getD_some, SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
      cases op
      all_goals simp only [BinOp.evalConst, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
        evalAlu32, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      all_goals try split at hc
      all_goals simp_all
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1
      rcases hB with rfl
      simpa [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64] using
        callerBox_hdrSafe_add_walk hA (Nat.le_refl _) hCond.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1
      rcases hA with rfl
      simpa [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, UInt64.add_comm] using
        callerBox_hdrSafe_add_walk hB (Nat.le_refl _) hCond.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hB
      simpa [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64] using
        callerBox_hdrSafe_add_walk hA (by omega) (by omega)
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hA
      have hComm : evalBinOp .add64 w z = z + w := UInt64.add_comm w z
      rw [hComm]
      exact callerBox_hdrSafe_add_walk hB (by omega) (by omega)
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      simp only [SpillVal.ModelsWalk] at hB
      simpa [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64] using
        callerBox_hdrSafe_add_walk hA (by omega) (by omega)
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      simp only [SpillVal.ModelsWalk] at hA
      have hComm : evalBinOp .add64 w z = z + w := UInt64.add_comm w z
      rw [hComm]
      exact callerBox_hdrSafe_add_walk hB (by omega) (by omega)
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hk, hDup⟩, rfl⟩
      cases (show z = 8 from hB)
      exact ⟨hk, rfl, accWalk_next_of_dup hk hDup⟩
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hk, hNd⟩, rfl⟩
      rcases hB with ⟨hk', _, rfl⟩
      exact ⟨hk, rfl, accWalk_next_of_nonDup hk hNd⟩
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, _, rfl⟩
      rcases hB with ⟨⟨_, hNd⟩, rfl⟩
      refine ⟨hk, rfl, ?_⟩
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      exact accWalk_next_of_nonDup hk hNd
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1
      rcases hB with rfl
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      exact accWalk_add_const_sound hA hCond.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1
      rcases hB with rfl
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      have hRes := accWalkOff_add_ofNat_sound hA hCond.1.2 hCond.2
      rwa [UInt64.ofNat_toNat] at hRes
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      exact accWalk_add_range_sound hA hCond.1.1.2 hCond.1.2 hCond.2 hB
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      exact accWalk_add_range_sound hB hCond.1.1.2 hCond.1.2 hCond.2 hA
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1.1
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      exact accWalkOff_add_range_sound hA hCond.1.1.1.2 hCond.1.1.2 hCond.1.2 hCond.2 hB
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1.1
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      exact accWalkOff_add_range_sound hB hCond.1.1.1.2 hCond.1.1.2 hCond.1.2 hCond.2 hA
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      rcases hCond.1.1.2 with rfl
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      exact fixed_add_dataBound_sound hA hB hCond.1.2 hCond.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      rcases hCond.1.1.2 with rfl
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      exact fixed_add_dataBound_sound hB hA hCond.1.2 hCond.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1
      rcases hB with rfl
      rcases hA with ⟨hk, hNd, hBound, hBelow⟩
      have hW := ws.valid.slotsValid _ hk
      unfold ValidAccSlot at hW
      simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hW
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      have hAdd : (w + z).toNat = w.toNat + z.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hk, hNd, by omega⟩
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1
      rcases hA with rfl
      rcases hB with ⟨hk, hNd, hBound⟩
      have hW := ws.valid.slotsValid _ hk
      unfold ValidAccSlot at hW
      simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hW
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      have hAdd : (w + z).toNat = w.toNat + z.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hk, hNd, by omega, by omega⟩
    · exact trivial
  · rcases hB with rfl
    rcases hA with ⟨hk, hNd, hMin, rfl⟩
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      cases binOp_beq_eq hCond.1
      refine ⟨hk, hNd, ?_⟩
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [hCond.2]
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      obtain ⟨⟨hOp, hPos⟩, hLe⟩ := hCond
      cases binOp_beq_eq hOp
      refine ⟨hk, hNd, ?_, ?_⟩
      all_goals simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      · rw [u64_add_neg_toNat hPos (by omega)]
        omega
      · exact Nat.le_of_lt_succ (UInt64.toNat_lt _)
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1
      refine ⟨hk, hNd, ?_, ?_⟩
      all_goals simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        omega
      · exact Nat.le_of_lt_succ (UInt64.toNat_lt _)
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨_, _, rfl⟩
      rcases hB with rfl
      exact rfl
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨_, _, _, rfl⟩
      rcases hB with rfl
      exact rfl
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with rfl
      rcases hB with ⟨_, _, rfl⟩
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      rfl
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with rfl
      rcases hB with ⟨_, _, _, rfl⟩
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      rfl
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1
      rcases hA with ⟨_, _, rfl⟩
      exact spillBin_ixSpan_sound hCond.1.2 hCond.2 rfl hB.2.2.2.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1
      rcases hA with ⟨_, _, _, rfl⟩
      exact spillBin_ixSpan_sound hCond.1.2 hCond.2 rfl hB.2.2.2.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1
      rcases hB with ⟨_, _, rfl⟩
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      exact spillBin_ixSpan_sound hCond.1.2 hCond.2 rfl hA.2.2.2.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1
      rcases hB with ⟨_, _, _, rfl⟩
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      exact spillBin_ixSpan_sound hCond.1.2 hCond.2 rfl hA.2.2.2.2
    · exact trivial
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1
      rcases hB with rfl
      rcases hA with ⟨hm, rfl, most⟩
      have hLen64 := ws.valid.lenLt64
      have hA' : (UInt64.ofNat ws.accs.length).toNat = ws.accs.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64]
      rw [hA'] at most
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      have left := u64_add_neg_toNat (w := UInt64.ofNat ws.accs.length) hCond.1.2 (by omega)
      rw [hA'] at left
      refine ⟨by omega, UInt64.toNat_inj.mp ?_, by omega⟩
      rw [left, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · split
      · rename_i _ hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases binOp_beq_eq hCond.1
        rcases hB with rfl
        rcases hA with ⟨hm, rfl, most⟩
        have hLen64 := ws.valid.lenLt64
        have hA' : (UInt64.ofNat ws.accs.length).toNat = ws.accs.length := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64]
        rw [hA'] at most
        simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
        have left := UInt64.toNat_sub_of_le (UInt64.ofNat ws.accs.length) z
          (UInt64.le_iff_toNat_le.mpr (by omega))
        rw [hA'] at left
        refine ⟨by omega, UInt64.toNat_inj.mp ?_, by omega⟩
        rw [left, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      · exact modelsWalk_of_models (spillBinTransferPure_isWalk op (.range _ _) (.const _))
          (spillBinTransferPure_sound sp frameLo op (.range _ _) (.const _) w z
            ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hA.2.2⟩ hB)
  · rcases hA with ⟨hl0, hlh, hWLo, hWHi, hIx⟩
    rcases hB with rfl
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      cases binOp_beq_eq hCond.1.1.1
      have hMulNW : w.toNat * z.toNat < 2 ^ 64 := by
        have : (w.toNat : Int) * (z.toNat : Int) ≤ _ * (z.toNat : Int) :=
          Int.mul_le_mul_of_nonneg_right hWHi (Int.natCast_nonneg _)
        omega
      have hW' : (evalBinOp .mul64 w z).toNat = w.toNat * z.toNat := by
        simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hMulNW]
      have hDiv : z.toNat * (_ / z.toNat) = _ := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hCond.1.2)
      have hLo : _ * (z.toNat : Int) ≤ (w.toNat : Int) * (z.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right hWLo (Int.natCast_nonneg _)
      have hHi : (w.toNat : Int) * (z.toNat : Int) ≤ _ * (z.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right hWHi (Int.natCast_nonneg _)
      have hLH : _ * (z.toNat : Int) ≤ _ * (z.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right hlh (Int.natCast_nonneg _)
      refine ⟨Int.mul_nonneg hl0 (Int.natCast_nonneg _), hLH, ?_, ?_, ?_⟩
      · rw [hW', Int.natCast_mul]
        exact hLo
      · rw [hW', Int.natCast_mul]
        exact hHi
      · rw [hW', Nat.mul_assoc, hDiv]
        exact hIx
    · split
      · rename_i _ hCond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        cases binOp_beq_eq hCond.1.1.1
        have hNW : w.toNat * 2 ^ z.toNat < 2 ^ 64 := by
          have : (w.toNat : Int) * (2 ^ z.toNat : Nat) ≤ _ * (2 ^ z.toNat : Nat) :=
            Int.mul_le_mul_of_nonneg_right hWHi (Int.natCast_nonneg _)
          omega
        have hW' := u64_lsh64_toNat_noWrap hCond.1.1.2 hNW
        have hDiv : 2 ^ z.toNat * (_ / 2 ^ z.toNat) = _ :=
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hCond.1.2)
        have hLo : _ * (2 ^ z.toNat : Nat) ≤ (w.toNat : Int) * (2 ^ z.toNat : Nat) :=
          Int.mul_le_mul_of_nonneg_right hWLo (Int.natCast_nonneg _)
        have hHi : (w.toNat : Int) * (2 ^ z.toNat : Nat) ≤ _ * (2 ^ z.toNat : Nat) :=
          Int.mul_le_mul_of_nonneg_right hWHi (Int.natCast_nonneg _)
        have hLH : _ * ((2 ^ z.toNat : Nat) : Int) ≤ _ * ((2 ^ z.toNat : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right hlh (Int.natCast_nonneg _)
        refine ⟨Int.mul_nonneg hl0 (Int.natCast_nonneg _), hLH, ?_, ?_, ?_⟩
        · rw [hW', Int.natCast_mul]
          exact hLo
        · rw [hW', Int.natCast_mul]
          exact hHi
        · rw [hW', Nat.mul_assoc, hDiv]
          exact hIx
      · exact modelsWalk_of_models (spillBinTransferPure_isWalk op (.range _ _) (.const z))
          (spillBinTransferPure_sound sp frameLo op (.range _ _) (.const z) w z ⟨hWLo, hWHi⟩ rfl)
  · rcases hA with ⟨_, _, hWLo, hWHi, _⟩
    cases hBW : b.isWalk
    · exact modelsWalk_of_models (spillBinTransferPure_isWalk op (.range _ _) b)
        (spillBinTransferPure_sound sp frameLo op (.range _ _) b w z ⟨hWLo, hWHi⟩
          (models_of_modelsWalk_not_walk hBW hB))
    · rw [spillBinTransferPure_unknown_of_isWalk_right hBW]
      exact trivial
  · rcases hB with ⟨_, _, hZLo, hZHi, _⟩
    cases hAW : a.isWalk
    · exact modelsWalk_of_models (spillBinTransferPure_isWalk op a (.range _ _))
        (spillBinTransferPure_sound sp frameLo op a (.range _ _) w z
          (models_of_modelsWalk_not_walk hAW hA) ⟨hZLo, hZHi⟩)
    · rw [spillBinTransferPure_unknown_of_isWalk_left hAW]
      exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, hNd, hW⟩
      cases (show z = 10343 from hB)
      refine ⟨hk, hNd, ?_⟩
      rw [hW]
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, hNd, hW⟩
      cases (show z = 0xfffffffffffffff8 from hB)
      refine ⟨hk, hNd, ?_⟩
      rw [hW]
      simp only [SerializedAccSpec.stride, hNd, Bool.false_eq_true, ↓reduceIte,
        evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, hNd, hW⟩
      cases (show z = 10343 from hB)
      refine ⟨hk, hNd, ?_⟩
      rw [hW]
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, hNd, hW⟩
      cases (show z = 0xfffffffffffffff8 from hB)
      refine ⟨hk, hNd, ?_⟩
      rw [hW]
      simp only [SerializedAccSpec.stride, hNd, Bool.false_eq_true, ↓reduceIte,
        evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
    · exact trivial
  · split
    · rename_i base h hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hkLe, hkIn⟩, from_, rfl, most⟩
      have hk := hkIn rfl
      cases (show z = 1 from hB)
      have hLen64 := ws.valid.lenLt64
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte] at from_ most ⊢
      have next : UInt64.ofNat (k - base) + 1 = UInt64.ofNat (k + 1 - base) := by
        rw [Nat.sub_add_comm from_, UInt64.ofNat_add]
        rfl
      rw [next]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at most
      refine ⟨⟨hk, rfl⟩, Nat.le_succ_of_le from_, rfl, ?_⟩
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    · have range := countRange_modelsWalk hA
      exact modelsWalk_of_models (spillBinTransferPure_isWalk op (.range _ _) (.const 1))
        (spillBinTransferPure_sound sp frameLo op (.range _ _) (.const 1) w z range hB)
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hkLe, hkIn⟩, rfl⟩
      have hk := hkIn rfl
      cases (show z = 1 from hB)
      have hLen64 := ws.valid.lenLt64
      have hOne : (1 : UInt64).toNat = 1 := rfl
      have hSubLt : ws.accs.length - k < 2 ^ 64 := by omega
      have hGe : (1 : UInt64) ≤ UInt64.ofNat (ws.accs.length - k) := by
        apply UInt64.le_iff_toNat_le.mpr
        rw [hOne, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSubLt]
        omega
      have hSub1 : UInt64.ofNat (ws.accs.length - k) - 1 = UInt64.ofNat (ws.accs.length - (k + 1)) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ hGe, hOne, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt hSubLt, Nat.mod_eq_of_lt (by omega)]
        change (ws.accs.length - k) - 1 = ws.accs.length - (k + 1)
        omega
      exact ⟨⟨hk, by simp⟩, by simp [WalkDir.Holds, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hSub1]⟩
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hkLe, hkIn⟩, rfl⟩
      have hk := hkIn rfl
      cases (show z = 0xffffffffffffffff from hB)
      have hLen64 := ws.valid.lenLt64
      have hNeg1 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
      have hAdd1 : UInt64.ofNat (ws.accs.length - k) + 0xffffffffffffffff =
          UInt64.ofNat (ws.accs.length - (k + 1)) := by
        apply UInt64.toNat_inj.mp
        have hA' : (UInt64.ofNat (ws.accs.length - k)).toNat = ws.accs.length - k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hB' : (UInt64.ofNat (ws.accs.length - (k + 1))).toNat = ws.accs.length - (k + 1) := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hSum : (ws.accs.length - k) + (2 ^ 64 - 1) = 2 ^ 64 + (ws.accs.length - (k + 1)) := by omega
        rw [UInt64.toNat_add, hA', hB', hNeg1, hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact ⟨⟨hk, by simp⟩, by simp [WalkDir.Holds, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hAdd1]⟩
    · exact trivial
  · replace hA := countRange_modelsWalk hA
    replace hB := countRange_modelsWalk hB
    cases hAW : (countRange a).isWalk
    · cases hBW : (countRange b).isWalk
      · exact modelsWalk_of_models (spillBinTransferPure_isWalk op _ _)
          (spillBinTransferPure_sound sp frameLo op _ _ w z
            (models_of_modelsWalk_not_walk hAW hA) (models_of_modelsWalk_not_walk hBW hB))
      · rw [spillBinTransferPure_unknown_of_isWalk_right hBW]
        exact trivial
    · rw [spillBinTransferPure_unknown_of_isWalk_left hAW]
      exact trivial
theorem spillBinTransfer_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.ModelsWalk ws k sp frameLo w) (hB : b.ModelsWalk ws k sp frameLo z) :
    (spillBinTransfer op a b).ModelsWalk ws k sp frameLo (evalBinOp op w z) := by
  have hCore := spillBinTransferCore_sound_walk ws k sp frameLo op a b w z hA hB
  unfold spillBinTransfer
  split
  case h_2 => exact hCore
  have hR : ∀ (v : SpillVal) (x : UInt64), v.ModelsWalk ws k sp frameLo x →
      ∀ l h, smallRange v = some (l, h) → l ≤ (x.toNat : Int) ∧ (x.toNat : Int) ≤ h := by
    intro v x m l h hv
    have r := SpillSafeProofs.spillRange_modelsWalk sp frameLo v x m
    unfold smallRange at hv
    dsimp only at hv
    split at hv
    case isFalse => cases hv
    simp only [Option.some.injEq] at hv
    simp only [Prod.mk.injEq] at hv
    obtain ⟨e1, e2⟩ := hv
    rw [e1, e2] at r
    exact r
  have hC := spillBinCoarse_sound sp frameLo op a b w z (hR a w hA) (hR b z hB)
    (fun _ _ h => asNoFrame_modelsWalk h hA) (fun _ _ h => asNoFrame_modelsWalk h hB)
  refine modelsWalk_of_models ?_ hC
  unfold spillBinCoarse
  dsimp only
  repeat' split
  all_goals first | rfl | (rename_i h; repeat' split at h
                           all_goals first | exact Option.noConfusion h | (cases h <;> rfl))
def spillFrameSlotRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (off : Int16) : SpillVal :=
  let bl : Int := -(stackAllocBytes : Int)
  if frameLo ≤ spLo + bl && bl ≤ off.toInt && off.toInt ≤ 0 && 0 ≤ spLo + off.toInt &&
      spHi + off.toInt < 2 ^ 64 then .stackPtr bl 0 off.toInt off.toInt else .unknown
def spillFrameSlot (sp frameLo : Int) (stackAllocBytes : Nat) (off : Int16) : SpillVal :=
  spillFrameSlotRange sp sp frameLo stackAllocBytes off
def spillPtrBelowAccLo (spHi : Int) (p : SpillVal) (n : Nat) : Bool :=
  match spillAddr p with
  | .stackPtr _ bh _ h => decide (spHi + bh ≤ 2 ^ 64 ∧ spHi + h + (n : Int) ≤ 0x400000000)
  | .regionPtr _ bh _ h => decide (0x200001000 + bh ≤ (2 : Int) ^ 64 ∧ 0x200001000 + h + (n : Int) ≤ 0x400000000)
  | .callerBox _ bytes .belowAcc => decide (n ≤ bytes)
  | _ => decide (n = 0)
/-! These ask the same of every entry's own value first: a key whose value passes has its first entry pass, so the
answer is that of looking every key up, without doing so. -/
private def SpillVal.countsAcc0 : SpillVal → Bool
  | .accCountGe m _ => decide (1 ≤ m)
  | _ => false
private def SpillVal.nonDupAcc0 : SpillVal → Bool
  | .acc0 (.state 0 true) | .accWalk false (.fixed 0 _ true) | .accWalkOff (.fixed 0 _ true) _ => true
  | _ => false
def SpillEnv.hasAcc0 (env : SpillEnv) : Bool :=
  env.entries.any fun p => SpillVal.countsAcc0 p.2 && SpillVal.countsAcc0 (env.get p.1)

/-- Some register says whether account `idx` is a copy of an earlier one. -/
def SpillEnv.hasState (env : SpillEnv) (idx : Nat) (isNonDup : Bool) : Bool :=
  env.entries.any fun p => p.2 == .acc0 (.state idx isNonDup) && env.get p.1 == .acc0 (.state idx isNonDup)

def SpillEnv.hasAcc0NonDup (env : SpillEnv) : Bool :=
  env.entries.any fun p => SpillVal.nonDupAcc0 p.2 && SpillVal.nonDupAcc0 (env.get p.1)

def SpillEnv.minIx (env : SpillEnv) : Nat :=
  env.entries.foldl (fun acc p => match env.get p.1 with
    | .accWalk false (.atEndIx m) => max acc m
    | _ => acc) 0
private theorem SpillEnv.hasAcc0_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (h : env.hasAcc0 = true) : 0 < ws.accs.length := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  replace hp := (Bool.and_eq_true_iff.mp hp).2
  simp only [SpillVal.countsAcc0] at hp
  have hM := hRegs p.1
  cases hG : env.get p.1
  all_goals simp only [hG] at hp hM
  all_goals try exact Bool.noConfusion hp
  simp only [decide_eq_true_eq] at hp
  exact Nat.lt_of_lt_of_le hp hM.1
private theorem SpillEnv.hasState_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {idx : Nat} {isNonDup : Bool}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (h : env.hasState idx isNonDup = true) :
    ∃ hk : idx < ws.accs.length, (ws.accs[idx]'hk).isDup = !isNonDup := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  replace hp := (Bool.and_eq_true_iff.mp hp).2
  have hM := hRegs p.1
  rw [beq_iff_eq.mp hp] at hM
  exact hM
theorem SpillEnv.hasAcc0NonDup_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (h : env.hasAcc0NonDup = true) :
    ∃ hk : 0 < ws.accs.length, (ws.accs[0]'hk).isDup = false := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  replace hp := (Bool.and_eq_true_iff.mp hp).2
  simp only [SpillVal.nonDupAcc0] at hp
  have hM := hRegs p.1
  cases hv : env.get p.1
  all_goals rw [hv] at hp hM
  all_goals try exact Bool.noConfusion hp
  · rename_i v0
    cases v0
    all_goals try exact Bool.noConfusion hp
    rename_i idx nd
    cases idx
    all_goals try exact Bool.noConfusion hp
    cases nd
    all_goals try exact Bool.noConfusion hp
    exact hM
  · rename_i nxt kind
    cases nxt
    all_goals try exact Bool.noConfusion hp
    cases kind
    all_goals try exact Bool.noConfusion hp
    rename_i idx m nd
    cases idx
    all_goals try exact Bool.noConfusion hp
    cases nd
    all_goals try exact Bool.noConfusion hp
    exact hM.2.2.1 rfl
  · rename_i kind off
    cases kind
    all_goals try exact Bool.noConfusion hp
    rename_i idx m nd
    cases idx
    all_goals try exact Bool.noConfusion hp
    cases nd
    all_goals try exact Bool.noConfusion hp
    exact hM.2.2.1 rfl
private theorem SpillEnv.minIx_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)) :
    env.minIx ≤ ws.ixLen.toNat := by
  have go : ∀ (xs : List (VReg × SpillVal)) (acc : Nat), acc ≤ ws.ixLen.toNat →
      xs.foldl (fun a p => match env.get p.1 with
        | .accWalk false (.atEndIx m) => max a m
        | _ => a) acc ≤ ws.ixLen.toNat := by
    intro xs
    induction xs with
    | nil =>
      intro acc hAcc
      exact hAcc
    | cons p rest ih =>
      intro acc hAcc
      apply ih
      have hM := hRegs p.1
      cases hG : env.get p.1 with
      | accWalk next kind =>
        cases next with
        | false =>
          cases kind with
          | atEndIx m =>
            rw [hG] at hM
            simpa [hG] using Nat.max_le.mpr ⟨hAcc, hM.1⟩
          | _ => simpa [hG] using hAcc
        | true => simpa [hG] using hAcc
      | _ => simpa [hG] using hAcc
  exact go env.entries 0 (Nat.zero_le _)
def SpillEnv.maxAccCountGe (env : SpillEnv) : Nat :=
  env.entries.foldl (fun acc p => match env.get p.1 with
    | .accCountGe m _ | .accRem m _ => max acc m
    | _ => acc) 0
private theorem SpillEnv.maxAccCountGe_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)) :
    env.maxAccCountGe ≤ ws.accs.length := by
  have go : ∀ (xs : List (VReg × SpillVal)) (acc : Nat), acc ≤ ws.accs.length →
      xs.foldl (fun a p => match env.get p.1 with
        | .accCountGe m _ | .accRem m _ => max a m
        | _ => a) acc ≤ ws.accs.length := by
    intro xs
    induction xs with
    | nil =>
      intro acc hAcc
      exact hAcc
    | cons p rest ih =>
      intro acc hAcc
      apply ih
      have hM := hRegs p.1
      cases hG : env.get p.1 with
      | accCountGe m _ | accRem m _ =>
        rw [hG] at hM
        simpa [hG] using Nat.max_le.mpr ⟨hAcc, hM.1⟩
      | _ => simpa [hG] using hAcc
  exact go env.entries 0 (Nat.zero_le _)
def findPtrUpper (env : SpillEnv) (r : VReg) : Option Nat :=
  env.affRels.findSome? fun rel => match rel with
    | .ptrUpper p hi => if p == r then some hi else none
    | _ => none
private theorem findPtrUpper_sound {env : SpillEnv} {st : IRState} {r : VReg} {hi : Nat}
    (hAff : ∀ rel ∈ env.affRels, rel.Models st) (hFind : findPtrUpper env r = some hi) :
    0x400000000 ≤ (st.vregs r).toNat ∧ (st.vregs r).toNat ≤ 0x400000000 + hi := by
  unfold findPtrUpper at hFind
  obtain ⟨rel, hMem, hR⟩ := List.exists_of_findSome?_eq_some hFind
  cases rel with
  | ptrUpper p hi' =>
    dsimp only at hR
    split at hR
    · rename_i hEq
      rcases Option.some.inj hR with rfl
      have h0 := hAff (.ptrUpper p hi') hMem
      simpa [AffRel.Models, beq_iff_eq.mp hEq] using h0
    · cases hR
  | _ => cases hR
def accSpanAdd (env : SpillEnv) (p o : VReg) : Option SpillVal :=
  let direct := env.affRels.findSome? fun rel => match rel with
    | .accSpan b (some o') rem pad =>
        if b == p && o' == o then
          let minRem := max 0 (spillRange (env.get rem)).1
          let remBytes := minRem.toNat + pad
          if 0 < remBytes then some (.accWalk false (.accRead remBytes)) else none
        else none
    | _ => none
  direct.orElse fun _ =>
    match env.affRels.findSome? (fun rel => match rel with
      | .lin d src 1 c => if d == o then some (src, c) else none
      | _ => none) with
    | some (o0, c) =>
        env.affRels.findSome? fun rel => match rel with
          | .accSpan b (some o') rem pad =>
              if b == p && o' == o0 then
                let minRem := max 0 (spillRange (env.get rem)).1
                if c < minRem.toNat + pad then some (.accWalk false (.accRead (minRem.toNat + pad - c))) else none
              else none
          | _ => none
    | none => none
def affRelsAfterBinOp (env : SpillEnv) (op : BinOp) (d l r : VReg) : List AffRel :=
  let base := env.affRels.filter (!·.touches d)
  if d == l || d == r then base
  else
    let added : List AffRel :=
      if op == .add64 then
        let stepSpans := env.affRels.flatMap fun rel => match rel with
          | .accSpan b (some o) remA pad =>
              if (o == l || o == r) && b != d then
                let addend := if o == l then r else l
                env.affRels.filterMap fun rel2 => match rel2 with
                  | .subEq remNew remA' sub =>
                      if remA' == remA && sub == addend && remNew != d then
                        some (.accSpan b (some d) remNew pad)
                      else none
                  | _ => none
              else []
          | _ => []
        .addEq d l r :: stepSpans
      else if op == .sub64 && env.affRels.contains (.leReg r l) then
        [.subEq d l r]
      else []
    added ++ base
def affRelsAfterBinImm (env : SpillEnv) (op : BinOp) (d l : VReg) (imm64 : UInt64) : List AffRel :=
  let base := env.affRels.filter (!·.touches d)
  if d == l then base
  else
    let (lo, hi) := spillRange (env.get l)
    let added : List AffRel :=
      if op == .mul64 && 0 ≤ lo && hi * (imm64.toNat : Int) < 2 ^ 64 then
        [.lin d l imm64.toNat 0]
      else if op == .lsh64 && 0 ≤ lo && imm64.toNat < 64 &&
          hi * (2 ^ imm64.toNat : Nat) < 2 ^ 64 then
        [.lin d l (2 ^ imm64.toNat) 0]
      else if op == .add64 && 0 ≤ lo && hi + (imm64.toNat : Int) < 2 ^ 64 then
        (env.affRels.filterMap fun rel =>
          match rel with
          | .lin l' src sc ad => if l' == l && src != d then some (.lin d src sc (ad + imm64.toNat)) else none
          | _ => none) ++ [.lin d l 1 imm64.toNat]
      else if op == .add64 && imm64 == 0xffffffffffffffff && 1 ≤ lo && hi < 2 ^ 64 then
        env.affRels.flatMap fun rel =>
          match rel with
          | .sum a b sc tot =>
            if b == l && a != d then
              env.affRels.filterMap fun rel2 =>
                match rel2 with
                | .lin a' a1 1 sc1 =>
                    if a1 == a && sc1 == sc && a' != d then some (.sum a' d sc tot) else none
                | _ => none
            else []
          | _ => []
      else []
    let spanAdded : List AffRel :=
      if op == .add64 then
        let k : Nat := 2 ^ 64 - imm64.toNat
        let decRem := if 0 < k && (k : Int) ≤ lo && hi < 2 ^ 64 then
            env.affRels.filterMap fun rel => match rel with
              | .accSpan b o? rem pad =>
                  if rem == l && b != d && (o?.map (· != d) |>.getD true) then
                    some (.accSpan b o? d (pad + k))
                  else none
              | _ => none
          else []
        let incOff := env.affRels.filterMap fun rel => match rel with
          | .accSpan b (some o) rem pad =>
              if o == l && imm64.toNat ≤ pad && b != d && rem != d then
                some (.accSpan b (some d) rem (pad - imm64.toNat))
              else none
          | _ => none
        let linOff := env.affRels.filterMap fun rel => match rel with
          | .accSpan _ (some o) rem pad =>
              let loR := max 0 (spillRange (env.get rem)).1
              if o == l && imm64.toNat < loR.toNat + pad then some (.lin d l 1 imm64.toNat) else none
          | _ => none
        decRem ++ incOff ++ linOff
      else []
    let ptrAdded : List AffRel :=
      if op == .add64 then
        match findPtrUpper env l with
        | some hiP => if 0x400000000 + hiP + imm64.toNat < 2 ^ 64 then [.ptrUpper d (hiP + imm64.toNat)] else []
        | none => []
      else []
    (ptrAdded ++ spanAdded) ++ (added ++ base)
def stackSlotsAfterStoreStack (spLo spHi : Int) (slots : List (Int × SpillVal))
    (off : Int16) (sz : MemSize) (val : SpillVal) : List (Int × SpillVal) :=
  let o := off.toInt
  let n : Int := rodataStride sz
  if 0 ≤ spLo + o && spHi + o + n ≤ 2 ^ 64 then
    let kept := slots.filter fun sl => decide (sl.1 + 8 ≤ o ∨ o + n ≤ sl.1)
    if sz == .b8 && 0x200000000 ≤ spLo + o && spHi + o + 8 ≤ 0x400000000 &&
        val != .unknown && val.isWalkIdxFree && !val.isCallerBox then
      (o, val) :: kept
    else kept
  else []
def storeDstAboveAccLo (dst : SpillVal) (n : Nat) : Bool :=
  match spillAddr dst with
  | .inputPtr l h => decide (0 ≤ l ∧ 0x400000000 + h + (n : Int) ≤ 2 ^ 64)
  | .accWalkOff kind off => decide (0 ≤ off ∧ off + (n : Int) ≤ kind.maxOff)
  | _ => false
def stackSlotsAfterStore (slots : List (Int × SpillVal)) (dst : SpillVal) (sz : MemSize) :
    List (Int × SpillVal) :=
  if storeDstAboveAccLo dst (rodataStride sz) then slots else []
private def pointsIntoInput (v : SpillVal) : Bool :=
  match spillAddr v with
  | .inputPtr .. | .accWalk .. | .accWalkOff .. => true
  | _ => false
/-- The box slots after a store of `val` at `off` behind `base`; `dst` is that address. A store into a buffer of
`alloc` records a pointer into the input and keeps only words behind the same base that it does not touch. -/
def boxSlotsAfterStore (slots : List (VReg × Int × SpillVal)) (dst : SpillVal) (sz : MemSize)
    (base : VReg) (off : Int16) (val : SpillVal) : List (VReg × Int × SpillVal) :=
  let o := off.toInt
  let n : Int := rodataStride sz
  if storeDstAboveAccLo dst (rodataStride sz) then slots else
  match dst with
  | .regionPtr _ _ l h =>
      if 0 ≤ o && framesEnd ≤ 0x200001000 + l && h + n ≤ regionTop then
        let kept := slots.filter fun bs => bs.1 == base && decide (bs.2.1 + 8 ≤ o ∨ o + n ≤ bs.2.1)
        if sz == .b8 && pointsIntoInput val && val.isWalkIdxFree && !val.isCallerBox then
          (base, o, val) :: kept
        else kept
      else []
  | _ => []
def boxSlotsAfterStoreStack (spLo spHi : Int) (slots : List (VReg × Int × SpillVal))
    (off : Int16) (sz : MemSize) : List (VReg × Int × SpillVal) :=
  let o := off.toInt
  let n : Int := rodataStride sz
  if -4096 ≤ o && 0 ≤ spLo + o && spHi + o + n ≤ framesEnd then slots else []
def lookupStackSlot (slots : List (Int × SpillVal)) (dst : SpillVal) : Option SpillVal :=
  match spillAddr dst with
  | .stackPtr _ _ l h => if l == h then (slots.find? fun sl => sl.1 == l).map Prod.snd else none
  | _ => none
def lookupBoxSlot (slots : List (VReg × Int × SpillVal)) (base : VReg) (off : Int16) : Option SpillVal :=
  let o := off.toInt
  if 0 ≤ o then (slots.find? fun bs => bs.1 == base && bs.2.1 == o).map (·.2.2) else none
private def fixedAccDupIdx? (env : SpillEnv) (base : VReg) : Option Nat :=
  match env.get base with
  | .accWalk false (.fixed idx _ _) => if idx < env.maxAccCountGe then some idx else none
  | _ => none
private def fixedAccNonDupIdx? (env : SpillEnv) (base : VReg) : Option Nat :=
  match env.get base with
  | .accWalk false (.fixed idx _ true) => some idx
  | _ => none
/-- The account that starts at a pointer into the input, and how long the instruction data is at least. -/
private def accStart : SpillVal → Option (Nat × Nat)
  | .inputPtr 8 8 => some (0, 0)
  | .accWalk false (.fixed idx minIx _) => some (idx, minIx)
  | _ => none
private def stepBy (env : SpillEnv) (p n : VReg) : Option SpillVal :=
  match accStart (env.get p), env.get n with
  | some (idx, minIx), .acc0 (.stride i true) =>
      if idx == i then some (.accWalk false (.fixed (idx + 1) (max minIx env.minIx))) else none
  | _, _ => none
/-- The step to the next account, written in place: from an account that is no copy, its size further on. -/
def nextAcc (env : SpillEnv) (l r : VReg) : Option SpillVal := (stepBy env l r).orElse fun _ => stepBy env r l
/-- The step to the next account, written in place: from a copy of an earlier account, eight bytes on. -/
def nextAccDup (env : SpillEnv) (l : VReg) (n : UInt64) : Option SpillVal :=
  let start := if env.get l == .inputPtr 0 0 && n == 16 then some (0, 0)
    else if n == 8 then accStart (env.get l) else none
  match start with
  | some (idx, minIx) =>
      if env.hasState idx false then some (.accWalk false (.fixed (idx + 1) (max minIx env.minIx))) else none
  | none => none
theorem nextAcc_notBox (env : SpillEnv) (l r : VReg) : ((nextAcc env l r).getD .unknown).isCallerBox = false := by
  have step : ∀ p n : VReg, ((stepBy env p n).getD .unknown).isCallerBox = false := by
    intro p n
    unfold stepBy
    split
    · split
      all_goals rfl
    · rfl
  unfold nextAcc
  cases first : stepBy env l r with
  | none => exact step r l
  | some v =>
    have := step l r
    rw [first] at this
    exact this
theorem nextAccDup_notBox (env : SpillEnv) (l : VReg) (n : UInt64) :
    ((nextAccDup env l n).getD .unknown).isCallerBox = false := by
  unfold nextAccDup
  dsimp only
  split
  · split
    all_goals rfl
  · rfl
private theorem accStart_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {v : SpillVal} {w : UInt64}
    {idx minIx : Nat} (start : accStart v = some (idx, minIx)) (holds : v.ModelsWalk ws k sp frameLo w) :
    minIx ≤ ws.ixLen.toNat ∧ w = accPtr ACC_MEM_LO ws.accs idx := by
  unfold accStart at start
  split at start
  · cases start
    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at holds
    have first : (ACC_MEM_LO + 8).toNat = 0x400000000 + 8 := by decide
    rw [accWalk_zero]
    exact ⟨Nat.zero_le _, UInt64.toNat_inj.mp (by omega)⟩
  · cases start
    exact ⟨holds.2.1, holds.2.2.2⟩
  · cases start
private theorem stepBy_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)) {p n : VReg} {v : SpillVal}
    (next : stepBy env p n = some v) : v.ModelsWalk ws k sp frameLo (st.vregs p + st.vregs n) := by
  unfold stepBy at next
  split at next
  · rename_i idx minIx i start size
    split at next
    · rename_i same
      cases next
      cases beq_iff_eq.mp same
      have ⟨long, at_⟩ := accStart_sound start (hRegs p)
      have bytes := hRegs n
      rw [size] at bytes
      obtain ⟨hk, notDup, is⟩ := bytes
      refine ⟨hk, Nat.max_le.mpr ⟨long, env.minIx_sound hRegs⟩, fun h => Bool.noConfusion h, ?_⟩
      rw [at_, is]
      exact accWalk_next_of_nonDup hk notDup
    · cases next
  · cases next
private theorem nextAcc_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)) {l r : VReg} {v : SpillVal}
    (next : nextAcc env l r = some v) : v.ModelsWalk ws k sp frameLo (st.vregs l + st.vregs r) := by
  unfold nextAcc at next
  cases first : stepBy env l r with
  | some u =>
    rw [first] at next
    cases next
    exact stepBy_sound hRegs first
  | none =>
    rw [first] at next
    rw [UInt64.add_comm]
    exact stepBy_sound hRegs next
private theorem nextAccDup_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)) {l : VReg} {n : UInt64} {v : SpillVal}
    (next : nextAccDup env l n = some v) : v.ModelsWalk ws k sp frameLo (st.vregs l + n) := by
  have step : ∀ idx minIx : Nat, minIx ≤ ws.ixLen.toNat → st.vregs l + n = accPtr ACC_MEM_LO ws.accs idx + 8 →
      (if env.hasState idx false then some (SpillVal.accWalk false (.fixed (idx + 1) (max minIx env.minIx)))
        else none) = some v → v.ModelsWalk ws k sp frameLo (st.vregs l + n) := by
    intro idx minIx long at_ eq
    split at eq
    · rename_i known
      cases eq
      obtain ⟨hk, dup⟩ := env.hasState_sound hRegs known
      refine ⟨hk, Nat.max_le.mpr ⟨long, env.minIx_sound hRegs⟩, fun h => Bool.noConfusion h, ?_⟩
      rw [at_]
      exact accWalk_next_of_dup hk dup
    · cases eq
  have holds := hRegs l
  unfold nextAccDup at next
  dsimp only at next
  by_cases base : (env.get l == .inputPtr 0 0 && n == 16) = true
  · simp only [base, ↓reduceIte] at next
    simp only [Bool.and_eq_true, beq_iff_eq] at base
    rw [base.1] at holds
    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at holds
    have low : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have is : st.vregs l = ACC_MEM_LO := UInt64.toNat_inj.mp (by omega)
    refine step 0 0 (Nat.zero_le _) ?_ next
    rw [accWalk_zero, is, base.2]
    decide
  · simp only [base] at next
    by_cases eight : (n == 8) = true
    · simp only [eight, ↓reduceIte] at next
      cases start : accStart (env.get l) with
      | none =>
        rw [start] at next
        cases next
      | some at_ =>
        rw [start] at next
        have ⟨long, is⟩ := accStart_sound start holds
        exact step at_.1 at_.2 long (by rw [is, beq_iff_eq.mp eight]) next
    · simp only [eight] at next
      cases next
/-- The buffer of an `alloc` of `size` bytes: somewhere between `lo` and the cell, both as offsets from the entry
frame's `r10`. `lo` is the certificate's floor, above every frame; without one the result is not followed. -/
def spillAllocVal (lo : Option Int) (size : Int32) : SpillVal :=
  let top : Int := 0x3EFF8  -- `stackCell - 0x200001000`
  match lo with
  | some lo => if 0 ≤ size.toInt && lo ≤ top - size.toInt then
      .regionPtr lo top lo (top - size.toInt) else .unknown
  | none => .unknown
def spillStmtEnvRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv)
    (s : Stmt) (useWalk : Bool := false) (accClean : Bool := true) (allocLo : Option Int := none) : SpillEnv :=
  match s with
  | .constImm d val => env.set d (.const val)
  | .constRodata d _ => env.set d .rodataPtr
  | .alloc d size =>
      -- The count in `stackCell` changes, so no slot at or above the cell survives. None is, in a real frame.
      let e := env.set d (spillAllocVal allocLo size)
      { e with stackSlots := e.stackSlots.filter fun sl => decide (spHi + sl.1 + 8 ≤ 0x20003FFF8),
               boxSlots := if spHi ≤ 0x20003FFF8 then e.boxSlots else [] }
  | .mov d src => env.set d (env.get src)
  | .binOp op d l r =>
      let ptrAdd (p rIdx : VReg) : Option SpillVal :=
        match findPtrUpper env p, env.get rIdx with
        | some hiP, .range loR hiR =>
            if 0 ≤ loR && loR ≤ hiR && 0x400000000 + (hiP : Int) + hiR < 2 ^ 64 then
              some (.inputPtr loR ((hiP : Int) + hiR))
            else none
        | _, _ => none
      let v :=
        if useWalk && accClean && op == .add64 && (nextAcc env l r).isSome then (nextAcc env l r).getD .unknown
        else if useWalk && op == .add64 && ((ptrAdd l r).isSome || (ptrAdd r l).isSome) then
          ((ptrAdd l r).orElse (fun _ => ptrAdd r l)).getD .unknown
        else if useWalk && op == .add64 && ((accSpanAdd env l r).isSome || (accSpanAdd env r l).isSome) then
          ((accSpanAdd env l r).orElse (fun _ => accSpanAdd env r l)).getD .unknown
        else spillBinTransfer op (env.get l) (env.get r)
      if useWalk then
        ⟨(d, v) :: env.entries, affRelsAfterBinOp env op d l r, env.stackSlots,
          env.boxSlots.filter (·.1 != d)⟩
      else env.set d v
  | .binImm op d l i =>
      let imm64 := if op.is32 then zeroExt32 i else signExt32 i
      let v :=
        if useWalk && accClean && op == .add64 && (nextAccDup env l imm64).isSome then
          (nextAccDup env l imm64).getD .unknown
        else spillBinTransfer op (env.get l) (.const imm64)
      if useWalk then
        ⟨(d, v) :: env.entries, affRelsAfterBinImm env op d l imm64, env.stackSlots,
          env.boxSlots.filter (·.1 != d)⟩
      else env.set d v
  | .cmp op d l r =>
      env.set d ((spillCmp op (env.get l) (env.get r)).map (fun b => .const (if b then 1 else 0)) |>.getD (.range 0 1))
  | .stackAddr d off => env.set d (spillFrameSlotRange spLo spHi frameLo stackAllocBytes off)
  | .load sz d base off =>
      env.set d (
        if useWalk && accClean && sz == .b8 && off == 0 && env.get base == .inputPtr 0 0 then .accCount
        else if useWalk && accClean && sz == .b1 && off == 0 &&
            (match env.get base with
             | .accWalk false .inBounds | .accWalk false .nonDup | .accWalk false .dup => true
             | _ => false) then .accDupByte
        else if useWalk && accClean && sz == .b8 && off == 80 &&
            env.get base == .accWalk false .nonDup then .accWalkDataLen
        else if useWalk && accClean && sz == .b8 && off == 0 &&
            (match env.get base with
             | .accWalk false .atEnd | .accWalk false (.atEndIx _) => true
             | _ => false) then .accIxLen
        else if useWalk && accClean && sz == .b1 && env.hasAcc0 &&
            ((off == 8 && env.get base == .inputPtr 0 0) ||
             (off == 0 && env.get base == .inputPtr 8 8)) then .acc0 .dupByte
        else if useWalk && accClean && sz == .b8 && env.hasState 0 true &&
            ((off == 88 && env.get base == .inputPtr 0 0) ||
             (off == 80 && env.get base == .inputPtr 8 8)) then .acc0 .dataLen
        else if useWalk && accClean && sz == .b1 && off == 0 && (fixedAccDupIdx? env base).isSome then
          match fixedAccDupIdx? env base with | some idx => .acc0 (.fixedDup idx) | none => .unknown
        else if useWalk && accClean && sz == .b8 && off == 80 && (fixedAccNonDupIdx? env base).isSome then
          match fixedAccNonDupIdx? env base with | some idx => .acc0 (.fixedDataLen idx 0) | none => .unknown
        else if useWalk && sz == .b8 then
          ((lookupStackSlot env.stackSlots (spillShiftAddrRange spLo spHi (env.get base) off)).orElse
            (fun _ => lookupBoxSlot env.boxSlots base off)).getD .unknown
        else if useWalk && sz == .b1 then .range 0 255
        else if useWalk && sz == .b2 then .range 0 65535
        else if useWalk && sz == .b4 then .range 0 4294967295
        else .unknown)
  | .neg64 d _ | .loadStack _ d _ | .rodataLoad _ d _ _ _ => env.set d .unknown
  | .syscall (some d) _ _ =>
      let e := env.set d .unknown
      if useWalk then ⟨e.entries, e.affRels, [], []⟩ else e
  | .syscall none _ _ => if useWalk then ⟨env.entries, env.affRels, [], []⟩ else env
  | .store sz b o v =>
      if useWalk then
        let dst := spillShiftAddrRange spLo spHi (env.get b) o
        ⟨env.entries, env.affRels, stackSlotsAfterStore env.stackSlots dst sz,
          boxSlotsAfterStore env.boxSlots dst sz b o (env.get v)⟩
      else env
  | .storeImm sz b o _ =>
      if useWalk then
        let dst := spillShiftAddrRange spLo spHi (env.get b) o
        ⟨env.entries, env.affRels, stackSlotsAfterStore env.stackSlots dst sz,
          boxSlotsAfterStore env.boxSlots dst sz b o .unknown⟩
      else env
  | .storeStack sz o v =>
      if useWalk then
        ⟨env.entries, env.affRels,
          stackSlotsAfterStoreStack spLo spHi env.stackSlots o sz (env.get v),
          boxSlotsAfterStoreStack spLo spHi env.boxSlots o sz⟩
      else env
  | .storeStackImm sz o imm =>
      if useWalk then
        ⟨env.entries, env.affRels,
          stackSlotsAfterStoreStack spLo spHi env.stackSlots o sz (.const (signExt32 imm)),
          boxSlotsAfterStoreStack spLo spHi env.boxSlots o sz⟩
      else env
  | .call .. => env
  | .callTagWord t w _ _ => (env.set t .unknown).set w .unknown
def spillStmtEnv (sp frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → SpillEnv :=
  spillStmtEnvRange sp sp frameLo stackAllocBytes env
/-- Exact `(pointer, byteLen)` output buffers unconditionally overwritten on success by syscall `sym`. -/
def syscallWriteSpans (env : SpillEnv) (sym : String) (args : Array VReg) : List (SpillVal × Nat) :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  if sym == "sol_memset_" || sym == "sol_memcpy_" then
    match a 2 with
    | .const n => [(a 0, n.toNat)]
    | _ => []
  else if sym == "sol_memcmp_" then [(a 3, 4)]
  else if sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" then [(a 2, 32)]
  else if sym == "sol_get_clock_sysvar" then [(a 0, 40)]
  else if sym == "sol_get_rent_sysvar" then [(a 0, 24)]
  else []

/-- Check that a syscall's memory-writing arguments are verified spill-disjoint (or reject). -/
def checkSpillSyscallWrites (env : SpillEnv) (sym : String) (args : Array VReg) : Bool :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  if sym == "sol_log_" || sym == "sol_log_64_" ||
      sym == "sol_log_compute_units_" || sym == "sol_set_return_data" then true
  else if sym == "sol_memcpy_" || sym == "sol_memmove_" || sym == "sol_memset_" then
    match a 2 with
    | .const n => spillWritable (a 0) n.toNat
    | .range _ h | .bits _ h _ _ => decide (0 ≤ h) && spillWritable (a 0) h.toNat
    | _ => false
  else if sym == "sol_memcmp_" || sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" ||
      sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar" then
    (syscallWriteSpans env sym args).all fun pn => spillWritable pn.1 pn.2
  else if sym == "sol_secp256k1_recover" then spillWritable (a 3) 64
  else if sym == "sol_create_program_address" then spillWritable (a 3) 32
  else if sym == "sol_try_find_program_address" then
    spillWritable (a 3) 32 && spillWritable (a 4) 1
  else if sym == "sol_invoke_signed_c" then
    -- only a call without account infos: it writes nothing. The 40 bytes of the instruction are read.
    a 2 == .const 0 && spillWritable (a 0) 40
  else if sym == "sol_get_return_data" then
    match a 1 with
    | .const n => n == 0 || (spillWritable (a 0) n.toNat && spillWritable (a 2) 32)
    | .range _ h | .bits _ h _ _ =>
        decide (0 ≤ h) && (h == 0 || (spillWritable (a 0) h.toNat && spillWritable (a 2) 32))
    | _ => false
  else false
def stmtWalkMemSafe (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (_env : SpillEnv) : Stmt → Bool
  | .storeStack sz o _ | .storeStackImm sz o _ =>
      spillPtrBelowAccLo spHi (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
  | .syscall .. => false
  | _ => true
def spillStoreBodyPreservesHeader (env : SpillEnv) (dst : SpillVal) (n : Nat) : Bool :=
  match dst with
  | .accWalkOff kind off => isNonDupBodySpan kind off n
  | .inputPtr l h => env.hasAcc0NonDup && isAcc0BodySpan l h n
  | .callerBox _ bytes z => z.preservesHdr && decide (n ≤ bytes)
  | _ => false
def spillStorePreservesHeader (spHi : Int) (env : SpillEnv) (dst : SpillVal) (n : Nat) : Bool :=
  spillPtrBelowAccLo spHi dst n || spillStoreBodyPreservesHeader env dst n
def syscallPreservesAccClean (spHi : Int) (env : SpillEnv) (sym : String) (args : Array VReg) : Bool :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  match sym with
  | "sol_log_" | "sol_log_64_" | "sol_log_compute_units_" | "sol_set_return_data" => true
  | "sol_memcmp_" => spillPtrBelowAccLo spHi (a 3) 4
  | "sol_sha256" | "sol_keccak256" | "sol_blake3" => spillPtrBelowAccLo spHi (a 2) 32
  | "sol_get_clock_sysvar" => spillPtrBelowAccLo spHi (a 0) 40
  | "sol_get_rent_sysvar" => spillPtrBelowAccLo spHi (a 0) 24
  | "sol_try_find_program_address" =>
      spillPtrBelowAccLo spHi (a 3) 32 && spillPtrBelowAccLo spHi (a 4) 1
  | "sol_create_program_address" => spillPtrBelowAccLo spHi (a 3) 32
  | "sol_invoke_signed_c" => a 2 == .const 0
  | _ => false
def spillStmtClean (spLo spHi : Int) (env : SpillEnv) (s : Stmt) (accClean : Bool := true) : Bool :=
  match s with
  | .store sz b o _ | .storeImm sz b o _ =>
      accClean && spillStorePreservesHeader spHi env (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz)
  | .syscall _ sym args =>
      accClean && syscallPreservesAccClean spHi env sym args
  | .call .. => false
  | _ => accClean
def checkSpillStmtRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (useWalk : Bool := false) (accClean : Bool := true)
    (allocLo : Option Int := none) : Bool :=
  let writeOk := match s with
    | .store sz b o _ | .storeImm sz b o _ =>
        let dst := spillShiftAddrRange spLo spHi (preEnv.get b) o
        spillWritable dst (rodataStride sz) ||
          (useWalk && match dst with
            | .accWalkOff kind off =>
                decide (0 < rodataStride sz ∧ 0 ≤ off ∧ off + (rodataStride sz : Int) ≤ kind.maxOff)
            | .callerBox _ bytes _ => decide (rodataStride sz ≤ bytes)
            | _ => false)
    | .storeStack sz o _ | .storeStackImm sz o _ =>
        spillWritable (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
    | .syscall _ sym args => checkSpillSyscallWrites preEnv sym args
    -- The write to the cell is below no frame's spills; an `alloc` with no room below the floor is refused.
    | .alloc _ size => spillAllocVal allocLo size != .unknown
    | .callTagWord .. => false -- not yet: no spill summary for a call with two result words
    | _ => true
  writeOk && (!useWalk || stmtWalkMemSafe spLo spHi frameLo stackAllocBytes preEnv s) &&
    (spillStmtEnvRange spLo spHi frameLo stackAllocBytes preEnv s useWalk accClean allocLo).le postEnv

theorem SpillVal.le_refl (v : SpillVal) : SpillVal.le v v = true := by
  simp [SpillVal.le]

/-- `checkSpillStmtRange` of a statement against the env it produces. `SpillEnv.le` of an env with itself looks every
    entry and relation up only to compare it with itself, which for a long function is most of the kernel's time; here
    only the parts that can fail are asked. -/
def checkSpillStmtOwn (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (preEnv postEnv : SpillEnv) (s : Stmt)
    (useWalk accClean : Bool) (allocLo : Option Int) : Bool :=
  checkSpillStmtRange spLo spHi frameLo stackAllocBytes preEnv ⟨[], [], [], []⟩ s useWalk accClean allocLo &&
  (stackSlotsLe postEnv.stackSlots postEnv.stackSlots && boxSlotsLe postEnv.boxSlots postEnv.boxSlots)

theorem checkSpillStmtOwn_eq (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (preEnv : SpillEnv) (s : Stmt)
    (useWalk accClean : Bool) (allocLo : Option Int) :
    checkSpillStmtOwn spLo spHi frameLo stackAllocBytes preEnv
        (spillStmtEnvRange spLo spHi frameLo stackAllocBytes preEnv s useWalk accClean allocLo) s useWalk accClean
        allocLo =
      checkSpillStmtRange spLo spHi frameLo stackAllocBytes preEnv
        (spillStmtEnvRange spLo spHi frameLo stackAllocBytes preEnv s useWalk accClean allocLo) s useWalk accClean
        allocLo := by
  have self : ∀ e : SpillEnv, e.le e =
      (stackSlotsLe e.stackSlots e.stackSlots && boxSlotsLe e.boxSlots e.boxSlots) := by
    intro e
    have rels : e.affRels.all (affRelImplied e) = true := List.all_eq_true.mpr (affRelImplied_of_mem e)
    have entries : e.entries.all (fun p => SpillVal.le (e.get p.1) (e.get p.1)) = true :=
      List.all_eq_true.mpr fun _ _ => SpillVal.le_refl _
    simp only [SpillEnv.le, SpillEnv.leWith_eq, entries, rels, Bool.true_and]
  have empty : ∀ e : SpillEnv, e.le ⟨[], [], [], []⟩ = true := by
    intro e
    rfl
  simp only [checkSpillStmtOwn, checkSpillStmtRange, self, empty, Bool.and_true]
def checkSpillStmt (sp frameLo : Int) (stackAllocBytes : Nat) (preEnv postEnv : SpillEnv) (s : Stmt) : Bool :=
  checkSpillStmtRange sp sp frameLo stackAllocBytes preEnv postEnv s
theorem spillEnvModels_set (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (d : VReg) (av : SpillVal) (cv : UInt64)
    (hMod : SpillEnvModels sp frameLo env st) (hVal : av.Models sp frameLo cv) :
    SpillEnvModels sp frameLo (env.set d av) (st.setVReg d cv) := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne st d r cv hrd]
    exact hMod.2 r
private theorem spillEnvModels_setVReg_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (env : SpillEnv) (st' : IRState) (d : VReg) (av : SpillVal) (accClean : Bool)
    {k? : Option Nat} (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st'.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st'.mem a = ws.initMem a)
    (hExtra : SpillEnvExtra sp frameLo (env.set d av) st' ws)
    (hk : k ≤ ws.accs.length)
    (hVal : av.ModelsWalk ws k sp frameLo (st'.vregs d))
    (hRegs : ∀ r : VReg, r ≠ d → (env.get r).ModelsWalk ws k sp frameLo (st'.vregs r)) :
    SpillEnvModels sp frameLo (env.set d av) st' (some ws) accClean k? := by
  refine ⟨hSp, hMem, hExtra, k, hKEq, hk, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte]
    exact hRegs r hrd
private theorem spillEnvExtra_setVReg {sp frameLo : Int} {env : SpillEnv} {st : IRState}
    {ws : SpillWalkSpec} {d : VReg} {av : SpillVal} {cv : UInt64}
    (hExtra : SpillEnvExtra sp frameLo env st ws) :
    SpillEnvExtra sp frameLo (env.set d av) (st.setVReg d cv) ws := by
  refine ⟨fun rel hRel => ?_, hExtra.2.1, fun bs hBs => ?_⟩
  · simp only [SpillEnv.set, List.mem_filter, Bool.not_eq_true'] at hRel
    exact affRel_models_of_vregs_eq (fun r hr =>
      IRState.setVReg_ne st d r cv (fun hEq => by
        subst hEq
        rw [hRel.2] at hr
        exact Bool.noConfusion hr)) (hExtra.1 rel hRel.1)
  · simp only [SpillEnv.set, List.mem_filter, bne_iff_ne] at hBs
    have h0 := hExtra.2.2 bs hBs.1
    simpa [BoxSlotModels, IRState.setVReg_ne st d bs.1 cv hBs.2] using h0
theorem spillEnvModels_set_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (env : SpillEnv) (st : IRState) (d : VReg) (av : SpillVal) (cv : UInt64) (accClean : Bool)
    {k? : Option Nat} (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a)
    (hExtra : SpillEnvExtra sp frameLo env st ws)
    (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hVal : av.ModelsWalk ws k sp frameLo cv) :
    SpillEnvModels sp frameLo (env.set d av) (st.setVReg d cv) (some ws) accClean k? :=
  spillEnvModels_setVReg_walk ws k sp frameLo env (st.setVReg d cv) d av accClean hKEq
    hSp hMem (spillEnvExtra_setVReg hExtra) hk (by simpa [IRState.setVReg] using hVal) (fun r hrd => by
      rw [IRState.setVReg_ne st d r cv hrd]
      exact hRegs r)
private theorem spillPtrBelowAccLo_bounds {sp spHi frameLo : Int} {p : SpillVal} {addr : UInt64} {n : Nat}
    (hn : 0 < n) (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo addr)
    (hSafe : spillPtrBelowAccLo spHi p n = true) :
    addr.toNat + n ≤ ACC_MEM_LO.toNat := by
  unfold spillPtrBelowAccLo at hSafe
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hM : p.Models sp frameLo addr := hMod
  unfold SpillVal.Models at hM
  cases hv : spillAddr p
  case stackPtr bl bh l h =>
    rw [hv] at hSafe hM
    simp only [decide_eq_true_eq] at hSafe
    omega
  case regionPtr bl bh l h =>
    rw [hv] at hSafe hM
    simp only [decide_eq_true_eq] at hSafe
    omega
  case callerBox cl bytes z =>
    rw [hv] at hSafe hM
    cases z with
    | any | hdrSafe =>
      simp only [decide_eq_true_eq] at hSafe
      omega
    | belowAcc =>
      simp only [decide_eq_true_eq] at hSafe
      have hBel := hM.2.2.2 rfl
      omega
  all_goals rw [hv] at hSafe
  all_goals simp only [decide_eq_true_eq] at hSafe
  all_goals omega
private theorem spillPtrBelowAccLo_mem {ws : SpillWalkSpec} {sp spHi frameLo : Int}
    {p : SpillVal} {addr val : UInt64} {sz : MemSize} {mem : UInt64 → UInt8}
    (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo addr)
    (hSafe : spillPtrBelowAccLo spHi p (rodataStride sz) = true)
    (hMem : ∀ a : UInt64, IsWalkHeaderByte ws a → mem a = ws.initMem a) :
    ∀ a : UInt64, IsWalkHeaderByte ws a → storeBytes mem addr sz val a = ws.initMem a := by
  intro a ha
  have hStr : 0 < rodataStride sz := by
    cases sz
    all_goals decide
  have hBd := spillPtrBelowAccLo_bounds hStr hHi hMod hSafe
  have haLo := ha.ge_accLo
  have hSz : rodataStride sz = ProgramRefinement.memSizeNat sz := by
    cases sz
    all_goals rfl
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hOut : ∀ j < ProgramRefinement.memSizeNat sz, a ≠ addr + UInt64.ofNat j := by
    intro j hj hEq
    have hAdd : (addr + UInt64.ofNat j).toNat = addr.toNat + j := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← hEq] at hAdd
    omega
  rw [ProgramRefinement.storeBytes_eq_outside mem addr sz val a hOut]
  exact hMem a ha
private theorem loadBytes_congr_walkHeader {ws : SpillWalkSpec} {mem : UInt64 → UInt8}
    {addr : UInt64} {sz : MemSize}
    (hMem : ∀ a : UInt64, IsWalkHeaderByte ws a → mem a = ws.initMem a)
    (hHdr : ∀ j < ProgramRefinement.memSizeNat sz, IsWalkHeaderByte ws (addr + UInt64.ofNat j)) :
    loadBytes mem addr sz = loadBytes ws.s0.mem addr sz :=
  ProgramRefinement.loadBytes_eq_of_mem_agree mem ws.s0.mem addr sz (fun j hj => hMem _ (hHdr j hj))
theorem spillFrameSlotRange_sound (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat) (off : Int16)
    (ir : IRState) (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp) :
    (spillFrameSlotRange spLo spHi frameLo stackAllocBytes off).Models sp frameLo
      (ir.stackPtr + signExt16 off) := by
  dsimp only [spillFrameSlotRange]
  split
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    have _ := toNat_add_signExt16 ir.stackPtr off (by omega) (by omega)
    simp only [SpillVal.Models, spillAddr]
    omega
  · exact trivial

theorem spillFrameSlotRange_sound_walk (ws : SpillWalkSpec) (k : Nat)
    (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat) (off : Int16)
    (ir : IRState) (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp) :
    (spillFrameSlotRange spLo spHi frameLo stackAllocBytes off).ModelsWalk ws k sp frameLo
      (ir.stackPtr + signExt16 off) := by
  refine modelsWalk_of_models ?_
    (spillFrameSlotRange_sound sp spLo spHi frameLo stackAllocBytes off ir hLo hHi hSp)
  dsimp only [spillFrameSlotRange]
  split
  all_goals rfl

private theorem storeDstAboveAccLo_bounds {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {dst : SpillVal} {addr : UInt64} {sz : MemSize}
    (hDst : dst.ModelsWalk ws k sp frameLo addr)
    (hAb : storeDstAboveAccLo dst (rodataStride sz) = true) :
    0x400000000 ≤ addr.toNat ∧ addr.toNat + ProgramRefinement.memSizeNat sz ≤ 2 ^ 64 := by
  have hSz : rodataStride sz = ProgramRefinement.memSizeNat sz := by
    cases sz
    all_goals rfl
  have hStr : 0 < rodataStride sz := by
    cases sz
    all_goals decide
  unfold storeDstAboveAccLo at hAb
  cases hv : spillAddr dst
  all_goals rw [hv] at hAb
  all_goals try exact Bool.noConfusion hAb
  · simp only [decide_eq_true_eq] at hAb
    have hM : dst.Models sp frameLo addr := by
      cases dst
      all_goals simp_all [spillAddr, SpillVal.ModelsWalk]
    unfold SpillVal.Models at hM
    rw [hv] at hM
    omega
  · rename_i kind off
    simp only [decide_eq_true_eq] at hAb
    have hP : dst = .accWalkOff kind off := by
      cases dst
      all_goals simp_all [spillAddr]
    subst hP
    have hBd := accWalkOff_bounds hStr hDst hAb
    omega

private theorem loadBytes_storeBytes_disjoint_b8 (mem : UInt64 → UInt8) (dst addr : UInt64)
    (sz : MemSize) (val : UInt64)
    (hAddrNoWrap : addr.toNat + 8 ≤ 2 ^ 64)
    (hDstNoWrap : dst.toNat + ProgramRefinement.memSizeNat sz ≤ 2 ^ 64)
    (hDisj : addr.toNat + 8 ≤ dst.toNat ∨ dst.toNat + ProgramRefinement.memSizeNat sz ≤ addr.toNat) :
    loadBytes (storeBytes mem dst sz val) addr .b8 = loadBytes mem addr .b8 := by
  refine ProgramRefinement.loadBytes_eq_of_mem_agree _ _ _ .b8 fun j hj => ?_
  apply ProgramRefinement.storeBytes_eq_outside
  intro i hi hEqA
  change j < 8 at hj
  have hLhs : (addr + UInt64.ofNat j).toNat = addr.toNat + j := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hRhs : (dst + UInt64.ofNat i).toNat = dst.toNat + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hC := congrArg UInt64.toNat hEqA
  rw [hLhs, hRhs] at hC
  omega

private theorem stackSlotsAfterStore_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {slots : List (Int × SpillVal)} {dst : SpillVal} {addr val : UInt64} {sz : MemSize} {st : IRState}
    (hDst : dst.ModelsWalk ws k sp frameLo addr)
    (hSlots : ∀ sl ∈ slots, StackSlotModels sp frameLo ws st sl.1 sl.2) :
    ∀ sl ∈ stackSlotsAfterStore slots dst sz,
      StackSlotModels sp frameLo ws (st.setMem (storeBytes st.mem addr sz val)) sl.1 sl.2 := by
  intro sl hSl
  unfold stackSlotsAfterStore at hSl
  split at hSl
  · rename_i hAb
    have hGe := storeDstAboveAccLo_bounds hDst hAb
    rcases hSlots sl hSl with ⟨hLo, hHi, hFree, hM⟩
    refine ⟨hLo, hHi, hFree, ?_⟩
    have hBase : (UInt64.ofNat (sp + sl.1).toNat).toNat = (sp + sl.1).toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hEq := loadBytes_storeBytes_disjoint_b8 st.mem addr (UInt64.ofNat (sp + sl.1).toNat) sz val
      (by omega) (by omega) (Or.inl (by omega))
    simpa [IRState.setMem, hEq] using hM
  · cases hSl

private theorem boxSlotsAfterStore_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {slots : List (VReg × Int × SpillVal)} {dst sv : SpillVal} {val : UInt64} {sz : MemSize} {st : IRState}
    {base : VReg} {off : Int16}
    (hDst : dst.ModelsWalk ws k sp frameLo (st.vregs base + signExt16 off))
    (hVal : sv.ModelsWalk ws k sp frameLo val)
    (hSlots : ∀ bs ∈ slots, BoxSlotModels sp frameLo ws st bs.1 bs.2.1 bs.2.2) :
    ∀ bs ∈ boxSlotsAfterStore slots dst sz base off sv,
      BoxSlotModels sp frameLo ws (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz val))
        bs.1 bs.2.1 bs.2.2 := by
  have hSz : rodataStride sz = ProgramRefinement.memSizeNat sz := by
    cases sz
    all_goals rfl
  have keep : ∀ bs ∈ slots,
      ((st.vregs bs.1).toNat : Int) + bs.2.1 + 8 ≤ ((st.vregs base + signExt16 off).toNat : Int) ∨
        ((st.vregs base + signExt16 off).toNat : Int) + ProgramRefinement.memSizeNat sz ≤
          ((st.vregs bs.1).toNat : Int) + bs.2.1 →
      (st.vregs base + signExt16 off).toNat + ProgramRefinement.memSizeNat sz ≤ 2 ^ 64 →
      BoxSlotModels sp frameLo ws (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz val))
        bs.1 bs.2.1 bs.2.2 := by
    intro bs hBs apart room
    rcases hSlots bs hBs with ⟨hO, hLo, hSpB, hAccB, hFree, hM⟩
    refine ⟨hO, hLo, hSpB, hAccB, hFree, ?_⟩
    have hBase : (st.vregs bs.1 + UInt64.ofNat bs.2.1.toNat).toNat = (st.vregs bs.1).toNat + bs.2.1.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hEq := loadBytes_storeBytes_disjoint_b8 st.mem (st.vregs base + signExt16 off)
      (st.vregs bs.1 + UInt64.ofNat bs.2.1.toNat) sz val (by omega) (by omega) (by omega)
    simpa [IRState.setMem, hEq] using hM
  intro bs hBs
  unfold boxSlotsAfterStore at hBs
  dsimp only at hBs
  split at hBs
  · rename_i hAb
    have hGe := storeDstAboveAccLo_bounds hDst hAb
    have hB := (hSlots bs hBs).2.2.2.1
    exact keep bs hBs (Or.inl (by omega)) hGe.2
  · split at hBs
    · rename_i bl bh l h _
      split at hBs
      · rename_i hC
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
        have hTop : regionTop = 0x3EFF8 := rfl
        have hR : SpillVal.Models sp frameLo (.regionPtr bl bh l h) (st.vregs base + signExt16 off) := hDst
        simp only [SpillVal.Models, spillAddr] at hR
        have hOff := signExt16_of_nonneg off hC.1.1
        have hOffLt := off.toInt_lt
        have hAddr : ((st.vregs base + signExt16 off).toNat : Int) = (st.vregs base).toNat + off.toInt := by
          have hv := (st.vregs base).toNat_lt
          have e : (st.vregs base + signExt16 off).toNat = ((st.vregs base).toNat + off.toInt.toNat) % 2 ^ 64 := by
            rw [hOff, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := off.toInt.toNat) (by omega)]
          omega
        have hKept : ∀ bs ∈ slots.filter (fun bs => bs.1 == base &&
              decide (bs.2.1 + 8 ≤ off.toInt ∨ off.toInt + (rodataStride sz : Int) ≤ bs.2.1)),
            BoxSlotModels sp frameLo ws (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz val))
              bs.1 bs.2.1 bs.2.2 := by
          intro bs hIn
          simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hIn
          refine keep bs hIn.1 ?_ (by omega)
          rw [hIn.2.1]
          omega
        split at hBs
        · rename_i hV
          simp only [Bool.and_eq_true] at hV
          obtain ⟨⟨⟨hSzB8, _⟩, hFree⟩, _⟩ := hV
          have hSzEq : sz = .b8 := by
            cases sz
            all_goals first | rfl | exact Bool.noConfusion hSzB8
          subst hSzEq
          rcases List.mem_cons.mp hBs with rfl | hIn
          · have hN : rodataStride .b8 = 8 := rfl
            refine ⟨hC.1.1, ?_, Or.inr ?_, ?_, hFree, ?_⟩
            · dsimp only [IRState.setMem]
              omega
            · dsimp only [IRState.setMem]
              omega
            · dsimp only [IRState.setMem]
              omega
            · simp only [IRState.setMem, ← hOff, Proofs.loadBytes_storeBytes_b8_same]
              exact modelsWalk_k_indep hFree hVal
          · exact hKept bs hIn
        · exact hKept bs hBs
      · cases hBs
    · cases hBs

private theorem boxSlotsAfterStoreStack_sound {ws : SpillWalkSpec}
    {sp spLo spHi frameLo : Int} {slots : List (VReg × Int × SpillVal)} {off : Int16} {sz : MemSize}
    {cv : UInt64} {st : IRState}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (st.stackPtr.toNat : Int) = sp)
    (hSlots : ∀ bs ∈ slots, BoxSlotModels sp frameLo ws st bs.1 bs.2.1 bs.2.2) :
    ∀ bs ∈ boxSlotsAfterStoreStack spLo spHi slots off sz,
      BoxSlotModels sp frameLo ws
        (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 off) sz cv)) bs.1 bs.2.1 bs.2.2 := by
  have hSz : rodataStride sz = ProgramRefinement.memSizeNat sz := by
    cases sz
    all_goals rfl
  have hStrPos : 0 < rodataStride sz := by
    cases sz
    all_goals decide
  intro bs hBs
  unfold boxSlotsAfterStoreStack at hBs
  dsimp only at hBs
  split at hBs
  · rename_i hRange
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRange
    have hAddrNat : ((st.stackPtr + signExt16 off).toNat : Int) = sp + off.toInt := by
      have := toNat_add_signExt16 st.stackPtr off (by omega) (by omega)
      omega
    rcases hSlots bs hBs with ⟨hO, hBLo, hSpB, hAccB, hFree, hM⟩
    refine ⟨hO, hBLo, hSpB, hAccB, hFree, ?_⟩
    have hBase : (st.vregs bs.1 + UInt64.ofNat bs.2.1.toNat).toNat = (st.vregs bs.1).toNat + bs.2.1.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hEq := loadBytes_storeBytes_disjoint_b8 st.mem (st.stackPtr + signExt16 off)
      (st.vregs bs.1 + UInt64.ofNat bs.2.1.toNat) sz cv (by omega) (by omega) (by omega)
    simpa [IRState.setMem, hEq] using hM
  · cases hBs

private theorem stackSlotsAfterStoreStack_sound {ws : SpillWalkSpec} {k : Nat}
    {sp spLo spHi frameLo : Int} {slots : List (Int × SpillVal)} {off : Int16} {sz : MemSize}
    {val : SpillVal} {cv : UInt64} {st : IRState}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (st.stackPtr.toNat : Int) = sp)
    (hVal : val.ModelsWalk ws k sp frameLo cv)
    (hSlots : ∀ sl ∈ slots, StackSlotModels sp frameLo ws st sl.1 sl.2) :
    ∀ sl ∈ stackSlotsAfterStoreStack spLo spHi slots off sz val,
      StackSlotModels sp frameLo ws
        (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 off) sz cv)) sl.1 sl.2 := by
  have hSz : rodataStride sz = ProgramRefinement.memSizeNat sz := by
    cases sz
    all_goals rfl
  have hStrPos : 0 < rodataStride sz := by
    cases sz
    all_goals decide
  intro sl hSl
  unfold stackSlotsAfterStoreStack at hSl
  dsimp only at hSl
  split at hSl
  · rename_i hRange
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRange
    have hAddrNat : ((st.stackPtr + signExt16 off).toNat : Int) = sp + off.toInt := by
      have := toNat_add_signExt16 st.stackPtr off (by omega) (by omega)
      omega
    have hKept : ∀ sl0 ∈ slots.filter (fun s =>
          decide (s.1 + 8 ≤ off.toInt ∨ off.toInt + (rodataStride sz : Int) ≤ s.1)),
        StackSlotModels sp frameLo ws
          (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 off) sz cv)) sl0.1 sl0.2 := by
      intro sl0 hMem
      simp only [List.mem_filter, decide_eq_true_eq] at hMem
      rcases hSlots sl0 hMem.1 with ⟨hSLo, hSHi, hFree, hM⟩
      refine ⟨hSLo, hSHi, hFree, ?_⟩
      have hBase : (UInt64.ofNat (sp + sl0.1).toNat).toNat = (sp + sl0.1).toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hEq := loadBytes_storeBytes_disjoint_b8 st.mem (st.stackPtr + signExt16 off)
        (UInt64.ofNat (sp + sl0.1).toNat) sz cv (by omega) (by omega) (by omega)
      simpa [IRState.setMem, hEq] using hM
    split at hSl
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hCond
      obtain ⟨⟨⟨⟨⟨hSzB8, hOLo⟩, hOHi⟩, _⟩, hFree⟩, _⟩ := hCond
      have hSzEq : sz = .b8 := by
        cases sz
        all_goals first | rfl | exact Bool.noConfusion hSzB8
      subst hSzEq
      rcases List.mem_cons.mp hSl with rfl | hIn
      · refine ⟨by omega, by omega, hFree, ?_⟩
        have hAddr : st.stackPtr + signExt16 off = UInt64.ofNat (sp + off.toInt).toNat := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [IRState.setMem, hAddr, Proofs.loadBytes_storeBytes_b8_same]
        exact modelsWalk_k_indep hFree hVal
      · exact hKept sl hIn
    · exact hKept sl hSl
  · cases hSl

private theorem accDupByte_load_sound {ws : SpillWalkSpec} {st : IRState} {base : VReg} {idx : Nat}
    (hkLt : idx < ws.accs.length) (hW : st.vregs base = accPtr ACC_MEM_LO ws.accs idx)
    (hMem : ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a) :
    ∃ _ : idx < ws.accs.length, loadBytes st.mem (st.vregs base + signExt16 0) .b1 =
      UInt64.ofNat (ws.initMem (accPtr ACC_MEM_LO ws.accs idx)).toNat := by
  have hS0 : signExt16 0 = 0 := by decide
  have hAddr : st.vregs base + signExt16 0 = accPtr ACC_MEM_LO ws.accs idx := by
    rw [hW, hS0, UInt64.add_zero]
  rw [hAddr, loadBytes_congr_walkHeader hMem (fun j hj => by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    exact Or.inr (Or.inl ⟨idx, hkLt, Or.inl (by simp)⟩))]
  exact ⟨hkLt, by simp [loadBytes]⟩
private theorem accDataLen_load_sound {ws : SpillWalkSpec} {st : IRState} {base : VReg} {idx : Nat}
    (hkLt : idx < ws.accs.length) (hNd : (ws.accs[idx]'hkLt).isDup = false)
    (hW : st.vregs base = accPtr ACC_MEM_LO ws.accs idx)
    (hMem : ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a) :
    loadBytes st.mem (st.vregs base + signExt16 80) .b8 = (ws.accs[idx]'hkLt).dataLen := by
  have hSlot := ws.valid.slotsValid idx hkLt
  unfold ValidAccSlot at hSlot
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hpk := ws.valid.accPtr_toNat (Nat.le_of_lt hkLt)
  have hRoom := accOffsetNat_nonDup_dataLen_room hkLt hNd
  have hNW := ws.valid.noWrap
  have hS80 : signExt16 80 = ABI.accDataLenOffset := by decide
  have hDL80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hAdd80 : (accPtr ACC_MEM_LO ws.accs idx + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO ws.accs idx).toNat + 80 := by
    rw [UInt64.toNat_add, hDL80, Nat.mod_eq_of_lt (by omega)]
  rw [hW, hS80, loadBytes_congr_walkHeader hMem (fun j hj => by
    change j < 8 at hj
    have hAddJ : ((accPtr ACC_MEM_LO ws.accs idx + ABI.accDataLenOffset) + UInt64.ofNat j).toNat =
        (accPtr ACC_MEM_LO ws.accs idx).toNat + 80 + j := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
        hAdd80, Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (Or.inl ⟨idx, hkLt, Or.inr ⟨hNd, by omega, by omega⟩⟩)),
    ← CompileProofs.svmState_readU64_eq_loadBytes]
  exact hSlot.2.2.2.2.2.2.2.1
private theorem spillStorePreservesHeader_body_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {preEnv : SpillEnv} {st : IRState} {dst : SpillVal} {w : UInt64} {n : Nat}
    (hRegs : ∀ r : VReg, (preEnv.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hSh : dst.ModelsWalk ws k sp frameLo w)
    (hBody : spillStoreBodyPreservesHeader preEnv dst n = true) :
    ∀ a : UInt64, IsWalkHeaderByte ws a → ∀ j < n, a ≠ w + UInt64.ofNat j := by
  intro a ha j hj hEq
  unfold spillStoreBodyPreservesHeader at hBody
  cases dst with
  | accWalkOff kind doff =>
    exact accWalkOff_nonDupBody_not_walkHeader hSh hBody j hj (hEq ▸ ha)
  | inputPtr l h =>
    simp only [Bool.and_eq_true] at hBody
    obtain ⟨hk0, hNd0⟩ := preEnv.hasAcc0NonDup_sound hRegs hBody.1
    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hSh
    exact inputPtr_acc0Body_not_walkHeader hk0 hNd0 hSh.1 hSh.2 hBody.2 j hj (hEq ▸ ha)
  | callerBox cl bytes z =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBody
    cases z with
    | any => exact Bool.noConfusion hBody.1
    | hdrSafe => exact hSh.2 j (Nat.lt_of_lt_of_le hj hBody.2) (hEq ▸ ha)
    | belowAcc =>
      have hBel : (w.toNat : Int) + (bytes : Int) ≤ 0x400000000 := hSh.2.2.2 rfl
      exact belowAcc_not_walkHeader (by omega) j hj (hEq ▸ ha)
  | _ => exact Bool.noConfusion hBody
private theorem spillTransfer_store_walk_sound {ws : SpillWalkSpec} {k : Nat} {sp spLo spHi frameLo : Int}
    {preEnv : SpillEnv} {st : IRState} {sz : MemSize} {base : VReg} {off : Int16} {val : UInt64}
    {sv : SpillVal} {accClean : Bool} {k? : Option Nat}
    (hVal : sv.ModelsWalk ws k sp frameLo val)
    (hKEq : match k? with | none => True | some k0 => k = k0)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a)
    (hExtra : SpillEnvExtra sp frameLo preEnv st ws) (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (preEnv.get r).ModelsWalk ws k sp frameLo (st.vregs r)) :
    let dst := spillShiftAddrRange spLo spHi (preEnv.get base) off
    let pres := spillStorePreservesHeader spHi preEnv dst (rodataStride sz)
    SpillEnvModels sp frameLo
      ⟨preEnv.entries, preEnv.affRels, stackSlotsAfterStore preEnv.stackSlots dst sz,
        boxSlotsAfterStore preEnv.boxSlots dst sz base off sv⟩
      (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz val)) (some ws)
      (accClean && pres) k? := by
  have hSh := spillShiftAddrRange_sound_walk ws k sp spLo spHi frameLo (preEnv.get base)
    (st.vregs base) off hLo hHi (hRegs base)
  refine ⟨hSp, ?_,
    ⟨hExtra.1, stackSlotsAfterStore_sound hSh hExtra.2.1, boxSlotsAfterStore_sound hSh hVal hExtra.2.2⟩,
    k, hKEq, hk, hRegs⟩
  intro hC
  obtain ⟨hc, hPres⟩ := Bool.and_eq_true _ _ |>.mp hC
  have hSz : rodataStride sz = ProgramRefinement.memSizeNat sz := by
    cases sz
    all_goals rfl
  rcases Bool.or_eq_true _ _ |>.mp hPres with hBel | hBody
  · by_cases hShW : (spillShiftAddrRange spLo spHi (preEnv.get base) off).isWalk = false
    · have hShM : (spillShiftAddrRange spLo spHi (preEnv.get base) off).Models sp frameLo
          (st.vregs base + signExt16 off) := models_of_modelsWalk_not_walk hShW hSh
      exact spillPtrBelowAccLo_mem hHi hShM hBel (hMem hc)
    · have hStr : 0 < rodataStride sz := by
        cases sz
        all_goals decide
      cases hX : spillShiftAddrRange spLo spHi (preEnv.get base) off
      case callerBox cl bytes z =>
        rw [hX] at hShW hBel
        cases z
        all_goals simp_all [spillPtrBelowAccLo, SpillVal.isWalk, SpillVal.isWalkStep, spillAddr]
      all_goals rw [hX] at hShW hBel
      all_goals simp_all [spillPtrBelowAccLo, SpillVal.isWalk, SpillVal.isWalkStep, spillAddr]
      all_goals omega
  · intro a ha
    have hOut : ∀ j < ProgramRefinement.memSizeNat sz, a ≠ (st.vregs base + signExt16 off) + UInt64.ofNat j :=
      fun j hj => spillStorePreservesHeader_body_sound hRegs hSh hBody a ha j (hSz ▸ hj)
    simp only [IRState.setMem]
    rw [ProgramRefinement.storeBytes_eq_outside st.mem _ sz val a hOut]
    exact hMem hc a ha

private theorem accSpanAdd_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {p o : VReg} {v : SpillVal}
    (hAff : ∀ rel ∈ env.affRels, rel.Models st)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hFind : accSpanAdd env p o = some v) :
    v.ModelsWalk ws k sp frameLo (st.vregs p + st.vregs o) := by
  unfold accSpanAdd at hFind
  cases hDir : (env.affRels.findSome? fun rel => match rel with
    | .accSpan b (some o') rem pad =>
        if b == p && o' == o then
          let minRem := max 0 (spillRange (env.get rem)).1
          let remBytes := minRem.toNat + pad
          if 0 < remBytes then some (SpillVal.accWalk false (.accRead remBytes)) else none
        else none
    | _ => none) with
  | some v1 =>
    rw [hDir, Option.orElse_some] at hFind
    rcases Option.some.inj hFind with rfl
    obtain ⟨rel, hMem, hSome⟩ := List.exists_of_findSome?_eq_some hDir
    cases rel with
    | accSpan b o? rem pad =>
      cases o? with
      | none => cases hSome
      | some o' =>
        dsimp only at hSome
        split at hSome
        · rename_i hEq
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          split at hSome
          · rename_i hPos
            rcases Option.some.inj hSome with rfl
            have hM := hAff (.accSpan b (some o') rem pad) hMem
            have hRem := spillRange_modelsWalk sp frameLo (env.get rem) (st.vregs rem) (hRegs rem)
            simp only [AffRel.Models, Option.elim, hEq.1, hEq.2] at hM
            simp only [SpillVal.ModelsWalk]
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
            omega
          · cases hSome
        · cases hSome
    | _ => cases hSome
  | none =>
    rw [hDir, Option.orElse_none] at hFind
    split at hFind
    · rename_i o0 c hLin
      obtain ⟨relL, hMemL, hSomeL⟩ := List.exists_of_findSome?_eq_some hLin
      have hLinEq : (st.vregs o).toNat = (st.vregs o0).toNat + c := by
        cases relL with
        | lin d src sc ad =>
          cases sc with
          | zero => cases hSomeL
          | succ sc' =>
            cases sc' with
            | succ _ => cases hSomeL
            | zero =>
              change (if d == o then some (src, ad) else none) = some (o0, c) at hSomeL
              split at hSomeL
              · rename_i hEq
                have hP := Option.some.inj hSomeL
                rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
                have h0 := hAff (.lin d src 1 ad) hMemL
                simp only [AffRel.Models, Nat.mul_one, beq_iff_eq.mp hEq] at h0
                exact h0
              · cases hSomeL
        | _ => cases hSomeL
      obtain ⟨rel, hMem, hSome⟩ := List.exists_of_findSome?_eq_some hFind
      cases rel with
      | accSpan b o? rem pad =>
        cases o? with
        | none => cases hSome
        | some o' =>
          dsimp only at hSome
          split at hSome
          · rename_i hEq
            simp only [Bool.and_eq_true, beq_iff_eq] at hEq
            split at hSome
            · rename_i hPos
              rcases Option.some.inj hSome with rfl
              have hM := hAff (.accSpan b (some o') rem pad) hMem
              have hRem := spillRange_modelsWalk sp frameLo (env.get rem) (st.vregs rem) (hRegs rem)
              simp only [AffRel.Models, Option.elim, hEq.1, hEq.2] at hM
              simp only [SpillVal.ModelsWalk]
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
              omega
            · cases hSome
          · cases hSome
      | _ => cases hSome
    · cases hFind
private theorem affRelsAfterBinOp_sound {ws : SpillWalkSpec} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {op : BinOp} {d l r : VReg}
    (hAff : ∀ rel ∈ env.affRels, rel.Models st) :
    ∀ rel ∈ affRelsAfterBinOp env op d l r,
      rel.Models (st.setVReg d (evalBinOp op (st.vregs l) (st.vregs r))) := by
  intro rel hRel
  have hBase : ∀ rel0 ∈ env.affRels.filter (!·.touches d),
      rel0.Models (st.setVReg d (evalBinOp op (st.vregs l) (st.vregs r))) := by
    intro rel0 hM
    exact (spillEnvExtra_setVReg (ws := ws) (sp := sp) (frameLo := frameLo) (av := .unknown)
      (cv := evalBinOp op (st.vregs l) (st.vregs r))
      (show SpillEnvExtra sp frameLo ⟨env.entries, env.affRels, [], []⟩ st ws from
        ⟨hAff, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)).1 rel0 hM
  unfold affRelsAfterBinOp at hRel
  dsimp only at hRel
  split at hRel
  · exact hBase rel hRel
  · rename_i hDLR
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hDLR
    rcases List.mem_append.mp hRel with hAdd | hOld
    · split at hAdd
      · rename_i hOp
        cases binOp_beq_eq hOp
        rcases List.mem_cons.mp hAdd with rfl | hStep
        · simp only [AffRel.Models, IRState.setVReg, beq_self_eq_true,
            beq_false_of_ne (Ne.symm hDLR.1), beq_false_of_ne (Ne.symm hDLR.2),
            Bool.false_eq_true, ↓reduceIte,
            evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
        · obtain ⟨rel1, hRel1Mem, hIn1⟩ := List.mem_flatMap.mp hStep
          cases rel1 with
          | accSpan b o? remA pad =>
            cases o? with
            | none => cases hIn1
            | some o =>
              dsimp only at hIn1
              split at hIn1
              · rename_i hC1
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hC1
                obtain ⟨rel2, hRel2Mem, hIn2⟩ := List.mem_filterMap.mp hIn1
                cases rel2 with
                | subEq remNew remA' sub =>
                  dsimp only at hIn2
                  by_cases hC2 : (remA' == remA && sub == (if o == l then r else l) && remNew != d) = true
                  · simp only [hC2, ↓reduceIte] at hIn2
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hC2
                    rcases Option.some.inj hIn2 with rfl
                    have h1 := hAff (.accSpan b (some o) remA pad) hRel1Mem
                    have h2 := hAff (.subEq remNew remA' sub) hRel2Mem
                    simp only [AffRel.Models, Option.elim, hC2.1.1] at h1 h2
                    simp only [AffRel.Models, Option.elim,
                      IRState.setVReg, beq_self_eq_true,
                      beq_false_of_ne hC1.2, beq_false_of_ne hC2.2,
                      Bool.false_eq_true, ↓reduceIte,
                      evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
                    have hSumEq : (st.vregs l + st.vregs r).toNat = (st.vregs o).toNat + (st.vregs sub).toNat := by
                      by_cases hOL : o = l
                      · have hSubR : sub = r := by simpa [hOL] using hC2.1.2
                        rw [← hOL, ← hSubR, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                      · have hOR : o = r := hC1.1.resolve_left hOL
                        have hSubL : sub = l := by simpa [hOL] using hC2.1.2
                        rw [← hSubL, ← hOR, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                        omega
                    exact ⟨h1.1, by omega⟩
                  · simp only [hC2, Bool.false_eq_true, ↓reduceIte] at hIn2
                    cases hIn2
                | _ => cases hIn2
              · cases hIn1
          | _ => cases hIn1
      · split at hAdd
        · rename_i _ hSub
          simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hSub
          cases binOp_beq_eq hSub.1
          rcases List.mem_singleton.mp hAdd with rfl
          have hLe := hAff (.leReg r l) hSub.2
          simp only [AffRel.Models] at hLe ⊢
          rw [IRState.setVReg_ne st d l _ (Ne.symm hDLR.1),
              IRState.setVReg_ne st d r _ (Ne.symm hDLR.2)]
          simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte,
            evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true]
          rw [UInt64.toNat_sub_of_le (st.vregs l) (st.vregs r) (UInt64.le_iff_toNat_le.mpr hLe)]
          omega
        · cases hAdd
    · exact hBase rel hOld
private theorem affRelsAfterBinImm_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {op : BinOp} {d l : VReg} {imm64 : UInt64}
    (hAff : ∀ rel ∈ env.affRels, rel.Models st)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)) :
    ∀ rel ∈ affRelsAfterBinImm env op d l imm64,
      rel.Models (st.setVReg d (evalBinOp op (st.vregs l) imm64)) := by
  intro rel hRel
  have hBase : ∀ rel0 ∈ env.affRels.filter (!·.touches d),
      rel0.Models (st.setVReg d (evalBinOp op (st.vregs l) imm64)) := by
    intro rel0 hM
    exact (spillEnvExtra_setVReg (ws := ws) (sp := sp) (frameLo := frameLo) (av := .unknown)
      (cv := evalBinOp op (st.vregs l) imm64)
      (show SpillEnvExtra sp frameLo ⟨env.entries, env.affRels, [], []⟩ st ws from
        ⟨hAff, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)).1 rel0 hM
  unfold affRelsAfterBinImm at hRel
  split at hRel
  · exact hBase rel hRel
  · rename_i hDL
    have hNeDL : d ≠ l := fun h => hDL (beq_iff_eq.mpr h)
    have hLRange := spillRange_modelsWalk sp frameLo (env.get l) (st.vregs l) (hRegs l)
    rcases hSpR : spillRange (env.get l) with ⟨lo, hi⟩
    simp only [hSpR] at hRel hLRange
    rcases List.mem_append.mp hRel with hPtrSpan | hRest
    · rcases List.mem_append.mp hPtrSpan with hPtrAdd | hSpanAdd
      · split at hPtrAdd
        · rename_i hOp
          cases binOp_beq_eq hOp
          cases hF : findPtrUpper env l with
          | none =>
            rw [hF] at hPtrAdd
            cases hPtrAdd
          | some hiP =>
            rw [hF] at hPtrAdd
            dsimp only at hPtrAdd
            split at hPtrAdd
            · rename_i hHiP
              rcases List.mem_singleton.mp hPtrAdd with rfl
              have hP := findPtrUpper_sound hAff hF
              simp only [AffRel.Models, IRState.setVReg, beq_self_eq_true, ↓reduceIte,
                evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true]
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
              omega
            · cases hPtrAdd
        · cases hPtrAdd
      · split at hSpanAdd
        · rename_i hOp
          cases binOp_beq_eq hOp
          rcases List.mem_append.mp hSpanAdd with hDecInc | hLinOff
          · rcases List.mem_append.mp hDecInc with hDec | hInc
            · split at hDec
              · rename_i hKC
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hKC
                obtain ⟨rel0, hRel0Mem, hSome⟩ := List.mem_filterMap.mp hDec
                cases rel0 with
                | accSpan b o? rem pad =>
                  dsimp only at hSome
                  split at hSome
                  · rename_i hC
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hC
                    rcases Option.some.inj hSome with rfl
                    have h0 := hAff (.accSpan b o? rem pad) hRel0Mem
                    simp only [AffRel.Models, hC.1.1] at h0
                    have hSub : (evalBinOp .add64 (st.vregs l) imm64).toNat =
                        (st.vregs l).toNat - (2 ^ 64 - imm64.toNat) := by
                      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
                      exact u64_add_neg_toNat (by omega) (by omega)
                    simp only [AffRel.Models, IRState.setVReg, beq_self_eq_true,
                      beq_false_of_ne hC.1.2, Bool.false_eq_true, ↓reduceIte, hSub]
                    cases o? with
                    | none =>
                      simp only [Option.elim] at h0 ⊢
                      omega
                    | some o =>
                      have hOD : o ≠ d := by simpa using hC.2
                      simp only [Option.elim, beq_false_of_ne hOD, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
                      omega
                  · cases hSome
                | _ => cases hSome
              · cases hDec
            · obtain ⟨rel0, hRel0Mem, hSome⟩ := List.mem_filterMap.mp hInc
              cases rel0 with
              | accSpan b o? rem pad =>
                cases o? with
                | none => cases hSome
                | some o =>
                  dsimp only at hSome
                  split at hSome
                  · rename_i hC
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hC
                    rcases Option.some.inj hSome with rfl
                    have h0 := hAff (.accSpan b (some o) rem pad) hRel0Mem
                    simp only [AffRel.Models, Option.elim, hC.1.1.1] at h0
                    simp only [AffRel.Models, Option.elim,
                      IRState.setVReg, beq_self_eq_true,
                      beq_false_of_ne hC.1.2, beq_false_of_ne hC.2,
                      Bool.false_eq_true, ↓reduceIte,
                      evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
                    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                    omega
                  · cases hSome
              | _ => cases hSome
          · obtain ⟨rel0, hRel0Mem, hSome⟩ := List.mem_filterMap.mp hLinOff
            cases rel0 with
            | accSpan b o? rem pad =>
              cases o? with
              | none => cases hSome
              | some o =>
                dsimp only at hSome
                split at hSome
                · rename_i hC
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
                  rcases Option.some.inj hSome with rfl
                  have h0 := hAff (.accSpan b (some o) rem pad) hRel0Mem
                  have hRem := spillRange_modelsWalk sp frameLo (env.get rem) (st.vregs rem) (hRegs rem)
                  simp only [AffRel.Models, Option.elim, hC.1] at h0
                  simp only [AffRel.Models, IRState.setVReg, beq_self_eq_true,
                    beq_false_of_ne (Ne.symm hNeDL), Bool.false_eq_true, ↓reduceIte,
                    evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Nat.mul_one]
                  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                · cases hSome
            | _ => cases hSome
        · cases hSpanAdd
    · have hSplit := List.mem_append.mp hRest
      by_cases hOld : rel ∈ env.affRels.filter (!·.touches d)
      · exact hBase rel hOld
      have hAdd := hSplit.resolve_right hOld
      split at hAdd
      · rename_i hC
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
        cases binOp_beq_eq hC.1.1
        rcases List.mem_singleton.mp hAdd with rfl
        have hHi : ((st.vregs l).toNat : Int) * (imm64.toNat : Int) ≤ hi * (imm64.toNat : Int) :=
          Int.mul_le_mul_of_nonneg_right hLRange.2 (Int.natCast_nonneg _)
        have hMulLt : (st.vregs l).toNat * imm64.toNat < 2 ^ 64 := by
          have : (((st.vregs l).toNat * imm64.toNat : Nat) : Int) < 2 ^ 64 := by
            rw [Int.natCast_mul]
            omega
          exact Int.ofNat_lt.mp this
        simp only [AffRel.Models]
        rw [IRState.setVReg_ne st d l _ (Ne.symm hNeDL)]
        simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte,
          evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true,
          UInt64.toNat_mul, Nat.mod_eq_of_lt hMulLt, Nat.add_zero]
      · split at hAdd
        · rename_i _ hC
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
          cases binOp_beq_eq hC.1.1.1
          rcases List.mem_singleton.mp hAdd with rfl
          have hHi : ((st.vregs l).toNat : Int) * ((2 ^ imm64.toNat : Nat) : Int) ≤
              hi * ((2 ^ imm64.toNat : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right hLRange.2 (Int.natCast_nonneg _)
          have hShLt : (st.vregs l).toNat * 2 ^ imm64.toNat < 2 ^ 64 := by
            have : (((st.vregs l).toNat * 2 ^ imm64.toNat : Nat) : Int) < 2 ^ 64 := by
              rw [Int.natCast_mul]
              omega
            exact Int.ofNat_lt.mp this
          simp only [AffRel.Models]
          rw [IRState.setVReg_ne st d l _ (Ne.symm hNeDL)]
          simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte,
            u64_lsh64_toNat_noWrap hC.1.2 hShLt, Nat.add_zero]
        · split at hAdd
          · rename_i _ _ hC
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
            cases binOp_beq_eq hC.1.1
            have hSum : (evalBinOp .add64 (st.vregs l) imm64).toNat = (st.vregs l).toNat + imm64.toNat := by
              simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
            rcases List.mem_append.mp hAdd with hFM | hSing
            · obtain ⟨rel0, hRel0Mem, hRel0⟩ := List.mem_filterMap.mp hFM
              cases rel0 with
              | lin l' src sc ad =>
                dsimp only at hRel0
                split at hRel0
                · rename_i hCond
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hCond
                  rcases Option.some.inj hRel0 with rfl
                  have h0 := hAff (.lin l' src sc ad) hRel0Mem
                  simp only [AffRel.Models, hCond.1] at h0
                  have hSetSrc : (st.setVReg d (evalBinOp .add64 (st.vregs l) imm64)).vregs src = st.vregs src :=
                    IRState.setVReg_ne st d src _ hCond.2
                  simp only [AffRel.Models, hSetSrc]
                  simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hSum, h0]
                  omega
                · cases hRel0
              | _ => cases hRel0
            · rcases List.mem_singleton.mp hSing with rfl
              simp only [AffRel.Models]
              rw [IRState.setVReg_ne st d l _ (Ne.symm hNeDL)]
              simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hSum, Nat.mul_one]
          · split at hAdd
            · rename_i _ _ _ hC
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
              cases binOp_beq_eq hC.1.1.1
              have hImm : imm64 = 0xffffffffffffffff := hC.1.1.2
              have hNeg1 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
              have hSub : (evalBinOp .add64 (st.vregs l) imm64).toNat = (st.vregs l).toNat - 1 := by
                simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte, hImm]
                rw [u64_add_neg_toNat (by omega) (by omega), hNeg1]
              obtain ⟨rel1, hRel1Mem, hIn1⟩ := List.mem_flatMap.mp hAdd
              cases rel1 with
              | sum a b sc tot =>
                dsimp only at hIn1
                split at hIn1
                · rename_i hC1
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hC1
                  obtain ⟨rel2, hRel2Mem, hIn2⟩ := List.mem_filterMap.mp hIn1
                  cases rel2 with
                  | lin a' a1 u1 sc1 =>
                    cases u1 with
                    | zero => cases hIn2
                    | succ u1' =>
                      cases u1' with
                      | succ _ => cases hIn2
                      | zero =>
                        change (if a1 == a && sc1 == sc && a' != d then some (.sum a' d sc tot) else none) = some rel
                          at hIn2
                        split at hIn2
                        · rename_i hC2
                          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hC2
                          rcases Option.some.inj hIn2 with rfl
                          have h1 := hAff (.sum a b sc tot) hRel1Mem
                          have h2 := hAff (.lin a' a1 1 sc1) hRel2Mem
                          simp only [AffRel.Models, hC1.1, hC2.1.1, hC2.1.2, Nat.mul_one] at h1 h2
                          have hSetA' : (st.setVReg d (evalBinOp .add64 (st.vregs l) imm64)).vregs a' = st.vregs a' :=
                            IRState.setVReg_ne st d a' _ hC2.2
                          simp only [AffRel.Models, hSetA']
                          simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hSub, h2]
                          have hPosL : 1 ≤ (st.vregs l).toNat := by omega
                          have hDist : ((st.vregs l).toNat - 1) * sc + sc = (st.vregs l).toNat * sc := by
                            cases hLNat : (st.vregs l).toNat with
                            | zero => omega
                            | succ m => simp [Nat.succ_mul]
                          omega
                        · cases hIn2
                  | _ => cases hIn2
                · cases hIn1
              | _ => cases hIn1
            · cases hAdd

/-- What the transfer of an `alloc` assumes of the state: the buffer it takes lies above the floor `lo`. -/
def AllocRoom (frameLo : Int) (lo : Option Int) (s : Stmt) (mem : UInt64 → UInt8) : Prop :=
  ∀ d size l, s = .alloc d size → lo = some l →
    frameLo ≤ 0x200001000 + l ∧ 0 ≤ 0x200001000 + l ∧
    ((loadBytes mem stackCell .b8).toNat : Int) + size.toInt ≤ 0x3EFF8 - l

private theorem spillAllocVal_sound (sp frameLo : Int) (lo : Option Int) (d : VReg) (size : Int32)
    (mem : UInt64 → UInt8) (hRoom : AllocRoom frameLo lo (.alloc d size) mem)
    (hOk : spillAllocVal lo size ≠ .unknown) :
    (spillAllocVal lo size).Models sp frameLo
      (stackCell - evalBinImm .add64 (loadBytes mem stackCell .b8) size) := by
  cases lo with
  | none => exact absurd rfl hOk
  | some l =>
    unfold spillAllocVal at hOk ⊢
    simp only at hOk ⊢
    split at hOk
    case isFalse => exact absurd rfl hOk
    case isTrue hc =>
      rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hFl, h0, hFit⟩ := hRoom d size l rfl rfl
      have hCell : stackCell.toNat = 8590196728 := by decide
      have hT : ((loadBytes mem stackCell .b8 + signExt32 size).toNat : Int) =
          (loadBytes mem stackCell .b8).toNat + size.toInt :=
        DataLenBounds.signExt32_add_toNat (by omega) (by omega)
      have add : evalBinImm .add64 (loadBytes mem stackCell .b8) size =
          loadBytes mem stackCell .b8 + signExt32 size := rfl
      have hLe : loadBytes mem stackCell .b8 + signExt32 size ≤ stackCell := by
        rw [UInt64.le_iff_toNat_le]
        omega
      have hW : ((stackCell - (loadBytes mem stackCell .b8 + signExt32 size)).toNat : Int) =
          8590196728 - ((loadBytes mem stackCell .b8).toNat + size.toInt) := by
        rw [UInt64.toNat_sub_of_le _ _ hLe]
        have := UInt64.le_iff_toNat_le.mp hLe
        omega
      rw [add]
      simp only [SpillVal.Models, spillAddr]
      refine ⟨hFl, by omega, by omega, by omega, by omega⟩

private theorem spillAlloc_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp spHi frameLo : Int)
    (env : SpillEnv) (st : IRState) (d : VReg) (av : SpillVal) (cv total : UInt64) (accClean : Bool)
    {k? : Option Nat} (hKEq : match k? with | none => True | some k0 => k = k0)
    (hHi : sp ≤ spHi) (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a)
    (hExtra : SpillEnvExtra sp frameLo env st ws)
    (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hVal : av.ModelsWalk ws k sp frameLo cv) :
    SpillEnvModels sp frameLo
      { env.set d av with
        stackSlots := (env.set d av).stackSlots.filter fun sl => decide (spHi + sl.1 + 8 ≤ 0x20003FFF8),
        boxSlots := if spHi ≤ 0x20003FFF8 then (env.set d av).boxSlots else [] }
      ((st.setMem (storeBytes st.mem stackCell .b8 total)).setVReg d cv) (some ws) accClean k? := by
  have hCell : stackCell.toNat = 8590196728 := by decide
  have keep : ∀ a : UInt64, a.toNat + 8 ≤ stackCell.toNat →
      loadBytes (storeBytes st.mem stackCell .b8 total) a .b8 = loadBytes st.mem a .b8 := fun a ha =>
    loadBytes_storeBytes_disjoint_b8 _ _ _ _ _ (by omega) (by simp [ProgramRefinement.memSizeNat, hCell])
      (Or.inl ha)
  have base := spillEnvModels_set_walk ws k sp frameLo env st d av cv accClean hKEq hSp hMem hExtra hk hRegs hVal
  obtain ⟨hSp', _, hExtra', k', hKEq', hk', hRegs'⟩ := base
  refine ⟨hSp', fun hc a ha => ?_, ⟨hExtra'.1, fun sl hsl => ?_, fun bs hbs => ?_⟩, k', hKEq', hk', hRegs'⟩
  · have := ha.ge_accLo
    have hAcc : ACC_MEM_LO.toNat = 17179869184 := by decide
    refine (?_ : storeBytes st.mem stackCell .b8 total a = st.mem a).trans (hMem hc a ha)
    refine ProgramRefinement.storeBytes_outside _ _ _ _ _ fun j hj => ?_
    intro h
    have := congrArg UInt64.toNat h
    change j < 8 at hj
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · simp only [List.mem_filter, decide_eq_true_eq] at hsl
    have h0 := hExtra'.2.1 sl hsl.1
    obtain ⟨lo, hi, free, val⟩ := h0
    refine ⟨lo, hi, free, ?_⟩
    have hA : (UInt64.ofNat (sp + sl.1).toNat).toNat = (sp + sl.1).toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    change sl.2.ModelsWalk ws 0 sp frameLo (loadBytes (storeBytes st.mem stackCell .b8 total) _ .b8)
    rw [keep _ (by omega)]
    exact val
  · simp only at hbs
    split at hbs
    case isFalse => exact nomatch hbs
    case isTrue hs =>
      have h0 := hExtra'.2.2 bs hbs
      obtain ⟨o0, lo, below, hi, free, val⟩ := h0
      refine ⟨o0, lo, below, hi, free, ?_⟩
      have hR := ((st.setVReg d cv).vregs bs.1).toNat_lt
      have hA : ((st.setVReg d cv).vregs bs.1 + UInt64.ofNat bs.2.1.toNat).toNat =
          ((st.setVReg d cv).vregs bs.1).toNat + bs.2.1.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := bs.2.1.toNat) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      change bs.2.2.ModelsWalk ws 0 sp frameLo (loadBytes (storeBytes st.mem stackCell .b8 total)
        ((st.setVReg d cv).vregs bs.1 + UInt64.ofNat bs.2.1.toNat) .b8)
      rw [keep _ (by omega)]
      exact val

/-- An `accIdx` arm of a walk edge that keeps its value, whether or not the arm has to split on its flags first. -/
local macro "keepIdx" d:ident inB:ident : tactic => do
  let h := Lean.mkIdent `hSpec
  let b := Lean.mkIdent `hBR
  let lem := Lean.mkIdent `modelsWalk_idxFree_le
  `(tactic| first
    | exact $lem $h $b
    | (cases $d:ident <;> (try cases $inB:ident) <;> exact $lem $h $b))

theorem spillTransferRange_sound_walk (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false) (accClean : Bool := true)
    (k? : Option Nat := none)
    (hWalk : walk?.isSome = useWalk)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi)
    (hPre : SpillEnvModels sp frameLo preEnv st walk? accClean k?) (hEval : evalIRStmt s st = some st')
    (allocLo : Option Int := none)
    (hRoom : AllocRoom frameLo allocLo s st.mem := by intro _ _ _ _ h; cases h)
    (hCheck : checkSpillStmtRange spLo spHi frameLo stackAllocBytes preEnv postEnv s useWalk accClean
      allocLo = true) :
    SpillEnvModels sp frameLo postEnv st' walk? (spillStmtClean spLo spHi preEnv s accClean) k? := by
  simp only [checkSpillStmtRange, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hCheck
  apply spillEnv_le_sound_walk sp frameLo _ postEnv st' walk? _ k? hCheck.2
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    cases s
    case alloc d size =>
      simp only [evalIRStmt, Option.some.injEq] at hEval
      simp only [bne_iff_ne] at hCheck
      rw [← hEval]
      exact spillEnvModels_set sp frameLo preEnv (st.setMem _) d _ _ hPre
        (spillAllocVal_sound sp frameLo allocLo d size st.mem hRoom hCheck.1.1)
    all_goals simp only [evalIRStmt] at hEval
    all_goals try contradiction
    all_goals try simp only [Option.some.injEq] at hEval
    all_goals try exact hEval ▸ hPre
    all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre trivial
    all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre rfl
    all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre (hPre.2 _)
    · split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      simp only [Option.some.injEq] at hEval
      exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
        (spillBinTransfer_sound sp frameLo _ _ _ _ _ (hPre.2 _) (hPre.2 _))
    · split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      simp only [Option.some.injEq] at hEval
      rename_i op _ l imm _ _
      have hEq : evalBinImm op (st.vregs l) imm =
          evalBinOp op (st.vregs l) (if op.is32 then zeroExt32 imm else signExt32 imm) := by
        unfold evalBinImm evalBinOp
        cases op.is32
        all_goals rfl
      rw [← hEval, hEq]
      exact spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
        (spillBinTransfer_sound sp frameLo op _ _ _ _ (hPre.2 l) rfl)
    · rw [← hEval]
      apply spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
      cases hCmp : spillCmp _ (preEnv.get _) (preEnv.get _) with
      | none =>
        simp only [Option.map_none, Option.getD_none, SpillVal.Models, spillAddr]
        split
        all_goals decide
      | some b => simp [spillCmp_sound sp frameLo _ _ _ _ _ b (hPre.2 _) (hPre.2 _) hCmp, SpillVal.Models, spillAddr]
    · rw [← hEval]
      rename_i _ off
      exact spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
        (spillFrameSlotRange_sound sp spLo spHi frameLo stackAllocBytes off st hLo hHi hPre.1)
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    obtain ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩ := hPre
    cases s
    case alloc d size =>
      simp only [evalIRStmt, Option.some.injEq] at hEval
      simp only [bne_iff_ne] at hCheck
      rw [← hEval]
      have hVal : (spillAllocVal allocLo size).ModelsWalk ws k sp frameLo
          (stackCell - evalBinImm .add64 (loadBytes st.mem stackCell .b8) size) := by
        have h := spillAllocVal_sound sp frameLo allocLo d size st.mem hRoom hCheck.1.1
        revert h
        unfold spillAllocVal
        cases allocLo with
        | none => exact id
        | some l => simp only; split <;> exact id
      exact spillAlloc_sound_walk ws k sp spHi frameLo preEnv st d _ _ _ accClean hKEq hHi hSp hMem hExtra hk
        hRegs hVal
    all_goals simp only [evalIRStmt] at hEval
    all_goals try contradiction
    all_goals try simp only [Option.some.injEq] at hEval
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hExtra hk hRegs rfl
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hExtra hk hRegs trivial
    · rename_i d src
      exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hExtra hk hRegs (hRegs _)
    · split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      simp only [Option.some.injEq] at hEval
      rename_i op d l r _ _
      rw [← hEval]
      simp only [spillStmtEnvRange, ↓reduceIte]
      refine ⟨hSp, hMem,
        ⟨affRelsAfterBinOp_sound (ws := ws) (sp := sp) (frameLo := frameLo) hExtra.1,
          hExtra.2.1, fun bs hBs => by
            simp only [List.mem_filter, bne_iff_ne] at hBs
            simpa [BoxSlotModels, IRState.setVReg_ne st d bs.1 _ hBs.2] using hExtra.2.2 bs hBs.1⟩,
        k, hKEq, hk, fun rv => ?_⟩
      by_cases hrd : rv ≠ d
      · simp only [IRState.setVReg_ne st d rv _ hrd, SpillEnv.get, SpillEnv.getList,
          beq_false_of_ne (Ne.symm hrd), Bool.false_eq_true, ↓reduceIte]
        exact hRegs rv
      have hEqRD : rv = d := Classical.byContradiction hrd
      subst hEqRD
      have hGetD : ∀ v : SpillVal, (⟨(rv, v) :: preEnv.entries, affRelsAfterBinOp preEnv op rv l r,
          preEnv.stackSlots, preEnv.boxSlots.filter (·.1 != rv)⟩ : SpillEnv).get rv = v := fun _ => by
        simp [SpillEnv.get, SpillEnv.getList]
      rw [hGetD]
      simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, Bool.true_and]
      split
      · rename_i hC
        simp only [Bool.and_eq_true] at hC
        cases binOp_beq_eq hC.1.2
        obtain ⟨v, next⟩ := Option.isSome_iff_exists.mp hC.2
        rw [next]
        exact nextAcc_sound hRegs next
      · have hPtrSound : ∀ (p rIdx : VReg) (v : SpillVal),
            (match findPtrUpper preEnv p, preEnv.get rIdx with
             | some hiP, .range loR hiR =>
                 if 0 ≤ loR && loR ≤ hiR && 0x400000000 + (hiP : Int) + hiR < 2 ^ 64 then
                   some (.inputPtr loR ((hiP : Int) + hiR))
                 else none
             | _, _ => none) = some v →
            v.ModelsWalk ws k sp frameLo (st.vregs p + st.vregs rIdx) := by
          intro p rIdx v hSome
          cases hFP : findPtrUpper preEnv p with
          | none => simp [hFP] at hSome
          | some hiP =>
            cases hGR : preEnv.get rIdx with
            | range loR hiR =>
              simp only [hFP, hGR] at hSome
              split at hSome
              · rename_i hCond
                rcases Option.some.inj hSome with rfl
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                have hP := findPtrUpper_sound hExtra.1 hFP
                have hR := hRegs rIdx
                rw [hGR] at hR
                simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hR ⊢
                rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                omega
              · cases hSome
            | _ => simp [hFP, hGR] at hSome
        by_cases hPAdd : (op == .add64 &&
            ((match findPtrUpper preEnv l, preEnv.get r with
              | some hiP, .range loR hiR =>
                  if 0 ≤ loR && loR ≤ hiR && 0x400000000 + (hiP : Int) + hiR < 2 ^ 64 then
                    some (SpillVal.inputPtr loR ((hiP : Int) + hiR))
                  else none
              | _, _ => none).isSome ||
             (match findPtrUpper preEnv r, preEnv.get l with
              | some hiP, .range loR hiR =>
                  if 0 ≤ loR && loR ≤ hiR && 0x400000000 + (hiP : Int) + hiR < 2 ^ 64 then
                    some (SpillVal.inputPtr loR ((hiP : Int) + hiR))
                  else none
              | _, _ => none).isSome)) = true
        · simp only [hPAdd, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hPAdd
          cases binOp_beq_eq hPAdd.1
          simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
          cases hLR : (match findPtrUpper preEnv l, preEnv.get r with
              | some hiP, .range loR hiR =>
                  if 0 ≤ loR && loR ≤ hiR && 0x400000000 + (hiP : Int) + hiR < 2 ^ 64 then
                    some (SpillVal.inputPtr loR ((hiP : Int) + hiR))
                  else none
              | _, _ => none) with
          | some v =>
            simp only [Option.orElse_some, Option.getD_some]
            exact hPtrSound l r v hLR
          | none =>
            simp only [Option.orElse_none]
            cases hRL : (match findPtrUpper preEnv r, preEnv.get l with
                | some hiP, .range loR hiR =>
                    if 0 ≤ loR && loR ≤ hiR && 0x400000000 + (hiP : Int) + hiR < 2 ^ 64 then
                      some (SpillVal.inputPtr loR ((hiP : Int) + hiR))
                    else none
                | _, _ => none) with
            | some v =>
              simp only [Option.getD_some]
              rw [UInt64.add_comm]
              exact hPtrSound r l v hRL
            | none => exact trivial
        · simp only [hPAdd, Bool.false_eq_true, ↓reduceIte]
          by_cases hSAdd : (op == .add64 &&
              ((accSpanAdd preEnv l r).isSome || (accSpanAdd preEnv r l).isSome)) = true
          · simp only [hSAdd, ↓reduceIte]
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hSAdd
            cases binOp_beq_eq hSAdd.1
            simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
            cases hSLR : accSpanAdd preEnv l r with
            | some v =>
              rw [Option.orElse_some, Option.getD_some]
              exact accSpanAdd_sound hExtra.1 hRegs hSLR
            | none =>
              rw [Option.orElse_none]
              cases hSRL : accSpanAdd preEnv r l with
              | some v =>
                rw [Option.getD_some, UInt64.add_comm]
                exact accSpanAdd_sound hExtra.1 hRegs hSRL
              | none => exact trivial
          · simp only [hSAdd, Bool.false_eq_true, ↓reduceIte]
            exact spillBinTransfer_sound_walk ws k sp frameLo op _ _ _ _ (hRegs l) (hRegs r)
    · split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      simp only [Option.some.injEq] at hEval
      rename_i op d l imm _ _
      have hEq : evalBinImm op (st.vregs l) imm =
          evalBinOp op (st.vregs l) (if op.is32 then zeroExt32 imm else signExt32 imm) := by
        unfold evalBinImm evalBinOp
        cases op.is32
        all_goals rfl
      rw [← hEval, hEq]
      simp only [spillStmtEnvRange, ↓reduceIte]
      refine ⟨hSp, hMem,
        ⟨affRelsAfterBinImm_sound hExtra.1 hRegs, hExtra.2.1, fun bs hBs => by
          simp only [List.mem_filter, bne_iff_ne] at hBs
          simpa [BoxSlotModels, IRState.setVReg_ne st d bs.1 _ hBs.2] using hExtra.2.2 bs hBs.1⟩,
        k, hKEq, hk, fun r => ?_⟩
      by_cases hrd : r = d
      · subst hrd
        simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte]
        rw [SpillEnv.get, SpillEnv.getList]
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hC : (true && accClean && op == .add64 &&
            (nextAccDup preEnv l (if op.is32 then zeroExt32 imm else signExt32 imm)).isSome) = true
        · simp only [hC, ↓reduceIte]
          simp only [Bool.and_eq_true] at hC
          cases binOp_beq_eq hC.1.2
          obtain ⟨v, next⟩ := Option.isSome_iff_exists.mp hC.2
          rw [next]
          exact nextAccDup_sound hRegs next
        · simp only [hC, Bool.false_eq_true, ↓reduceIte]
          exact spillBinTransfer_sound_walk ws k sp frameLo op _ _ _ _ (hRegs l) rfl
      · simp only [SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
          Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne st d r _ hrd]
        exact hRegs r
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hExtra hk hRegs trivial
    · rw [← hEval]
      rename_i op d l r
      apply spillEnvModels_set_walk ws k sp frameLo preEnv st d _ _ accClean hKEq
        hSp hMem hExtra hk hRegs
      cases hCmp : spillCmp op (preEnv.get l) (preEnv.get r) with
      | none =>
        simp only [Option.map_none, Option.getD_none, SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
        split
        all_goals decide
      | some b =>
        have hx := spillRange_modelsWalk sp frameLo (preEnv.get l) (st.vregs l) (hRegs l)
        have hy := spillRange_modelsWalk sp frameLo (preEnv.get r) (st.vregs r) (hRegs r)
        have hOp : op.evalU64 (st.vregs l) (st.vregs r) = b :=
          spillCmp_sound sp frameLo op (.range (spillRange (preEnv.get l)).1 (spillRange (preEnv.get l)).2)
            (.range (spillRange (preEnv.get r)).1 (spillRange (preEnv.get r)).2) (st.vregs l) (st.vregs r) b
            hx hy (by
              simp only [spillCmp, spillRange] at hCmp ⊢
              exact hCmp)
        simp [hOp, SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
    · rw [← hEval]
      rename_i sz d base off
      apply spillEnvModels_set_walk ws k sp frameLo preEnv st d _ _ accClean hKEq hSp hMem hExtra
        hk hRegs
      by_cases hC1 : (true && accClean && sz == .b8 && off == 0 && preEnv.get base == .inputPtr 0 0) = true
      · simp only [hC1, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hC1
        obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, rfl⟩, hBase⟩ := hC1
        have hSz : sz = .b8 := by
          cases sz
          all_goals first | rfl | exact Bool.noConfusion hSzB8
        subst hSz
        have hW : st.vregs base = ACC_MEM_LO := by
          have hM := hRegs base
          rw [hBase] at hM
          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
          have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
          exact UInt64.toNat_inj.mp (by omega)
        have hS0 : signExt16 0 = 0 := by decide
        have hAddr : st.vregs base + signExt16 0 = ACC_MEM_LO := by
          rw [hW, hS0, UInt64.add_zero]
        have hNW0 : ACC_MEM_LO.toNat + ProgramRefinement.memSizeNat .b8 ≤ 2 ^ 64 := by decide
        rw [hAddr, loadBytes_congr_walkHeader (hMem hCl) (fun j hj => by
          change j < 8 at hj
          have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
          have hAddJ : (ACC_MEM_LO + UInt64.ofNat j).toNat = ACC_MEM_LO.toNat + j := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (by omega)]
          exact Or.inl ⟨by omega, by omega⟩),
          ← CompileProofs.svmState_readU64_eq_loadBytes]
        exact ws.valid.numAccsEq
      · by_cases hC2 : (true && accClean && sz == .b1 && off == 0 &&
            (match preEnv.get base with
             | .accWalk false .inBounds | .accWalk false .nonDup | .accWalk false .dup => true
             | _ => false)) = true
        · simp only [hC1, Bool.false_eq_true, ↓reduceIte, hC2]
          simp only [Bool.and_eq_true, beq_iff_eq] at hC2
          obtain ⟨⟨⟨⟨_, hCl⟩, hSzB1⟩, rfl⟩, hBase⟩ := hC2
          have hSz : sz = .b1 := by
            cases sz
            all_goals first | rfl | exact Bool.noConfusion hSzB1
          subst hSz
          have hkLt : k < ws.accs.length := by
            have hM := hRegs base
            split at hBase
            all_goals try exact Bool.noConfusion hBase
            all_goals rename_i hEq
            all_goals rw [hEq] at hM
            · exact hM.1
            · exact hM.1.1
            · exact hM.1.1
          have hW : st.vregs base = accPtr ACC_MEM_LO ws.accs k := by
            have hM := hRegs base
            split at hBase
            all_goals try exact Bool.noConfusion hBase
            all_goals rename_i hEq
            all_goals rw [hEq] at hM
            all_goals exact hM.2
          exact accDupByte_load_sound hkLt hW (hMem hCl)
        · by_cases hC3 : (true && accClean && sz == .b8 && off == 80 &&
              preEnv.get base == .accWalk false .nonDup) = true
          · simp only [hC1, hC2, Bool.false_eq_true, ↓reduceIte, hC3]
            simp only [Bool.and_eq_true, beq_iff_eq] at hC3
            obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, rfl⟩, hBase⟩ := hC3
            have hSz : sz = .b8 := by
              cases sz
              all_goals first | rfl | exact Bool.noConfusion hSzB8
            subst hSz
            have hM := hRegs base
            rw [hBase] at hM
            obtain ⟨⟨hkLt, hNd⟩, hW⟩ := hM
            exact ⟨hkLt, hNd, accDataLen_load_sound hkLt hNd hW (hMem hCl)⟩
          · by_cases hC4 : (true && accClean && sz == .b8 && off == 0 &&
                (match preEnv.get base with
                 | .accWalk false .atEnd | .accWalk false (.atEndIx _) => true
                 | _ => false)) = true
            · simp only [hC1, hC2, hC3, Bool.false_eq_true, ↓reduceIte, hC4]
              simp only [Bool.and_eq_true, beq_iff_eq] at hC4
              obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, rfl⟩, hBase⟩ := hC4
              have hSz : sz = .b8 := by
                cases sz
                all_goals first | rfl | exact Bool.noConfusion hSzB8
              subst hSz
              have hW : st.vregs base = accPtr ACC_MEM_LO ws.accs ws.accs.length := by
                have hM := hRegs base
                split at hBase
                all_goals try exact Bool.noConfusion hBase
                all_goals rename_i hEq
                all_goals rw [hEq] at hM
                · exact hM
                · exact hM.2
              have hS0 : signExt16 0 = 0 := by decide
              have hAddr : st.vregs base + signExt16 0 =
                  LeanSVM.Verify.afterAccsPtr ACC_MEM_LO ws.accs := by
                rw [hW, hS0, UInt64.add_zero]
                rfl
              have hpk := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
              have hOffTot := accOffsetNat_le_total (Nat.le_refl ws.accs.length)
              have hNW := ws.valid.noWrap
              have hAbove : ACC_MEM_LO.toNat ≤ (LeanSVM.Verify.afterAccsPtr ACC_MEM_LO ws.accs).toNat := by
                change ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat
                omega
              have hNW8 : (LeanSVM.Verify.afterAccsPtr ACC_MEM_LO ws.accs).toNat +
                  ProgramRefinement.memSizeNat .b8 ≤ 2 ^ 64 := by
                change (accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat + 8 ≤ 2 ^ 64
                omega
              rw [hAddr, loadBytes_congr_walkHeader (hMem hCl) (fun j hj => by
                change j < 8 at hj
                change IsWalkHeaderByte ws (accPtr ACC_MEM_LO ws.accs ws.accs.length + UInt64.ofNat j)
                have hAddJ : (accPtr ACC_MEM_LO ws.accs ws.accs.length + UInt64.ofNat j).toNat =
                    (accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat + j := by
                  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
                    Nat.mod_eq_of_lt (by omega)]
                exact Or.inr (Or.inr ⟨by omega, by omega⟩)),
                ← CompileProofs.svmState_readU64_eq_loadBytes]
              exact ws.valid.ixLenEq
            · by_cases hC5 : (true && accClean && sz == .b1 && preEnv.hasAcc0 &&
                  ((off == 8 && preEnv.get base == .inputPtr 0 0) ||
                   (off == 0 && preEnv.get base == .inputPtr 8 8))) = true
              · simp only [hC1, hC2, hC3, hC4, Bool.false_eq_true, ↓reduceIte, hC5]
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC5
                obtain ⟨⟨⟨⟨_, hCl⟩, hSzB1⟩, hHas0⟩, hPair⟩ := hC5
                have hSz : sz = .b1 := by
                  cases sz
                  all_goals first | rfl | exact Bool.noConfusion hSzB1
                subst hSz
                have hk0 := preEnv.hasAcc0_sound hRegs hHas0
                have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
                have hAddr : st.vregs base + signExt16 off = accPtr ACC_MEM_LO ws.accs 0 := by
                  rw [accWalk_zero]
                  rcases hPair with ⟨rfl, hB⟩ | ⟨rfl, hB⟩
                  · have hM := hRegs base
                    rw [hB] at hM
                    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
                    have hBase : st.vregs base = ACC_MEM_LO := UInt64.toNat_inj.mp (by omega)
                    rw [hBase]
                    decide
                  · have hM := hRegs base
                    rw [hB] at hM
                    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
                    have h8 : (ACC_MEM_LO + 8).toNat = 0x400000000 + 8 := by decide
                    have hBase : st.vregs base = ACC_MEM_LO + 8 := UInt64.toNat_inj.mp (by omega)
                    rw [hBase]
                    decide
                have hAbove : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO ws.accs 0).toNat := by
                  rw [accWalk_zero]
                  decide
                have hNW1 : (accPtr ACC_MEM_LO ws.accs 0).toNat + ProgramRefinement.memSizeNat .b1 ≤ 2 ^ 64 := by
                  rw [accWalk_zero]
                  decide
                rw [hAddr, loadBytes_congr_walkHeader (hMem hCl) (fun j hj => by
                  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
                  subst hj0
                  exact Or.inr (Or.inl ⟨0, hk0, Or.inl (by simp)⟩))]
                exact ⟨hk0, by simp [loadBytes]⟩
              · by_cases hC6 : (true && accClean && sz == .b8 && preEnv.hasState 0 true &&
                    ((off == 88 && preEnv.get base == .inputPtr 0 0) ||
                     (off == 80 && preEnv.get base == .inputPtr 8 8))) = true
                · simp only [hC1, hC2, hC3, hC4, hC5, Bool.false_eq_true, ↓reduceIte, hC6]
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC6
                  obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, hNdSt⟩, hPair⟩ := hC6
                  have hSz : sz = .b8 := by
                    cases sz
                    all_goals first | rfl | exact Bool.noConfusion hSzB8
                  subst hSz
                  obtain ⟨hk0, hNd⟩ := preEnv.hasState_sound hRegs hNdSt
                  have hSlot := ws.valid.slotsValid 0 hk0
                  unfold ValidAccSlot at hSlot
                  simp only [hNd] at hSlot
                  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
                  have hAddr : st.vregs base + signExt16 off =
                      accPtr ACC_MEM_LO ws.accs 0 + ABI.accDataLenOffset := by
                    rw [accWalk_zero]
                    rcases hPair with ⟨rfl, hB⟩ | ⟨rfl, hB⟩
                    · have hM := hRegs base
                      rw [hB] at hM
                      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
                      have hBase : st.vregs base = ACC_MEM_LO := UInt64.toNat_inj.mp (by omega)
                      rw [hBase]
                      decide
                    · have hM := hRegs base
                      rw [hB] at hM
                      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
                      have h8 : (ACC_MEM_LO + 8).toNat = 0x400000000 + 8 := by decide
                      have hBase : st.vregs base = ACC_MEM_LO + 8 := UInt64.toNat_inj.mp (by omega)
                      rw [hBase]
                      decide
                  have hAbove : ACC_MEM_LO.toNat ≤
                      (accPtr ACC_MEM_LO ws.accs 0 + ABI.accDataLenOffset).toNat := by
                    rw [accWalk_zero]
                    decide
                  have hNW8 : (accPtr ACC_MEM_LO ws.accs 0 + ABI.accDataLenOffset).toNat +
                      ProgramRefinement.memSizeNat .b8 ≤ 2 ^ 64 := by
                    rw [accWalk_zero]
                    decide
                  rw [hAddr, loadBytes_congr_walkHeader (hMem hCl) (fun j hj => by
                    change j < 8 at hj
                    have hAdd0 : (accPtr ACC_MEM_LO ws.accs 0 + ABI.accDataLenOffset).toNat =
                        (accPtr ACC_MEM_LO ws.accs 0).toNat + 80 := by
                      rw [accWalk_zero]
                      decide
                    have hP0 : (accPtr ACC_MEM_LO ws.accs 0).toNat = 0x400000008 := by
                      rw [accWalk_zero]
                      decide
                    have hAddJ : ((accPtr ACC_MEM_LO ws.accs 0 + ABI.accDataLenOffset) + UInt64.ofNat j).toNat =
                        (accPtr ACC_MEM_LO ws.accs 0).toNat + 80 + j := by
                      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
                        hAdd0, Nat.mod_eq_of_lt (by omega)]
                    exact Or.inr (Or.inl ⟨0, hk0, Or.inr ⟨hNd, by omega, by omega⟩⟩)),
                    ← CompileProofs.svmState_readU64_eq_loadBytes]
                  exact ⟨hk0, hNd, hSlot.2.2.2.2.2.2.2.1⟩
                · simp only [hC1, hC2, hC3, hC4, hC5, hC6, Bool.false_eq_true, ↓reduceIte]
                  by_cases hC6b : (true && accClean && sz == .b1 && off == 0 &&
                        (fixedAccDupIdx? preEnv base).isSome) = true
                  · simp only [hC6b, ↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hC6b
                    obtain ⟨⟨⟨⟨_, hCl⟩, hSzB1⟩, rfl⟩, hSome⟩ := hC6b
                    have hSz : sz = .b1 := by
                      cases sz
                      all_goals first | rfl | exact Bool.noConfusion hSzB1
                    subst hSz
                    cases hF : fixedAccDupIdx? preEnv base with
                    | none => simp [hF] at hSome
                    | some idx =>
                      dsimp only
                      unfold fixedAccDupIdx? at hF
                      split at hF
                      · rename_i idx' m nd hBase
                        split at hF
                        · rename_i hIdxLt
                          rcases (Option.some.inj hF).symm with rfl
                          have hMax := preEnv.maxAccCountGe_sound hRegs
                          have hkLt : idx < ws.accs.length := Nat.lt_of_lt_of_le hIdxLt hMax
                          have hM := hRegs base
                          rw [hBase] at hM
                          have hW : st.vregs base = accPtr ACC_MEM_LO ws.accs idx := hM.2.2.2
                          exact accDupByte_load_sound hkLt hW (hMem hCl)
                        · cases hF
                      · cases hF
                  · simp only [hC6b, Bool.false_eq_true, ↓reduceIte]
                    by_cases hC6c : (true && accClean && sz == .b8 && off == 80 &&
                          (fixedAccNonDupIdx? preEnv base).isSome) = true
                    · simp only [hC6c, ↓reduceIte]
                      simp only [Bool.and_eq_true, beq_iff_eq] at hC6c
                      obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, rfl⟩, hSome⟩ := hC6c
                      have hSz : sz = .b8 := by
                        cases sz
                        all_goals first | rfl | exact Bool.noConfusion hSzB8
                      subst hSz
                      cases hF : fixedAccNonDupIdx? preEnv base with
                      | none => simp [hF] at hSome
                      | some idx =>
                        dsimp only
                        unfold fixedAccNonDupIdx? at hF
                        split at hF
                        · rename_i idx' m hBase
                          rcases (Option.some.inj hF).symm with rfl
                          have hM := hRegs base
                          rw [hBase] at hM
                          obtain ⟨hkLt, hNd⟩ := hM.2.2.1 rfl
                          exact ⟨hkLt, hNd, Nat.zero_le _, accDataLen_load_sound hkLt hNd hM.2.2.2 (hMem hCl)⟩
                        · cases hF
                    · simp only [hC6c, Bool.false_eq_true, ↓reduceIte]
                      by_cases hC7 : (true && sz == .b8) = true
                      · simp only [hC7, ↓reduceIte]
                        have hSz : sz = .b8 := by
                          simp only [Bool.true_and] at hC7
                          cases sz
                          all_goals first | rfl | exact Bool.noConfusion hC7
                        subst hSz
                        cases hLk : lookupStackSlot preEnv.stackSlots
                            (spillShiftAddrRange spLo spHi (preEnv.get base) off) with
                        | none =>
                          cases hBx : lookupBoxSlot preEnv.boxSlots base off with
                          | none => exact trivial
                          | some sv =>
                            simp only [Option.orElse_none, Option.getD_some]
                            unfold lookupBoxSlot at hBx
                            dsimp only at hBx
                            split at hBx
                            · rename_i hOffNN
                              obtain ⟨bs, hFind, hBsEq⟩ := Option.map_eq_some_iff.mp hBx
                              have hBsMem := List.mem_of_find?_eq_some hFind
                              have hBsP := List.find?_some
                                (p := fun (b : VReg × Int × SpillVal) => b.1 == base && b.2.1 == off.toInt) hFind
                              simp only [Bool.and_eq_true, beq_iff_eq] at hBsP
                              rcases hExtra.2.2 bs hBsMem with ⟨hO, hBLo, hSpB, hAccB, hFree, hBM⟩
                              rw [hBsP.1] at hBLo hSpB hAccB hBM
                              rw [hBsP.2] at hO hBLo hSpB hAccB hBM
                              have hAddrEq : st.vregs base + signExt16 off =
                                  st.vregs base + UInt64.ofNat off.toInt.toNat := by
                                have h1 := toNat_add_signExt16 (st.vregs base) off (by omega) (by omega)
                                have h2 : (st.vregs base + UInt64.ofNat off.toInt.toNat).toNat =
                                    (st.vregs base).toNat + off.toInt.toNat := by
                                  rw [UInt64.toNat_add, UInt64.toNat_ofNat',
                                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                exact UInt64.toNat_inj.mp (by omega)
                              rw [hAddrEq, ← hBsEq]
                              exact modelsWalk_k_indep hFree hBM
                            · cases hBx
                        | some sv =>
                          simp only [Option.orElse_some, Option.getD_some]
                          unfold lookupStackSlot at hLk
                          have hSh := spillShiftAddrRange_sound_walk ws k sp spLo spHi frameLo (preEnv.get base)
                            (st.vregs base) off hLo hHi (hRegs base)
                          cases hv : spillAddr (spillShiftAddrRange spLo spHi (preEnv.get base) off)
                          case stackPtr bl bh l h =>
                            rw [hv] at hLk
                            dsimp only at hLk
                            split at hLk
                            · rename_i hLH
                              have hEqLH : l = h := beq_iff_eq.mp hLH
                              obtain ⟨sl, hFind, hSlEq⟩ := Option.map_eq_some_iff.mp hLk
                              have hSlMem := List.mem_of_find?_eq_some hFind
                              have hSlOff : sl.1 = l :=
                                beq_iff_eq.mp (List.find?_some (p := fun (s : Int × SpillVal) => s.1 == l) hFind)
                              rcases hExtra.2.1 sl hSlMem with ⟨hSLo, hSHi, hFree, hSM⟩
                              have hShM : (spillShiftAddrRange spLo spHi (preEnv.get base) off).Models sp frameLo
                                  (st.vregs base + signExt16 off) := by
                                generalize spillShiftAddrRange spLo spHi (preEnv.get base) off = sv at hSh hv
                                cases sv
                                all_goals simp only [spillAddr] at hv
                                all_goals try cases hv
                                exact hSh
                              unfold SpillVal.Models at hShM
                              rw [hv] at hShM
                              have hAddrEq : st.vregs base + signExt16 off = UInt64.ofNat (sp + sl.1).toNat := by
                                apply UInt64.toNat_inj.mp
                                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                                omega
                              rw [hAddrEq, ← hSlEq]
                              exact modelsWalk_k_indep hFree hSM
                            · cases hLk
                          all_goals rw [hv] at hLk
                          all_goals cases hLk
                      · simp only [hC7, Bool.false_eq_true, ↓reduceIte]
                        split
                        · rename_i hB1
                          simp only [Bool.true_and] at hB1
                          have hSz : sz = .b1 := by
                            cases sz
                            all_goals first | rfl | exact Bool.noConfusion hB1
                          subst hSz
                          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr, loadBytes]
                          have hLt := UInt8.toNat_lt (st.mem (st.vregs base + signExt16 off))
                          have hU : (st.mem (st.vregs base + signExt16 off)).toUInt64.toNat < 256 := by
                            simpa [UInt8.toNat_toUInt64] using hLt
                          omega
                        · split
                          · rename_i _ hB2
                            simp only [Bool.true_and] at hB2
                            have hSz : sz = .b2 := by
                              cases sz
                              all_goals first | rfl | exact Bool.noConfusion hB2
                            subst hSz
                            simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
                            have hB2M := Proofs.VRange.forMemSize_sound st.mem
                              (st.vregs base + signExt16 off) .b2
                            simp only [VRange.forMemSize, VRange.u16, VRange.contains] at hB2M
                            omega
                          · split
                            · rename_i _ _ hB4
                              simp only [Bool.true_and] at hB4
                              have hSz : sz = .b4 := by
                                cases sz
                                all_goals first | rfl | exact Bool.noConfusion hB4
                              subst hSz
                              simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
                              have hB4M := Proofs.VRange.forMemSize_sound st.mem
                                (st.vregs base + signExt16 off) .b4
                              simp only [VRange.forMemSize, VRange.u32, VRange.u32Max, VRange.contains] at hB4M
                              omega
                            · exact trivial
    · rw [← hEval]
      exact spillTransfer_store_walk_sound (hRegs _) hKEq hLo hHi hSp hMem hExtra hk hRegs
    · rw [← hEval]
      exact spillTransfer_store_walk_sound (sv := .unknown) trivial hKEq hLo hHi hSp hMem hExtra hk hRegs
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hExtra hk hRegs trivial
    · rename_i sz off val
      rw [← hEval]
      have hSafe : stmtWalkMemSafe spLo spHi frameLo stackAllocBytes preEnv (.storeStack sz off val) = true :=
        hCheck.1.2.resolve_left (fun h => Bool.noConfusion h)
      exact ⟨hSp, fun hc => spillPtrBelowAccLo_mem hHi (spillFrameSlotRange_sound sp spLo spHi frameLo
        stackAllocBytes off st hLo hHi hSp) hSafe (hMem hc),
        ⟨hExtra.1, stackSlotsAfterStoreStack_sound hLo hHi hSp (hRegs val) hExtra.2.1,
          boxSlotsAfterStoreStack_sound hLo hHi hSp hExtra.2.2⟩, k, hKEq, hk, hRegs⟩
    · rename_i sz off imm
      rw [← hEval]
      have hSafe : stmtWalkMemSafe spLo spHi frameLo stackAllocBytes preEnv (.storeStackImm sz off imm) = true :=
        hCheck.1.2.resolve_left (fun h => Bool.noConfusion h)
      exact ⟨hSp, fun hc => spillPtrBelowAccLo_mem hHi (spillFrameSlotRange_sound sp spLo spHi frameLo
        stackAllocBytes off st hLo hHi hSp) hSafe (hMem hc),
        ⟨hExtra.1, stackSlotsAfterStoreStack_sound (k := k) hLo hHi hSp rfl hExtra.2.1,
          boxSlotsAfterStoreStack_sound hLo hHi hSp hExtra.2.2⟩, k, hKEq, hk, hRegs⟩
    · rw [← hEval]
      rename_i _ off
      exact spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq hSp hMem hExtra hk hRegs
        (spillFrameSlotRange_sound_walk ws k sp spLo spHi frameLo stackAllocBytes off st hLo hHi hSp)
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hExtra hk hRegs trivial
theorem spillTransferRange_sound (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi)
    (hPre : SpillEnvModels sp frameLo preEnv st) (hEval : evalIRStmt s st = some st')
    (hCheck : checkSpillStmtRange spLo spHi frameLo stackAllocBytes preEnv postEnv s = true) :
    SpillEnvModels sp frameLo postEnv st' :=
  spillTransferRange_sound_walk sp spLo spHi frameLo stackAllocBytes preEnv postEnv s st st'
    none false true none rfl hLo hHi hPre hEval none (by intro _ _ _ _ h; cases h) hCheck
/-- Statement transfer soundness: any non-trapping `evalIRStmt` step preserves `SpillEnvModels`. -/
theorem spillTransfer_sound (sp frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (hPre : SpillEnvModels sp frameLo preEnv st) (hEval : evalIRStmt s st = some st')
    (hCheck : checkSpillStmt sp frameLo stackAllocBytes preEnv postEnv s = true) :
    SpillEnvModels sp frameLo postEnv st' :=
  spillTransferRange_sound sp sp sp frameLo stackAllocBytes preEnv postEnv s st st'
    (Int.le_refl _) (Int.le_refl _) hPre hEval hCheck
/-- Checked `.store` statements write strictly outside the caller's spill region. -/
theorem spillStore_disjoint_spills (sp frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (sz : MemSize) (base val : VReg) (off : Int16) (st : IRState)
    (hFrame : frameLo ≤ 0x300000000) (hPre : SpillEnvModels sp frameLo preEnv st)
    (hCheck : checkSpillStmt sp frameLo stackAllocBytes preEnv postEnv (.store sz base off val) = true) :
    spillRegionDisjointFromSpills sp frameLo (st.vregs base + signExt16 off) (rodataStride sz) := by
  simp only [checkSpillStmt, checkSpillStmtRange, Bool.and_eq_true, Bool.false_and, Bool.or_false] at hCheck
  exact spillWritable_disjoint_spills sp frameLo _ _ (rodataStride sz) hFrame
    (spillShiftAddr_sound sp frameLo (preEnv.get base) (st.vregs base) off (hPre.2 base)) hCheck.1.1
/-- Bridge from `spillRegionDisjointFromSpills` to frame-level `¬ inFrameSpill`:
    every byte of a non-wrapping region disjoint from `[STACK_MEM_LO, frameLo)` lies strictly
    outside any stack frame's spill slots when `STACK_MEM_LO + total ≤ sp` and `sp - base ≤ frameLo`. -/
theorem spillRegionDisjointFromSpills_not_inFrameSpill (spInt frameLo : Int)
    (addr : UInt64) (n : Nat) (sp : UInt64) (base total : Nat) (i : Nat)
    (hi : i < n) (hDisj : spillRegionDisjointFromSpills spInt frameLo addr n)
    (hNoWrap : addr.toNat + n ≤ 2 ^ 64)
    (hSpLo : 0x200000000 + total ≤ sp.toNat)
    (hSpHi : (sp.toNat : Int) - (base : Int) ≤ frameLo)
    (hTot : total ≤ 4096) :
    ¬ ProgramRefinement.inFrameSpill sp base total (addr + UInt64.ofNat i) := by
  intro ⟨off, k, hoLo, hoHi, hk, hEq⟩
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hMid := toNat_add_signExt16 sp off (by omega) (by omega)
  have hRhs : ((sp + signExt16 off + UInt64.ofNat k).toNat : Int) =
      (sp.toNat : Int) + off.toInt + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hLhs : ((addr + UInt64.ofNat i).toNat : Int) = (addr.toNat : Int) + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hEqNat := congrArg (fun x : UInt64 => (x.toNat : Int)) hEq
  rw [hLhs, hRhs] at hEqNat
  have hD := hDisj i hi
  omega
/-! ## 3b. Branch Condition Refinement (`spillRefineVal`, `spillRefineBranch`) -/
private def refineLoHi (x y rl rh : Int) : CmpOp → Int × Int
  | .eq  => (max x rl, min y rh)
  | .ult => (x, min y (rh - 1))
  | .ule => (x, min y rh)
  | .ugt => (max x (rl + 1), y)
  | .uge => (max x rl, y)
  | _    => (x, y)
def spillRefineCore (cur rhs : SpillVal) (op : CmpOp) : SpillVal :=
  match cur with
  | .unknown | .range .. | .const .. =>
    let (x, y) := spillRange cur
    let (rl, rh) := spillRange rhs
    let (lo, hi) := refineLoHi x y rl rh op
    if hi < lo then .bot
    else if lo == hi && 0 ≤ lo && hi < 2 ^ 64 then .const (UInt64.ofNat lo.toNat)
    -- A value checked to lie between the input's start and near the top of the address space is
    -- an input address. The upper end is asked to be large because a range with a small one is
    -- more use as a range.
    else if 0x400000000 ≤ lo && 2 ^ 63 ≤ hi && hi < 2 ^ 64 - 1 then
      .inputPtr (lo - 0x400000000) (hi - 0x400000000)
    else .range lo hi
  | _ => cur
/-- `spillRefineCore`, and for a walk cursor the same as for an unknown value when the comparison puts it among the
    input's addresses: what a comparison says about a value does not depend on what was known before. -/
def spillRefineVal (cur rhs : SpillVal) (op : CmpOp) : SpillVal :=
  match cur with
  | .accWalk false _ =>
    match spillRefineCore .unknown rhs op with
    | .range lo hi => if 0x400000000 ≤ lo then .range lo hi else cur
    | .inputPtr lo hi => .inputPtr lo hi
    | _ => cur
  | _ => spillRefineCore cur rhs op
def spillRefineVar (env : SpillEnv) (op : CmpOp) (lhs : VReg) (rhs : SpillVal) : SpillEnv :=
  env.setValOnly lhs (spillRefineVal (env.get lhs) rhs op)
def SpillEnv.mapVals (env : SpillEnv) (f : SpillVal → SpillVal) : SpillEnv :=
  ⟨env.entries.map fun kv => (kv.1, f kv.2), env.affRels, env.stackSlots, env.boxSlots⟩
theorem getList_mapVals (f : SpillVal → SpillVal) (hf : f .unknown = .unknown) (r : VReg) :
    ∀ xs : List (VReg × SpillVal), SpillEnv.getList (xs.map fun kv => (kv.1, f kv.2)) r = f (SpillEnv.getList xs r)
  | [] => hf.symm
  | (k, v) :: rest => by
    simp only [List.map_cons, SpillEnv.getList]
    by_cases hkr : k = r
    · simp [hkr]
    · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte]
      exact getList_mapVals f hf r rest
def walkUpdInBounds : SpillVal → SpillVal
  | .accWalk false .any => .accWalk false .inBounds
  | .accIdx d false false => .accIdx d false true
  | v => v
def walkUpdAtEnd : SpillVal → SpillVal
  | .accWalk false .any => .accWalk false .atEnd
  | v => v
def walkUpdDup (isNonDup : Bool) : SpillVal → SpillVal
  | .accWalk false .inBounds => .accWalk false (if isNonDup then .nonDup else .dup)
  | v => v
def walkUpdFixedNonDup (idx : Nat) : SpillVal → SpillVal
  | .accWalk false (.fixed i m nd) => .accWalk false (.fixed i m (nd || i == idx))
  | .accWalkOff (.fixed i m nd) off => .accWalkOff (.fixed i m (nd || i == idx)) off
  | .accWalk false (.nonDupOr i) => if i == idx then .accWalk false (.someAcc true) else .accWalk false (.nonDupOr i)
  | .accWalkOff (.nonDupOr i) off =>
      if i == idx then .accWalkOff (.someAcc true) off else .accWalkOff (.nonDupOr i) off
  | v => v
def walkUpdAtEndIx (m : Nat) : SpillVal → SpillVal
  | .accWalk false .atEnd => .accWalk false (.atEndIx m)
  | .accWalk false (.atEndIx m0) => .accWalk false (.atEndIx (max m0 m))
  | v => v
/-- What every count says once there are at most `n` accounts. -/
def walkUpdCountMax (n : Nat) : SpillVal → SpillVal
  | .accCountGe m h => .accCountGe m (min h n)
  | .accRem idx h => .accRem idx (min h (n - idx))
  | v => v
/-- An `up` counter beside the number of accounts from its base on: they are equal at the end of the walk. -/
def countsAgainst : SpillVal → SpillVal → Bool
  | .accIdx (.up base _) false false, .accCount => base == 0
  | .accIdx (.up base _) false false, .accRem idx _ => base == idx
  | _, _ => false
/-- The upper bound that a comparison with `c` gives. -/
def cmpUpper (op : CmpOp) (taken : Bool) (c : Nat) : Option Nat :=
  match if taken then op else op.invert with
  | .ule | .eq => some c
  | .ult => some (c - 1)
  | _ => none
def findLinRel (env : SpillEnv) (dst : VReg) : Option (VReg × Nat × Nat) :=
  env.affRels.findSome? fun rel => match rel with
    | .lin d src sc ad => if d == dst then some (src, sc, ad) else none
    | _ => none
def refineSumNe0 (env : SpillEnv) (l : VReg) : SpillEnv :=
  let (lo, hi) := spillRange (env.get l)
  let e1 := if 0 ≤ lo && lo < 1 && 1 ≤ hi &&
      (match env.get l with | .unknown | .range .. => true | _ => false) then
      env.setValOnly l (.range 1 hi)
    else env
  env.affRels.foldl (fun acc rel => match rel with
    | .sum a b sc tot =>
      if b == l && sc ≤ tot then
        let (la, ha) := spillRange (acc.get a)
        let ha' := min ha ((tot - sc : Nat) : Int)
        if 0 ≤ la && la ≤ ha' &&
            (match acc.get a with | .unknown | .range .. => true | _ => false) then
          acc.setValOnly a (.range la ha')
        else acc
      else acc
    | _ => acc) e1
private def refineFixedDataBound (env : SpillEnv) (x : VReg) (idx : Nat) : SpillEnv :=
  match findLinRel env x with
  | some (src, sc, ad) =>
    let e1 := if 1 ≤ sc then env.setValOnly src (.acc0 (.fixedDataBound idx (if sc == 1 then ad else 0) (spillRange (env.get src)).2.toNat)) else env
    env.affRels.foldl (fun acc rel => match rel with
      | .lin d src' sc' ad' =>
        if src' == src && sc' ≤ sc && ad' ≤ ad then
          acc.setValOnly d (.acc0 (.fixedDataBound idx (if sc' == sc then ad - ad' else 0) (spillRange (env.get d)).2.toNat))
        else acc
      | _ => acc) e1
  | none => env.setValOnly x (.acc0 (.fixedDataBound idx 0 (spillRange (env.get x)).2.toNat))
def addFixedPtrUpper (env : SpillEnv) (targetIdx hi : Nat) : SpillEnv :=
  let extra := env.entries.filterMap fun (r, _) =>
    match env.get r with
    | .accWalk false (.fixed idx _ _) => if idx == targetIdx then some (.ptrUpper r hi) else none
    | _ => none
  ⟨env.entries, extra ++ env.affRels, env.stackSlots, env.boxSlots⟩
def findFixedPtrUpper (env : SpillEnv) (idx : Nat) : Option Nat :=
  env.entries.findSome? fun (r, _) =>
    match env.get r with
    | .accWalk false (.fixed i _ _) => if i == idx then findPtrUpper env r else none
    | _ => none
def addCmpAffRels (env : SpillEnv) (op : CmpOp) (l r : VReg) (taken : Bool) : SpillEnv :=
  let op' := if taken then op else op.invert
  let lePair? : Option (VReg × VReg) :=
    match op' with
    | .ule | .ult => some (l, r)
    | .uge | .ugt => some (r, l)
    | _ => none
  match lePair? with
  | none => env
  | some (lo, hi) =>
      let spanRels := env.affRels.filterMap fun rel => match rel with
        | .addEq dst a b =>
            if dst == hi then
              if a == lo && isAccBasePtr (env.get lo) then some (.accSpan lo none b 0)
              else if b == lo && isAccBasePtr (env.get lo) then some (.accSpan lo none a 0)
              else none
            else none
        | _ => none
      ⟨env.entries, (.leReg lo hi :: spanRels) ++ env.affRels, env.stackSlots, env.boxSlots⟩
def spillRefineWalkBranch (env : SpillEnv) (t : Term) (taken : Bool) : SpillEnv :=
  match t with
  | .brCmp op l r _ _ _ _ =>
      let e1 :=
        let vl := env.get l
        let vr := env.get r
        if countsAgainst vl vr then
          if (op == .ult && taken) || (op == .uge && !taken) then env.mapVals walkUpdInBounds
          else if (op == .ult && !taken) || (op == .uge && taken) then env.mapVals walkUpdAtEnd
          else env
        else if countsAgainst vr vl then
          if (op == .ugt && taken) || (op == .ule && !taken) then env.mapVals walkUpdInBounds
          else if (op == .ugt && !taken) || (op == .ule && taken) then env.mapVals walkUpdAtEnd
          else env
        else match vl, vr with
          | .accIxLen, .const c =>
              if (op == .uge && taken) || (op == .ult && !taken) then env.mapVals (walkUpdAtEndIx c.toNat)
              else if (op == .ugt && taken) || (op == .ule && !taken) then env.mapVals (walkUpdAtEndIx (c.toNat + 1))
              else env
          | .const c, .accIxLen =>
              if (op == .ule && taken) || (op == .ugt && !taken) then env.mapVals (walkUpdAtEndIx c.toNat)
              else if (op == .ult && taken) || (op == .uge && !taken) then env.mapVals (walkUpdAtEndIx (c.toNat + 1))
              else env
          | _, .accIxLen =>
              match findLinRel env l with
              | some (src, sc, ad) =>
                let (lo, hi) := spillRange (env.get src)
                if 0 ≤ lo && lo ≤ hi && ((op == .ule && taken) || (op == .ugt && !taken)) then
                  env.setValOnly src (.ixBound ad sc lo hi)
                else if 0 ≤ lo && lo ≤ hi && ((op == .ult && taken) || (op == .uge && !taken)) then
                  env.setValOnly src (.ixBound (ad + 1) sc lo hi)
                else env
              | none => env
          | .accIxLen, _ =>
              match findLinRel env r with
              | some (src, sc, ad) =>
                let (lo, hi) := spillRange (env.get src)
                if 0 ≤ lo && lo ≤ hi && ((op == .uge && taken) || (op == .ult && !taken)) then
                  env.setValOnly src (.ixBound ad sc lo hi)
                else if 0 ≤ lo && lo ≤ hi && ((op == .ugt && taken) || (op == .ule && !taken)) then
                  env.setValOnly src (.ixBound (ad + 1) sc lo hi)
                else env
              | none => env
          | _, .ixBound bd sc _ hr =>
              if (op == .ult && taken) || (op == .uge && !taken) then
                let (lo, hi) := spillRange vl
                let hi' := min hi (hr - 1)
                if 0 ≤ lo && lo ≤ hi' then env.setValOnly l (.ixBound (bd + sc) sc lo hi') else env
              else env
          | .ixBound bd sc _ hl, _ =>
              if (op == .ugt && taken) || (op == .ule && !taken) then
                let (lo, hi) := spillRange vr
                let hi' := min hi (hl - 1)
                if 0 ≤ lo && lo ≤ hi' then env.setValOnly r (.ixBound (bd + sc) sc lo hi') else env
              else env
          | _, .acc0 (.fixedDataLen idx _) =>
              if (op == .ule && taken) || (op == .ugt && !taken) ||
                 (op == .ult && taken) || (op == .uge && !taken) then
                refineFixedDataBound env l idx
              else env
          | .acc0 (.fixedDataLen idx _), _ =>
              if (op == .uge && taken) || (op == .ult && !taken) ||
                 (op == .ugt && taken) || (op == .ule && !taken) then
                refineFixedDataBound env r idx
              else env
          | _, _ => env
      addCmpAffRels e1 op l r taken
  | .brCmpImm op l imm _ _ _ _ =>
      let vl := env.get l
      let imm64 := signExt32 imm
      if vl == .accIdx .down false false && imm64 == 0 then
        if (op == .ne && taken) || (op == .eq && !taken) then env.mapVals walkUpdInBounds
        else if (op == .eq && taken) || (op == .ne && !taken) then env.mapVals walkUpdAtEnd
        else env
      else if vl == .accDupByte && imm64 == 255 then
        if (op == .eq && taken) || (op == .ne && !taken) then env.mapVals (walkUpdDup true)
        else if (op == .ne && taken) || (op == .eq && !taken) then env.mapVals (walkUpdDup false)
        else env
      else if vl == .accIxLen then
        if (op == .uge && taken) || (op == .ult && !taken) then env.mapVals (walkUpdAtEndIx imm64.toNat)
        else if (op == .ugt && taken) || (op == .ule && !taken) then env.mapVals (walkUpdAtEndIx (imm64.toNat + 1))
        else env
      else if vl == .acc0 .dupByte && imm64 == 255 then
        if (op == .eq && taken) || (op == .ne && !taken) then env.setValOnly l (.acc0 (.state 0 true))
        else if (op == .ne && taken) || (op == .eq && !taken) then env.setValOnly l (.acc0 (.state 0 false))
        else env
      else match vl with
        | .acc0 (.fixedDup idx) =>
            if imm64 == 255 && ((op == .eq && taken) || (op == .ne && !taken)) then
              env.mapVals (walkUpdFixedNonDup idx)
            else if imm64 == 255 && ((op == .ne && taken) || (op == .eq && !taken)) then
              env.setValOnly l (.acc0 (.state idx false))
            else env
        | .accCount =>
            if (op == .uge && taken) || (op == .ult && !taken) then
              env.setValOnly l (.accCountGe imm64.toNat 18446744073709551615)
            else if (op == .ugt && taken) || (op == .ule && !taken) then
              env.setValOnly l (.accCountGe (imm64.toNat + 1) 18446744073709551615)
            else env
        | .accCountGe m0 h =>
            if (op == .uge && taken) || (op == .ult && !taken) then
              env.setValOnly l (.accCountGe (max m0 imm64.toNat) h)
            else if (op == .ugt && taken) || (op == .ule && !taken) then
              env.setValOnly l (.accCountGe (max m0 (imm64.toNat + 1)) h)
            else match cmpUpper op taken imm64.toNat with
              | some n => env.mapVals (walkUpdCountMax n)
              | none => env
        | .accRem idx _ =>
            match cmpUpper op taken imm64.toNat with
            | some n => env.mapVals (walkUpdCountMax (idx + n))
            | none => env
        | .accIdx (.up base h) next inB =>
            match cmpUpper op taken imm64.toNat with
            | some n => env.setValOnly l (.accIdx (.up base (min h n)) next inB)
            | none => env
        | .acc0 .dataLen =>
            if ((op == .eq && taken) || (op == .ne && !taken)) && imm64.toNat + 10343 < 2 ^ 64 then
              addFixedPtrUpper env 1 (8 + imm64.toNat + 10343)
            else env
        | .acc0 (.fixedDataLen idx m0) =>
            if (op == .uge && taken) || (op == .ult && !taken) then
              env.setValOnly l (.acc0 (.fixedDataLen idx (max m0 imm64.toNat)))
            else if (op == .ugt && taken) || (op == .ule && !taken) then
              env.setValOnly l (.acc0 (.fixedDataLen idx (max m0 (imm64.toNat + 1))))
            else if ((op == .eq && taken) || (op == .ne && !taken)) && imm64.toNat + 10343 < 2 ^ 64 then
              match findFixedPtrUpper env idx with
              | some hiPrev =>
                  if hiPrev + imm64.toNat + 10343 < 2 ^ 64 then
                    addFixedPtrUpper env (idx + 1) (hiPrev + imm64.toNat + 10343)
                  else env
              | none => env
            else env
        | _ =>
            if imm64 == 0 && ((op == .ne && taken) || (op == .eq && !taken)) then
              refineSumNe0 env l
            else env
  | _ => env
private def spillRefineBase (env : SpillEnv) (t : Term) (taken : Bool) : SpillEnv :=
  match t with
  | .br cond _ _ _ _ => spillRefineVar env (if taken then .ne else .eq) cond (.const 0)
  | .brCmp op l r _ _ _ _ =>
      let op' := if taken then op else op.invert
      (env.setValOnly l (spillRefineVal (env.get l) (env.get r) op')).setValOnly r
        (spillRefineVal (env.get r) (env.get l) op'.flip)
  | .brCmpImm op l imm _ _ _ _ =>
      spillRefineVar env (if taken then op else op.invert) l (.const (signExt32 imm))
  | _ => env
def spillRefineBranch (env : SpillEnv) (t : Term) (taken : Bool) (useWalk : Bool := false) : SpillEnv :=
  let env1 := spillRefineBase env t taken
  if useWalk then spillRefineWalkBranch env1 t taken else env1
theorem spillRefineBranch_callerBox_pres (env : SpillEnv) (t : Term) (taken useWalk : Bool) :
    (∀ r, (spillRefineBranch env t taken useWalk).get r = env.get r ∨
      ((spillRefineBranch env t taken useWalk).get r).isCallerBox = false) ∧
    (spillRefineBranch env t taken useWalk).stackSlots = env.stackSlots ∧
    (spillRefineBranch env t taken useWalk).boxSlots = env.boxSlots := by
  let P (e0 e1 : SpillEnv) : Prop :=
    (∀ r, e1.get r = e0.get r ∨ (e1.get r).isCallerBox = false) ∧
    e1.stackSlots = e0.stackSlots ∧ e1.boxSlots = e0.boxSlots
  have hRefl : ∀ e, P e e := fun _ => ⟨fun _ => Or.inl rfl, rfl, rfl⟩
  have hTrans : ∀ {e0 e1 e2}, P e0 e1 → P e1 e2 → P e0 e2 := fun h01 h12 =>
    ⟨fun r => (h12.1 r).elim (fun h => h ▸ h01.1 r) Or.inr, h12.2.1.trans h01.2.1, h12.2.2.trans h01.2.2⟩
  have hSetVO : ∀ e d v, (v = e.get d ∨ v.isCallerBox = false) → P e (e.setValOnly d v) := fun e d v hv =>
    ⟨fun r => by
      by_cases hrd : r = d
      · subst hrd
        simpa [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList] using hv
      · simp [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd)], rfl, rfl⟩
  have hMap : ∀ e (f : SpillVal → SpillVal), (∀ v, f v = v ∨ (f v).isCallerBox = false) → P e (e.mapVals f) := by
    intro e f hf
    refine ⟨fun r => ?_, rfl, rfl⟩
    have go : ∀ xs : List (VReg × SpillVal),
        SpillEnv.getList (xs.map fun kv => (kv.1, f kv.2)) r = f (SpillEnv.getList xs r) ∨
        SpillEnv.getList (xs.map fun kv => (kv.1, f kv.2)) r = .unknown := by
      intro xs
      induction xs with
      | nil => exact Or.inr rfl
      | cons kv rest ih =>
        simp only [List.map_cons, SpillEnv.getList]
        by_cases hkr : kv.1 = r
        · simp [hkr]
        · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte]
          exact ih
    rcases go e.entries with hEq | hUnk
    · rw [SpillEnv.get, SpillEnv.mapVals, hEq]
      exact hf (e.get r)
    · right
      simp [SpillEnv.get, SpillEnv.mapVals, hUnk, SpillVal.isCallerBox]
  have hCore : ∀ cur rhs op, spillRefineCore cur rhs op = cur ∨ (spillRefineCore cur rhs op).isCallerBox = false := by
    intro cur rhs op
    cases cur
    all_goals dsimp only [spillRefineCore]
    all_goals try split
    all_goals try split
    all_goals try split
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  have hRefVal : ∀ cur rhs op, spillRefineVal cur rhs op = cur ∨ (spillRefineVal cur rhs op).isCallerBox = false := by
    intro cur rhs op
    have hAny : (spillRefineCore .unknown rhs op).isCallerBox = false :=
      (hCore .unknown rhs op).elim (fun h => by rw [h]; rfl) id
    unfold spillRefineVal
    split
    · split
      · split
        · rename_i hEq _
          exact Or.inr (by rw [hEq] at hAny; exact hAny)
        · exact Or.inl rfl
      · rename_i hEq
        exact Or.inr (by rw [hEq] at hAny; exact hAny)
      · exact Or.inl rfl
    · exact hCore _ rhs op
  have hBase : P env (spillRefineBase env t taken) := by
    have hSet2 : ∀ {e0 e1} d v, P e0 e1 → (v = e0.get d ∨ v.isCallerBox = false) → P e0 (e1.setValOnly d v) :=
      fun d v h01 hv => ⟨fun r => by
        by_cases hrd : r = d
        · subst hrd
          simpa [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList] using hv
        · simp only [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
            Bool.false_eq_true, ↓reduceIte]
          exact h01.1 r, h01.2⟩
    cases t with
    | br cond _ _ _ _ => exact hSetVO env cond _ (hRefVal (env.get cond) (.const 0) (if taken then .ne else .eq))
    | brCmp op l r _ _ _ _ =>
      let op' := if taken then op else op.invert
      exact hSet2 r _ (hSetVO env l _ (hRefVal (env.get l) (env.get r) op'))
        (hRefVal (env.get r) (env.get l) op'.flip)
    | brCmpImm op l imm _ _ _ _ =>
      exact hSetVO env l _ (hRefVal (env.get l) (.const (signExt32 imm)) (if taken then op else op.invert))
    | _ => exact hRefl env
  have hIf : ∀ {e} (c : Bool) (a b : SpillEnv), P e a → P e b → P e (if c then a else b) := fun c a b ha hb => by
    cases c
    · exact hb
    · exact ha
  have hFoldSum : ∀ (rels : List AffRel) (e0 acc : SpillEnv) (l : VReg), P e0 acc →
      P e0 (rels.foldl (fun acc rel => match rel with
        | .sum a b sc tot =>
          if b == l && sc ≤ tot then
            let (la, ha) := spillRange (acc.get a)
            let ha' := min ha ((tot - sc : Nat) : Int)
            if 0 ≤ la && la ≤ ha' &&
                (match acc.get a with | .unknown | .range .. => true | _ => false) then
              acc.setValOnly a (.range la ha')
            else acc
          else acc
        | _ => acc) acc) := by
    intro rels
    induction rels with
    | nil => exact fun _ _ _ h => h
    | cons rel rest ih =>
      intro e0 acc l hA
      apply ih
      cases rel with
      | sum a b sc tot =>
        dsimp only
        exact hIf _ _ _ (hIf _ _ _ (hTrans hA (hSetVO acc a _ (Or.inr rfl))) hA) hA
      | _ => exact hA
  have hSumNe0 : ∀ e l, P e (refineSumNe0 e l) := fun e l => by
    unfold refineSumNe0
    dsimp only
    exact hFoldSum e.affRels e _ l (hIf _ _ _ (hSetVO e l _ (Or.inr rfl)) (hRefl e))
  have hFixedBd : ∀ e x idx, P e (refineFixedDataBound e x idx) := fun e x idx => by
    unfold refineFixedDataBound
    split
    · rename_i src sc ad _
      have h1 : P e
          (if 1 ≤ sc then e.setValOnly src (.acc0 (.fixedDataBound idx (if sc == 1 then ad else 0) (spillRange (e.get src)).2.toNat)) else e) := by
        split
        · exact hSetVO e src _ (Or.inr rfl)
        · exact hRefl e
      have go : ∀ (rels : List AffRel) (acc : SpillEnv), P e acc →
          P e (rels.foldl (fun acc rel => match rel with
            | .lin d src' sc' ad' =>
              if src' == src && sc' ≤ sc && ad' ≤ ad then
                acc.setValOnly d (.acc0 (.fixedDataBound idx (if sc' == sc then ad - ad' else 0) (spillRange (e.get d)).2.toNat))
              else acc
            | _ => acc) acc) := by
        intro rels
        induction rels with
        | nil => exact fun _ h => h
        | cons rel rest ih =>
          intro acc hA
          apply ih
          cases rel with
          | lin d src' sc' ad' =>
            dsimp only
            split
            · exact hTrans hA (hSetVO acc d _ (Or.inr rfl))
            · exact hA
          | _ => exact hA
      exact go e.affRels _ h1
    · exact hSetVO e x _ (Or.inr rfl)
  have hUpdNB : ∀ v, (walkUpdInBounds v = v ∨ (walkUpdInBounds v).isCallerBox = false) ∧
      (walkUpdAtEnd v = v ∨ (walkUpdAtEnd v).isCallerBox = false) ∧
      (∀ b, walkUpdDup b v = v ∨ (walkUpdDup b v).isCallerBox = false) ∧
      (∀ i, walkUpdFixedNonDup i v = v ∨ (walkUpdFixedNonDup i v).isCallerBox = false) ∧
      (∀ m, walkUpdAtEndIx m v = v ∨ (walkUpdAtEndIx m v).isCallerBox = false) ∧
      (∀ m, walkUpdCountMax m v = v ∨ (walkUpdCountMax m v).isCallerBox = false) := fun v => by
    cases v
    all_goals refine ⟨?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    all_goals dsimp only [walkUpdInBounds, walkUpdAtEnd, walkUpdDup, walkUpdFixedNonDup, walkUpdAtEndIx,
      walkUpdCountMax]
    all_goals try split
    all_goals try split
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  have hWalk : ∀ e, P e (spillRefineWalkBranch e t taken) := fun e => by
    cases t with
    | brCmp op l r _ _ _ _ =>
      dsimp only [spillRefineWalkBranch]
      have hAddCmp : ∀ e1, P e1 (addCmpAffRels e1 op l r taken) := fun e1 => by
        unfold addCmpAffRels
        dsimp only
        split
        · exact hRefl e1
        · exact ⟨fun _ => Or.inl rfl, rfl, rfl⟩
      refine hTrans ?_ (hAddCmp _)
      apply hIf
      · exact hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).1))
          (hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.1)) (hRefl e))
      · apply hIf
        · exact hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).1))
            (hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.1)) (hRefl e))
        · split
          · exact hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.2.2.1 _))
              (hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.2.2.1 _)) (hRefl e))
          · exact hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.2.2.1 _))
              (hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.2.2.1 _)) (hRefl e))
          · split
            · exact hIf _ _ _ (hSetVO e _ _ (Or.inr rfl))
                (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) (hRefl e))
            · exact hRefl e
          · split
            · exact hIf _ _ _ (hSetVO e _ _ (Or.inr rfl))
                (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) (hRefl e))
            · exact hRefl e
          · exact hIf _ _ _ (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) (hRefl e)) (hRefl e)
          · exact hIf _ _ _ (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) (hRefl e)) (hRefl e)
          · exact hIf _ _ _ (hFixedBd e _ _) (hRefl e)
          · exact hIf _ _ _ (hFixedBd e _ _) (hRefl e)
          · exact hRefl e
    | brCmpImm op l imm _ _ _ _ =>
      dsimp only [spillRefineWalkBranch]
      apply hIf
      · exact hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).1))
          (hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.1)) (hRefl e))
      · apply hIf
        · exact hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.1 _))
            (hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.1 _)) (hRefl e))
        · apply hIf
          · exact hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.2.2.1 _))
              (hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.2.2.1 _)) (hRefl e))
          · apply hIf
            · exact hIf _ _ _ (hSetVO e _ _ (Or.inr rfl))
                (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) (hRefl e))
            · split
              · exact hIf _ _ _ (hMap e _ (fun v => (hUpdNB v).2.2.2.1 _))
                  (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) (hRefl e))
              · exact hIf _ _ _ (hSetVO e _ _ (Or.inr rfl))
                  (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) (hRefl e))
              · refine hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl)) ?_)
                split
                · exact hMap e _ (fun v => (hUpdNB v).2.2.2.2.2 _)
                · exact hRefl e
              · split
                · exact hMap e _ (fun v => (hUpdNB v).2.2.2.2.2 _)
                · exact hRefl e
              · split
                · exact hSetVO e _ _ (Or.inr rfl)
                · exact hRefl e
              · exact hIf _ _ _ ⟨fun _ => Or.inl rfl, rfl, rfl⟩ (hRefl e)
              · rename_i idx _ _
                have hAddP : ∀ (t hi : Nat), P e (addFixedPtrUpper e t hi) := fun _ _ => ⟨fun _ => Or.inl rfl, rfl, rfl⟩
                have hFP : P e (match findFixedPtrUpper e idx with
                    | some hiPrev =>
                        if hiPrev + (signExt32 imm).toNat + 10343 < 2 ^ 64 then
                          addFixedPtrUpper e (idx + 1) (hiPrev + (signExt32 imm).toNat + 10343)
                        else e
                    | none => e) := by
                  cases findFixedPtrUpper e idx with
                  | none => exact hRefl e
                  | some hiPrev =>
                    dsimp only
                    split
                    · exact hAddP _ _
                    · exact hRefl e
                exact hIf _ _ _ (hSetVO e _ _ (Or.inr rfl))
                  (hIf _ _ _ (hSetVO e _ _ (Or.inr rfl))
                    (hIf _ _ _ hFP (hRefl e)))
              · exact hIf _ _ _ (hSumNe0 e _) (hRefl e)
    | _ => exact hRefl e
  dsimp only [spillRefineBranch]
  split
  · exact hTrans hBase (hWalk _)
  · exact hBase
private theorem evalU64_invert (op : CmpOp) (a b : UInt64) : op.invert.evalU64 a b = !(op.evalU64 a b) := by
  cases op
  all_goals simp only [CmpOp.invert, CmpOp.evalU64]
  all_goals try simp [bne, Bool.not_not]
  all_goals (apply Bool.eq_iff_iff.mpr
             simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
             try omega)
private theorem evalU64_flip (op : CmpOp) (a b : UInt64) : op.flip.evalU64 b a = op.evalU64 a b := by
  cases op
  all_goals simp only [CmpOp.flip, CmpOp.evalU64]
  all_goals try (apply Bool.eq_iff_iff.mpr
                 simp
                 try omega)
  · simp [eq_comm]
  · simp [ne_comm]
private theorem refineLoHi_sound {x y rl rh : Int} {op : CmpOp} {w z : UInt64}
    (hx : x ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ y)
    (hz : rl ≤ (z.toNat : Int) ∧ (z.toNat : Int) ≤ rh)
    (hCmp : op.evalU64 w z = true) :
    (refineLoHi x y rl rh op).1 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ (refineLoHi x y rl rh op).2 := by
  cases op
  all_goals simp only [CmpOp.evalU64] at hCmp
  all_goals simp only [refineLoHi]
  all_goals try simp only [beq_iff_eq, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hCmp
  all_goals try (have := congrArg UInt64.toNat hCmp
                 omega)
  all_goals omega
theorem spillRefineCore_sound (sp frameLo : Int) (cur rhs : SpillVal) (op : CmpOp) (w z : UInt64)
    (hCur : cur.Models sp frameLo w) (hRhs : rhs.Models sp frameLo z)
    (hCmp : op.evalU64 w z = true) :
    (spillRefineCore cur rhs op).Models sp frameLo w := by
  have ⟨hx, hy⟩ := spillRange_models sp frameLo cur w hCur
  have ⟨hrl, hrh⟩ := spillRange_models sp frameLo rhs z hRhs
  have hwLt : w.toNat < 2 ^ 64 := w.toNat_lt
  have hBd := refineLoHi_sound ⟨hx, hy⟩ ⟨hrl, hrh⟩ hCmp
  unfold spillRefineCore
  split
  all_goals try exact hCur
  all_goals dsimp only
  all_goals split
  all_goals try omega
  all_goals split
  all_goals try split
  all_goals try (simp only [SpillVal.Models, spillAddr]
                 omega)
  all_goals (
    rename_i hEq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEq
    simp only [SpillVal.Models, spillAddr]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega)
theorem spillRefineVal_sound (sp frameLo : Int) (cur rhs : SpillVal) (op : CmpOp) (w z : UInt64)
    (hCur : cur.Models sp frameLo w) (hRhs : rhs.Models sp frameLo z)
    (hCmp : op.evalU64 w z = true) :
    (spillRefineVal cur rhs op).Models sp frameLo w := by
  have hAny := spillRefineCore_sound sp frameLo .unknown rhs op w z (by simp [SpillVal.Models, spillAddr]) hRhs hCmp
  unfold spillRefineVal
  split
  · split
    · split
      · rename_i hEq _
        rwa [hEq] at hAny
      · exact hCur
    · rename_i hEq
      rwa [hEq] at hAny
    · exact hCur
  · exact spillRefineCore_sound sp frameLo cur rhs op w z hCur hRhs hCmp
private theorem spillEnvModels_update (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (d : VReg) (av : SpillVal) (hMod : SpillEnvModels sp frameLo env st)
    (hVal : av.Models sp frameLo (st.vregs d)) :
    SpillEnvModels sp frameLo (env.setValOnly d av) st := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte]
    exact hMod.2 r
theorem spillRefineVar_sound (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (op : CmpOp) (lhs : VReg) (rhs : SpillVal) (z : UInt64)
    (hMod : SpillEnvModels sp frameLo env st) (hRhs : rhs.Models sp frameLo z)
    (hCmp : op.evalU64 (st.vregs lhs) z = true) :
    SpillEnvModels sp frameLo (spillRefineVar env op lhs rhs) st :=
  spillEnvModels_update sp frameLo env st lhs _ hMod
    (spillRefineVal_sound sp frameLo (env.get lhs) rhs op (st.vregs lhs) z (hMod.2 lhs) hRhs hCmp)
private theorem spillEnvModels_update_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (env : SpillEnv) (st : IRState) (d : VReg) (av : SpillVal) (accClean : Bool)
    {k? : Option Nat} (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a)
    (hExtra : SpillEnvExtra sp frameLo env st ws)
    (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hVal : av.ModelsWalk ws k sp frameLo (st.vregs d)) :
    SpillEnvModels sp frameLo (env.setValOnly d av) st (some ws) accClean k? := by
  refine ⟨hSp, hMem, hExtra, k, hKEq, hk, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte]
    exact hRegs r
theorem spillRefineCore_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (cur rhs : SpillVal) (op : CmpOp) (w z : UInt64)
    (hCur : cur.ModelsWalk ws k sp frameLo w) (hRhs : rhs.ModelsWalk ws k sp frameLo z)
    (hCmp : op.evalU64 w z = true) :
    (spillRefineCore cur rhs op).ModelsWalk ws k sp frameLo w := by
  have hMod : (cur = .unknown ∨ (∃ l h, cur = .range l h) ∨ (∃ c, cur = .const c)) →
      (spillRefineCore cur rhs op).ModelsWalk ws k sp frameLo w := by
    intro hCase
    have ⟨hx, hy⟩ := spillRange_modelsWalk sp frameLo cur w hCur
    have ⟨hrl, hrh⟩ := spillRange_modelsWalk sp frameLo rhs z hRhs
    have hwLt : w.toNat < 2 ^ 64 := w.toNat_lt
    have hBd := refineLoHi_sound ⟨hx, hy⟩ ⟨hrl, hrh⟩ hCmp
    rcases hCase with rfl | ⟨l, h, rfl⟩ | ⟨c, rfl⟩
    all_goals dsimp only [spillRefineCore]
    all_goals split
    all_goals try omega
    all_goals split
    all_goals try split
    all_goals try (simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
                   omega)
    all_goals (
      rename_i hEq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEq
      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  cases cur
  case unknown => exact hMod (Or.inl rfl)
  case range l h => exact hMod (Or.inr (Or.inl ⟨l, h, rfl⟩))
  case const c => exact hMod (Or.inr (Or.inr ⟨c, rfl⟩))
  all_goals exact hCur
theorem spillRefineVal_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (cur rhs : SpillVal) (op : CmpOp) (w z : UInt64)
    (hCur : cur.ModelsWalk ws k sp frameLo w) (hRhs : rhs.ModelsWalk ws k sp frameLo z)
    (hCmp : op.evalU64 w z = true) :
    (spillRefineVal cur rhs op).ModelsWalk ws k sp frameLo w := by
  have hAny := spillRefineCore_sound_walk ws k sp frameLo .unknown rhs op w z
    (by simp [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]) hRhs hCmp
  unfold spillRefineVal
  split
  · split
    · split
      · rename_i hEq _
        rwa [hEq] at hAny
      · exact hCur
    · rename_i hEq
      rwa [hEq] at hAny
    · exact hCur
  · exact spillRefineCore_sound_walk ws k sp frameLo cur rhs op w z hCur hRhs hCmp
private theorem walk_brCmp_lt {op : CmpOp} {taken : Bool} {k n : Nat}
    (hk : k < 2 ^ 64) (hn : n < 2 ^ 64)
    (hOpB : ((op == .ult && taken) || (op == .uge && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat k) (UInt64.ofNat n) = taken) : k < n := by
  have hkNat : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  have hnNat : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · simp only [CmpOp.evalU64, UInt64.lt_iff_toNat_lt, hkNat, hnNat, decide_eq_true_eq] at hCond
    exact hCond
  · simp only [CmpOp.evalU64, UInt64.le_iff_toNat_le, hkNat, hnNat, decide_eq_false_iff_not] at hCond
    omega
private theorem walk_brCmp_eq {op : CmpOp} {taken : Bool} {k n : Nat}
    (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) (hle : k ≤ n)
    (hOpB : ((op == .ult && !taken) || (op == .uge && taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat k) (UInt64.ofNat n) = taken) : k = n := by
  have hkNat : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  have hnNat : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · simp only [CmpOp.evalU64, UInt64.lt_iff_toNat_lt, hkNat, hnNat, decide_eq_false_iff_not] at hCond
    omega
  · simp only [CmpOp.evalU64, UInt64.le_iff_toNat_le, hkNat, hnNat, decide_eq_true_eq] at hCond
    omega
private theorem walk_brCmp_gt_lt {op : CmpOp} {taken : Bool} {k n : Nat}
    (hk : k < 2 ^ 64) (hn : n < 2 ^ 64)
    (hOpB : ((op == .ugt && taken) || (op == .ule && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat n) (UInt64.ofNat k) = taken) : k < n := by
  rw [← evalU64_flip] at hCond
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact walk_brCmp_lt hk hn rfl hCond
private theorem walk_brCmp_gt_eq {op : CmpOp} {taken : Bool} {k n : Nat}
    (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) (hle : k ≤ n)
    (hOpB : ((op == .ugt && !taken) || (op == .ule && taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat n) (UInt64.ofNat k) = taken) : k = n := by
  rw [← evalU64_flip] at hCond
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact walk_brCmp_eq hk hn hle rfl hCond
private theorem walk_brImm_lt {op : CmpOp} {taken : Bool} {k n : Nat}
    (hn : n < 2 ^ 64) (hle : k ≤ n)
    (hOpB : ((op == .ne && taken) || (op == .eq && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat (n - k)) 0 = taken) : k < n := by
  have hDiffNat : (UInt64.ofNat (n - k)).toNat = n - k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hNe : UInt64.ofNat (n - k) ≠ 0 := by
    cases op
    all_goals cases taken
    all_goals try exact absurd hOpB (by decide)
    · exact fun h => Bool.noConfusion (hCond.symm.trans (beq_iff_eq.mpr h))
    · exact bne_iff_ne.mp hCond
  have hTo : (UInt64.ofNat (n - k)).toNat ≠ 0 := fun h => hNe (UInt64.toNat_inj.mp h)
  rw [hDiffNat] at hTo
  omega
private theorem walk_brImm_eq {op : CmpOp} {taken : Bool} {k n : Nat}
    (hn : n < 2 ^ 64) (hle : k ≤ n)
    (hOpB : ((op == .eq && taken) || (op == .ne && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat (n - k)) 0 = taken) : k = n := by
  have hDiffNat : (UInt64.ofNat (n - k)).toNat = n - k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hEq : UInt64.ofNat (n - k) = 0 := by
    cases op
    all_goals cases taken
    all_goals try exact absurd hOpB (by decide)
    · simp only [CmpOp.evalU64, beq_iff_eq] at hCond
      exact hCond
    · simp only [CmpOp.evalU64, bne_eq_false_iff_eq] at hCond
      exact hCond
  have hTo := congrArg UInt64.toNat hEq
  rw [hDiffNat, UInt64.toNat_zero] at hTo
  omega
private theorem walk_brDup_nd {op : CmpOp} {taken : Bool} (b : UInt8)
    (hOpB : ((op == .eq && taken) || (op == .ne && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat b.toNat) 255 = taken) : b = 0xFF := by
  have hEq64 : UInt64.ofNat b.toNat = 255 := by
    cases op
    all_goals cases taken
    all_goals try exact absurd hOpB (by decide)
    · simp only [CmpOp.evalU64, beq_iff_eq] at hCond
      exact hCond
    · simp only [CmpOp.evalU64, bne_eq_false_iff_eq] at hCond
      exact hCond
  apply UInt8.toNat_inj.mp
  have hCeq := congrArg UInt64.toNat hEq64
  have hU8 := b.toNat_lt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hCeq
  exact hCeq
private theorem walk_brDup_dup {op : CmpOp} {taken : Bool}
    (hOpB : ((op == .ne && taken) || (op == .eq && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat (0xFF : UInt8).toNat) 255 = taken) : False := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact absurd hCond (by decide)
private theorem walk_brIx_ge {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .uge && taken) || (op == .ult && !taken)) = true)
    (hCond : op.evalU64 w c = taken) : c.toNat ≤ w.toNat := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · simp only [CmpOp.evalU64, UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not] at hCond
    omega
  · simp only [CmpOp.evalU64, ge_iff_le, UInt64.le_iff_toNat_le, decide_eq_true_eq] at hCond
    exact hCond
private theorem walk_brIx_gt {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .ugt && taken) || (op == .ule && !taken)) = true)
    (hCond : op.evalU64 w c = taken) : c.toNat + 1 ≤ w.toNat := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · simp only [CmpOp.evalU64, UInt64.le_iff_toNat_le, decide_eq_false_iff_not] at hCond
    omega
  · simp only [CmpOp.evalU64, gt_iff_lt, UInt64.lt_iff_toNat_lt, decide_eq_true_eq] at hCond
    omega
private theorem walk_brIx_le_flip {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .ule && taken) || (op == .ugt && !taken)) = true)
    (hCond : op.evalU64 c w = taken) : c.toNat ≤ w.toNat := by
  rw [← evalU64_flip] at hCond
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact walk_brIx_ge rfl hCond
private theorem walk_brIx_lt_flip {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .ult && taken) || (op == .uge && !taken)) = true)
    (hCond : op.evalU64 c w = taken) : c.toNat + 1 ≤ w.toNat := by
  rw [← evalU64_flip] at hCond
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact walk_brIx_gt rfl hCond
private theorem cmpUpper_sound {op : CmpOp} {taken : Bool} {w c : UInt64} {n : Nat}
    (upper : cmpUpper op taken c.toNat = some n) (hCond : op.evalU64 w c = taken) : w.toNat ≤ n := by
  cases op
  all_goals cases taken
  all_goals first | exact absurd upper (by decide) | cases upper
  all_goals simp only [CmpOp.evalU64, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, decide_eq_false_iff_not,
    decide_eq_true_eq, beq_iff_eq, bne_eq_false_iff_eq, ge_iff_le, gt_iff_lt] at hCond
  all_goals first | omega | exact Nat.le_of_eq (congrArg UInt64.toNat hCond)
private theorem countsAgainst_models {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {a b : SpillVal} {w z : UInt64}
    (against : countsAgainst a b = true) (hA : a.ModelsWalk ws k sp frameLo w) (hB : b.ModelsWalk ws k sp frameLo z) :
    ∃ base, base ≤ k ∧ w = UInt64.ofNat (k - base) ∧ z = UInt64.ofNat (ws.accs.length - base) := by
  unfold countsAgainst at against
  split at against
  · cases beq_iff_eq.mp against
    exact ⟨0, hA.2.1, hA.2.2.1, hB⟩
  · cases beq_iff_eq.mp against
    exact ⟨_, hA.2.1, hA.2.2.1, hB.2.1⟩
  · cases against
private theorem accSlot_nonDup_of_br {ws : SpillWalkSpec} {idx : Nat} {op : CmpOp} {taken : Bool}
    {w imm : UInt64} (hk : idx < ws.accs.length)
    (hByte : w = UInt64.ofNat (ws.initMem (accPtr ACC_MEM_LO ws.accs idx)).toNat)
    (hImm : imm = 255) (hOpB : ((op == .eq && taken) || (op == .ne && !taken)) = true)
    (hCond : op.evalU64 w imm = taken) : (ws.accs[idx]'hk).isDup = false := by
  have h255 := walk_brDup_nd _ hOpB (hByte ▸ hImm ▸ hCond)
  have hSlot := ws.valid.slotsValid idx hk
  unfold ValidAccSlot at hSlot
  cases hd : (ws.accs[idx]'hk).isDup
  · rfl
  · simp only [hd, ↓reduceIte] at hSlot
    have hR8 : ws.s0.readU8 (accPtr ACC_MEM_LO ws.accs idx) =
        ws.initMem (accPtr ACC_MEM_LO ws.accs idx) := rfl
    rw [hR8] at hSlot
    exact absurd (hSlot.1.symm.trans h255) hSlot.2
private theorem accSlot_dup_of_br {ws : SpillWalkSpec} {idx : Nat} {op : CmpOp} {taken : Bool}
    {w imm : UInt64} (hk : idx < ws.accs.length)
    (hByte : w = UInt64.ofNat (ws.initMem (accPtr ACC_MEM_LO ws.accs idx)).toNat)
    (hImm : imm = 255) (hOpB : ((op == .ne && taken) || (op == .eq && !taken)) = true)
    (hCond : op.evalU64 w imm = taken) : (ws.accs[idx]'hk).isDup = true := by
  have hSlot := ws.valid.slotsValid idx hk
  unfold ValidAccSlot at hSlot
  cases hd : (ws.accs[idx]'hk).isDup
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hSlot
    have hEq : ws.initMem (accPtr ACC_MEM_LO ws.accs idx) = 0xFF := hSlot.1
    rw [hByte, hEq, hImm] at hCond
    exact (walk_brDup_dup hOpB hCond).elim
  · rfl
private theorem findLinRel_sound {env : SpillEnv} {st : IRState} {dst src : VReg} {sc ad : Nat}
    (hAff : ∀ rel ∈ env.affRels, rel.Models st)
    (hFind : findLinRel env dst = some (src, sc, ad)) :
    (st.vregs dst).toNat = (st.vregs src).toNat * sc + ad := by
  unfold findLinRel at hFind
  obtain ⟨l1, rel, l2, hEqL, hSome, _⟩ := List.findSome?_eq_some_iff.mp hFind
  have hMem : rel ∈ env.affRels := by
    rw [hEqL]
    simp
  cases rel with
  | lin d s' sc' ad' =>
    dsimp only at hSome
    split at hSome
    · rename_i hEq
      have hT := Option.some.inj hSome
      rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
      rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
      have h0 := hAff (.lin d s' sc' ad') hMem
      simpa [AffRel.Models, beq_iff_eq.mp hEq] using h0
    · cases hSome
  | _ => cases hSome
private theorem refineSumNe0_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {l : VReg} {accClean : Bool} {k? : Option Nat}
    (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a)
    (hExtra : SpillEnvExtra sp frameLo env st ws)
    (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hNe0 : st.vregs l ≠ 0) :
    SpillEnvModels sp frameLo (refineSumNe0 env l) st (some ws) accClean k? := by
  have hPosL : 1 ≤ (st.vregs l).toNat := by
    have hZ : (st.vregs l).toNat ≠ 0 := fun h => hNe0 (UInt64.toNat_inj.mp h)
    omega
  unfold refineSumNe0
  have hE1 : SpillEnvModels sp frameLo
      (if 0 ≤ (spillRange (env.get l)).1 && (spillRange (env.get l)).1 < 1 &&
          1 ≤ (spillRange (env.get l)).2 &&
          (match env.get l with | .unknown | .range .. => true | _ => false) then
        env.setValOnly l (.range 1 (spillRange (env.get l)).2)
      else env) st (some ws) accClean k? := by
    by_cases hC : (decide (0 ≤ (spillRange (env.get l)).1) && decide ((spillRange (env.get l)).1 < 1) &&
        decide (1 ≤ (spillRange (env.get l)).2) &&
        (match env.get l with | .unknown | .range .. => true | _ => false)) = true
    · simp only [hC, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
      have hLR := spillRange_modelsWalk sp frameLo (env.get l) (st.vregs l) (hRegs l)
      exact spillEnvModels_update_walk ws k sp frameLo env st l _ accClean hKEq hSp hMem hExtra hk hRegs
        (by
          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
          omega)
    · simp only [hC, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩
  have go : ∀ (xs : List AffRel) (acc : SpillEnv),
      (∀ rel ∈ xs, rel.Models st) →
      SpillEnvModels sp frameLo acc st (some ws) accClean k? →
      SpillEnvModels sp frameLo (xs.foldl (fun acc rel => match rel with
        | .sum a b sc tot =>
          if b == l && sc ≤ tot then
            let (la, ha) := spillRange (acc.get a)
            let ha' := min ha ((tot - sc : Nat) : Int)
            if 0 ≤ la && la ≤ ha' &&
                (match acc.get a with | .unknown | .range .. => true | _ => false) then
              acc.setValOnly a (.range la ha')
            else acc
          else acc
        | _ => acc) acc) st (some ws) accClean k? := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hAcc
      exact hAcc
    | cons rel rest ih =>
      intro acc hXs hAcc
      apply ih _ (fun r hr => hXs r (List.mem_cons_of_mem _ hr))
      cases rel with
      | sum a b sc tot =>
        dsimp only
        split
        · rename_i hC
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
          by_cases hC2 : (decide (0 ≤ (spillRange (acc.get a)).1) &&
              decide ((spillRange (acc.get a)).1 ≤ min (spillRange (acc.get a)).2 ((tot - sc : Nat) : Int)) &&
              (match acc.get a with | .unknown | .range .. => true | _ => false)) = true
          · simp only [hC2, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hC2
            obtain ⟨hSpA, hMemA, hExA, kA, hKA, hkA, hRegsA⟩ := hAcc
            have hSum := hXs (.sum a b sc tot) (List.mem_cons_self ..)
            simp only [AffRel.Models, hC.1] at hSum
            have hSc : sc ≤ (st.vregs l).toNat * sc := Nat.le_mul_of_pos_left sc hPosL
            have hAR := spillRange_modelsWalk sp frameLo (acc.get a) (st.vregs a) (hRegsA a)
            exact spillEnvModels_update_walk ws kA sp frameLo acc st a _ accClean hKA hSpA hMemA hExA hkA hRegsA
              (by
                simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
                omega)
          · simp only [hC2, Bool.false_eq_true, ↓reduceIte]
            exact hAcc
        · exact hAcc
      | _ => exact hAcc
  exact go env.affRels _ hExtra.1 hE1
theorem brImm0_ne0 {op : CmpOp} {taken : Bool} {w : UInt64}
    (hOpB : ((op == .ne && taken) || (op == .eq && !taken)) = true)
    (hCond : op.evalU64 w 0 = taken) : w ≠ 0 := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · exact fun h => Bool.noConfusion (hCond.symm.trans (beq_iff_eq.mpr h))
  · exact bne_iff_ne.mp hCond
private theorem refineFixedDataBound_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {x : VReg} {idx : Nat} {accClean : Bool} {k? : Option Nat}
    (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a)
    (hExtra : SpillEnvExtra sp frameLo env st ws) (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hkI : idx < ws.accs.length) (hNd : (ws.accs[idx]'hkI).isDup = false)
    (hLe : (st.vregs x).toNat ≤ (ws.accs[idx]'hkI).dataLen.toNat) :
    SpillEnvModels sp frameLo (refineFixedDataBound env x idx) st (some ws) accClean k? := by
  have hBelow : ∀ r : VReg, (st.vregs r).toNat ≤ (spillRange (env.get r)).2.toNat := fun r => by
    have := spillRange_modelsWalk sp frameLo (env.get r) (st.vregs r) (hRegs r)
    omega
  unfold refineFixedDataBound
  cases hFind : findLinRel env x with
  | none =>
    exact spillEnvModels_update_walk ws k sp frameLo env st x
      (.acc0 (.fixedDataBound idx 0 (spillRange (env.get x)).2.toNat))
      accClean hKEq hSp hMem hExtra hk hRegs ⟨hkI, hNd, by omega, hBelow x⟩
  | some p =>
    rcases p with ⟨src, sc, ad⟩
    have hLin := findLinRel_sound hExtra.1 hFind
    have hE1 : SpillEnvModels sp frameLo
        (if 1 ≤ sc then env.setValOnly src (.acc0 (.fixedDataBound idx (if sc == 1 then ad else 0) (spillRange (env.get src)).2.toNat)) else env)
        st (some ws) accClean k? := by
      split
      · rename_i hSc
        have hMul : (st.vregs src).toNat * 1 ≤ (st.vregs src).toNat * sc := Nat.mul_le_mul_left _ hSc
        refine spillEnvModels_update_walk ws k sp frameLo env st src
          (.acc0 (.fixedDataBound idx (if sc == 1 then ad else 0) (spillRange (env.get src)).2.toNat))
          accClean hKEq hSp hMem hExtra hk hRegs ⟨hkI, hNd, ?_, hBelow src⟩
        by_cases hSc1 : sc = 1
        · simp [hSc1]
          omega
        · simp [beq_false_of_ne hSc1]
          omega
      · exact ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩
    have go : ∀ (rels : List AffRel) (acc : SpillEnv),
        (∀ rel ∈ rels, rel.Models st) →
        SpillEnvModels sp frameLo acc st (some ws) accClean k? →
        SpillEnvModels sp frameLo
          (rels.foldl (fun acc rel => match rel with
            | .lin d src' sc' ad' =>
              if src' == src && sc' ≤ sc && ad' ≤ ad then
                acc.setValOnly d (.acc0 (.fixedDataBound idx (if sc' == sc then ad - ad' else 0) (spillRange (env.get d)).2.toNat))
              else acc
            | _ => acc) acc) st (some ws) accClean k? := by
      intro rels
      induction rels with
      | nil =>
        intro acc _ hAccM
        exact hAccM
      | cons rel rest ih =>
        intro acc hRelM hAccM
        apply ih _ (fun r hr => hRelM r (List.mem_cons_of_mem _ hr))
        cases rel with
        | lin d src' sc' ad' =>
          dsimp only
          split
          · rename_i hC
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
            rcases hC with ⟨⟨hSrcEq, hSc'⟩, hAd'⟩
            have hDM : (st.vregs d).toNat = (st.vregs src).toNat * sc' + ad' := by
              have := hRelM (.lin d src' sc' ad') (List.mem_cons_self ..)
              simpa [AffRel.Models, hSrcEq] using this
            have hMul : (st.vregs src).toNat * sc' ≤ (st.vregs src).toNat * sc :=
              Nat.mul_le_mul_left _ hSc'
            obtain ⟨hSpA, hMemA, hExA, kA, hKA, hkA, hRA⟩ := hAccM
            refine spillEnvModels_update_walk ws kA sp frameLo acc st d
              (.acc0 (.fixedDataBound idx (if sc' == sc then ad - ad' else 0) (spillRange (env.get d)).2.toNat))
              accClean hKA hSpA hMemA hExA hkA hRA ⟨hkI, hNd, ?_, hBelow d⟩
            by_cases hEqS : sc' = sc
            · simp [hEqS]
              rw [hEqS] at hDM
              omega
            · simp [beq_false_of_ne hEqS]
              omega
          · exact hAccM
        | _ => exact hAccM
    exact go env.affRels _ hExtra.1 hE1
private theorem addFixedPtrUpper_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {targetIdx hi : Nat} {accClean : Bool} {k? : Option Nat}
    (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a → st.mem a = ws.initMem a)
    (hExtra : SpillEnvExtra sp frameLo env st ws) (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hHi : targetIdx ≤ ws.accs.length →
      0x400000000 ≤ (accPtr ACC_MEM_LO ws.accs targetIdx).toNat ∧
      (accPtr ACC_MEM_LO ws.accs targetIdx).toNat ≤ 0x400000000 + hi) :
    SpillEnvModels sp frameLo (addFixedPtrUpper env targetIdx hi) st (some ws) accClean k? := by
  refine ⟨hSp, hMem, ⟨fun rel hRel => ?_, hExtra.2.1, hExtra.2.2⟩, k, hKEq, hk, hRegs⟩
  rcases List.mem_append.mp hRel with hNew | hOld
  · obtain ⟨kv, _, hSome⟩ := List.mem_filterMap.mp hNew
    cases hG : env.get kv.1 with
    | accWalk next kind =>
      cases next with
      | true => simp [hG] at hSome
      | false =>
        cases kind with
        | fixed idx m nd =>
          simp only [hG] at hSome
          split at hSome
          · rename_i hEq
            rcases Option.some.inj hSome with rfl
            have hM := hRegs kv.1
            rw [hG] at hM
            have hIdxEq : idx = targetIdx := beq_iff_eq.mp hEq
            subst hIdxEq
            have hBound := hHi hM.1
            simp only [AffRel.Models, hM.2.2.2]
            exact hBound
          · cases hSome
        | _ => simp [hG] at hSome
    | _ => simp [hG] at hSome
  · exact hExtra.1 rel hOld
private theorem findFixedPtrUpper_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {idx hi : Nat}
    (hAff : ∀ rel ∈ env.affRels, rel.Models st)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hFind : findFixedPtrUpper env idx = some hi) :
    (accPtr ACC_MEM_LO ws.accs idx).toNat ≤ 0x400000000 + hi := by
  unfold findFixedPtrUpper at hFind
  obtain ⟨kv, _, hSome⟩ := List.exists_of_findSome?_eq_some hFind
  cases hG : env.get kv.1 with
  | accWalk next kind =>
    cases next with
    | true => simp [hG] at hSome
    | false =>
      cases kind with
      | fixed i m nd =>
        simp only [hG] at hSome
        split at hSome
        · rename_i hEq
          have hP := findPtrUpper_sound hAff hSome
          have hM := hRegs kv.1
          rw [hG] at hM
          have hIEq : i = idx := beq_iff_eq.mp hEq
          subst hIEq
          rw [← hM.2.2.2]
          exact hP.2
        · cases hSome
      | _ => simp [hG] at hSome
  | _ => simp [hG] at hSome
private theorem walk_brImm_eq_u64 {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .eq && taken) || (op == .ne && !taken)) = true)
    (hCond : op.evalU64 w c = taken) : w = c := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · exact beq_iff_eq.mp hCond
  · simp only [CmpOp.evalU64, bne_eq_false_iff_eq] at hCond
    exact hCond
private theorem addCmpAffRels_sound {ws : SpillWalkSpec} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {op : CmpOp} {l r : VReg} {taken : Bool}
    {accClean : Bool} {k? : Option Nat}
    (hCond : op.evalU64 (st.vregs l) (st.vregs r) = taken)
    (hMod : SpillEnvModels sp frameLo env st (some ws) accClean k?) :
    SpillEnvModels sp frameLo (addCmpAffRels env op l r taken) st (some ws) accClean k? := by
  have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (st.vregs r) = true := by
    cases taken
    · simp [evalU64_invert, hCond]
    · simpa using hCond
  have hNoWrap : ∀ (x y : UInt64), x.toNat ≤ (x + y).toNat → x.toNat + y.toNat < 2 ^ 64 := by
    intro x y hLe
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    rw [UInt64.toNat_add] at hLe
    by_cases hW : x.toNat + y.toNat < 2 ^ 64
    · exact hW
    · have hModW : (x.toNat + y.toNat) % 2 ^ 64 = x.toNat + y.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  obtain ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩ := hMod
  unfold addCmpAffRels
  dsimp only
  generalize hOp' : (if taken then op else op.invert) = op' at hOp ⊢
  cases op'
  all_goals dsimp only
  all_goals try exact ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩
  all_goals
    have hLePair : ∀ (lo hi : VReg), (st.vregs lo).toNat ≤ (st.vregs hi).toNat →
        SpillEnvModels sp frameLo
          ⟨env.entries, (.leReg lo hi :: env.affRels.filterMap fun rel => match rel with
            | .addEq dst a b =>
                if dst == hi then
                  if a == lo && isAccBasePtr (env.get lo) then some (.accSpan lo none b 0)
                  else if b == lo && isAccBasePtr (env.get lo) then some (.accSpan lo none a 0)
                  else none
                else none
            | _ => none) ++ env.affRels, env.stackSlots, env.boxSlots⟩
          st (some ws) accClean k? := by
      intro lo hi hLoHi
      refine ⟨hSp, hMem, ⟨fun rel hRel => ?_, hExtra.2.1, hExtra.2.2⟩, k, hKEq, hk, hRegs⟩
      rcases List.mem_append.mp hRel with hNew | hOld
      · rcases List.mem_cons.mp hNew with rfl | hSpans
        · exact hLoHi
        · obtain ⟨rel0, hRel0Mem, hSome⟩ := List.mem_filterMap.mp hSpans
          cases rel0 with
          | addEq dst a b =>
            dsimp only at hSome
            split at hSome
            · rename_i hDst
              have hDstEq := beq_iff_eq.mp hDst
              have hAdd := hExtra.1 (.addEq dst a b) hRel0Mem
              simp only [AffRel.Models, hDstEq] at hAdd
              split at hSome
              · rename_i hA
                simp only [Bool.and_eq_true, beq_iff_eq] at hA
                rcases Option.some.inj hSome with rfl
                have hGe := isAccBasePtr_ge_accLo hA.2 (hRegs lo)
                rw [hA.1] at hAdd
                have hNW := hNoWrap (st.vregs lo) (st.vregs b) (hAdd ▸ hLoHi)
                simp only [AffRel.Models, Option.elim]
                exact ⟨hGe, by omega⟩
              · split at hSome
                · rename_i _ hB
                  simp only [Bool.and_eq_true, beq_iff_eq] at hB
                  rcases Option.some.inj hSome with rfl
                  have hGe := isAccBasePtr_ge_accLo hB.2 (hRegs lo)
                  rw [hB.1, UInt64.add_comm] at hAdd
                  have hNW := hNoWrap (st.vregs lo) (st.vregs a) (hAdd ▸ hLoHi)
                  simp only [AffRel.Models, Option.elim]
                  exact ⟨hGe, by omega⟩
                · cases hSome
            · cases hSome
          | _ => cases hSome
      · exact hExtra.1 rel hOld
  · exact hLePair l r (by
      simp only [CmpOp.evalU64, decide_eq_true_eq] at hOp
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hOp))
  · exact hLePair l r (by
      simp only [CmpOp.evalU64, decide_eq_true_eq] at hOp
      exact UInt64.le_iff_toNat_le.mp hOp)
  · exact hLePair r l (by
      simp only [CmpOp.evalU64, decide_eq_true_eq] at hOp
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hOp))
  · exact hLePair r l (by
      simp only [CmpOp.evalU64, decide_eq_true_eq] at hOp
      exact UInt64.le_iff_toNat_le.mp hOp)
theorem spillRefineBranch_sound_walk (sp frameLo : Int) (env : SpillEnv) (t : Term) (st : IRState)
    (taken : Bool) (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false)
    (accClean : Bool := true) (k? : Option Nat := none)
    (hWalk : walk?.isSome = useWalk)
    (hMod : SpillEnvModels sp frameLo env st walk? accClean k?)
    (hCond : match t with
      | .br cond _ _ _ _ => (st.vregs cond != 0) = taken
      | .brCmp op l r _ _ _ _ => op.evalU64 (st.vregs l) (st.vregs r) = taken
      | .brCmpImm op l imm _ _ _ _ => op.evalU64 (st.vregs l) (signExt32 imm) = taken
      | _ => True) :
    SpillEnvModels sp frameLo (spillRefineBranch env t taken useWalk) st walk? accClean k? := by
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    cases t with
    | br cond tB tA eB eA =>
      simp only [spillRefineBranch]
      cases taken
      · have hEq : CmpOp.eq.evalU64 (st.vregs cond) 0 = true := by
          simp only [CmpOp.evalU64, beq_iff_eq]
          simpa using hCond
        exact spillRefineVar_sound sp frameLo env st .eq cond (.const 0) 0 hMod rfl hEq
      · have hNe : CmpOp.ne.evalU64 (st.vregs cond) 0 = true := by
          simp only [CmpOp.evalU64]
          simpa using hCond
        exact spillRefineVar_sound sp frameLo env st .ne cond (.const 0) 0 hMod rfl hNe
    | brCmp op l r tB tA eB eA =>
      simp only [spillRefineBranch]
      have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (st.vregs r) = true := by
        cases taken
        · simp [evalU64_invert, hCond]
        · simpa using hCond
      have h1 := spillEnvModels_update sp frameLo env st l _ hMod
        (spillRefineVal_sound sp frameLo _ _ _ _ _ (hMod.2 l) (hMod.2 r) hOp)
      exact spillEnvModels_update sp frameLo _ st r _ h1
        (spillRefineVal_sound sp frameLo _ _ _ _ _ (hMod.2 r) (hMod.2 l) (by rwa [evalU64_flip]))
    | brCmpImm op l imm tB tA eB eA =>
      simp only [spillRefineBranch]
      have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (signExt32 imm) = true := by
        cases taken
        · simp [evalU64_invert, hCond]
        · simpa using hCond
      exact spillRefineVar_sound sp frameLo env st _ l (.const (signExt32 imm)) (signExt32 imm) hMod rfl hOp
    | jmp _ _ | ret _ | retTagWord _ _ | unreach => exact hMod
  | some ws =>
    obtain ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩ := hMod
    have hE1 : SpillEnvModels sp frameLo (spillRefineBase env t taken) st (some ws) accClean k? := by
      dsimp only [spillRefineBase]
      cases t with
      | br cond _ _ _ _ =>
        cases taken
        · have hEq : CmpOp.eq.evalU64 (st.vregs cond) 0 = true := by
            simp only [CmpOp.evalU64, beq_iff_eq]
            simpa using hCond
          exact spillEnvModels_update_walk ws k sp frameLo env st cond _ accClean hKEq hSp hMem hExtra hk hRegs
            (spillRefineVal_sound_walk ws k sp frameLo _ (.const 0) .eq _ 0 (hRegs cond) rfl hEq)
        · have hNe : CmpOp.ne.evalU64 (st.vregs cond) 0 = true := by
            simp only [CmpOp.evalU64]
            simpa using hCond
          exact spillEnvModels_update_walk ws k sp frameLo env st cond _ accClean hKEq hSp hMem hExtra hk hRegs
            (spillRefineVal_sound_walk ws k sp frameLo _ (.const 0) .ne _ 0 (hRegs cond) rfl hNe)
      | brCmp op l r _ _ _ _ =>
        have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (st.vregs r) = true := by
          cases taken
          · simp [evalU64_invert, hCond]
          · simpa using hCond
        let e1 := env.setValOnly l (spillRefineVal (env.get l) (env.get r) (if taken then op else op.invert))
        have hRegs1 : ∀ v : VReg, (e1.get v).ModelsWalk ws k sp frameLo (st.vregs v) := fun v => by
          by_cases hvl : v = l
          · subst hvl
            simpa [e1, SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList] using
              spillRefineVal_sound_walk ws k sp frameLo _ _ _ _ _ (hRegs v) (hRegs r) hOp
          · simp only [e1, SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hvl),
              Bool.false_eq_true, ↓reduceIte]
            exact hRegs v
        exact spillEnvModels_update_walk ws k sp frameLo e1 st r _ accClean hKEq hSp hMem hExtra hk hRegs1
          (spillRefineVal_sound_walk ws k sp frameLo _ _ _ _ _ (hRegs r) (hRegs l) (by rwa [evalU64_flip]))
      | brCmpImm op l imm _ _ _ _ =>
        have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (signExt32 imm) = true := by
          cases taken
          · simp [evalU64_invert, hCond]
          · simpa using hCond
        exact spillEnvModels_update_walk ws k sp frameLo env st l _ accClean hKEq hSp hMem hExtra hk hRegs
          (spillRefineVal_sound_walk ws k sp frameLo _ (.const (signExt32 imm)) _ _ (signExt32 imm)
            (hRegs l) rfl hOp)
      | jmp _ _ | ret _ | retTagWord _ _ | unreach => exact ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    simp only [spillRefineBranch, eq_self, ↓reduceIte]
    obtain ⟨_, _, hExtra1, k1, hK1Eq, hk1, hRegs1⟩ := hE1
    dsimp only [spillRefineWalkBranch]
    have hLen64 := ws.valid.lenLt64
    have mapAtEndIx : ∀ (e : SpillEnv) (_hEx : SpillEnvExtra sp frameLo e st ws)
        (_hRE : ∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r))
        (m : Nat), m ≤ ws.ixLen.toNat →
        SpillEnvModels sp frameLo (e.mapVals (walkUpdAtEndIx m)) st (some ws) accClean k? :=
      fun e hEx hRE m hm => ⟨hSp, hMem, hEx, k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals (walkUpdAtEndIx m) rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdAtEndIx m (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdAtEndIx]
        all_goals try exact hR
        rename_i next kind
        cases next
        · cases kind
          all_goals dsimp only
          case atEnd => exact ⟨hm, hR⟩
          case atEndIx m0 => exact ⟨Nat.max_le.mpr ⟨hR.1, hm⟩, hR.2⟩
          all_goals exact hR
        · exact hR⟩
    have mapCountMax : ∀ e : SpillEnv, SpillEnvExtra sp frameLo e st ws →
        (∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r)) → ∀ n, ws.accs.length ≤ n →
        SpillEnvModels sp frameLo (e.mapVals (walkUpdCountMax n)) st (some ws) accClean k? :=
      fun e hEx hRE n most => ⟨hSp, hMem, hEx, k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals (walkUpdCountMax n) rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdCountMax n (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdCountMax]
        all_goals try exact hR
        all_goals
          refine ⟨hR.1, hR.2.1, Nat.le_min.mpr ⟨hR.2.2, ?_⟩⟩
          rw [hR.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega⟩
    have mapInBd : ∀ e : SpillEnv, SpillEnvExtra sp frameLo e st ws →
        (∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r)) →
        k1 < ws.accs.length → SpillEnvModels sp frameLo (e.mapVals walkUpdInBounds) st (some ws) accClean k? :=
      fun e hEx hRE hkLt => ⟨hSp, hMem, hEx, k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals walkUpdInBounds rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdInBounds (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdInBounds]
        all_goals try exact hR
        · rename_i next kind
          cases next
          · cases kind
            all_goals dsimp only
            · exact ⟨hkLt, hR.2⟩
            all_goals exact hR
          · exact hR
        · rename_i d next inB
          cases next
          · cases inB
            · dsimp only
              exact ⟨⟨hk1, fun _ => hkLt⟩, hR.2⟩
            · exact hR
          · exact hR⟩
    have mapAtEnd : ∀ e : SpillEnv, SpillEnvExtra sp frameLo e st ws →
        (∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r)) →
        k1 = ws.accs.length → SpillEnvModels sp frameLo (e.mapVals walkUpdAtEnd) st (some ws) accClean k? :=
      fun e hEx hRE hkEq => ⟨hSp, hMem, hEx, k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals walkUpdAtEnd rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdAtEnd (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdAtEnd]
        all_goals try exact hR
        · rename_i next kind
          cases next
          · cases kind
            all_goals dsimp only
            · exact hkEq ▸ hR.2
            all_goals exact hR
          · exact hR⟩
    have mapDup : ∀ (e : SpillEnv) (_hEx : SpillEnvExtra sp frameLo e st ws)
        (_hRE : ∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r))
        (isNd : Bool), (∃ hkLt : k1 < ws.accs.length, (ws.accs[k1]'hkLt).isDup = !isNd) →
        SpillEnvModels sp frameLo (e.mapVals (walkUpdDup isNd)) st (some ws) accClean k? :=
      fun e hEx hRE isNd hD => ⟨hSp, hMem, hEx, k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals (walkUpdDup isNd) rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdDup isNd (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdDup]
        all_goals try exact hR
        · rename_i next kind
          cases next
          · cases kind
            all_goals dsimp only
            case inBounds =>
              cases isNd
              · exact ⟨hD, hR.2⟩
              · exact ⟨hD, hR.2⟩
            all_goals exact hR
          · exact hR⟩
    cases t with
    | br _ _ _ _ _ | jmp _ _ | ret _ | retTagWord _ _ | unreach => exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
    | brCmp op l r _ _ _ _ =>
      dsimp only at hCond
      dsimp only [spillRefineWalkBranch]
      refine addCmpAffRels_sound hCond ?_
      have hk64 : k1 < 2 ^ 64 := Nat.lt_of_le_of_lt hk1 hLen64
      split
      · rename_i hC
        obtain ⟨base, from_, hL, hR⟩ := countsAgainst_models hC (hRegs1 l) (hRegs1 r)
        have small : k1 - base < 2 ^ 64 := by omega
        have small' : ws.accs.length - base < 2 ^ 64 := by omega
        split
        · rename_i hOpB
          have lt := walk_brCmp_lt small small' hOpB (hL ▸ hR ▸ hCond)
          exact mapInBd _ hExtra1 hRegs1 (by omega)
        · split
          · rename_i _ hOpB
            have eq := walk_brCmp_eq small small' (by omega) hOpB (hL ▸ hR ▸ hCond)
            exact mapAtEnd _ hExtra1 hRegs1 (by omega)
          · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
      · split
        · rename_i hC
          obtain ⟨base, from_, hR, hL⟩ := countsAgainst_models hC (hRegs1 r) (hRegs1 l)
          have small : k1 - base < 2 ^ 64 := by omega
          have small' : ws.accs.length - base < 2 ^ 64 := by omega
          split
          · rename_i hOpB
            have lt := walk_brCmp_gt_lt small small' hOpB (hL ▸ hR ▸ hCond)
            exact mapInBd _ hExtra1 hRegs1 (by omega)
          · split
            · rename_i _ hOpB
              have eq := walk_brCmp_gt_eq small small' (by omega) hOpB (hL ▸ hR ▸ hCond)
              exact mapAtEnd _ hExtra1 hRegs1 (by omega)
            · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
        · generalize hVL : (spillRefineBase env (.brCmp op l r _ _ _ _) taken).get l = vl
          generalize hVR : (spillRefineBase env (.brCmp op l r _ _ _ _) taken).get r = vr
          split
          · rename_i c
            have hLM := hRegs1 l
            have hRM := hRegs1 r
            rw [hVL] at hLM
            rw [hVR] at hRM
            dsimp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hLM hRM
            split
            · rename_i hOpB
              exact mapAtEndIx _ hExtra1 hRegs1 c.toNat (walk_brIx_ge hOpB (hLM ▸ hRM ▸ hCond))
            · split
              · rename_i _ hOpB
                exact mapAtEndIx _ hExtra1 hRegs1 (c.toNat + 1) (walk_brIx_gt hOpB (hLM ▸ hRM ▸ hCond))
              · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · rename_i c
            have hLM := hRegs1 l
            have hRM := hRegs1 r
            rw [hVL] at hLM
            rw [hVR] at hRM
            dsimp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hLM hRM
            split
            · rename_i hOpB
              exact mapAtEndIx _ hExtra1 hRegs1 c.toNat (walk_brIx_le_flip hOpB (hLM ▸ hRM ▸ hCond))
            · split
              · rename_i _ hOpB
                exact mapAtEndIx _ hExtra1 hRegs1 (c.toNat + 1) (walk_brIx_lt_flip hOpB (hLM ▸ hRM ▸ hCond))
              · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · have hRM := hRegs1 r
            rw [hVR] at hRM
            dsimp only [SpillVal.ModelsWalk] at hRM
            split
            · rename_i src sc ad hFind
              have hLin := findLinRel_sound hExtra1.1 hFind
              have hSrcR := spillRange_modelsWalk sp frameLo _ (st.vregs src) (hRegs1 src)
              split
              · rename_i hC
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                have hLe := walk_brIx_le_flip hC.2 (hRM ▸ hCond)
                exact spillEnvModels_update_walk ws k1 sp frameLo _ st src _ accClean hK1Eq hSp hMem
                  hExtra1 hk1 hRegs1 ⟨hC.1.1, hC.1.2, hSrcR.1, hSrcR.2, by omega⟩
              · split
                · rename_i _ hC
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                  have hLt := walk_brIx_lt_flip hC.2 (hRM ▸ hCond)
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st src _ accClean hK1Eq hSp hMem
                    hExtra1 hk1 hRegs1 ⟨hC.1.1, hC.1.2, hSrcR.1, hSrcR.2, by omega⟩
                · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
            · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · have hLM := hRegs1 l
            rw [hVL] at hLM
            dsimp only [SpillVal.ModelsWalk] at hLM
            split
            · rename_i src sc ad hFind
              have hLin := findLinRel_sound hExtra1.1 hFind
              have hSrcR := spillRange_modelsWalk sp frameLo _ (st.vregs src) (hRegs1 src)
              split
              · rename_i hC
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                have hGe := walk_brIx_ge hC.2 (hLM ▸ hCond)
                exact spillEnvModels_update_walk ws k1 sp frameLo _ st src _ accClean hK1Eq hSp hMem
                  hExtra1 hk1 hRegs1 ⟨hC.1.1, hC.1.2, hSrcR.1, hSrcR.2, by omega⟩
              · split
                · rename_i _ hC
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                  have hGt := walk_brIx_gt hC.2 (hLM ▸ hCond)
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st src _ accClean hK1Eq hSp hMem
                    hExtra1 hk1 hRegs1 ⟨hC.1.1, hC.1.2, hSrcR.1, hSrcR.2, by omega⟩
                · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
            · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · rename_i sc _ _ _
            have hRM := hRegs1 r
            rw [hVR] at hRM
            dsimp only [SpillVal.ModelsWalk] at hRM
            split
            · rename_i hOpB
              have hLt := walk_brIx_lt_flip hOpB hCond
              have hLR := spillRange_modelsWalk sp frameLo _ (st.vregs l) (hRegs1 l)
              rw [hVL] at hLR
              split
              · rename_i hC
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                have hMul : ((st.vregs l).toNat + 1) * sc ≤ (st.vregs r).toNat * sc :=
                  Nat.mul_le_mul_right sc hLt
                rw [Nat.add_mul, Nat.one_mul] at hMul
                exact spillEnvModels_update_walk ws k1 sp frameLo _ st l _ accClean hK1Eq hSp hMem
                  hExtra1 hk1 hRegs1 ⟨hC.1, hC.2, hLR.1, by omega, by omega⟩
              · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
            · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · rename_i sc _ _ _ _
            have hLM := hRegs1 l
            rw [hVL] at hLM
            dsimp only [SpillVal.ModelsWalk] at hLM
            split
            · rename_i hOpB
              have hGt := walk_brIx_gt hOpB hCond
              have hRR := spillRange_modelsWalk sp frameLo _ (st.vregs r) (hRegs1 r)
              rw [hVR] at hRR
              split
              · rename_i hC
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                have hMul : ((st.vregs r).toNat + 1) * sc ≤ (st.vregs l).toNat * sc :=
                  Nat.mul_le_mul_right sc hGt
                rw [Nat.add_mul, Nat.one_mul] at hMul
                exact spillEnvModels_update_walk ws k1 sp frameLo _ st r _ accClean hK1Eq hSp hMem
                  hExtra1 hk1 hRegs1 ⟨hC.1, hC.2, hRR.1, by omega, by omega⟩
              · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
            · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · have hRM := hRegs1 r
            rw [hVR] at hRM
            dsimp only [SpillVal.ModelsWalk] at hRM
            rcases hRM with ⟨hkI, hNd, _, hRData⟩
            split
            · rename_i hOpB
              simp only [Bool.or_eq_true] at hOpB
              refine refineFixedDataBound_sound hK1Eq hSp hMem hExtra1 hk1 hRegs1 hkI hNd ?_
              rcases hOpB with ((h1 | h2) | h3) | h4
              · exact walk_brIx_le_flip (Bool.or_eq_true_iff.mpr (.inl h1)) (hRData ▸ hCond)
              · exact walk_brIx_le_flip (Bool.or_eq_true_iff.mpr (.inr h2)) (hRData ▸ hCond)
              · exact Nat.le_of_lt (walk_brIx_lt_flip (Bool.or_eq_true_iff.mpr (.inl h3)) (hRData ▸ hCond))
              · exact Nat.le_of_lt (walk_brIx_lt_flip (Bool.or_eq_true_iff.mpr (.inr h4)) (hRData ▸ hCond))
            · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · have hLM := hRegs1 l
            rw [hVL] at hLM
            dsimp only [SpillVal.ModelsWalk] at hLM
            rcases hLM with ⟨hkI, hNd, _, hLData⟩
            split
            · rename_i hOpB
              simp only [Bool.or_eq_true] at hOpB
              refine refineFixedDataBound_sound hK1Eq hSp hMem hExtra1 hk1 hRegs1 hkI hNd ?_
              rcases hOpB with ((h1 | h2) | h3) | h4
              · exact walk_brIx_ge (Bool.or_eq_true_iff.mpr (.inl h1)) (hLData ▸ hCond)
              · exact walk_brIx_ge (Bool.or_eq_true_iff.mpr (.inr h2)) (hLData ▸ hCond)
              · exact Nat.le_of_lt (walk_brIx_gt (Bool.or_eq_true_iff.mpr (.inl h3)) (hLData ▸ hCond))
              · exact Nat.le_of_lt (walk_brIx_gt (Bool.or_eq_true_iff.mpr (.inr h4)) (hLData ▸ hCond))
            · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
    | brCmpImm op l imm _ _ _ _ =>
      dsimp only at hCond
      dsimp only [spillRefineWalkBranch]
      split
      · rename_i hC
        simp only [Bool.and_eq_true, beq_iff_eq] at hC
        have hL := hRegs1 l
        rw [hC.1] at hL
        dsimp only [SpillVal.ModelsWalk] at hL
        split
        · rename_i hOpB
          exact mapInBd _ hExtra1 hRegs1 (walk_brImm_lt hLen64 hk1 hOpB (hL.2 ▸ hC.2 ▸ hCond))
        · split
          · rename_i _ hOpB
            exact mapAtEnd _ hExtra1 hRegs1 (walk_brImm_eq hLen64 hk1 hOpB (hL.2 ▸ hC.2 ▸ hCond))
          · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
      · split
        · rename_i hC
          simp only [Bool.and_eq_true, beq_iff_eq] at hC
          have hL := hRegs1 l
          rw [hC.1] at hL
          dsimp only [SpillVal.ModelsWalk] at hL
          rcases hL with ⟨hkLt, hByte⟩
          have hSlot := ws.valid.slotsValid k1 hkLt
          split
          · rename_i hOpB
            exact mapDup _ hExtra1 hRegs1 true ⟨hkLt, accSlot_nonDup_of_br hkLt hByte hC.2 hOpB hCond⟩
          · split
            · rename_i _ hOpB
              have hDup : (ws.accs[k1]'hkLt).isDup = true := by
                have hNe : ws.initMem (accPtr ACC_MEM_LO ws.accs k1) ≠ 0xFF := fun hEq => by
                  have hCond' := hCond
                  rw [hByte, hEq, hC.2] at hCond'
                  exact walk_brDup_dup hOpB hCond'
                unfold ValidAccSlot at hSlot
                cases hd : (ws.accs[k1]'hkLt).isDup
                · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hSlot
                  exact absurd hSlot.1 hNe
                · rfl
              exact mapDup _ hExtra1 hRegs1 false ⟨hkLt, hDup⟩
            · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
        · split
          · rename_i hC
            have hL := hRegs1 l
            rw [beq_iff_eq.mp hC] at hL
            dsimp only [SpillVal.ModelsWalk] at hL
            split
            · rename_i hOpB
              exact mapAtEndIx _ hExtra1 hRegs1 (signExt32 imm).toNat (walk_brIx_ge hOpB (hL ▸ hCond))
            · split
              · rename_i _ hOpB
                exact mapAtEndIx _ hExtra1 hRegs1 ((signExt32 imm).toNat + 1) (walk_brIx_gt hOpB (hL ▸ hCond))
              · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
          · split
            · rename_i hC
              simp only [Bool.and_eq_true, beq_iff_eq] at hC
              have hL := hRegs1 l
              rw [hC.1] at hL
              dsimp only [SpillVal.ModelsWalk] at hL
              rcases hL with ⟨hk0, hByte⟩
              split
              · rename_i hOpB
                exact spillEnvModels_update_walk ws k1 sp frameLo _ st l (.acc0 (.state 0 true))
                  accClean hK1Eq hSp hMem hExtra1 hk1 hRegs1
                  ⟨hk0, accSlot_nonDup_of_br hk0 hByte hC.2 hOpB hCond⟩
              · split
                · rename_i _ hOpB
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st l (.acc0 (.state 0 false))
                    accClean hK1Eq hSp hMem hExtra1 hk1 hRegs1 ⟨hk0, accSlot_dup_of_br hk0 hByte hC.2 hOpB hCond⟩
                · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
            · split
              · rename_i idx hL
                split
                · rename_i hCondF
                  simp only [Bool.and_eq_true, beq_iff_eq] at hCondF
                  have hLM := hRegs1 l
                  rw [hL] at hLM
                  dsimp only [SpillVal.ModelsWalk] at hLM
                  rcases hLM with ⟨hkI, hByte⟩
                  have hNd := accSlot_nonDup_of_br hkI hByte hCondF.1 hCondF.2 hCond
                  have mapFixed : ∀ (e : SpillEnv) (_hEx : SpillEnvExtra sp frameLo e st ws)
                      (_hRE : ∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r)),
                      SpillEnvModels sp frameLo (e.mapVals (walkUpdFixedNonDup idx)) st (some ws) accClean k? :=
                    fun e hEx hRE => ⟨hSp, hMem, hEx, k1, hK1Eq, hk1, fun r => by
                      rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals (walkUpdFixedNonDup idx) rfl]
                      have hR := hRE r
                      change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
                      change (walkUpdFixedNonDup idx (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
                      generalize e.get r = v at hR ⊢
                      cases v
                      all_goals dsimp only [walkUpdFixedNonDup]
                      all_goals try exact hR
                      · rename_i next kind
                        cases next
                        · cases kind
                          all_goals dsimp only
                          case fixed i m nd =>
                            by_cases hEq : i = idx
                            · subst hEq
                              simp only [beq_self_eq_true, Bool.or_true]
                              exact ⟨hR.1, hR.2.1, fun _ => ⟨hkI, hNd⟩, hR.2.2.2⟩
                            · simp only [beq_false_of_ne hEq, Bool.or_false]
                              exact hR
                          case nonDupOr i =>
                            by_cases hEq : i = idx
                            · subst hEq
                              simp only [beq_self_eq_true, ↓reduceIte]
                              rcases hR with ⟨j, hj, hNdJ, hW⟩ | ⟨_, hW⟩
                              · exact ⟨j, hj, fun _ => hNdJ, hW⟩
                              · exact ⟨i, hkI, fun _ => hNd, hW⟩
                            · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
                              exact hR
                          all_goals exact hR
                        · exact hR
                      · rename_i kind off
                        cases kind
                        all_goals dsimp only
                        case fixed i m nd =>
                          by_cases hEq : i = idx
                          · subst hEq
                            simp only [beq_self_eq_true, Bool.or_true]
                            have hOffLt : off < WalkKind.maxOff (.fixed i m true) := by
                              have hOld := hR.2.2.2.2.1
                              cases nd
                              all_goals simp only [WalkKind.maxOff, Bool.false_eq_true, ↓reduceIte] at hOld ⊢
                              all_goals omega
                            exact ⟨hR.1, hR.2.1, fun _ => ⟨hkI, hNd⟩, hR.2.2.2.1, hOffLt, hR.2.2.2.2.2⟩
                          · simp only [beq_false_of_ne hEq, Bool.or_false]
                            exact hR
                        case nonDupOr i =>
                          by_cases hEq : i = idx
                          · subst hEq
                            simp only [beq_self_eq_true, ↓reduceIte]
                            rcases hR with ⟨hO0, hO8, ⟨j, hj, hNdJ, hW⟩ | ⟨_, hW⟩⟩
                            · refine ⟨hO0, ?_, j, hj, fun _ => hNdJ, hW⟩
                              simp only [WalkKind.maxOff, ↓reduceIte]
                              omega
                            · refine ⟨hO0, ?_, i, hkI, fun _ => hNd, hW⟩
                              simp only [WalkKind.maxOff, ↓reduceIte]
                              omega
                          · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
                            exact hR
                        all_goals exact hR⟩
                  exact mapFixed _ hExtra1 hRegs1
                · split
                  · rename_i _ hCondF
                    simp only [Bool.and_eq_true, beq_iff_eq] at hCondF
                    have hLM := hRegs1 l
                    rw [hL] at hLM
                    dsimp only [SpillVal.ModelsWalk] at hLM
                    rcases hLM with ⟨hkI, hByte⟩
                    exact spillEnvModels_update_walk ws k1 sp frameLo _ st l (.acc0 (.state idx false))
                      accClean hK1Eq hSp hMem hExtra1 hk1 hRegs1
                      ⟨hkI, accSlot_dup_of_br hkI hByte hCondF.1 hCondF.2 hCond⟩
                  · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
              · rename_i hL
                have hLM := hRegs1 l
                rw [hL] at hLM
                dsimp only [SpillVal.ModelsWalk] at hLM
                have hLenNat : (UInt64.ofNat ws.accs.length).toNat = ws.accs.length := by
                  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64]
                split
                · rename_i hOpB
                  have hGe := walk_brIx_ge hOpB (hLM ▸ hCond)
                  rw [hLenNat] at hGe
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                    (.accCountGe (signExt32 imm).toNat 18446744073709551615) accClean hK1Eq hSp hMem hExtra1
                    hk1 hRegs1 ⟨hGe, hLM, Nat.le_of_lt_succ (UInt64.toNat_lt _)⟩
                · split
                  · rename_i _ hOpB
                    have hGt := walk_brIx_gt hOpB (hLM ▸ hCond)
                    rw [hLenNat] at hGt
                    exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                      (.accCountGe ((signExt32 imm).toNat + 1) 18446744073709551615) accClean hK1Eq hSp hMem hExtra1
                      hk1 hRegs1 ⟨hGt, hLM, Nat.le_of_lt_succ (UInt64.toNat_lt _)⟩
                  · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
              · rename_i m0 h hL
                have hLM := hRegs1 l
                rw [hL] at hLM
                dsimp only [SpillVal.ModelsWalk] at hLM
                have hLenNat : (UInt64.ofNat ws.accs.length).toNat = ws.accs.length := by
                  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64]
                split
                · rename_i hOpB
                  have hGe := walk_brIx_ge hOpB (hLM.2.1 ▸ hCond)
                  rw [hLenNat] at hGe
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                    (.accCountGe (max m0 (signExt32 imm).toNat) h) accClean hK1Eq hSp hMem hExtra1
                    hk1 hRegs1 ⟨Nat.max_le.mpr ⟨hLM.1, hGe⟩, hLM.2⟩
                · split
                  · rename_i _ hOpB
                    have hGt := walk_brIx_gt hOpB (hLM.2.1 ▸ hCond)
                    rw [hLenNat] at hGt
                    exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                      (.accCountGe (max m0 ((signExt32 imm).toNat + 1)) h) accClean hK1Eq hSp hMem hExtra1
                      hk1 hRegs1 ⟨Nat.max_le.mpr ⟨hLM.1, hGt⟩, hLM.2⟩
                  · split
                    · rename_i n upper
                      have most := cmpUpper_sound upper hCond
                      rw [hLM.2.1, hLenNat] at most
                      exact mapCountMax _ hExtra1 hRegs1 n most
                    · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
              · rename_i idx _ hL
                have hLM := hRegs1 l
                rw [hL] at hLM
                split
                · rename_i n upper
                  have most := cmpUpper_sound upper hCond
                  rw [hLM.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at most
                  exact mapCountMax _ hExtra1 hRegs1 _ (by omega)
                · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
              · rename_i base h next inB hL
                have hLM := hRegs1 l
                rw [hL] at hLM
                split
                · rename_i n upper
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                    (.accIdx (.up base (min h n)) next inB) accClean hK1Eq hSp hMem hExtra1 hk1 hRegs1
                    ⟨hLM.1, hLM.2.1, hLM.2.2.1, Nat.le_min.mpr ⟨hLM.2.2.2, cmpUpper_sound upper hCond⟩⟩
                · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
              · rename_i hL
                have hLM := hRegs1 l
                rw [hL] at hLM
                dsimp only [SpillVal.ModelsWalk] at hLM
                rcases hLM with ⟨hk0, hNd0, hEqD⟩
                split
                · rename_i hC
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                  have hDVal := walk_brImm_eq_u64 hC.1 (hEqD ▸ hCond)
                  have hDNat : (ws.accs[0]'hk0).dataLen.toNat = (signExt32 imm).toNat :=
                    congrArg UInt64.toNat hDVal
                  refine addFixedPtrUpper_sound hK1Eq hSp hMem hExtra1 hk1 hRegs1 (fun _ => ?_)
                  have hP1 := ws.valid.accPtr_toNat hk0
                  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
                  have hRound : ABI.accStrideRoundAdd.toNat = 10343 := rfl
                  have hMask : ABI.align8Mask = ~~~(7 : UInt64) := rfl
                  have hNW := ws.valid.noWrap
                  have hStrTot := accOffsetNat_add_stride_le_total hk0
                  have hStr := (accStride_bounds (ws.accs[0]'hk0).dataLen (by omega)).2
                  have hNext := accWalk_next_of_nonDup hk0 hNd0
                  have hP0 : (accPtr ACC_MEM_LO ws.accs 0).toNat = 0x400000000 + 8 := by
                    rw [accWalk_zero]
                    decide
                  have hOff0 : LeanSVM.Verify.accOffsetNat ws.accs 0 = 0 := by
                    cases ws.accs
                    all_goals rfl
                  have hStrEq : (ws.accs[0]'hk0).stride.toNat ≤ (signExt32 imm).toNat + 10343 := by
                    have hDef : (ws.accs[0]'hk0).stride =
                        ((ws.accs[0]'hk0).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
                      unfold SerializedAccSpec.stride
                      rw [hMask]
                      simp [hNd0]
                    rw [hDef, hDVal]
                    have hStr2 : ((signExt32 imm + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat ≤
                        (signExt32 imm).toNat + ABI.accStrideRoundAdd.toNat := by
                      simpa [hDVal] using hStr
                    omega
                  have hAdd1 : (accPtr ACC_MEM_LO ws.accs 1).toNat =
                      (accPtr ACC_MEM_LO ws.accs 0).toNat + (ws.accs[0]'hk0).stride.toNat := by
                    rw [← hNext, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  omega
                · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
              · rename_i idx m0 hL
                have hLM := hRegs1 l
                rw [hL] at hLM
                dsimp only [SpillVal.ModelsWalk] at hLM
                rcases hLM with ⟨hkI, hNd, hMin, hEqD⟩
                split
                · rename_i hOpB
                  have hGe := walk_brIx_ge hOpB (hEqD ▸ hCond)
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                    (.acc0 (.fixedDataLen idx (max m0 (signExt32 imm).toNat))) accClean hK1Eq hSp hMem hExtra1
                    hk1 hRegs1 ⟨hkI, hNd, Nat.max_le.mpr ⟨hMin, hGe⟩, hEqD⟩
                · split
                  · rename_i _ hOpB
                    have hGt := walk_brIx_gt hOpB (hEqD ▸ hCond)
                    exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                      (.acc0 (.fixedDataLen idx (max m0 ((signExt32 imm).toNat + 1)))) accClean hK1Eq hSp hMem
                      hExtra1 hk1 hRegs1 ⟨hkI, hNd, Nat.max_le.mpr ⟨hMin, hGt⟩, hEqD⟩
                  · split
                    · rename_i _ _ hC
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                      have hDVal := walk_brImm_eq_u64 hC.1 (hEqD ▸ hCond)
                      have hStep : ∀ (e1 : SpillEnv), SpillEnvExtra sp frameLo e1 st ws →
                          (∀ r : VReg, (e1.get r).ModelsWalk ws k1 sp frameLo (st.vregs r)) →
                          SpillEnvModels sp frameLo
                            (match findFixedPtrUpper e1 idx with
                             | some hiPrev =>
                               if hiPrev + (signExt32 imm).toNat + 10343 < 2 ^ 64 then
                                 addFixedPtrUpper e1 (idx + 1) (hiPrev + (signExt32 imm).toNat + 10343)
                               else e1
                             | none => e1) st (some ws) accClean k? := by
                        intro e1 hEx1 hR1
                        cases hFP : findFixedPtrUpper e1 idx with
                        | none => exact ⟨hSp, hMem, hEx1, k1, hK1Eq, hk1, hR1⟩
                        | some hiPrev =>
                          dsimp only
                          split
                          · rename_i hBound
                            have hPrevLe := findFixedPtrUpper_sound hEx1.1 hR1 hFP
                            have hDNat : (ws.accs[idx]'hkI).dataLen.toNat = (signExt32 imm).toNat :=
                              congrArg UInt64.toNat hDVal
                            refine addFixedPtrUpper_sound hK1Eq hSp hMem hEx1 hk1 hR1 (fun _ => ?_)
                            have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
                            have hRound : ABI.accStrideRoundAdd.toNat = 10343 := rfl
                            have hMask : ABI.align8Mask = ~~~(7 : UInt64) := rfl
                            have hNW := ws.valid.noWrap
                            have hStrTot := accOffsetNat_add_stride_le_total hkI
                            have hPIdx := ws.valid.accPtr_toNat (Nat.le_of_lt hkI)
                            have hStr := (accStride_bounds (ws.accs[idx]'hkI).dataLen (by omega)).2
                            have hNext := accWalk_next_of_nonDup hkI hNd
                            have hStrEq : (ws.accs[idx]'hkI).stride.toNat ≤ (signExt32 imm).toNat + 10343 := by
                              have hDef : (ws.accs[idx]'hkI).stride =
                                  ((ws.accs[idx]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
                                unfold SerializedAccSpec.stride
                                rw [hMask]
                                simp [hNd]
                              rw [hDef, hDVal]
                              have hStr2 : ((signExt32 imm + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat ≤
                                  (signExt32 imm).toNat + ABI.accStrideRoundAdd.toNat := by
                                simpa [hDVal] using hStr
                              omega
                            have hAddN : (accPtr ACC_MEM_LO ws.accs (idx + 1)).toNat =
                                (accPtr ACC_MEM_LO ws.accs idx).toNat + (ws.accs[idx]'hkI).stride.toNat := by
                              rw [← hNext, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                            omega
                          · exact ⟨hSp, hMem, hEx1, k1, hK1Eq, hk1, hR1⟩
                      exact hStep _ hExtra1 hRegs1
                    · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
              · split
                · rename_i hC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hC
                  exact refineSumNe0_sound hK1Eq hSp hMem hExtra1 hk1 hRegs1
                    (brImm0_ne0 hC.2 (hC.1 ▸ hCond))
                · exact ⟨hSp, hMem, hExtra1, k1, hK1Eq, hk1, hRegs1⟩
theorem spillRefineBranch_sound (sp frameLo : Int) (env : SpillEnv) (t : Term) (st : IRState)
    (taken : Bool) (hMod : SpillEnvModels sp frameLo env st)
    (hCond : match t with
      | .br cond _ _ _ _ => (st.vregs cond != 0) = taken
      | .brCmp op l r _ _ _ _ => op.evalU64 (st.vregs l) (st.vregs r) = taken
      | .brCmpImm op l imm _ _ _ _ => op.evalU64 (st.vregs l) (signExt32 imm) = taken
      | _ => True) :
    SpillEnvModels sp frameLo (spillRefineBranch env t taken) st :=
  spillRefineBranch_sound_walk sp frameLo env t st taken none false true none rfl hMod hCond
/-! ## 4. Block-Entry / CFG Edge Transfer (`checkSpillEdge`, `spillBlockEntry_sound`) -/
def bindAffRels (rels : List AffRel) (ps args : List VReg) : List AffRel :=
  let kept := rels.filter fun rel => !(ps.any rel.touches)
  if ps.Nodup then
    let pairs := ps.zip args
    let mapped := rels.filterMap fun rel => match rel with
      | .sum a b sc tot =>
        match pairs.find? (·.2 == a), pairs.find? (·.2 == b) with
        | some (p1, _), some (p2, _) => if p1 != p2 then some (.sum p1 p2 sc tot) else none
        | _, _ => none
      | .ptrUpper a hi =>
        match pairs.find? (·.2 == a) with
        | some (p1, _) => some (.ptrUpper p1 hi)
        | none => none
      | .accSpan b o? rem pad =>
        let mapR (r : VReg) : Option VReg :=
          match pairs.find? (·.2 == r) with
          | some (p, _) => some p
          | none => if ps.contains r then none else some r
        match mapR b, mapR rem with
        | some b', some rem' =>
          match o? with
          | none => some (.accSpan b' none rem' pad)
          | some o =>
            match mapR o with
            | some o' => some (.accSpan b' (some o') rem' pad)
            | none => none
        | _, _ => none
      | _ => none
    mapped ++ kept
  else kept
def bindSpillParams (env : SpillEnv) (params args : Array VReg) : SpillEnv :=
  let e1 := (params.toList.zip (args.toList.map env.get)).foldl (fun acc kv => acc.set kv.1 kv.2) env
  ⟨e1.entries, bindAffRels env.affRels params.toList args.toList, env.stackSlots,
    env.boxSlots.filter fun bs => !(params.toList.contains bs.1)⟩
private theorem modelsWalk_idxFree_le {ws : SpillWalkSpec} {k k' : Nat} {sp frameLo : Int} {a b : SpillVal}
    {w : UInt64} (h : (b.isWalkIdxFree && SpillVal.le a b) = true) (hA : a.ModelsWalk ws k sp frameLo w) :
    b.ModelsWalk ws k' sp frameLo w :=
  modelsWalk_k_indep (Bool.and_eq_true _ _ |>.mp h).1
    (spillVal_le_sound_walk ws k sp frameLo a b w (Bool.and_eq_true _ _ |>.mp h).2 hA)
def checkWalkEdge0 (bound tgtEnv : SpillEnv) : Bool :=
  tgtEnv.affRels.isEmpty &&
  tgtEnv.stackSlots.isEmpty &&
  tgtEnv.boxSlots.isEmpty &&
  tgtEnv.entries.any (fun p => match tgtEnv.get p.1 with
    | .accWalk false .any | .accIdx _ false false => true | _ => false) &&
  tgtEnv.entries.all fun p => match tgtEnv.get p.1 with
    | .accWalk false .any => bound.get p.1 == .inputPtr 8 8
    | .accIdx (.up base _) false false => base == 0 && bound.get p.1 == .const 0
    | .accIdx .down false false => bound.get p.1 == .accCount
    | tv => tv.isWalkIdxFree && SpillVal.le (bound.get p.1) tv
def checkWalkEdgeSucc (bound tgtEnv : SpillEnv) : Bool :=
  tgtEnv.affRels.isEmpty &&
  tgtEnv.stackSlots.isEmpty &&
  tgtEnv.boxSlots.isEmpty &&
  tgtEnv.entries.any (fun p => match tgtEnv.get p.1 with
    | .accWalk false .any | .accIdx _ false false => true | _ => false) &&
  tgtEnv.entries.all fun p => match tgtEnv.get p.1 with
    | .accWalk false .any => bound.get p.1 == .accWalk true .any
    | .accIdx d false false => match bound.get p.1 with
      | .accIdx d' true false => d'.le d
      | _ => false
    | tv => tv.isWalkIdxFree && SpillVal.le (bound.get p.1) tv
/-- Entry into an account walk that starts at account `idx`, after the accounts before it were read one by one. -/
def checkWalkEdgeAt (idx : Nat) (bound tgtEnv : SpillEnv) : Bool :=
  tgtEnv.affRels.isEmpty &&
  tgtEnv.stackSlots.isEmpty &&
  tgtEnv.boxSlots.isEmpty &&
  tgtEnv.entries.any (fun p => match tgtEnv.get p.1 with
    | .accWalk false .any | .accIdx _ false false => true | _ => false) &&
  tgtEnv.entries.all fun p => match tgtEnv.get p.1 with
    | .accWalk false .any => match bound.get p.1 with
      | .accWalk false (.fixed i _ _) => i == idx
      | _ => false
    | .accIdx .down false false => match bound.get p.1 with
      | .accRem i _ => i == idx
      | _ => false
    | .accIdx (.up base h) false false => match bound.get p.1 with
      | .const c => base + c.toNat == idx && decide (c.toNat ≤ h)
      | _ => false
    | tv => tv.isWalkIdxFree && SpillVal.le (bound.get p.1) tv
/-- `checkWalkEdgeAt` at the account that the remaining-account counter names. -/
def checkWalkEdgeRem (bound tgtEnv : SpillEnv) : Bool :=
  bound.entries.any fun p => match bound.get p.1 with
    | .accRem idx _ => checkWalkEdgeAt idx bound tgtEnv
    | _ => false
def checkSpillEdge (srcEnv dstEnv : SpillEnv) (params args : Array VReg)
    (useWalk : Bool := false) (allowWalkStep : Bool := true) : Bool :=
  let bound := bindSpillParams srcEnv params args
  params.size == args.size &&
  (bound.le dstEnv ||
    (useWalk && allowWalkStep &&
      (checkWalkEdge0 bound dstEnv || checkWalkEdgeSucc bound dstEnv || checkWalkEdgeRem bound dstEnv)))
private theorem bindParallel_models (sp frameLo : Int) (f : VReg → SpillVal) (g : VReg → UInt64)
    (hFG : ∀ r, (f r).Models sp frameLo (g r)) :
    ∀ (ps args : List VReg) (env : SpillEnv) (st : IRState), SpillEnvModels sp frameLo env st →
      SpillEnvModels sp frameLo ((ps.zip (args.map f)).foldl (fun acc kv => acc.set kv.1 kv.2) env)
        (bindParallelVals st (ps.zip (args.map g)))
  | [], _, _, _, hMod => hMod
  | _, [], _, _, hMod => by simp [List.zip_nil_right, bindParallelVals, hMod]
  | p :: ps, a :: args, env, st, hMod =>
      bindParallel_models sp frameLo f g hFG ps args (env.set p (f a)) (st.setVReg p (g a))
        (spillEnvModels_set sp frameLo env st p (f a) (g a) hMod (hFG a))
private theorem bindParallelVals_mem (ir : IRState) (xs : List (VReg × UInt64)) :
    (bindParallelVals ir xs).mem = ir.mem := by
  induction xs generalizing ir with
  | nil => rfl
  | cons kv rest ih => exact ih (ir.setVReg kv.1 kv.2)
private theorem bindParallelVals_vregs_not_mem (ir : IRState) (xs : List (VReg × UInt64))
    (r : VReg) (hNot : ∀ kv ∈ xs, kv.1 ≠ r) :
    (bindParallelVals ir xs).vregs r = ir.vregs r := by
  induction xs generalizing ir with
  | nil => rfl
  | cons kv rest ih =>
    rw [bindParallelVals, ih (ir.setVReg kv.1 kv.2) (fun x hx => hNot x (List.mem_cons_of_mem _ hx))]
    exact IRState.setVReg_ne ir kv.1 r kv.2 (Ne.symm (hNot kv (List.mem_cons_self ..)))
private theorem bindParallelVals_vregs_nodup (ir : IRState) (ps : List VReg) (vals : List UInt64)
    (hNd : ps.Nodup) (p : VReg) (v : UInt64) (hMem : (p, v) ∈ ps.zip vals) :
    (bindParallelVals ir (ps.zip vals)).vregs p = v := by
  induction ps generalizing vals ir with
  | nil => cases hMem
  | cons p0 ps ih =>
    cases vals with
    | nil => cases hMem
    | cons v0 vs =>
      rw [List.nodup_cons] at hNd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hMem
      simp only [List.zip_cons_cons, bindParallelVals]
      rcases hMem with ⟨rfl, rfl⟩ | hTail
      · rw [bindParallelVals_vregs_not_mem _ _ p (fun kv hkv hEq =>
          hNd.1 (hEq ▸ (List.of_mem_zip hkv).1))]
        simp [IRState.setVReg]
      · exact ih (ir.setVReg p0 v0) vs hNd.2 hTail
private theorem mem_zip_map_snd {α β γ : Type} {f : β → γ} {xs : List α} {ys : List β} {a : α} {b : β}
    (h : (a, b) ∈ xs.zip ys) : (a, f b) ∈ xs.zip (ys.map f) := by
  induction xs generalizing ys with
  | nil => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, List.map_cons] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ht
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (ih ht)
private theorem bindAffRels_sound (rels : List AffRel) (ps args : List VReg) (st : IRState)
    (hAff : ∀ rel ∈ rels, rel.Models st) :
    ∀ rel ∈ bindAffRels rels ps args, rel.Models (bindParallelVals st (ps.zip (args.map st.vregs))) := by
  have hKept : ∀ rel ∈ rels.filter (fun rel => !(ps.any rel.touches)),
      rel.Models (bindParallelVals st (ps.zip (args.map st.vregs))) := by
    intro rel hM
    simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false] at hM
    have h0 := hAff rel hM.1
    have hNotV : ∀ r, (∀ p ∈ ps, p ≠ r) → (bindParallelVals st (ps.zip (args.map st.vregs))).vregs r = st.vregs r :=
      fun r hr => bindParallelVals_vregs_not_mem st _ r (fun kv hkv => hr kv.1 (List.of_mem_zip hkv).1)
    exact affRel_models_of_vregs_eq (fun r hr => hNotV r (fun p hp hEq => by
      have hT := hM.2 p hp
      exact hT (hEq ▸ hr))) h0
  intro rel hRel
  unfold bindAffRels at hRel
  split at hRel
  · rename_i hNd
    rcases List.mem_append.mp hRel with hMap | hK
    · obtain ⟨rel0, hRel0Mem, hSome⟩ := List.mem_filterMap.mp hMap
      cases rel0 with
      | ptrUpper a hi =>
        dsimp only at hSome
        cases hF1 : (ps.zip args).find? (·.2 == a) with
        | none =>
          rw [hF1] at hSome
          cases hSome
        | some pa1 =>
          rw [hF1] at hSome
          rcases Option.some.inj hSome with rfl
          have hM1 := List.mem_of_find?_eq_some hF1
          have hEq1 : pa1.2 = a := beq_iff_eq.mp (List.find?_some (p := fun (x : VReg × VReg) => x.2 == a) hF1)
          have hV1 := bindParallelVals_vregs_nodup st ps (args.map st.vregs) hNd pa1.1 (st.vregs a)
            (mem_zip_map_snd (hEq1 ▸ hM1))
          have h0 := hAff (.ptrUpper a hi) hRel0Mem
          simp only [AffRel.Models, hV1] at h0 ⊢
          exact h0
      | accSpan b o? rem pad =>
        dsimp only at hSome
        have hMapR : ∀ r r',
            (match (ps.zip args).find? (·.2 == r) with
              | some (p, _) => some p
              | none => if ps.contains r then none else some r) = some r' →
            (bindParallelVals st (ps.zip (args.map st.vregs))).vregs r' = st.vregs r := by
          intro r r' hM
          cases hF : (ps.zip args).find? (·.2 == r) with
          | some pa =>
            rw [hF] at hM
            rcases Option.some.inj hM with rfl
            have hMem := List.mem_of_find?_eq_some hF
            have hEq := beq_iff_eq.mp (List.find?_some (p := fun (x : VReg × VReg) => x.2 == r) hF)
            exact bindParallelVals_vregs_nodup st ps (args.map st.vregs) hNd pa.1 (st.vregs r)
              (mem_zip_map_snd (hEq ▸ hMem))
          | none =>
            rw [hF] at hM
            cases hC : ps.contains r with
            | true =>
              simp only [hC, ↓reduceIte] at hM
              cases hM
            | false =>
              simp only [hC, Bool.false_eq_true, ↓reduceIte] at hM
              rcases Option.some.inj hM with rfl
              have hNotMem : r ∉ ps := by
                intro hIn
                exact Bool.noConfusion ((List.contains_iff_mem.mpr hIn).symm.trans hC)
              exact bindParallelVals_vregs_not_mem st _ r (fun kv hkv hEq =>
                hNotMem (hEq ▸ (List.of_mem_zip hkv).1))
        cases hB : (match (ps.zip args).find? (·.2 == b) with
            | some (p, _) => some p | none => if ps.contains b then none else some b) with
        | none =>
          rw [hB] at hSome
          cases hSome
        | some b' =>
          cases hRm : (match (ps.zip args).find? (·.2 == rem) with
              | some (p, _) => some p | none => if ps.contains rem then none else some rem) with
          | none =>
            rw [hB, hRm] at hSome
            cases hSome
          | some rem' =>
            rw [hB, hRm] at hSome
            have hVB := hMapR b b' hB
            have hVR := hMapR rem rem' hRm
            have h0 := hAff (.accSpan b o? rem pad) hRel0Mem
            cases o? with
            | none =>
              rcases Option.some.inj hSome with rfl
              simp only [AffRel.Models, hVB, hVR] at h0 ⊢
              exact h0
            | some o =>
              dsimp only at hSome
              cases hO : (match (ps.zip args).find? (·.2 == o) with
                  | some (p, _) => some p | none => if ps.contains o then none else some o) with
              | none =>
                rw [hO] at hSome
                cases hSome
              | some o' =>
                rw [hO] at hSome
                rcases Option.some.inj hSome with rfl
                have hVO := hMapR o o' hO
                simp only [AffRel.Models, Option.elim, hVB, hVR, hVO] at h0 ⊢
                exact h0
      | sum a b sc tot =>
        dsimp only at hSome
        cases hF1 : (ps.zip args).find? (·.2 == a) with
        | none =>
          rw [hF1] at hSome
          cases hSome
        | some pa1 =>
          cases hF2 : (ps.zip args).find? (·.2 == b) with
          | none =>
            rw [hF1, hF2] at hSome
            cases hSome
          | some pa2 =>
            rw [hF1, hF2] at hSome
            dsimp only at hSome
            split at hSome
            · rcases Option.some.inj hSome with rfl
              have hM1 := List.mem_of_find?_eq_some hF1
              have hM2 := List.mem_of_find?_eq_some hF2
              have hEq1 : pa1.2 = a := beq_iff_eq.mp (List.find?_some (p := fun (x : VReg × VReg) => x.2 == a) hF1)
              have hEq2 : pa2.2 = b := beq_iff_eq.mp (List.find?_some (p := fun (x : VReg × VReg) => x.2 == b) hF2)
              have hV1 := bindParallelVals_vregs_nodup st ps (args.map st.vregs) hNd pa1.1 (st.vregs a)
                (mem_zip_map_snd (hEq1 ▸ hM1))
              have hV2 := bindParallelVals_vregs_nodup st ps (args.map st.vregs) hNd pa2.1 (st.vregs b)
                (mem_zip_map_snd (hEq2 ▸ hM2))
              have h0 := hAff (.sum a b sc tot) hRel0Mem
              simp only [AffRel.Models, hV1, hV2] at h0 ⊢
              exact h0
            · cases hSome
      | _ => cases hSome
    · exact hKept rel hK
  · exact hKept rel hRel

private theorem bindParallelVals_modelsWalk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (f : VReg → SpillVal) (g : VReg → UInt64)
    (hFG : ∀ a, (f a).ModelsWalk ws k sp frameLo (g a))
    (ps args' : List VReg) (env : SpillEnv) (ir : IRState)
    (hE : ∀ r, (env.get r).ModelsWalk ws k sp frameLo (ir.vregs r)) :
    ∀ r, ((ps.zip (args'.map f)).foldl (fun acc kv => acc.set kv.1 kv.2) env |>.get r).ModelsWalk
      ws k sp frameLo ((bindParallelVals ir (ps.zip (args'.map g))).vregs r) := by
  induction ps generalizing args' env ir with
  | nil => exact hE
  | cons p ps ih =>
    cases args' with
    | nil => exact hE
    | cons a as =>
      apply ih as (env.set p (f a)) (ir.setVReg p (g a))
      intro r
      by_cases hrd : r = p
      · subst hrd
        simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hFG a
      · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
          Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne ir p r (g a) hrd]
        exact hE r

theorem spillBlockEntry_sound_walk (sp frameLo : Int) (srcEnv dstEnv : SpillEnv)
    (params args : Array VReg) (st : IRState)
    (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false)
    (srcClean tgtClean : Bool := true) (allowWalkStep : Bool := true) (k? : Option Nat := none)
    (hWalk : walk?.isSome = useWalk)
    (hClean : tgtClean = true → srcClean = true)
    (hSrc : SpillEnvModels sp frameLo srcEnv st walk? srcClean k?)
    (hCheck : checkSpillEdge srcEnv dstEnv params args useWalk allowWalkStep = true) :
    SpillEnvModels sp frameLo dstEnv (bindBlockParams params args st) walk? tgtClean
      (if allowWalkStep then none else k?) := by
  simp only [checkSpillEdge, Bool.and_eq_true, Bool.or_eq_true] at hCheck
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    simp only [Bool.false_eq_true, false_and, or_false] at hCheck
    have hB := bindParallel_models sp frameLo srcEnv.get st.vregs hSrc.2 params.toList args.toList srcEnv st hSrc
    have hB' : SpillEnvModels sp frameLo (bindSpillParams srcEnv params args)
        (bindBlockParams params args st) := hB
    exact spillEnv_le_sound sp frameLo _ dstEnv _ hCheck.2 hB'
  | some ws =>
    obtain ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩ := hSrc
    have hBRegs := bindParallelVals_modelsWalk ws k sp frameLo srcEnv.get st.vregs hRegs
      params.toList args.toList srcEnv st hRegs
    have hMemB : tgtClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a →
        (bindBlockParams params args st).mem a = ws.initMem a := by
      intro hTC a ha
      rw [LowerProofs.bindBlockParams, bindParallelVals_mem]
      exact hMem (hClean hTC) a ha
    have hSpB : ((bindBlockParams params args st).stackPtr.toNat : Int) = sp := by
      simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using hSp
    have hExtraB : SpillEnvExtra sp frameLo (bindSpillParams srcEnv params args)
        (bindBlockParams params args st) ws := by
      refine ⟨bindAffRels_sound srcEnv.affRels params.toList args.toList st hExtra.1,
        fun sl hSl => ?_, fun bs hBs => ?_⟩
      · rcases hExtra.2.1 sl hSl with ⟨hSLo, hSHi, hFree, hSM⟩
        exact ⟨hSLo, hSHi, hFree, by simpa [LowerProofs.bindBlockParams, bindParallelVals_mem] using hSM⟩
      · simp only [bindSpillParams, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hBs
        have hVEq : (bindBlockParams params args st).vregs bs.1 = st.vregs bs.1 :=
          bindParallelVals_vregs_not_mem st _ bs.1 fun kv hkv hEq =>
            hBs.2 (hEq ▸ (List.of_mem_zip hkv).1)
        rcases hExtra.2.2 bs hBs.1 with ⟨hO, hBLo, hSpB, hAccB, hFree, hBM⟩
        have hMemEq : (LowerProofs.bindBlockParams params args st).mem = st.mem :=
          bindParallelVals_mem st _
        exact ⟨hO, hVEq ▸ hBLo, hVEq ▸ hSpB, hVEq ▸ hAccB, hFree, by
          rw [hMemEq, hVEq]
          exact hBM⟩
    rcases hCheck.2 with hLe | hWEdge
    · exact spillEnv_le_sound_walk sp frameLo (bindSpillParams srcEnv params args) dstEnv
        (bindBlockParams params args st) (some ws) tgtClean (if allowWalkStep then none else k?) hLe
        ⟨hSpB, hMemB, hExtraB, k, by
          cases allowWalkStep
          · exact hKEq
          · exact trivial, hk, hBRegs⟩
    · have hAllow : allowWalkStep = true := hWEdge.1.2
      subst hAllow
      rcases hWEdge.2 with (hE0 | hES) | hER
      · simp only [checkWalkEdge0, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hE0
        have hExD : SpillEnvExtra sp frameLo dstEnv (bindBlockParams params args st) ws := by
          refine ⟨fun rel h => ?_, fun sl h => ?_, fun bs h => ?_⟩
          · rw [hE0.1.1.1.1] at h
            cases h
          · rw [hE0.1.1.1.2] at h
            cases h
          · rw [hE0.1.1.2] at h
            cases h
        refine ⟨hSpB, hMemB, hExD, 0, trivial, Nat.zero_le _, fun r => ?_⟩
        by_cases hMemD : ∃ v, (r, v) ∈ dstEnv.entries
        · rcases hMemD with ⟨v, hv⟩
          have hSpec := hE0.2 (r, v) hv
          have hBR := hBRegs r
          cases hD : dstEnv.get r
          all_goals rw [hD] at hSpec
          case accWalk next kind =>
            cases next
            · cases kind
              all_goals try exact modelsWalk_idxFree_le hSpec hBR
              have hEq := beq_iff_eq.mp hSpec
              change ((bindSpillParams srcEnv params args).get r).ModelsWalk ws k sp frameLo _ at hBR
              rw [hEq] at hBR
              simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hBR
              have hPtr : (bindBlockParams params args st).vregs r = ACC_MEM_LO + 8 := by
                apply UInt64.toNat_inj.mp
                have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
                have h8 : (8 : UInt64).toNat = 8 := rfl
                rw [UInt64.toNat_add, hA, h8, Nat.mod_eq_of_lt (by decide)]
                change ((bindParallelVals st (params.toList.zip (args.toList.map st.vregs))).vregs r).toNat = _
                omega
              exact ⟨Nat.zero_le _, hPtr.trans (accWalk_zero ws.accs).symm⟩
            · exact modelsWalk_idxFree_le hSpec hBR
          case accIdx d next inB =>
            cases next
            · cases inB
              · cases d
                · have hEq := beq_iff_eq.mp hSpec
                  change ((bindSpillParams srcEnv params args).get r).ModelsWalk ws k sp frameLo _ at hBR
                  rw [hEq] at hBR
                  simp only [SpillVal.ModelsWalk] at hBR ⊢
                  exact ⟨⟨Nat.zero_le _, fun h => Bool.noConfusion h⟩, by
                    change (bindParallelVals st (params.toList.zip (args.toList.map st.vregs))).vregs r = _
                    simp [hBR]⟩
                · obtain ⟨from0, hEq⟩ := Bool.and_eq_true _ _ |>.mp hSpec
                  cases beq_iff_eq.mp from0
                  change ((bindSpillParams srcEnv params args).get r).ModelsWalk ws k sp frameLo _ at hBR
                  rw [beq_iff_eq.mp hEq] at hBR
                  have zero : (bindBlockParams params args st).vregs r = 0 := hBR
                  exact ⟨⟨Nat.zero_le _, fun h => Bool.noConfusion h⟩, Nat.le_refl _, zero, zero ▸ Nat.zero_le _⟩
              · keepIdx d inB
            · keepIdx d inB
          all_goals exact modelsWalk_idxFree_le hSpec hBR
        · simp [SpillEnv.get, getList_none r dstEnv.entries (fun v hv => hMemD ⟨v, hv⟩),
            SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
      · simp only [checkWalkEdgeSucc, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
          List.isEmpty_iff] at hES
        obtain ⟨⟨⟨⟨hAffE, hSlE⟩, hBxE⟩, ⟨p0, hp0Mem, hp0Kind⟩⟩, hAll⟩ := hES
        have hkSucc : k + 1 ≤ ws.accs.length := by
          have hP := hAll p0 hp0Mem
          have hBR0 := hBRegs p0.1
          change ((bindSpillParams srcEnv params args).get p0.1).ModelsWalk ws k sp frameLo _ at hBR0
          cases hD0 : dstEnv.get p0.1
          all_goals rw [hD0] at hp0Kind hP
          all_goals try contradiction
          case accWalk next kind =>
            cases next
            · cases kind
              all_goals try contradiction
              rw [beq_iff_eq.mp hP] at hBR0
              exact hBR0.1
            · contradiction
          case accIdx d next inB =>
            cases next
            · cases inB
              · dsimp only at hP
                split at hP
                · rename_i eq
                  rw [eq] at hBR0
                  exact hBR0.1.1
                · cases hP
              · contradiction
            · contradiction
        have hExD : SpillEnvExtra sp frameLo dstEnv (bindBlockParams params args st) ws := by
          refine ⟨fun rel h => ?_, fun sl h => ?_, fun bs h => ?_⟩
          · rw [hAffE] at h
            cases h
          · rw [hSlE] at h
            cases h
          · rw [hBxE] at h
            cases h
        refine ⟨hSpB, hMemB, hExD, k + 1, trivial, hkSucc, fun r => ?_⟩
        by_cases hMemD : ∃ v, (r, v) ∈ dstEnv.entries
        · rcases hMemD with ⟨v, hv⟩
          have hSpec := hAll (r, v) hv
          have hBR := hBRegs r
          change ((bindSpillParams srcEnv params args).get r).ModelsWalk ws k sp frameLo _ at hBR
          cases hD : dstEnv.get r
          all_goals rw [hD] at hSpec
          case accWalk next kind =>
            cases next
            · cases kind
              all_goals try exact modelsWalk_idxFree_le hSpec hBR
              rw [beq_iff_eq.mp hSpec] at hBR
              exact ⟨hkSucc, hBR.2.2⟩
            · exact modelsWalk_idxFree_le hSpec hBR
          case accIdx d next inB =>
            cases next
            · cases inB
              · dsimp only at hSpec
                split at hSpec
                · rename_i eq
                  rw [eq] at hBR
                  exact ⟨⟨hkSucc, fun h => Bool.noConfusion h⟩, WalkDir.le_sound hSpec hBR.2⟩
                · cases hSpec
              · keepIdx d inB
            · keepIdx d inB
          all_goals exact modelsWalk_idxFree_le hSpec hBR
        · simp [SpillEnv.get, getList_none r dstEnv.entries (fun v hv => hMemD ⟨v, hv⟩),
            SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
      · simp only [checkWalkEdgeRem, List.any_eq_true] at hER
        obtain ⟨q, _, hq⟩ := hER
        obtain ⟨idx, hkIdx, hER⟩ : ∃ idx, idx ≤ ws.accs.length ∧
            checkWalkEdgeAt idx (bindSpillParams srcEnv params args) dstEnv = true := by
          have hBQ := hBRegs q.1
          change ((bindSpillParams srcEnv params args).get q.1).ModelsWalk ws k sp frameLo _ at hBQ
          cases hQ : (bindSpillParams srcEnv params args).get q.1
          all_goals rw [hQ] at hq hBQ
          all_goals try exact Bool.noConfusion hq
          exact ⟨_, hBQ.1, hq⟩
        simp only [checkWalkEdgeAt, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hER
        obtain ⟨⟨⟨⟨hAffE, hSlE⟩, hBxE⟩, _⟩, hAll⟩ := hER
        have walkAt : ∀ r, (match (bindSpillParams srcEnv params args).get r with
            | .accWalk false (.fixed i _ _) => i == idx
            | _ => false) = true → (bindBlockParams params args st).vregs r = accPtr ACC_MEM_LO ws.accs idx := by
          intro r h
          have hBR := hBRegs r
          change ((bindSpillParams srcEnv params args).get r).ModelsWalk ws k sp frameLo _ at hBR
          cases hB : (bindSpillParams srcEnv params args).get r
          all_goals rw [hB] at h hBR
          all_goals try exact Bool.noConfusion h
          case accWalk next kind =>
            cases next
            · cases kind
              all_goals try exact Bool.noConfusion h
              obtain rfl := beq_iff_eq.mp h
              exact hBR.2.2.2
            · exact Bool.noConfusion h
        have hExD : SpillEnvExtra sp frameLo dstEnv (bindBlockParams params args st) ws := by
          refine ⟨fun rel h => ?_, fun sl h => ?_, fun bs h => ?_⟩
          · rw [hAffE] at h
            cases h
          · rw [hSlE] at h
            cases h
          · rw [hBxE] at h
            cases h
        refine ⟨hSpB, hMemB, hExD, idx, trivial, hkIdx, fun r => ?_⟩
        by_cases hMemD : ∃ v, (r, v) ∈ dstEnv.entries
        · rcases hMemD with ⟨v, hv⟩
          have hSpec := hAll (r, v) hv
          have hBR := hBRegs r
          change ((bindSpillParams srcEnv params args).get r).ModelsWalk ws k sp frameLo _ at hBR
          cases hD : dstEnv.get r
          all_goals rw [hD] at hSpec
          case accWalk next kind =>
            cases next
            · cases kind
              all_goals try exact modelsWalk_idxFree_le hSpec hBR
              exact ⟨hkIdx, walkAt r hSpec⟩
            · exact modelsWalk_idxFree_le hSpec hBR
          case accIdx d next inB =>
            cases next
            · cases inB
              · cases d
                all_goals
                  dsimp only at hSpec
                  split at hSpec
                all_goals try exact Bool.noConfusion hSpec
                · rename_i eq
                  rw [eq] at hBR
                  cases beq_iff_eq.mp hSpec
                  exact ⟨⟨hkIdx, fun h => Bool.noConfusion h⟩, hBR.2.1⟩
                · rename_i base h _ c eq
                  rw [eq] at hBR
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSpec
                  have word : (bindBlockParams params args st).vregs r = c := hBR
                  refine ⟨⟨hkIdx, fun h => Bool.noConfusion h⟩, ?_, ?_, word ▸ hSpec.2⟩
                  · change base ≤ idx
                    omega
                  · rw [word, ← hSpec.1]
                    simp
              · keepIdx d inB
            · keepIdx d inB
          all_goals exact modelsWalk_idxFree_le hSpec hBR
        · simp [SpillEnv.get, getList_none r dstEnv.entries (fun v hv => hMemD ⟨v, hv⟩),
            SpillVal.ModelsWalk, SpillVal.Models, spillAddr]

/-- Jumping across a CFG edge with block parameters preserves `SpillEnvModels`. -/
theorem spillBlockEntry_sound (sp frameLo : Int) (srcEnv dstEnv : SpillEnv)
    (params args : Array VReg) (st : IRState) (hSrc : SpillEnvModels sp frameLo srcEnv st)
    (hCheck : checkSpillEdge srcEnv dstEnv params args = true) :
    SpillEnvModels sp frameLo dstEnv (bindBlockParams params args st) :=
  spillBlockEntry_sound_walk sp frameLo srcEnv dstEnv params args st none false true true true none
    rfl (fun _ => rfl) hSrc hCheck
/-! ## 5. Call and Return Frame-Summary Transfer (`spillCall_sound`, `spillReturn_sound`) -/
structure SpillCallSummary where
  calleeParams      : Array VReg
  calleeEntry       : SpillEnv
  calleeRetVal      : SpillVal
  calleeInit        : List (Int × Int) := []
  calleeWrites      : List (Int × Int) := []
  entryClean        : Bool := false
  preservesAccClean : Bool := false
  /-- The second result of a helper that ends in `retTagWord`; `calleeRetVal` is its first. -/
  calleeRetWord     : SpillVal := .unknown
  /-- The second result at the exits whose first result may be 0. -/
  calleeRetWordEq0  : SpillVal := .unknown
  deriving Repr, BEq, Inhabited
def SpillCallSummary.fixesWalkIdx (s : SpillCallSummary) : Bool :=
  !s.calleeRetVal.isWalkIdxFree
def rebaseSpillVal (delta : Int) : SpillVal → SpillVal
  | .stackPtr bl bh l h => .stackPtr (bl + delta) (bh + delta) (l + delta) (h + delta)
  | .callerBox clean n z =>
      if delta ≤ 0 then .callerBox clean n (if z == .hdrSafe then .any else z) else .unknown
  | v => if v.isWalk then .unknown else v
/-- Rebase caller-stack pointers returned from a callee frame (`retDelta = calleeSp - callerSp`). -/
def rebaseReturnVal (retDelta : Int) : SpillVal → SpillVal
  | .stackPtr bl bh l h =>
      if bh ≤ -retDelta then .stackPtr (bl + retDelta) (bh + retDelta) (l + retDelta) (h + retDelta)
      else .unknown
  | .purePtrBox _ | .callerBox _ _ _ => .unknown
  | v => if v.isWalk then .unknown else v
def callRetVal (preserveWalk : Bool) (retDelta : Int) (v : SpillVal) : SpillVal :=
  if preserveWalk && v.isWalk && !v.isCallerBox then v else rebaseReturnVal retDelta v
/-- Concrete dirty-absence model for `sp`-relative half-open byte spans `[iv.1, iv.2)`. -/
def SpillWrittenModels (D : UInt64 → Prop) (sp : UInt64) (w : List (Int × Int)) : Prop :=
  ∀ iv ∈ w, ∀ a : UInt64,
    (sp.toNat : Int) + iv.1 ≤ (a.toNat : Int) → (a.toNat : Int) < (sp.toNat : Int) + iv.2 → ¬ D a
/-- Insert and coalesce touching/overlapping `sp`-relative clean spans. -/
def writtenInsert (iv : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [iv]
  | h :: t =>
    if h.1 ≤ iv.2 && iv.1 ≤ h.2 then writtenInsert (min h.1 iv.1, max h.2 iv.2) t
    else h :: writtenInsert iv t
def ivCoveredBy (x : Int × Int) (ws : List (Int × Int)) : Bool :=
  decide (x.2 ≤ x.1) || ws.any (fun y => decide (y.1 ≤ x.1 ∧ x.2 ≤ y.2))
def writtenLe (a b : List (Int × Int)) : Bool := b.all (fun x => ivCoveredBy x a)
def writtenFilterCall (ws : List (Int × Int)) : List (Int × Int) :=
  ws.filter (fun iv => decide (iv.2 ≤ 0))
def writtenInsertVal (spLo spHi : Int) (pv : SpillVal) (n : Nat) (w : List (Int × Int)) :
    List (Int × Int) :=
  match spillAddr pv with
  | .stackPtr _ _ l h =>
    if l == h && 0 < n && 0 < spLo + l && spHi + l + (n : Int) ≤ 2 ^ 64 then
      writtenInsert (l, l + (n : Int)) w
    else w
  | _ => w
def writtenAfterStmt (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv)
    (w : List (Int × Int)) : Stmt → List (Int × Int)
  | .store sz b o _ | .storeImm sz b o _ =>
    writtenInsertVal spLo spHi (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz) w
  | .storeStack sz o _ | .storeStackImm sz o _ =>
    writtenInsertVal spLo spHi (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz) w
  | .syscall _ sym args =>
    (syscallWriteSpans env sym args).foldl (fun acc pn => writtenInsertVal spLo spHi pn.1 pn.2 acc) w
  | _ => w
def writtenAfterCall (calleeWrites w : List (Int × Int)) : List (Int × Int) :=
  calleeWrites.foldl (fun acc iv => writtenInsert (iv.1 + 4096, iv.2 + 4096) acc) (writtenFilterCall w)
/-- Parameter-relative clean byte span `(paramIdx, lo, hi)` written into a `callerBox` parameter. -/
abbrev BoxWrite := Nat × Int × Int
def SpillBoxWrittenModels (params : Array VReg) (D : UInt64 → Prop) (vregs : VReg → UInt64)
    (bw : List BoxWrite) : Prop :=
  ∀ e ∈ bw, ∃ p, params[e.1]? = some p ∧ ∀ a : UInt64,
    ((vregs p).toNat : Int) + e.2.1 ≤ (a.toNat : Int) →
    (a.toNat : Int) < ((vregs p).toNat : Int) + e.2.2 → ¬ D a
def boxWrittenInsert (e : BoxWrite) : List BoxWrite → List BoxWrite
  | [] => [e]
  | h :: t =>
    if h.1 == e.1 && h.2.1 ≤ e.2.2 && e.2.1 ≤ h.2.2 then
      boxWrittenInsert (h.1, min h.2.1 e.2.1, max h.2.2 e.2.2) t
    else h :: boxWrittenInsert e t
def boxIvCoveredBy (x : BoxWrite) (ws : List BoxWrite) : Bool :=
  decide (x.2.2 ≤ x.2.1) || ws.any (fun y => y.1 == x.1 && decide (y.2.1 ≤ x.2.1 ∧ x.2.2 ≤ y.2.2))
def boxWrittenLe (a b : List BoxWrite) : Bool := b.all (fun x => boxIvCoveredBy x a)
def findParamIdx (params : Array VReg) (r : VReg) : Option Nat :=
  (List.range params.size).find? (fun i => params[i]? == some r)
def boxWrittenAfterStmt (params : Array VReg) (entryEnv : SpillEnv) (pres : VReg → Bool)
    (bw : List BoxWrite) : Stmt → List BoxWrite
  | .store sz b o _ | .storeImm sz b o _ =>
    if pres b then
      match findParamIdx params b, entryEnv.get b with
      | some idx, .callerBox _ n _ =>
        let oI : Int := o.toInt
        let szI : Int := rodataStride sz
        if 0 ≤ oI && oI + szI ≤ (n : Int) then boxWrittenInsert (idx, oI, oI + szI) bw else bw
      | _, _ => bw
    else bw
  | .call .. | .callTagWord .. | .syscall .. => []
  | _ => bw
def boxWrittenAfterStmts (params : Array VReg) (entryEnv : SpillEnv) (pres : VReg → Bool) :
    List BoxWrite → List Stmt → List BoxWrite
  | bw, [] => bw
  | bw, s :: rest => boxWrittenAfterStmts params entryEnv pres
      (boxWrittenAfterStmt params entryEnv pres bw s) rest
def instBoxWrites (spLo spHi : Int) (env : SpillEnv) (args : Array VReg) (dst? : Option VReg)
    (bws : List BoxWrite) : List (Int × Int) :=
  bws.filterMap fun (idx, lo, hi) =>
    match args[idx]? with
    | none => none
    | some r =>
      if dst?.any (· == r) then none
      else match env.get r with
      | .stackPtr _ _ l h =>
        if l == h && 0 ≤ lo && lo < hi && l + hi ≤ 0 &&
            0 < spLo + l + lo && spHi + l + hi ≤ 2 ^ 64 then
          some (l + lo, l + hi)
        else none
      | _ => none
def writtenInsertList (ivs w : List (Int × Int)) : List (Int × Int) :=
  ivs.foldl (fun acc iv => writtenInsert iv acc) w
def rebaseStackSlots (delta : Int) (slots : List (Int × SpillVal)) : List (Int × SpillVal) :=
  slots.filterMap fun sl =>
    if sl.1 + 8 ≤ 0 && sl.2.isWalkIdxFree && !sl.2.isCallerBox then
      some (sl.1 + delta, if sl.2.isWalk then sl.2 else rebaseSpillVal delta sl.2)
    else none
def callEntryBoxSlots (callerEnv : SpillEnv) (calleeParams args : Array VReg) (delta : Int) :
    List (VReg × Int × SpillVal) :=
  let pairs := calleeParams.toList.zip args.toList
  if delta != -4096 || !decide calleeParams.toList.Nodup then []
  else pairs.flatMap fun (p, a) =>
    let fromStack := match spillAddr (callerEnv.get a) with
      | .stackPtr _ _ l h =>
          if l == h then
            callerEnv.stackSlots.filterMap fun sl =>
              let off := sl.1 - l
              if 0 ≤ off && sl.1 + 8 ≤ 0 && sl.2.isWalkIdxFree && !sl.2.isCallerBox then
                some (p, off, if sl.2.isWalk then sl.2 else rebaseSpillVal delta sl.2)
              else none
          else []
      | _ => []
    let fromBox := callerEnv.boxSlots.filterMap fun bs =>
      if bs.1 == a && 0 ≤ bs.2.1 && bs.2.2.isWalkIdxFree && !bs.2.2.isCallerBox then
        some (p, bs.2.1, if bs.2.2.isWalk then bs.2.2 else rebaseSpillVal delta bs.2.2)
      else none
    fromStack ++ fromBox
def rebaseCallArg (delta : Int) (preserveWalk : Bool) (v : SpillVal) : SpillVal :=
  match preserveWalk, v with
  | true, .callerBox cl n .hdrSafe => if delta ≤ 0 then .callerBox cl n .hdrSafe else .unknown
  | true, v => if v.isWalk then v else rebaseSpillVal delta v
  | false, v => rebaseSpillVal delta v
def callEntryAffRels (callerEnv : SpillEnv) (calleeParams args : Array VReg) : List AffRel :=
  let ps := calleeParams.toList
  let as := args.toList
  if ps.Nodup then
    let pairs := ps.zip as
    let mapArg (r : VReg) : Option VReg :=
      match pairs.find? (·.2 == r) with
      | some (p, _) => some p
      | none => none
    callerEnv.affRels.flatMap fun rel => match rel with
      | .accSpan b o? rem pad =>
        match mapArg b, mapArg rem with
        | some b', some rem' =>
          match o? with
          | none =>
            let promoted := pairs.filterMap fun (pCur, aCur) =>
              match callerEnv.get aCur with
              | .const c => if c.toNat ≤ pad then some (.accSpan b' (some pCur) rem' (pad - c.toNat)) else none
              | _ => none
            .accSpan b' none rem' pad :: promoted
          | some o =>
            match mapArg o with
            | some o' => [.accSpan b' (some o') rem' pad]
            | none => []
        | _, _ => []
      | _ => []
  else []
def callEntryEnv (callerEnv : SpillEnv) (calleeParams args : Array VReg) (delta : Int)
    (preserveWalk : Bool := false) : SpillEnv :=
  let e := (calleeParams.toList.zip (args.toList.map fun r =>
    rebaseCallArg delta preserveWalk (callerEnv.get r))).foldl
    (fun (acc : SpillEnv) kv => acc.set kv.1 kv.2) ({ entries := [] } : SpillEnv)
  ⟨e.entries,
    if preserveWalk then callEntryAffRels callerEnv calleeParams args else [],
    if preserveWalk then rebaseStackSlots delta callerEnv.stackSlots else [],
    if preserveWalk then callEntryBoxSlots callerEnv calleeParams args delta else []⟩
/-- Caller-frame context `(spLo, spHi, ancSpills, allSpills)` for checking `callerBox` arguments. -/
abbrev BoxCallCtx := Int × Int × List (Int × Int) × List (Int × Int)
def stackPtrFitsCallerBox (spLo spHi : Int) (ancSpills allSpills written : List (Int × Int))
    (a b : SpillVal) : Bool :=
  match spillAddr a, b with
  | .stackPtr bl bh l h, .callerBox clean n z =>
      decide (0 < n ∧ bl ≤ l ∧ l ≤ h ∧ h + (n : Int) ≤ bh ∧ bh ≤ -4096 ∧
        0x200000000 ≤ spLo + 4096 + l ∧ spHi + 4096 + bh ≤ 2 ^ 64 ∧
        (!z.preservesHdr ∨ spHi + 4096 + bh ≤ 0x400000000)) &&
      ancSpills.all (fun iv => decide (h + 4096 + (n : Int) ≤ iv.1 ∨ iv.2 ≤ l + 4096)) &&
      (!clean || ivCoveredBy (l + 4096, h + 4096 + (n : Int)) written ||
        allSpills.all (fun iv => decide (h + 4096 + (n : Int) ≤ iv.1 ∨ iv.2 ≤ l + 4096)))
  | _, _ => false
def fitSomeAcc (maxAcc : Nat) : SpillVal → SpillVal → Bool
  | .inputPtr 8 8, .accWalk false (.someAcc false) => decide (0 < maxAcc)
  | .accWalk false (.fixed idx _ _), .accWalk false (.someAcc false) => decide (idx < maxAcc)
  | _, _ => false
def fitHdrSafeBox (acc0NonDup : Bool) (a b : SpillVal) : Bool :=
  match spillAddr a, b with
  | .inputPtr l h, .callerBox _ n .hdrSafe =>
      acc0NonDup && decide (0 < n) && isAcc0BodySpan l h n
  | _, _ => false
/-- A pointer into an `alloc` buffer as a box. The buffer is above the frames of 32 calls (offset `0x20000` of the
entry frame), and the `n` bytes are inside it. -/
def regionPtrFitsBox : SpillVal → SpillVal → Bool
  | .regionPtr bl bh l h, .callerBox _ n _ =>
      decide (0 < n ∧ 0x20000 ≤ bl ∧ bl ≤ l ∧ l ≤ h ∧ h + (n : Int) ≤ bh ∧ bh ≤ regionTop)
  | _, _ => false
def spillValLeCall (boxCtx? : Option BoxCallCtx) (written : List (Int × Int))
    (maxAcc : Nat := 0) (acc0NonDup : Bool := false) : SpillVal → SpillVal → Bool :=
  match boxCtx? with
  | none => fun a b => SpillVal.le a b || fitSomeAcc maxAcc a b || fitHdrSafeBox acc0NonDup a b
  | some (spLo, spHi, ancSpills, allSpills) =>
      fun a b => SpillVal.le a b || fitSomeAcc maxAcc a b || fitHdrSafeBox acc0NonDup a b ||
        stackPtrFitsCallerBox spLo spHi ancSpills allSpills written a b || regionPtrFitsBox a b
def callFixedIdxArg (maxAcc : Nat) (cv tv : SpillVal)
    (valLe : SpillVal → SpillVal → Bool := SpillVal.le) : Option (Option Nat) :=
  match tv with
  | .accWalk false .any =>
      match cv with
      | .inputPtr 8 8 => some (some 0)
      | .accWalk false (.fixed idx _ _) => some (some idx)
      | _ => none
  | .accWalk false .inBounds =>
      match cv with
      | .inputPtr 8 8 => if 0 < maxAcc then some (some 0) else none
      | .accWalk false (.fixed idx _ _) => if idx < maxAcc then some (some idx) else none
      | _ => none
  | .accWalk false .nonDup =>
      match cv with
      | .accWalk false (.fixed idx _ true) => if idx < maxAcc then some (some idx) else none
      | _ => none
  | .accIdx .down false false =>
      match cv with
      | .accCount | .accCountGe .. => some (some 0)
      | .accRem idx _ => some (some idx)
      | _ => none
  | .accIdx (.up base h) false false =>
      match cv with
      | .const c => if base + c.toNat ≤ maxAcc && c.toNat ≤ h then some (some (base + c.toNat)) else none
      | _ => none
  | _ => if tv.isWalkIdxFree && valLe cv tv then some none else none
def foldSingleOpt {α β : Type} [BEq β] (f : α → Option (Option β)) (xs : List α) : Option β :=
  match xs.foldl (fun acc x =>
    match acc with
    | none => none
    | some v? =>
      match f x with
      | none => none
      | some none => some v?
      | some (some v) =>
        match v? with
        | none => some (some v)
        | some v0 => if v0 == v then some (some v0) else none) (some none) with
  | some (some v) => some v
  | _ => none
def callFixedIdx? (callerEnv : SpillEnv) (summary : SpillCallSummary)
    (args : Array VReg) (delta : Int)
    (valLe : SpillVal → SpillVal → Bool := SpillVal.le) : Option Nat :=
  let ce := callEntryEnv callerEnv summary.calleeParams args delta true
  if !summary.calleeEntry.affRels.isEmpty ||
      !stackSlotsLe ce.stackSlots summary.calleeEntry.stackSlots ||
      !boxSlotsLe ce.boxSlots summary.calleeEntry.boxSlots then
    none
  else
    let maxAcc := callerEnv.maxAccCountGe
    foldSingleOpt (fun p => callFixedIdxArg maxAcc (ce.get p.1) (summary.calleeEntry.get p.1) valLe)
      summary.calleeEntry.entries
def callSomeAccArg (r : VReg) (cv tv : SpillVal)
    (valLe : SpillVal → SpillVal → Bool := SpillVal.le) : Option (Option VReg) :=
  match tv with
  | .accWalk false .any | .accWalk false .inBounds =>
      match cv with
      | .accWalk false (.someAcc _) => some (some r)
      | _ => none
  | .accWalk false .nonDup =>
      match cv with
      | .accWalk false (.someAcc true) => some (some r)
      | _ => none
  | _ => if tv.isWalkIdxFree && valLe cv tv then some none else none
def callSomeAccBind? (callerEnv : SpillEnv) (summary : SpillCallSummary)
    (args : Array VReg) (delta : Int)
    (valLe : SpillVal → SpillVal → Bool := SpillVal.le) : Option VReg :=
  let ce := callEntryEnv callerEnv summary.calleeParams args delta true
  if summary.fixesWalkIdx || !summary.calleeEntry.affRels.isEmpty ||
      !stackSlotsLe ce.stackSlots summary.calleeEntry.stackSlots ||
      !boxSlotsLe ce.boxSlots summary.calleeEntry.boxSlots then
    none
  else
    foldSingleOpt (fun p => callSomeAccArg p.1 (ce.get p.1) (summary.calleeEntry.get p.1) valLe)
      summary.calleeEntry.entries
def callSiteRetVal (useWalk : Bool) (callerEnv : SpillEnv) (summary : SpillCallSummary)
    (args : Array VReg) (retDelta : Int)
    (valLe : SpillVal → SpillVal → Bool := SpillVal.le) : SpillVal :=
  if useWalk then
    if summary.fixesWalkIdx then
      match callFixedIdx? callerEnv summary args (-retDelta) valLe with
      | some idx =>
          if summary.calleeRetVal == .accWalk true .any then
            .accWalk false (.fixed (idx + 1) callerEnv.minIx)
          else .unknown
      | none => callRetVal true retDelta summary.calleeRetVal
    else callRetVal true retDelta summary.calleeRetVal
  else callRetVal false retDelta summary.calleeRetVal

/-- A full account that the callee found is, for the caller, some full account: the callee's walk index is not the
    caller's. It only weakens what the callee's summary says: what a caller gets without testing the first word is still
    the join over all returns, and the join over the returns whose first word may be 0 applies on that branch only. -/
def anyAccount : SpillVal → SpillVal
  | .accWalk false .nonDup => .accWalk false (.someAcc true)
  | v => v

theorem anyAccount_models {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {v : SpillVal} {b : UInt64}
    (h : v.ModelsWalk ws k sp frameLo b) : (anyAccount v).ModelsWalk ws k sp frameLo b := by
  unfold anyAccount
  split
  · simp only [SpillVal.ModelsWalk, WalkKind.Satisfies] at h ⊢
    obtain ⟨⟨hk, full⟩, eq⟩ := h
    exact ⟨k, hk, fun _ => full, eq⟩
  · exact h

/-- What the caller knows about the second result of a `callTagWord`. -/
def callSiteWordVal (useWalk : Bool) (v : SpillVal) (retDelta : Int) : SpillVal :=
  let v := if useWalk then anyAccount v else v
  if v.isWalkIdxFree then callRetVal useWalk retDelta v else .unknown
def checkSpillCallSummary (callerSp calleeSp : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerWritten : List (Int × Int) := []) (useWalk : Bool := false)
    (boxCtx? : Option BoxCallCtx := none) : Bool :=
  let maxAcc := if useWalk then callerEnv.maxAccCountGe else 0
  let acc0Nd := useWalk && callerEnv.hasAcc0NonDup
  let valLe := spillValLeCall boxCtx? callerWritten maxAcc acc0Nd
  let rv := callSiteRetVal useWalk callerEnv summary args (calleeSp - callerSp) valLe
  let afterRet0 := match dst? with | some d => callerEnv.set d rv | none => callerEnv
  let afterRet := if useWalk then ⟨afterRet0.entries, afterRet0.affRels, [], []⟩ else afterRet0
  let ce := callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSp) useWalk
  let entryOk := ce.leWith valLe summary.calleeEntry ||
    (useWalk && ((callFixedIdx? callerEnv summary args (callerSp - calleeSp) valLe).isSome ||
      (callSomeAccBind? callerEnv summary args (callerSp - calleeSp) valLe).isSome))
  let initOk := summary.calleeInit.all fun iv =>
    decide (iv.2 ≤ -(calleeSp - callerSp)) &&
    ivCoveredBy (iv.1 + (calleeSp - callerSp), iv.2 + (calleeSp - callerSp)) callerWritten
  summary.calleeParams.size == args.size &&
  entryOk &&
  initOk && afterRet.le postEnv
def enterCallState (callerSt : IRState) (calleeParams args : Array VReg) (calleeSp : UInt64) : IRState :=
  bindParallelVals { callerSt with vregs := fun _ => 0, stackPtr := calleeSp }
    (calleeParams.toList.zip (args.toList.map callerSt.vregs))
def returnToCallerState (callerSt : IRState) (dst? : Option VReg) (retVal : UInt64)
    (retMem : UInt64 → UInt8) : IRState :=
  let st1 := callerSt.setMem retMem
  match dst? with | some d => st1.setVReg d retVal | none => st1
theorem ivCoveredBy_sound {D : UInt64 → Prop} {sp : UInt64} {x : Int × Int} {ws : List (Int × Int)}
    (hMod : SpillWrittenModels D sp ws) (hCov : ivCoveredBy x ws = true) :
    ∀ a : UInt64, (sp.toNat : Int) + x.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < (sp.toNat : Int) + x.2 → ¬ D a := by
  intro a hLo hHi
  simp only [ivCoveredBy, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hCov
  rcases hCov with hEmpty | ⟨y, hyMem, hyLo, hyHi⟩
  · omega
  · exact hMod y hyMem a (by omega) (by omega)
theorem writtenLe_sound {D : UInt64 → Prop} {sp : UInt64} {a b : List (Int × Int)}
    (hLe : writtenLe a b = true) (hMod : SpillWrittenModels D sp a) : SpillWrittenModels D sp b := by
  intro x hx
  exact ivCoveredBy_sound hMod (List.all_eq_true.mp hLe x hx)
theorem writtenInsert_sound {D : UInt64 → Prop} {sp : UInt64} {iv : Int × Int} {ws : List (Int × Int)}
    (hIv : ∀ a : UInt64, (sp.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < (sp.toNat : Int) + iv.2 → ¬ D a)
    (hWs : SpillWrittenModels D sp ws) : SpillWrittenModels D sp (writtenInsert iv ws) := by
  induction ws generalizing iv with
  | nil =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact hIv
  | cons h t ih =>
    simp only [writtenInsert]
    split
    · rename_i hOv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOv
      apply ih _ (fun x hx => hWs x (List.mem_cons_of_mem h hx))
      intro a hLo hHi hD
      by_cases hInH : (sp.toNat : Int) + h.1 ≤ (a.toNat : Int) ∧ (a.toNat : Int) < (sp.toNat : Int) + h.2
      · exact hWs h (List.mem_cons_self ..) a hInH.1 hInH.2 hD
      · exact hIv a (by omega) (by omega) hD
    · intro x hx
      cases hx with
      | head => exact hWs h (List.mem_cons_self ..)
      | tail _ hMem => exact ih hIv (fun y hy => hWs y (List.mem_cons_of_mem h hy)) x hMem
theorem spillWrittenModels_mono {D D' : UInt64 → Prop} {sp : UInt64} {w : List (Int × Int)}
    (hSub : ∀ a, D' a → D a) (hMod : SpillWrittenModels D sp w) : SpillWrittenModels D' sp w :=
  fun iv hMem a hLo hHi hD => hMod iv hMem a hLo hHi (hSub a hD)
private theorem writtenInsertVal_sound {D D' : UInt64 → Prop} {spLo spHi sp frameLo : Int}
    {addr : UInt64} {n : Nat} {pv : SpillVal} {ir : IRState} {w : List (Int × Int)}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp)
    (hSub : ∀ a, D' a → D a) (hMod : pv.Models sp frameLo addr)
    (hClean : 0 < addr.toNat → addr.toNat + n ≤ 2 ^ 64 →
      ∀ a : UInt64, addr.toNat ≤ a.toNat → a.toNat < addr.toNat + n → ¬ D' a)
    (hW : SpillWrittenModels D ir.stackPtr w) :
    SpillWrittenModels D' ir.stackPtr (writtenInsertVal spLo spHi pv n w) := by
  have hW' := spillWrittenModels_mono hSub hW
  dsimp only [writtenInsertVal]
  split
  · rename_i bl bh l h hEq
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      obtain ⟨⟨⟨rfl, hn⟩, hSpLo⟩, hSpHi⟩ := hCond
      unfold SpillVal.Models at hMod
      rw [hEq] at hMod
      apply writtenInsert_sound _ hW'
      intro a hALo hAHi
      exact hClean (by omega) (by omega) a (by omega) (by omega)
    · exact hW'
  · exact hW'
private theorem storeSpan_writtenInsert {D : UInt64 → Prop} {spLo spHi sp frameLo : Int}
    {addr : UInt64} {sz : MemSize} {v : SpillVal} {ir : IRState} {w : List (Int × Int)}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp)
    (hMod : v.Models sp frameLo addr)
    (hW : SpillWrittenModels D ir.stackPtr w) :
    SpillWrittenModels
      (fun a => D a ∧ ¬ (∃ k < ProgramRefinement.memSizeNat sz, a = addr + UInt64.ofNat k))
      ir.stackPtr (writtenInsertVal spLo spHi v (rodataStride sz) w) := by
  have hSz : ProgramRefinement.memSizeNat sz = rodataStride sz := by
    cases sz
    all_goals rfl
  refine writtenInsertVal_sound hLo hHi hSp (fun _ => And.left) hMod (fun _ hNW a haLo haHi hPair => ?_) hW
  have hK : (a.toNat - (addr.toNat : Int)).toNat < ProgramRefinement.memSizeNat sz := by omega
  apply hPair.2 ⟨_, hK, UInt64.toNat_inj.mp ?_⟩
  rw [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega
/-- Statement transfer updates `written` cleanly for stores while preserving prior clean spans. -/
theorem writtenAfterStmt_sound (D : UInt64 → Prop) (sp spLo spHi frameLo : Int) (sa : Nat)
    (env : SpillEnv) (w : List (Int × Int)) (s : Stmt) (ir ir' : IRState)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir)
    (hW : SpillWrittenModels D ir.stackPtr w) (hEval : evalIRStmt s ir = some ir') :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir s) ir'.stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w s) := by
  have hSp := ProgramBlockRefinement.evalIRStmt_sp s ir ir' hEval
  rw [hSp]
  cases s with
  | store sz b o _ | storeImm sz b o _ =>
    exact storeSpan_writtenInsert hLo hHi hEnv.1
      (spillShiftAddrRange_sound sp spLo spHi frameLo (env.get b) (ir.vregs b) o hLo hHi (hEnv.2 b)) hW
  | storeStack sz o _ | storeStackImm sz o _ =>
    exact storeSpan_writtenInsert hLo hHi hEnv.1
      (spillFrameSlotRange_sound sp spLo spHi frameLo sa o ir hLo hHi hEnv.1) hW
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ => simp [evalIRStmt] at hEval
  | _ => exact hW
theorem spillBoxWrittenModels_mono {params : Array VReg} {D D' : UInt64 → Prop} {vregs : VReg → UInt64}
    {bw : List BoxWrite} (hSub : ∀ a, D' a → D a) (hMod : SpillBoxWrittenModels params D vregs bw) :
    SpillBoxWrittenModels params D' vregs bw := by
  intro e he
  obtain ⟨p, hp, hClean⟩ := hMod e he
  exact ⟨p, hp, fun a hLo hHi hD => hClean a hLo hHi (hSub a hD)⟩
theorem boxWrittenLe_sound {params : Array VReg} {D : UInt64 → Prop} {vregs : VReg → UInt64}
    {a b : List BoxWrite} (hLe : boxWrittenLe a b = true)
    (hParams : ∀ e ∈ b, ∃ p, params[e.1]? = some p)
    (hMod : SpillBoxWrittenModels params D vregs a) : SpillBoxWrittenModels params D vregs b := by
  intro x hx
  have hCov := List.all_eq_true.mp hLe x hx
  simp only [boxIvCoveredBy, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hCov
  rcases hCov with hEmpty | ⟨y, hyMem, hyIdx, hyLo, hyHi⟩
  · obtain ⟨p, hp⟩ := hParams x hx
    exact ⟨p, hp, fun _ hLo hHi => by omega⟩
  · obtain ⟨p, hp, hClean⟩ := hMod y hyMem
    rw [hyIdx] at hp
    exact ⟨p, hp, fun a hLo hHi => hClean a (by omega) (by omega)⟩
theorem boxWrittenInsert_sound {params : Array VReg} {D : UInt64 → Prop} {vregs : VReg → UInt64}
    {e : BoxWrite} {ws : List BoxWrite} {p : VReg}
    (hp : params[e.1]? = some p)
    (hIv : ∀ a : UInt64, ((vregs p).toNat : Int) + e.2.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < ((vregs p).toNat : Int) + e.2.2 → ¬ D a)
    (hWs : SpillBoxWrittenModels params D vregs ws) :
    SpillBoxWrittenModels params D vregs (boxWrittenInsert e ws) := by
  induction ws generalizing e with
  | nil =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨p, hp, hIv⟩
  | cons h t ih =>
    simp only [boxWrittenInsert]
    split
    · rename_i hOv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOv
      obtain ⟨⟨hEqIdx, h1⟩, h2⟩ := hOv
      obtain ⟨ph, hph, hCleanH⟩ := hWs h (List.mem_cons_self ..)
      rw [hEqIdx] at hph
      have hpeq : ph = p := Option.some.inj (hph.symm.trans hp)
      subst hpeq
      refine ih (e := (h.1, min h.2.1 e.2.1, max h.2.2 e.2.2)) (by rwa [hEqIdx]) ?_
        (fun x hx => hWs x (List.mem_cons_of_mem h hx))
      intro a hLo hHi hD
      dsimp only at hLo hHi
      by_cases hInH : ((vregs ph).toNat : Int) + h.2.1 ≤ (a.toNat : Int) ∧
          (a.toNat : Int) < ((vregs ph).toNat : Int) + h.2.2
      · exact hCleanH a hInH.1 hInH.2 hD
      · exact hIv a (by omega) (by omega) hD
    · intro x hx
      cases hx with
      | head => exact hWs h (List.mem_cons_self ..)
      | tail _ hMem => exact ih hp hIv (fun y hy => hWs y (List.mem_cons_of_mem h hy)) x hMem
theorem findParamIdx_sound {params : Array VReg} {r : VReg} {idx : Nat}
    (hF : findParamIdx params r = some idx) : params[idx]? = some r := by
  have hP := List.find?_some hF
  simpa only [beq_iff_eq] using hP
theorem boxWrittenAfterStmt_sound (params : Array VReg) (entryEnv : SpillEnv) (pres : VReg → Bool)
    (D : UInt64 → Prop) (sp frameLo : Int) (bw : List BoxWrite) (s : Stmt) (ir ir' : IRState)
    (hPres : ∀ r, pres r = true → r ∉ s.defRegs ∧
      ∀ cl n ba, entryEnv.get r = .callerBox cl n ba →
        (SpillVal.callerBox cl n ba).Models sp frameLo (ir.vregs r))
    (hBW : SpillBoxWrittenModels params D ir.vregs bw)
    (hBWPres : ∀ e ∈ bw, ∃ p, params[e.1]? = some p ∧ pres p = true)
    (hEval : evalIRStmt s ir = some ir') :
    SpillBoxWrittenModels params (ProgramRefinement.stmtNextDirty D ir s) ir'.vregs
      (boxWrittenAfterStmt params entryEnv pres bw s) := by
  have hVreg : ∀ r, pres r = true → ir'.vregs r = ir.vregs r := fun r hr =>
    evalIRStmt_vreg_of_defReg_ne s ir ir' r (hPres r hr).1 hEval
  have hBW' : SpillBoxWrittenModels params D ir'.vregs bw := by
    intro e he
    obtain ⟨p, hp, hClean⟩ := hBW e he
    obtain ⟨p', hp', hpr⟩ := hBWPres e he
    have hpeq : p' = p := Option.some.inj (hp'.symm.trans hp)
    subst hpeq
    exact ⟨p', hp, by simpa only [hVreg p' hpr] using hClean⟩
  cases s with
  | store sz b o _ | storeImm sz b o _ =>
    have hSz : ProgramRefinement.memSizeNat sz = rodataStride sz := by
      cases sz
      all_goals rfl
    have hSzPos : 0 < rodataStride sz := by
      cases sz
      all_goals decide
    dsimp only [boxWrittenAfterStmt]
    split
    · rename_i hPrB
      split
      · rename_i idx cl n ba hFind hGet
        split
        · rename_i hBd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hBd
          have hPIdx := findParamIdx_sound hFind
          have hMod := (hPres b hPrB).2 cl n ba hGet
          have hModB : 0x200000000 ≤ ((ir.vregs b).toNat : Int) ∧
              ((ir.vregs b).toNat : Int) + (n : Int) ≤ 2 ^ 64 := by
            unfold SpillVal.Models at hMod
            exact ⟨hMod.1, hMod.2.1⟩
          have hAddrNat : ((ir.vregs b + signExt16 o).toNat : Int) =
              ((ir.vregs b).toNat : Int) + o.toInt :=
            toNat_add_signExt16 (ir.vregs b) o (by omega) (by omega)
          refine boxWrittenInsert_sound hPIdx (fun a hLo hHi hPair => ?_)
            (spillBoxWrittenModels_mono (fun _ => And.left) hBW')
          dsimp only at hLo hHi
          rw [hVreg b hPrB] at hLo hHi
          have hK : (a.toNat - (ir.vregs b + signExt16 o).toNat) <
              ProgramRefinement.memSizeNat sz := by omega
          apply hPair.2 ⟨_, hK, UInt64.toNat_inj.mp ?_⟩
          rw [UInt64.toNat_add, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        · exact spillBoxWrittenModels_mono (fun _ => And.left) hBW'
      · exact spillBoxWrittenModels_mono (fun _ => And.left) hBW'
    · exact spillBoxWrittenModels_mono (fun _ => And.left) hBW'
  | storeStack _ _ _ | storeStackImm _ _ _ =>
    exact spillBoxWrittenModels_mono (fun _ => And.left) hBW'
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ => simp [evalIRStmt] at hEval
  | _ => exact hBW'
theorem writtenInsertList_sound {D : UInt64 → Prop} {sp : UInt64} {ivs w : List (Int × Int)}
    (hW : SpillWrittenModels D sp w) :
    SpillWrittenModels (fun a => D a ∧ ∀ z ∈ ivs, ¬ ((sp.toNat : Int) + z.1 ≤ (a.toNat : Int) ∧
      (a.toNat : Int) < (sp.toNat : Int) + z.2)) sp (writtenInsertList ivs w) := by
  induction ivs generalizing D w with
  | nil => exact spillWrittenModels_mono (fun _ h => h.1) hW
  | cons iv rest ih =>
    simp only [writtenInsertList, List.foldl_cons]
    refine spillWrittenModels_mono (fun a h => ?_) (ih (writtenInsert_sound
      (D := fun a => D a ∧ ¬ ((sp.toNat : Int) + iv.1 ≤ (a.toNat : Int) ∧
        (a.toNat : Int) < (sp.toNat : Int) + iv.2))
      (fun a hLo hHi hBad => hBad.2 ⟨hLo, hHi⟩)
      (spillWrittenModels_mono (fun _ h => h.1) hW)))
    exact ⟨⟨h.1, h.2 iv (List.mem_cons_self ..)⟩, fun z hz => h.2 z (List.mem_cons_of_mem iv hz)⟩
theorem instBoxWrites_mem_elim {spLo spHi : Int} {env : SpillEnv} {args : Array VReg}
    {dst? : Option VReg} {bws : List BoxWrite} {z : Int × Int}
    (hz : z ∈ instBoxWrites spLo spHi env args dst? bws) :
    ∃ e ∈ bws, ∃ r bl bh l, args[e.1]? = some r ∧ dst?.any (· == r) = false ∧
      env.get r = .stackPtr bl bh l l ∧ 0 ≤ e.2.1 ∧ e.2.1 < e.2.2 ∧ l + e.2.2 ≤ 0 ∧
      0 < spLo + l + e.2.1 ∧ spHi + l + e.2.2 ≤ 2 ^ 64 ∧ z = (l + e.2.1, l + e.2.2) := by
  simp only [instBoxWrites, List.mem_filterMap] at hz
  obtain ⟨⟨idx, lo, hi⟩, he, hSome⟩ := hz
  dsimp only at hSome
  cases hArg : args[idx]? with
  | none =>
    rw [hArg] at hSome
    cases hSome
  | some r =>
    rw [hArg] at hSome
    cases hDst : dst?.any (· == r) with
    | true => simp [hDst] at hSome
    | false =>
      simp only [hDst, Bool.false_eq_true, ↓reduceIte] at hSome
      cases hEnv : env.get r with
      | stackPtr bl bh l h =>
        rw [hEnv] at hSome
        dsimp only at hSome
        split at hSome
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hCond
          cases hSome
          exact ⟨(idx, lo, hi), he, r, bl, bh, l, hArg, hDst, hEnv, h1, h2, h3, h4, h5, rfl⟩
        · cases hSome
      | _ =>
        rw [hEnv] at hSome
        cases hSome
theorem instBoxWrites_env_eq {spLo spHi : Int} {e1 e2 : SpillEnv} {args : Array VReg}
    {dst? : Option VReg} {bws : List BoxWrite}
    (hEq : ∀ r, dst?.any (· == r) = false → e1.get r = e2.get r) :
    instBoxWrites spLo spHi e1 args dst? bws = instBoxWrites spLo spHi e2 args dst? bws := by
  unfold instBoxWrites
  congr 1
  funext x
  rcases x with ⟨idx, lo, hi⟩
  dsimp only
  cases args[idx]? with
  | none => rfl
  | some r =>
    cases hDst : dst?.any (· == r) with
    | true => simp [hDst]
    | false => simp [hDst, hEq r hDst]
private theorem evalCallArg_idx (ir : IRState) (env : SpillEnv) (sp frameLo : Int)
    (hEnv : SpillEnvModels sp frameLo env ir) (args : Array VReg) (i : Nat) :
    ((args[i]?.map env.get).getD .unknown).Models sp frameLo
      (if h : i < args.size then ir.vregs args[i] else 0) := by
  by_cases hi : i < args.size
  · simp [hi, hEnv.2]
  · simp [hi, SpillVal.Models, spillAddr]
private theorem sysvar_ptr_good {p : UInt64} (hPos : 0 < p.toNat)
    (hNoAbort : p.toNat ≥ ACC_MEM_LO.toNat ∨ p.toNat % 8 ≠ 0 → False) :
    p ≠ 0 ∧ p.toNat < 0x400000000 ∧ p.toNat % 8 = 0 := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, UInt64.toNat_zero] at hPos
    exact absurd hPos (Nat.not_lt_zero _)
  · exact Classical.byContradiction fun hNot => hNoAbort (by
      rw [hAcc]
      omega)
/-- Successful syscalls mark their unconditionally overwritten stack output spans clean. -/
theorem writtenAfterSyscall_sound (D : UInt64 → Prop) (sp spLo spHi frameLo : Int)
    (sa : Nat) (env : SpillEnv) (w : List (Int × Int)) (dst? : Option VReg) (sym : String)
    (args : Array VReg) (ir : IRState) (rv : UInt64) (mem' : UInt64 → UInt8) (md env' : CompileProofs.SvmMeta)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir)
    (hW : SpillWrittenModels D ir.stackPtr w)
    (hSys : CompileProofs.solanaSyscallSem.call sym (ProgramRefinement.evalCallArgs ir args) ir.mem md =
      some (rv, mem', env')) :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir (.syscall dst? sym args))
      (match dst? with | some d => (ir.setMem mem').setVReg d rv | none => ir.setMem mem').stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w (.syscall dst? sym args)) := by
  have hSpRet :
      (match dst? with | some d => (ir.setMem mem').setVReg d rv | none => ir.setMem mem').stackPtr = ir.stackPtr := by
    cases dst?
    all_goals rfl
  rw [hSpRet]
  have hSub : ∀ a, ProgramRefinement.stmtNextDirty D ir (.syscall dst? sym args) a → D a :=
    fun _ => ProgramRefinement.stmtNextDirty_sub D ir _
  dsimp only [writtenAfterStmt, syscallWriteSpans]
  by_cases hMem : sym = "sol_memset_" ∨ sym = "sol_memcpy_"
  · have hCond : (sym == "sol_memset_" || sym == "sol_memcpy_") = true := by
      rcases hMem with rfl | rfl
      all_goals rfl
    simp only [hCond, ↓reduceIte]
    cases hA2 : (args[2]?.map env.get).getD .unknown with
    | const len =>
      simp only [List.foldl_cons, List.foldl_nil]
      refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
        (fun _ hNW a haLo haHi hD => ?_) hW
      have hLenEq : (ProgramRefinement.evalCallArgs ir args).2.2.1 = len := by
        have hM2 := evalCallArg_idx ir env sp frameLo hEnv args 2
        rw [hA2] at hM2
        exact hM2
      have hArg2 : (if h : 2 < args.size then ir.vregs args[2] else 0) = len := by
        simpa only [ProgramRefinement.evalCallArgs] using hLenEq
      have haLt := a.toNat_lt
      rcases hMem with rfl | rfl
      · apply hD.2
        simp only [ProgramRefinement.syscallCleared, ProgramRefinement.evalCallArgs, hArg2]
        refine ⟨a.toNat - (if h : 0 < args.size then ir.vregs args[0] else 0).toNat, by omega,
          UInt64.toNat_inj.mp ?_⟩
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · apply hD.2
        simp only [ProgramRefinement.syscallCleared, hLenEq]
        have hNonOv : (ProgramRefinement.evalCallArgs ir args).1.toNat + len.toNat ≤
            (ProgramRefinement.evalCallArgs ir args).2.1.toNat ∨
            (ProgramRefinement.evalCallArgs ir args).2.1.toNat + len.toNat ≤
            (ProgramRefinement.evalCallArgs ir args).1.toNat :=
          Classical.byContradiction fun hOv => by
            by_cases hLen0 : len = 0
            · subst hLen0
              apply hOv
              simp only [UInt64.toNat_zero, Nat.add_zero]
              exact Nat.le_total _ _
            · have hPQ : (decide ((ProgramRefinement.evalCallArgs ir args).1.toNat + len.toNat ≤
                  (ProgramRefinement.evalCallArgs ir args).2.1.toNat) ||
                  decide ((ProgramRefinement.evalCallArgs ir args).2.1.toNat + len.toNat ≤
                  (ProgramRefinement.evalCallArgs ir args).1.toNat)) = false := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                exact ⟨fun h => hOv (Or.inl h), fun h => hOv (Or.inr h)⟩
              simp only [CompileProofs.solanaSyscallSem, sysMemcpy_eq_loop, hLenEq, bne_iff_ne.mpr hLen0,
                hPQ, Bool.not_false, Bool.and_true, ↓reduceIte] at hSys
              cases hSys
        simp only [ProgramRefinement.evalCallArgs] at hNonOv ⊢
        exact ⟨hNonOv, hNW, haLo, haHi⟩
    | _ => exact spillWrittenModels_mono hSub hW
  · have hCond1 : (sym == "sol_memset_" || sym == "sol_memcpy_") = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => hMem (Or.inl h), fun h => hMem (Or.inr h)⟩
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte]
    by_cases hCmp : sym = "sol_memcmp_"
    · subst hCmp
      simp only [show ("sol_memcmp_" == "sol_memcmp_") = true from rfl, ↓reduceIte,
        List.foldl_cons, List.foldl_nil]
      refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 3)
        (fun _ _ a haLo haHi hD => ?_) hW
      have hMod4 : (ProgramRefinement.evalCallArgs ir args).2.2.2.1.toNat % 4 = 0 :=
        Classical.byContradiction fun hBad => by
          simp only [CompileProofs.solanaSyscallSem, sysMemcmp_unaligned_aborts _ _ _ _ _ hBad] at hSys
          cases hSys
      simp only [ProgramRefinement.evalCallArgs] at hMod4
      exact hD.2 ⟨hMod4, haLo, haHi⟩
    · have hCond2 : (sym == "sol_memcmp_") = false := beq_false_of_ne hCmp
      simp only [hCond2, Bool.false_eq_true, ↓reduceIte]
      by_cases hHash : sym = "sol_sha256" ∨ sym = "sol_keccak256" ∨ sym = "sol_blake3"
      · have hCond3 : (sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3") = true := by
          rcases hHash with rfl | rfl | rfl
          all_goals rfl
        simp only [hCond3, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 2)
          (fun _ _ a haLo haHi hD => ?_) hW
        have hSha : ((ProgramRefinement.evalCallArgs ir args).2.2.1 == 0 ||
            ((ProgramRefinement.evalCallArgs ir args).2.1 != 0 &&
              ((ProgramRefinement.evalCallArgs ir args).1 == 0 ||
               (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 != 0)) ||
            (ProgramRefinement.evalCallArgs ir args).2.1 > 20000) = false := by
          by_cases hC : ((ProgramRefinement.evalCallArgs ir args).2.2.1 == 0 ||
              ((ProgramRefinement.evalCallArgs ir args).2.1 != 0 &&
                ((ProgramRefinement.evalCallArgs ir args).1 == 0 ||
                 (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 != 0)) ||
              (ProgramRefinement.evalCallArgs ir args).2.1 > 20000) = true
          · rcases hHash with rfl | rfl | rfl
            all_goals (simp only [CompileProofs.solanaSyscallSem, sysSha256, sysKeccak256, sysBlake3,
                hC] at hSys; cases hSys)
          · simp only [Bool.not_eq_true] at hC
            exact hC
        simp only [ProgramRefinement.evalCallArgs] at hSha
        rcases hHash with rfl | rfl | rfl
        all_goals exact hD.2 ⟨hSha, haLo, haHi⟩
      · have hCond3 : (sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3") = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨fun h => hHash (Or.inl h), fun h => hHash (Or.inr (Or.inl h))⟩,
            fun h => hHash (Or.inr (Or.inr h))⟩
        simp only [hCond3, Bool.false_eq_true, ↓reduceIte]
        by_cases hClk : sym = "sol_get_clock_sysvar"
        · subst hClk
          simp only [show ("sol_get_clock_sysvar" == "sol_get_clock_sysvar") = true from rfl, ↓reduceIte,
            List.foldl_cons, List.foldl_nil]
          refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
            (fun hPos _ a haLo haHi hD => ?_) hW
          have hGood := sysvar_ptr_good hPos fun hBad => by
            have hBad' : (ProgramRefinement.evalCallArgs ir args).1.toNat ≥ ACC_MEM_LO.toNat ∨
                (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 ≠ 0 := hBad
            simp only [CompileProofs.solanaSyscallSem, sysGetClock_abort _ _ hBad'] at hSys
            cases hSys
          exact hD.2 ⟨hGood.1, hGood.2.1, hGood.2.2, haLo, haHi⟩
        · have hCond4 : (sym == "sol_get_clock_sysvar") = false := beq_false_of_ne hClk
          simp only [hCond4, Bool.false_eq_true, ↓reduceIte]
          by_cases hRent : sym = "sol_get_rent_sysvar"
          · subst hRent
            simp only [show ("sol_get_rent_sysvar" == "sol_get_rent_sysvar") = true from rfl, ↓reduceIte,
              List.foldl_cons, List.foldl_nil]
            refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
              (fun hPos _ a haLo haHi hD => ?_) hW
            have hGood := sysvar_ptr_good hPos fun hBad => by
              have hBad' : (ProgramRefinement.evalCallArgs ir args).1.toNat ≥ ACC_MEM_LO.toNat ∨
                  (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 ≠ 0 := hBad
              simp only [CompileProofs.solanaSyscallSem, sysGetRent_abort _ _ hBad'] at hSys
              cases hSys
            exact hD.2 ⟨hGood.1, hGood.2.1, hGood.2.2, haLo, haHi⟩
          · have hCond5 : (sym == "sol_get_rent_sysvar") = false := beq_false_of_ne hRent
            simp only [hCond5, Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
            exact spillWrittenModels_mono hSub hW
theorem writtenAfterSyscall_sound_walk (D : UInt64 → Prop) (sp spLo spHi frameLo : Int)
    (sa : Nat) (env : SpillEnv) (w : List (Int × Int)) (dst? : Option VReg) (sym : String)
    (args : Array VReg) (ir : IRState) (rv : UInt64) (mem' : UInt64 → UInt8) (md env' : CompileProofs.SvmMeta)
    (walk? : Option SpillWalkSpec) (accClean : Bool)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir walk? accClean)
    (hW : SpillWrittenModels D ir.stackPtr w)
    (hSys : CompileProofs.solanaSyscallSem.call sym (ProgramRefinement.evalCallArgs ir args) ir.mem md =
      some (rv, mem', env')) :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir (.syscall dst? sym args))
      (match dst? with | some d => (ir.setMem mem').setVReg d rv | none => ir.setMem mem').stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w (.syscall dst? sym args)) := by
  cases walk? with
  | none =>
    exact writtenAfterSyscall_sound D sp spLo spHi frameLo sa env w dst? sym args ir rv mem' md env'
      hLo hHi hEnv hW hSys
  | some ws =>
    obtain ⟨hSp, _, _, k, _, _, hRegs⟩ := hEnv
    have hScrub : SpillEnvModels sp frameLo env.scrubWalk ir := ⟨hSp, fun r => by
      rw [SpillEnv.scrubWalk_get]
      cases hW : (env.get r).isWalk
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact models_of_modelsWalk_not_walk hW (hRegs r)
      · simp only [↓reduceIte]
        exact trivial⟩
    have hEqVal : ∀ pv n acc,
        writtenInsertVal spLo spHi (if pv.isWalk then .unknown else pv) n acc =
          writtenInsertVal spLo spHi pv n acc := fun pv n acc => by
      cases pv
      case callerBox _ _ z =>
        cases z
        all_goals rfl
      all_goals try rfl
      all_goals simp [SpillVal.isWalk, SpillVal.isWalkStep, writtenInsertVal, spillAddr]
    have hWriteEq : writtenAfterStmt spLo spHi frameLo sa env w (.syscall dst? sym args) =
        writtenAfterStmt spLo spHi frameLo sa env.scrubWalk w (.syscall dst? sym args) := by
      dsimp only [writtenAfterStmt, syscallWriteSpans]
      have hArg : ∀ i : Nat,
          ((args[i]?.map env.scrubWalk.get).getD .unknown) =
            if ((args[i]?.map env.get).getD .unknown).isWalk then .unknown
            else (args[i]?.map env.get).getD .unknown := fun i => by
        cases hA : args[i]?
        · rfl
        · simp [SpillEnv.scrubWalk_get]
      by_cases hMem : (sym == "sol_memset_" || sym == "sol_memcpy_") = true
      · simp only [hMem, ↓reduceIte, hArg 2]
        cases (args[2]?.map env.get).getD .unknown with
        | const v =>
          have hNW : (SpillVal.const v).isWalk = false := rfl
          simp only [hNW, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 0, hEqVal]
        | callerBox _ _ z =>
          cases z
          all_goals rfl
        | _ => simp [SpillVal.isWalk, SpillVal.isWalkStep]
      · simp only [hMem, Bool.false_eq_true, ↓reduceIte]
        by_cases hCmp : (sym == "sol_memcmp_") = true
        · simp only [hCmp, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 3, hEqVal]
        · simp only [hCmp, Bool.false_eq_true, ↓reduceIte]
          by_cases hHash : (sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3") = true
          · simp only [hHash, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 2, hEqVal]
          · simp only [hHash, Bool.false_eq_true, ↓reduceIte]
            by_cases hClk : (sym == "sol_get_clock_sysvar") = true
            · simp only [hClk, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 0, hEqVal]
            · simp only [hClk, Bool.false_eq_true, ↓reduceIte]
              by_cases hRent : (sym == "sol_get_rent_sysvar") = true
              · simp only [hRent, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 0, hEqVal]
              · simp only [hRent, Bool.false_eq_true, ↓reduceIte]
    rw [hWriteEq]
    exact writtenAfterSyscall_sound D sp spLo spHi frameLo sa env.scrubWalk w dst? sym args ir rv mem' md env'
      hLo hHi hScrub hW hSys
private theorem writeU8_mem_above_acc (s : SvmState) (ptr a : UInt64) (b : UInt8)
    (hPtr : ptr.toNat + 1 ≤ ACC_MEM_LO.toNat) (ha : ACC_MEM_LO.toNat ≤ a.toNat) :
    (s.writeU8 ptr b).mem a = s.mem a := by
  have hNe : a ≠ ptr := by
    intro hEq
    subst hEq
    omega
  simp [SvmState.writeU8, hNe]
private theorem writeU64_mem_above_acc (s : SvmState) (ptr a v : UInt64)
    (hPtr : ptr.toNat + 8 ≤ ACC_MEM_LO.toNat) (ha : ACC_MEM_LO.toNat ≤ a.toNat) :
    (s.writeU64 ptr v).mem a = s.mem a := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hP8 : ptr ≤ (0xFFFFFFFFFFFFFFF7 : UInt64) := UInt64.le_iff_toNat_le.mpr (by
    have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
    omega)
  have hGe : ptr + 8 ≤ a := UInt64.le_iff_toNat_le.mpr (by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
    omega)
  exact SvmState.mem_writeU64_outside s ptr a v hP8 (Or.inr hGe)
private theorem writeBytes_mem_above_acc (s : SvmState) (ptr a : UInt64) (bs : List UInt8)
    (hPtr : ptr.toNat + bs.length ≤ ACC_MEM_LO.toNat) (ha : ACC_MEM_LO.toNat ≤ a.toNat) :
    (s.writeBytes ptr bs).mem a = s.mem a := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  exact SvmState.writeBytes_mem_outside s ptr bs a (by omega) (Or.inr (by omega))
private theorem spillPtrBelowAccLo_walk_bounds {ws : SpillWalkSpec} {k : Nat} {sp spHi frameLo : Int}
    {p : SpillVal} {addr : UInt64} {n : Nat}
    (hn : 0 < n) (hHi : sp ≤ spHi) (hMod : p.ModelsWalk ws k sp frameLo addr)
    (hSafe : spillPtrBelowAccLo spHi p n = true) :
    addr.toNat + n ≤ ACC_MEM_LO.toNat := by
  have hM : p.Models sp frameLo addr := by
    cases p
    case callerBox _ _ z =>
      cases z
      · exact hMod
      · exact hMod.1
      · exact hMod
    all_goals try exact hMod
    all_goals simp only [spillPtrBelowAccLo, spillAddr, decide_eq_true_eq] at hSafe
    all_goals omega
  exact spillPtrBelowAccLo_bounds hn hHi hM hSafe
private theorem evalCallArg_below_acc {ws : SpillWalkSpec} {k : Nat} {sp spHi frameLo : Int}
    {env : SpillEnv} {args : Array VReg} {ir : IRState} (i : Fin 5) {n : Nat}
    (hn : 0 < n) (hHi : sp ≤ spHi)
    (hRegs : ∀ r, (env.get r).ModelsWalk ws k sp frameLo (ir.vregs r))
    (hSafe : spillPtrBelowAccLo spHi ((args[i.val]?.map env.get).getD .unknown) n = true) :
    ((match i.val with
      | 0 => (ProgramRefinement.evalCallArgs ir args).1
      | 1 => (ProgramRefinement.evalCallArgs ir args).2.1
      | 2 => (ProgramRefinement.evalCallArgs ir args).2.2.1
      | 3 => (ProgramRefinement.evalCallArgs ir args).2.2.2.1
      | _ => (ProgramRefinement.evalCallArgs ir args).2.2.2.2).toNat) + n ≤ ACC_MEM_LO.toNat := by
  have hAt : ∀ j : Nat, ((args[j]?.map env.get).getD .unknown).ModelsWalk ws k sp frameLo
      (if h : j < args.size then ir.vregs args[j] else 0) := fun j => by
    by_cases h : j < args.size
    · simp only [Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some, h, ↓reduceDIte]
      exact hRegs _
    · simp only [Array.getElem?_eq_none (Nat.le_of_not_lt h), Option.map_none, Option.getD_none, h, ↓reduceDIte]
      trivial
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 | 1 | 2 | 3 | 4 =>
    exact spillPtrBelowAccLo_walk_bounds hn hHi (hAt _) hSafe
private theorem evalCallArg_const {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {env : SpillEnv}
    (ir : IRState) (args : Array VReg) (hRegs : ∀ r, (env.get r).ModelsWalk ws k sp frameLo (ir.vregs r))
    {n : UInt64} (h : (args[2]?.map env.get).getD .unknown = .const n) :
    (ProgramRefinement.evalCallArgs ir args).2.2.1 = n := by
  change (if hi : 2 < args.size then ir.vregs args[2] else 0) = n
  by_cases hi : 2 < args.size
  · rw [Array.getElem?_eq_getElem hi] at h
    have := hRegs args[2]
    simp only [Option.map_some, Option.getD_some] at h
    rw [h] at this
    simp only [hi, ↓reduceDIte]
    exact this
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
    cases h

private theorem svmStep_unit_some {st : SvmStep Unit} {rv : UInt64} {mem' : UInt64 → UInt8}
    {env' : CompileProofs.SvmMeta}
    (h : (match st with | .ok () s' => some (0, s'.mem, s'.toMeta) | .err _ _ => none) =
      some (rv, mem', env')) : ∃ s', st = .ok () s' ∧ mem' = s'.mem := by
  cases st with
  | ok u s' =>
    cases u
    cases h
    exact ⟨s', rfl, rfl⟩
  | err _ _ => cases h
private theorem svmStep_u64_some {st : SvmStep UInt64} {rv : UInt64} {mem' : UInt64 → UInt8}
    {env' : CompileProofs.SvmMeta}
    (h : (match st with | .ok rc s' => some (rc, s'.mem, s'.toMeta) | .err _ _ => none) =
      some (rv, mem', env')) : ∃ rc s', st = .ok rc s' ∧ mem' = s'.mem := by
  cases st with
  | ok rc s' =>
    cases h
    exact ⟨rv, s', rfl, rfl⟩
  | err _ _ => cases h
private theorem hashSyscall_mem_above_acc {cond : Bool} {s : SvmState} {dst : UInt64}
    {digest : List UInt8} {rc : UInt64} {s' : SvmState} {a : UInt64}
    (hLen : digest.length = 32)
    (hBd : dst.toNat + 32 ≤ ACC_MEM_LO.toNat) (ha : ACC_MEM_LO.toNat ≤ a.toNat)
    (hR : (if cond then SvmStep.err Err.invalidArgument s
      else SvmStep.ok 0 (s.writeBytes dst digest)) = SvmStep.ok rc s') :
    s'.mem a = s.mem a := by
  split at hR
  · cases hR
  · cases hR
    refine writeBytes_mem_above_acc _ _ _ _ ?_ ha
    rw [hLen]
    exact hBd
/-- A call without account infos leaves memory as it was, whatever the handler does. -/
theorem sysInvokeSignedC_noInfos_mem {ix infos seeds n rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ix infos 0 seeds n s = .ok rc t) : t.mem = s.mem := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  dsimp only at run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  cases run
  funext a
  have none_ : ∀ inv : CpiInvocation, inv.infos = [] → cpiActiveInfos s.mem inv = [] := fun inv h =>
    List.sublist_nil.mp (h ▸ cpiActiveInfos_sublist s.mem inv)
  simp only [none_ _ (show (decodeCpiInvocation s.mem ix infos 0 seeds n s.callerProgramId s.txDataAllocated
    s.callerSlotPrivileges s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlots).infos = [] from rfl), List.filterMap_nil, List.any_nil, Bool.false_eq_true,
    ↓reduceIte]

/-- Any syscall accepted by `syscallPreservesAccClean` preserves all memory at or above `ACC_MEM_LO`. -/
theorem solanaSyscallSem_preserves_accMem {ws : SpillWalkSpec} {k : Nat} {sp spHi frameLo : Int}
    {env : SpillEnv} {sym : String} {args : Array VReg} {ir : IRState}
    {rv : UInt64} {mem' : UInt64 → UInt8} {md env' : CompileProofs.SvmMeta}
    (hHi : sp ≤ spHi)
    (hRegs : ∀ r, (env.get r).ModelsWalk ws k sp frameLo (ir.vregs r))
    (hClean : syscallPreservesAccClean spHi env sym args = true)
    (hSys : CompileProofs.solanaSyscallSem.call sym (ProgramRefinement.evalCallArgs ir args) ir.mem md =
      some (rv, mem', env')) :
    ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → mem' a = ir.mem a := by
  intro a ha
  unfold syscallPreservesAccClean at hClean
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  split at hClean
  · simp only [CompileProofs.solanaSyscallSem, sysLog] at hSys
    cases hSys
    rfl
  · simp only [CompileProofs.solanaSyscallSem, sysLog64] at hSys
    cases hSys
    rfl
  · simp only [CompileProofs.solanaSyscallSem, sysLogComputeUnits] at hSys
    cases hSys
    rfl
  · simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨s', hR, rfl⟩ := svmStep_unit_some hSys
    unfold sysSetReturnData at hR
    split at hR
    · cases hR
    · cases hR
      rfl
  · have hBd : (ProgramRefinement.evalCallArgs ir args).2.2.2.1.toNat + 4 ≤ ACC_MEM_LO.toNat :=
      evalCallArg_below_acc 3 (by decide) hHi hRegs hClean
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨s', hR, rfl⟩ := svmStep_unit_some hSys
    unfold sysMemcmp at hR
    split at hR
    · cases hR
    · cases hR
      rw [CompileProofs.svmState_writeU32_eq_storeBytes]
      exact ProgramRefinement.storeBytes_eq_outside _ _ .b4 _ a fun j hj heq => by
        have hj4 : j < 4 := hj
        have hEqNat := congrArg UInt64.toNat heq
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hEqNat
        omega
  · have hBd := evalCallArg_below_acc 2 (by decide) hHi hRegs hClean
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := svmStep_u64_some hSys
    unfold sysSha256 at hR
    exact hashSyscall_mem_above_acc (Sha256.hash_length _) hBd ha hR
  · have hBd := evalCallArg_below_acc 2 (by decide) hHi hRegs hClean
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := svmStep_u64_some hSys
    unfold sysKeccak256 at hR
    exact hashSyscall_mem_above_acc (Keccak256.hash_length _) hBd ha hR
  · have hBd := evalCallArg_below_acc 2 (by decide) hHi hRegs hClean
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := svmStep_u64_some hSys
    unfold sysBlake3 at hR
    exact hashSyscall_mem_above_acc (Blake3.hash_length _) hBd ha hR
  · have hBd : (ProgramRefinement.evalCallArgs ir args).1.toNat + 40 ≤ ACC_MEM_LO.toNat :=
      evalCallArg_below_acc 0 (by decide) hHi hRegs hClean
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := svmStep_u64_some hSys
    unfold sysGetClock at hR
    split at hR
    · cases hR
      rfl
    · split at hR
      · cases hR
      · cases hR
        have hAdd : ∀ d : Nat, d + 8 ≤ 40 →
            ((ProgramRefinement.evalCallArgs ir args).1 + UInt64.ofNat d).toNat + 8 ≤ ACC_MEM_LO.toNat := by
          intro d hd
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        have h32 : ((ProgramRefinement.evalCallArgs ir args).1 + 32).toNat + 8 ≤ ACC_MEM_LO.toNat := hAdd 32 (by decide)
        have h24 : ((ProgramRefinement.evalCallArgs ir args).1 + 24).toNat + 8 ≤ ACC_MEM_LO.toNat := hAdd 24 (by decide)
        have h16 : ((ProgramRefinement.evalCallArgs ir args).1 + 16).toNat + 8 ≤ ACC_MEM_LO.toNat := hAdd 16 (by decide)
        have h8 : ((ProgramRefinement.evalCallArgs ir args).1 + 8).toNat + 8 ≤ ACC_MEM_LO.toNat := hAdd 8 (by decide)
        rw [writeU64_mem_above_acc _ _ _ _ h32 ha,
          writeU64_mem_above_acc _ _ _ _ h24 ha,
          writeU64_mem_above_acc _ _ _ _ h16 ha,
          writeU64_mem_above_acc _ _ _ _ h8 ha,
          writeU64_mem_above_acc _ _ _ _ (by omega) ha]
        rfl
  · have hBd := evalCallArg_below_acc 0 (by decide) hHi hRegs hClean
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := svmStep_u64_some hSys
    unfold sysGetRent at hR
    split at hR
    · cases hR
      rfl
    · split at hR
      · cases hR
      · cases hR
        refine writeBytes_mem_above_acc _ _ _ _ ?_ ha
        rw [RentSysvar.toBytes_length]
        exact hBd
  · simp only [Bool.and_eq_true] at hClean
    have hBd3 : (ProgramRefinement.evalCallArgs ir args).2.2.2.1.toNat + 32 ≤ ACC_MEM_LO.toNat :=
      evalCallArg_below_acc 3 (by decide) hHi hRegs hClean.1
    have hBd4 : (ProgramRefinement.evalCallArgs ir args).2.2.2.2.toNat + 1 ≤ ACC_MEM_LO.toNat :=
      evalCallArg_below_acc 4 (by decide) hHi hRegs hClean.2
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := svmStep_u64_some hSys
    unfold sysTryFindProgramAddress at hR
    split at hR
    · cases hR
    · cases hDec : decodeSignerSeedGroup (SvmState.ofMemMeta ir.mem md).mem
          (ProgramRefinement.evalCallArgs ir args).1
          (ProgramRefinement.evalCallArgs ir args).2.1.toNat with
      | none =>
        rw [hDec] at hR
        cases hR
      | some seedBytes =>
        rw [hDec] at hR
        dsimp only at hR
        split at hR
        · cases hR
          rfl
        · unfold tryFindPdaDecoded at hR
          dsimp only at hR
          cases hPda : tryFindPda seedBytes
              ((SvmState.ofMemMeta ir.mem md).readBytes (ProgramRefinement.evalCallArgs ir args).2.2.1 32) with
          | none =>
            rw [hPda] at hR
            simp only [applyPdaResult] at hR
            cases hR
            rfl
          | some db =>
            rcases db with ⟨digest, bump⟩
            rw [hPda] at hR
            simp only [applyPdaResult] at hR
            split at hR
            · cases hR
            · cases hR
              have hLen : digest.length = 32 :=
                (tryFindPdaLoop_some_spec _ _ 255 (Nat.le_refl _) hPda).2.2.2.1
              rw [writeBytes_mem_above_acc _ _ _ _ (by
                rw [hLen]
                exact hBd3) ha,
                writeU8_mem_above_acc _ _ _ _ hBd4 ha]
              rfl
  · have hBd3 := evalCallArg_below_acc 3 (by decide) hHi hRegs hClean
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := svmStep_u64_some hSys
    unfold sysCreateProgramAddress at hR
    split at hR
    · cases hR
    · split at hR
      · cases hR
      · cases hDec : decodeSignerSeedGroup (SvmState.ofMemMeta ir.mem md).mem
            (ProgramRefinement.evalCallArgs ir args).1
            (ProgramRefinement.evalCallArgs ir args).2.1.toNat with
        | none =>
          rw [hDec] at hR
          cases hR
        | some seedBytes =>
          rw [hDec] at hR
          dsimp only at hR
          split at hR
          · split at hR
            · cases hR
            · cases hR
              refine writeBytes_mem_above_acc _ _ _ _ ?_ ha
              rw [Sha256.hash_length]
              exact hBd3
          · cases hR
            rfl
  · have zero : (ProgramRefinement.evalCallArgs ir args).2.2.1 = 0 := by
      have count := evalCallArg_const ir args hRegs (beq_iff_eq.mp hClean)
      exact count
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := svmStep_u64_some hSys
    rw [zero] at hR
    exact congrFun (sysInvokeSignedC_noInfos_mem hR) a
  · exact Bool.noConfusion hClean
private theorem stackPtrFitsCallerBox_models {sp frameLo spLo spHi : Int}
    {ancSpills allSpills written : List (Int × Int)} {a b : SpillVal} {w : UInt64}
    (hLo : spLo + 4096 ≤ sp) (hHi : sp ≤ spHi + 4096)
    (hFit : stackPtrFitsCallerBox spLo spHi ancSpills allSpills written a b = true)
    (hMod : a.Models sp frameLo w) : b.Models sp frameLo w := by
  unfold stackPtrFitsCallerBox at hFit
  unfold SpillVal.Models at hMod
  cases hAddr : spillAddr a
  all_goals rw [hAddr] at hFit hMod
  all_goals try exact Bool.noConfusion hFit
  cases b
  all_goals try exact Bool.noConfusion hFit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFit
  simp only [SpillVal.Models, spillAddr]
  refine ⟨by omega, by omega, by omega, fun hBa => ?_⟩
  rcases hFit.1.1.2.2.2.2.2.2.2 with hF | hLe
  · simp [hBa, BoxZone.preservesHdr] at hF
  · omega
private theorem fitSomeAcc_zero (a b : SpillVal) : fitSomeAcc 0 a b = false := by
  unfold fitSomeAcc
  split
  · rfl
  · simp
  · rfl
private theorem fitHdrSafeBox_false (a b : SpillVal) : fitHdrSafeBox false a b = false := by
  unfold fitHdrSafeBox
  cases spillAddr a
  all_goals cases b
  all_goals try rfl
  rename_i z
  cases z
  all_goals rfl
private theorem fitHdrSafeBox_modelsWalk {ws : SpillWalkSpec} {k : Nat} {acc0Nd : Bool} {sp frameLo : Int}
    {a b : SpillVal} {w : UInt64}
    (hAcc0 : acc0Nd = true → ∃ hk0 : 0 < ws.accs.length, (ws.accs[0]'hk0).isDup = false)
    (hFit : fitHdrSafeBox acc0Nd a b = true) (hMod : a.ModelsWalk ws k sp frameLo w) :
    b.ModelsWalk ws k sp frameLo w := by
  unfold fitHdrSafeBox at hFit
  cases hAddr : spillAddr a
  all_goals rw [hAddr] at hFit
  all_goals try exact Bool.noConfusion hFit
  cases b
  all_goals try exact Bool.noConfusion hFit
  rename_i cl n z
  cases z
  all_goals try exact Bool.noConfusion hFit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFit
  obtain ⟨⟨hNd, hPos⟩, hSpan⟩ := hFit
  obtain ⟨hk0, hNd0⟩ := hAcc0 hNd
  have hNW : a.isWalk = false := isWalk_false_of_spillAddr_eq hAddr rfl
  have hAM : a.Models sp frameLo w := models_of_modelsWalk_not_walk hNW hMod
  unfold SpillVal.Models at hAM
  rw [hAddr] at hAM
  have hSpanD := hSpan
  simp only [isAcc0BodySpan, decide_eq_true_eq] at hSpanD
  have hHdr := inputPtr_acc0Body_not_walkHeader hk0 hNd0 hAM.1 hAM.2 hSpan
  refine ⟨⟨?_, ?_, ?_, fun h => BoxZone.noConfusion h⟩, hHdr⟩
  · rcases hSpanD.2 with ⟨_, _⟩ | ⟨_, _⟩
    all_goals omega
  · rcases hSpanD.2 with ⟨_, _⟩ | ⟨_, _⟩
    all_goals omega
  · right
    rcases hSpanD.2 with ⟨_, _⟩ | ⟨_, _⟩
    all_goals omega
private theorem fitSomeAcc_modelsWalk {ws : SpillWalkSpec} {k maxAcc : Nat} {sp frameLo : Int}
    {a b : SpillVal} {w : UInt64} (hMax : maxAcc ≤ ws.accs.length)
    (hFit : fitSomeAcc maxAcc a b = true) (hMod : a.ModelsWalk ws k sp frameLo w) :
    b.ModelsWalk ws k sp frameLo w := by
  unfold fitSomeAcc at hFit
  split at hFit
  · simp only [decide_eq_true_eq] at hFit
    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hMod
    have hPtr : w = accPtr ACC_MEM_LO ws.accs 0 := by
      rw [accWalk_zero]
      have hLo8 : (ACC_MEM_LO + 8).toNat = 0x400000008 := rfl
      exact UInt64.toNat_inj.mp (by omega)
    exact ⟨0, Nat.lt_of_lt_of_le hFit hMax, fun h => Bool.noConfusion h, hPtr⟩
  · rename_i idx _ _
    simp only [decide_eq_true_eq] at hFit
    exact ⟨idx, Nat.lt_of_lt_of_le hFit hMax, fun h => Bool.noConfusion h, hMod.2.2.2⟩
  · exact Bool.noConfusion hFit
private theorem regionPtrFitsBox_models {sp frameLo : Int} {a b : SpillVal} {w : UInt64}
    (h : regionPtrFitsBox a b = true) (hMod : a.Models sp frameLo w) : b.Models sp frameLo w := by
  unfold regionPtrFitsBox at h
  split at h
  · rename_i bl bh l h' cl n z
    obtain ⟨-, hFloor, hbl, -, hFit, hTop⟩ := of_decide_eq_true h
    simp only [regionTop] at hTop
    simp only [SpillVal.Models, spillAddr] at hMod ⊢
    obtain ⟨hLoF, -, -, hw1, hw2⟩ := hMod
    exact ⟨by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), fun _ => by omega⟩
  · exact Bool.noConfusion h
private theorem regionPtrFitsBox_modelsWalk {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {a b : SpillVal}
    {w : UInt64} (h : regionPtrFitsBox a b = true) (hMod : a.ModelsWalk ws k sp frameLo w) :
    b.ModelsWalk ws k sp frameLo w := by
  have fit := h
  unfold regionPtrFitsBox at h
  split at h
  · rename_i bl bh l h' cl n z
    have hA : (SpillVal.regionPtr bl bh l h').Models sp frameLo w := hMod
    have hB := regionPtrFitsBox_models fit hA
    obtain ⟨-, hFloor, hbl, -, hFit, hTop⟩ := of_decide_eq_true h
    simp only [regionTop] at hTop
    simp only [SpillVal.Models, spillAddr] at hA
    cases z
    case hdrSafe => exact ⟨hB, belowAcc_not_walkHeader (by omega)⟩
    all_goals exact hB
  · exact Bool.noConfusion h
private theorem spillValLeCall_models {sp frameLo : Int} {boxCtx? : Option BoxCallCtx}
    {written : List (Int × Int)} {a b : SpillVal} {w : UInt64}
    (hBoxSp : ∀ ctx, boxCtx? = some ctx → ctx.1 + 4096 ≤ sp ∧ sp ≤ ctx.2.1 + 4096)
    (hLe : spillValLeCall boxCtx? written 0 false a b = true) (hMod : a.Models sp frameLo w) :
    b.Models sp frameLo w := by
  cases hCtx : boxCtx? with
  | none =>
    simp only [spillValLeCall, hCtx, fitSomeAcc_zero, fitHdrSafeBox_false, Bool.or_false] at hLe
    exact spillVal_le_sound sp frameLo a b w hLe hMod
  | some ctx =>
    simp only [spillValLeCall, hCtx, fitSomeAcc_zero, fitHdrSafeBox_false, Bool.or_false,
      Bool.or_eq_true] at hLe
    rcases hLe with (hS | hB) | hR
    · exact spillVal_le_sound sp frameLo a b w hS hMod
    · have ⟨hLo, hHi⟩ := hBoxSp ctx hCtx
      exact stackPtrFitsCallerBox_models hLo hHi hB hMod
    · exact regionPtrFitsBox_models hR hMod
private theorem spillValLeCall_modelsWalk {ws : SpillWalkSpec} {k maxAcc : Nat} {acc0Nd : Bool}
    {sp frameLo : Int} {boxCtx? : Option BoxCallCtx} {written : List (Int × Int)} {a b : SpillVal} {w : UInt64}
    (hMax : maxAcc ≤ ws.accs.length)
    (hAcc0 : acc0Nd = true → ∃ hk0 : 0 < ws.accs.length, (ws.accs[0]'hk0).isDup = false)
    (hBoxSp : ∀ ctx, boxCtx? = some ctx → ctx.1 + 4096 ≤ sp ∧ sp ≤ ctx.2.1 + 4096)
    (hLe : spillValLeCall boxCtx? written maxAcc acc0Nd a b = true) (hMod : a.ModelsWalk ws k sp frameLo w) :
    b.ModelsWalk ws k sp frameLo w := by
  cases hCtx : boxCtx? with
  | none =>
    simp only [spillValLeCall, hCtx, Bool.or_eq_true] at hLe
    rcases hLe with (hS | hF) | hH
    · exact spillVal_le_sound_walk ws k sp frameLo a b w hS hMod
    · exact fitSomeAcc_modelsWalk hMax hF hMod
    · exact fitHdrSafeBox_modelsWalk hAcc0 hH hMod
  | some ctx =>
    simp only [spillValLeCall, hCtx, Bool.or_eq_true] at hLe
    rcases hLe with (((hS | hF) | hH) | hB) | hR
    rotate_right
    · exact regionPtrFitsBox_modelsWalk hR hMod
    · exact spillVal_le_sound_walk ws k sp frameLo a b w hS hMod
    · exact fitSomeAcc_modelsWalk hMax hF hMod
    · exact fitHdrSafeBox_modelsWalk hAcc0 hH hMod
    · rcases ctx with ⟨cLo, cHi, cAnc, cAll⟩
      have ⟨hLo, hHi⟩ := hBoxSp (cLo, cHi, cAnc, cAll) hCtx
      dsimp only at hLo hHi
      unfold stackPtrFitsCallerBox at hB
      cases hAddr : spillAddr a
      all_goals rw [hAddr] at hB
      all_goals try exact Bool.noConfusion hB
      cases b
      all_goals try exact Bool.noConfusion hB
      rename_i bl bh l h cl n z
      have hNW : a.isWalk = false := isWalk_false_of_spillAddr_eq hAddr rfl
      have hAM : a.Models sp frameLo w := models_of_modelsWalk_not_walk hNW hMod
      have hBM : (SpillVal.callerBox cl n z).Models sp frameLo w :=
        stackPtrFitsCallerBox_models hLo hHi (by simpa [stackPtrFitsCallerBox, hAddr] using hB) hAM
      cases z with
      | hdrSafe =>
        refine ⟨hBM, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, BoxZone.preservesHdr, Bool.not_true,
          Bool.false_eq_true, false_or] at hB
        unfold SpillVal.Models at hAM
        rw [hAddr] at hAM
        exact belowAcc_not_walkHeader (by omega)
      | any | belowAcc => exact modelsWalk_of_models rfl hBM
private theorem rebaseSpillVal_models {callerSp calleeSpInt frameLo : Int} {v : SpillVal} {w : UInt64}
    (hM : v.Models callerSp frameLo w) :
    (rebaseSpillVal (callerSp - calleeSpInt) v).Models calleeSpInt frameLo w := by
  cases v with
  | stackPtr bl bh l h =>
    simp only [rebaseSpillVal, SpillVal.Models, spillAddr] at hM ⊢
    omega
  | callerBox clean n z =>
    dsimp only [rebaseSpillVal]
    split
    · simp only [SpillVal.Models, spillAddr] at hM ⊢
      refine ⟨hM.1, hM.2.1, by omega, fun hBel => ?_⟩
      cases z
      all_goals simp at hBel
      exact hM.2.2.2 rfl
    · exact trivial
  | _ =>
    simp only [rebaseSpillVal, SpillVal.isWalk, SpillVal.isWalkStep, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte]
    first | exact trivial | exact hM
private theorem rebaseSpillVal_models_of_walk {ws : SpillWalkSpec} {k : Nat}
    {callerSp calleeSpInt frameLo : Int} {v : SpillVal} {w : UInt64}
    (hM : v.ModelsWalk ws k callerSp frameLo w) :
    (rebaseSpillVal (callerSp - calleeSpInt) v).Models calleeSpInt frameLo w := by
  by_cases hW : v.isWalk = true
  · cases v
    case callerBox cl n z =>
      cases z with
      | hdrSafe =>
        dsimp only [rebaseSpillVal]
        split
        · rename_i hD
          refine ⟨hM.1.1, hM.1.2.1, ?_, fun h => BoxZone.noConfusion h⟩
          rcases hM.1.2.2.1 with hL | hR
          · exact Or.inl (by omega)
          · exact Or.inr hR
        · exact trivial
      | any | belowAcc => exact False.elim (Bool.false_ne_true hW)
    all_goals try exact False.elim (Bool.false_ne_true hW)
    all_goals simp [rebaseSpillVal, hW, SpillVal.Models, spillAddr]
  · exact rebaseSpillVal_models (models_of_modelsWalk_not_walk (Bool.eq_false_iff.mpr hW) hM)
/-- Call soundness: entering a callee frame preserves `SpillEnvModels` under `checkSpillCallSummary`. -/
theorem spillCall_sound (callerSp calleeSpInt frameLo : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) (callerSt : IRState)
    (calleeSp : UInt64) (callerWritten : List (Int × Int) := [])
    {boxCtx? : Option BoxCallCtx}
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt) (hCalleeSp : (calleeSp.toNat : Int) = calleeSpInt)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary
      callerWritten false boxCtx? = true)
    (hBoxSp : ∀ ctx, boxCtx? = some ctx → ctx.1 + 4096 ≤ calleeSpInt ∧ calleeSpInt ≤ ctx.2.1 + 4096 := by
      intro _ h
      cases h) :
    SpillEnvModels calleeSpInt frameLo summary.calleeEntry
      (enterCallState callerSt summary.calleeParams args calleeSp) := by
  simp only [checkSpillCallSummary, Bool.and_eq_true] at hCheck
  have hReb : ∀ r, (rebaseSpillVal (callerSp - calleeSpInt) (callerEnv.get r)).Models calleeSpInt frameLo
      (callerSt.vregs r) := fun r => rebaseSpillVal_models (hCaller.2 r)
  have hLe : (callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSpInt) false).leWith
      (spillValLeCall boxCtx? callerWritten 0 false) summary.calleeEntry = true := by
    simpa [Bool.false_and, Bool.or_false] using hCheck.1.1.2
  exact spillEnv_leWith_sound_walk calleeSpInt frameLo (spillValLeCall boxCtx? callerWritten 0 false)
    _ summary.calleeEntry _ none true none
    (fun _ _ _ _ => spillValLeCall_models hBoxSp)
    (fun _ h => nomatch h) hLe
    (bindParallel_models calleeSpInt frameLo _ callerSt.vregs hReb
      summary.calleeParams.toList args.toList { entries := [] } _ ⟨hCalleeSp, fun _ => trivial⟩)
/-- Return soundness: binding a modeled callee return value into the caller preserves `SpillEnvModels`. -/
theorem spillReturn_sound (callerSp calleeSpInt calleeFrameLo frameLo : Int)
    (callerEnv postEnv : SpillEnv) (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerSt : IRState) (retVal : UInt64) (retMem : UInt64 → UInt8)
    (callerWritten : List (Int × Int) := []) (hFrame : frameLo ≤ calleeFrameLo := by omega)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt)
    (hRet : summary.calleeRetVal.Models calleeSpInt calleeFrameLo retVal)
    {boxCtx? : Option BoxCallCtx}
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary
      callerWritten false boxCtx? = true) :
    SpillEnvModels callerSp frameLo postEnv (returnToCallerState callerSt dst? retVal retMem) := by
  simp only [checkSpillCallSummary, Bool.and_eq_true] at hCheck
  apply spillEnv_le_sound callerSp frameLo _ postEnv _ hCheck.2
  have hSan : (rebaseReturnVal (calleeSpInt - callerSp) summary.calleeRetVal).Models callerSp frameLo retVal := by
    generalize summary.calleeRetVal = v at hRet ⊢
    cases v
    all_goals simp only [SpillVal.Models, spillAddr] at hRet
    case regionPtr bl bh l h =>
      simp [rebaseReturnVal, SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.Models, spillAddr]
      omega
    case stackPtr bl bh l h =>
      simp only [rebaseReturnVal]
      split
      · simp only [SpillVal.Models, spillAddr]
        omega
      · simp only [SpillVal.Models, spillAddr]
    all_goals simp only [rebaseReturnVal, SpillVal.Models, spillAddr]
    all_goals try exact hRet
    all_goals try exact trivial
  cases dst? with
  | none => exact hCaller
  | some d => exact spillEnvModels_set callerSp frameLo callerEnv (callerSt.setMem retMem) d _ retVal hCaller hSan
private theorem rebaseSpillVal_isWalk (delta : Int) (v : SpillVal) : (rebaseSpillVal delta v).isWalk = false := by
  cases v with
  | callerBox _ _ z =>
    dsimp only [rebaseSpillVal]
    split
    · cases z
      all_goals rfl
    · rfl
  | _ =>
    simp only [rebaseSpillVal, SpillVal.isWalk, SpillVal.isWalkStep, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte]
private theorem rebaseReturnVal_isWalk (delta : Int) (v : SpillVal) : (rebaseReturnVal delta v).isWalk = false := by
  cases v
  all_goals dsimp only [rebaseReturnVal]
  all_goals try split
  all_goals try rfl
  all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep]
private theorem modelsWalk_sp_indep {ws : SpillWalkSpec} {k : Nat} {sp1 sp2 frameLo1 frameLo2 : Int}
    {v : SpillVal} {w : UInt64} (hW : v.isWalk = true) (hNB : v.isCallerBox = false)
    (h : v.ModelsWalk ws k sp1 frameLo1 w) : v.ModelsWalk ws k sp2 frameLo2 w := by
  cases v
  case callerBox _ _ _ => exact Bool.noConfusion hNB
  case accWalk next kind =>
    cases next
    · cases kind
      all_goals exact h
    · exact h
  case accWalkOff kind off =>
    cases kind
    all_goals exact h
  case acc0 v0 =>
    cases v0
    all_goals exact h
  all_goals try exact Bool.noConfusion hW
  all_goals exact h
private theorem rebaseCallArg_modelsWalk {ws : SpillWalkSpec} {k : Nat}
    {callerSp calleeSpInt frameLo : Int} {v : SpillVal} {w : UInt64}
    (hM : v.ModelsWalk ws k callerSp frameLo w) :
    (rebaseCallArg (callerSp - calleeSpInt) true v).ModelsWalk ws k calleeSpInt frameLo w := by
  cases v with
  | callerBox cl n z =>
    cases z with
    | hdrSafe =>
      dsimp only [rebaseCallArg]
      split
      · rename_i hD
        refine ⟨⟨hM.1.1, hM.1.2.1, ?_, hM.1.2.2.2⟩, hM.2⟩
        rcases hM.1.2.2.1 with hL | hR
        · exact Or.inl (by omega)
        · exact Or.inr hR
      · exact trivial
    | any | belowAcc =>
      simp only [rebaseCallArg, SpillVal.isWalk, SpillVal.isWalkStep, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]
      exact modelsWalk_of_models (rebaseSpillVal_isWalk _ _) (rebaseSpillVal_models_of_walk hM)
  | _ =>
    dsimp only [rebaseCallArg]
    split
    · rename_i hW
      exact modelsWalk_sp_indep hW rfl hM
    · exact modelsWalk_of_models (rebaseSpillVal_isWalk _ _) (rebaseSpillVal_models_of_walk hM)
private theorem rebaseStackSlots_sound {ws : SpillWalkSpec} {callerSp calleeSpInt frameLo : Int}
    {slots : List (Int × SpillVal)} {st st' : IRState}
    (hMem : st'.mem = st.mem)
    (hSlots : ∀ sl ∈ slots, StackSlotModels callerSp frameLo ws st sl.1 sl.2) :
    ∀ sl ∈ rebaseStackSlots (callerSp - calleeSpInt) slots,
      StackSlotModels calleeSpInt frameLo ws st' sl.1 sl.2 := by
  intro sl hSl
  unfold rebaseStackSlots at hSl
  obtain ⟨sl0, hSl0Mem, hSome⟩ := List.mem_filterMap.mp hSl
  split at hSome
  · rename_i hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    rcases Option.some.inj hSome with rfl
    rcases hSlots sl0 hSl0Mem with ⟨hLo, hHi, hFree, hM⟩
    have hOffEq : calleeSpInt + (sl0.1 + (callerSp - calleeSpInt)) = callerSp + sl0.1 := by omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · split
      · exact hFree
      · exact isWalkIdxFree_of_isWalk_false (rebaseSpillVal_isWalk _ _)
    · rw [hMem, hOffEq]
      split
      · rename_i hW
        exact modelsWalk_sp_indep hW (Bool.eq_false_iff.mpr (by simpa using hC.2)) hM
      · exact modelsWalk_of_models (rebaseSpillVal_isWalk _ _) (rebaseSpillVal_models_of_walk hM)
  · cases hSome
private theorem callEntryBoxSlots_sound {ws : SpillWalkSpec} {k : Nat}
    {callerSp calleeSpInt frameLo : Int} {callerEnv : SpillEnv}
    {params args : Array VReg} {callerSt : IRState} {calleeSp : UInt64}
    (hRegs : ∀ r, (callerEnv.get r).ModelsWalk ws k callerSp frameLo (callerSt.vregs r))
    (hSlots : ∀ sl ∈ callerEnv.stackSlots, StackSlotModels callerSp frameLo ws callerSt sl.1 sl.2)
    (hBoxes : ∀ bs ∈ callerEnv.boxSlots, BoxSlotModels callerSp frameLo ws callerSt bs.1 bs.2.1 bs.2.2) :
    ∀ bs ∈ callEntryBoxSlots callerEnv params args (callerSp - calleeSpInt),
      BoxSlotModels calleeSpInt frameLo ws
        (enterCallState callerSt params args calleeSp) bs.1 bs.2.1 bs.2.2 := by
  intro bs hBs
  unfold callEntryBoxSlots at hBs
  dsimp only at hBs
  split at hBs
  · cases hBs
  · rename_i hGood
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Bool.not_eq_false,
      decide_eq_true_eq] at hGood
    have hDelta : callerSp - calleeSpInt = -4096 := Classical.byContradiction hGood.1
    obtain ⟨⟨p, a⟩, hPairMem, hInPair⟩ := List.mem_flatMap.mp hBs
    have hVReg : (enterCallState callerSt params args calleeSp).vregs p = callerSt.vregs a :=
      bindParallelVals_vregs_nodup _ params.toList (args.toList.map callerSt.vregs)
        hGood.2 p (callerSt.vregs a) (mem_zip_map_snd hPairMem)
    have hMemEq : (enterCallState callerSt params args calleeSp).mem = callerSt.mem := by
      simp [enterCallState]
    rcases List.mem_append.mp hInPair with hFromS | hFromB
    · cases hSa : spillAddr (callerEnv.get a) with
      | stackPtr bl bh l h =>
        simp only [hSa] at hFromS
        split at hFromS
        · rename_i hLH
          have hEqLH : l = h := beq_iff_eq.mp hLH
          obtain ⟨sl, hSlMem, hSome⟩ := List.mem_filterMap.mp hFromS
          split at hSome
          · rename_i hC
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
            rcases Option.some.inj hSome with rfl
            have hAM : (callerEnv.get a).Models callerSp frameLo (callerSt.vregs a) := by
              have hAW := hRegs a
              generalize callerEnv.get a = va at hAW hSa
              cases va
              all_goals simp only [spillAddr] at hSa
              all_goals try cases hSa
              exact hAW
            unfold SpillVal.Models at hAM
            rw [hSa] at hAM
            rcases hSlots sl hSlMem with ⟨hSLo, hSHi, hFree, hSM⟩
            have hAddrEq : callerSt.vregs a + UInt64.ofNat (sl.1 - l).toNat =
                UInt64.ofNat (callerSp + sl.1).toNat := by
              apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            refine ⟨hC.1.1.1, by
                dsimp only
                rw [hVReg]
                omega,
              by
                dsimp only
                rw [hVReg]
                omega,
              by
                dsimp only
                rw [hVReg]
                omega, ?_, ?_⟩
            · split
              · exact hFree
              · exact isWalkIdxFree_of_isWalk_false (rebaseSpillVal_isWalk _ _)
            · rw [hMemEq, hVReg, hAddrEq]
              split
              · rename_i hW
                exact modelsWalk_sp_indep hW (Bool.eq_false_iff.mpr (by simpa using hC.2)) hSM
              · exact modelsWalk_of_models (rebaseSpillVal_isWalk _ _) (rebaseSpillVal_models_of_walk hSM)
          · cases hSome
        · cases hFromS
      | _ =>
        rw [hSa] at hFromS
        cases hFromS
    · obtain ⟨bs0, hBs0Mem, hSome⟩ := List.mem_filterMap.mp hFromB
      dsimp only at hSome
      split at hSome
      · rename_i hC
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        rcases Option.some.inj hSome with rfl
        rcases hBoxes bs0 hBs0Mem with ⟨hO, hBLo, hSpB, hAccB, hFree, hBM⟩
        rw [hC.1.1.1] at hBLo hSpB hAccB hBM
        refine ⟨hO, by
            dsimp only
            rw [hVReg]
            omega,
          by
            dsimp only
            rw [hVReg]
            omega,
          by
            dsimp only
            rw [hVReg]
            omega, ?_, ?_⟩
        · split
          · exact hFree
          · exact isWalkIdxFree_of_isWalk_false (rebaseSpillVal_isWalk _ _)
        · rw [hMemEq, hVReg]
          split
          · rename_i hW
            exact modelsWalk_sp_indep hW (Bool.eq_false_iff.mpr (by simpa using hC.2)) hBM
          · exact modelsWalk_of_models (rebaseSpillVal_isWalk _ _) (rebaseSpillVal_models_of_walk hBM)
      · cases hSome
private theorem foldSingleOpt_foldl_inv {α β : Type} [BEq β] [LawfulBEq β]
    (f : α → Option (Option β)) :
    ∀ (xs : List α) (acc : Option (Option β)) (v : β),
      xs.foldl (fun acc x =>
        match acc with
        | none => none
        | some v? =>
          match f x with
          | none => none
          | some none => some v?
          | some (some v') =>
            match v? with
            | none => some (some v')
            | some v0 => if v0 == v' then some (some v0) else none) acc = some (some v) →
      (match acc with | some (some v0) => v0 = v | some none => ∃ x ∈ xs, f x = some (some v) | none => False) ∧
      ∀ x ∈ xs, f x = some none ∨ f x = some (some v) := by
  intro xs
  induction xs with
  | nil =>
    intro acc v hF
    cases acc with
    | none => cases hF
    | some o =>
      cases o with
      | none => cases hF
      | some v0 =>
        rcases Option.some.inj (Option.some.inj hF) with rfl
        exact ⟨rfl, fun _ h => nomatch h⟩
  | cons p rest ih =>
    intro acc v hF
    cases acc with
    | none =>
      rw [List.foldl_cons] at hF
      dsimp only at hF
      exact absurd (ih none v hF).1 (fun h => h)
    | some v? =>
      rw [List.foldl_cons] at hF
      dsimp only at hF
      cases hArg : f p with
      | none =>
        rw [hArg] at hF
        exact absurd (ih none v hF).1 (fun h => h)
      | some ov =>
        rw [hArg] at hF
        cases ov with
        | none =>
          obtain ⟨hA, hAll⟩ := ih (some v?) v hF
          refine ⟨?_, fun q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ Or.inl hArg) (hAll q)⟩
          cases v? with
          | none =>
            obtain ⟨x, hx, hfx⟩ := hA
            exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
          | some _ => exact hA
        | some v' =>
          cases v? with
          | none =>
            obtain ⟨hEq, hAll⟩ := ih (some (some v')) v hF
            subst hEq
            exact ⟨⟨p, List.mem_cons_self .., hArg⟩,
              fun q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ Or.inr hArg) (hAll q)⟩
          | some v0 =>
            by_cases hI : (v0 == v') = true
            · simp only [hI, ↓reduceIte] at hF
              obtain ⟨hEq, hAll⟩ := ih (some (some v0)) v hF
              have hEqI : v0 = v' := beq_iff_eq.mp hI
              subst hEq
              subst hEqI
              exact ⟨rfl, fun q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ Or.inr hArg) (hAll q)⟩
            · simp only [hI, Bool.false_eq_true, ↓reduceIte] at hF
              exact absurd (ih none v hF).1 (fun h => h)
private theorem foldSingleOpt_inv {α β : Type} [BEq β] [LawfulBEq β]
    {f : α → Option (Option β)} {xs : List α} {v : β} (h : foldSingleOpt f xs = some v) :
    (∃ x ∈ xs, f x = some (some v)) ∧ ∀ x ∈ xs, f x = some none ∨ f x = some (some v) := by
  unfold foldSingleOpt at h
  split at h
  · rename_i v' hFold
    rcases Option.some.inj h with rfl
    exact foldSingleOpt_foldl_inv f xs (some none) v' hFold
  · cases h
private theorem callFixedIdxArg_idx_le {ws : SpillWalkSpec} {k maxAcc idx : Nat} {sp frameLo : Int}
    {cv tv : SpillVal} {w : UInt64} {valLe : SpillVal → SpillVal → Bool}
    (hMax : maxAcc ≤ ws.accs.length) (hM : cv.ModelsWalk ws k sp frameLo w)
    (hArg : callFixedIdxArg maxAcc cv tv valLe = some (some idx)) :
    idx ≤ ws.accs.length := by
  unfold callFixedIdxArg at hArg
  split at hArg
  · split at hArg
    · cases hArg
      exact Nat.zero_le _
    · cases hArg
      exact hM.1
    · cases hArg
  · split at hArg
    · split at hArg
      · cases hArg
        exact Nat.zero_le _
      · cases hArg
    · split at hArg
      · cases hArg
        exact hM.1
      · cases hArg
    · cases hArg
  · split at hArg
    · split at hArg
      · cases hArg
        exact hM.1
      · cases hArg
    · cases hArg
  · split at hArg
    · cases hArg
      exact Nat.zero_le _
    · cases hArg
      exact Nat.zero_le _
    · cases hArg
      exact hM.1
    · cases hArg
  · split at hArg
    · split at hArg
      · rename_i hLe
        cases hArg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hLe
        exact Nat.le_trans hLe.1 hMax
      · cases hArg
    · cases hArg
  · split at hArg
    · cases hArg
    · cases hArg
private theorem callFixedIdxArg_models {ws : SpillWalkSpec} {k maxAcc idx : Nat} {sp frameLo : Int}
    {cv tv : SpillVal} {w : UInt64} {valLe : SpillVal → SpillVal → Bool}
    (hValW : ∀ av bv, valLe av bv = true → av.ModelsWalk ws k sp frameLo w → bv.ModelsWalk ws k sp frameLo w)
    (hMax : maxAcc ≤ ws.accs.length) (hIdxLe : idx ≤ ws.accs.length)
    (hM : cv.ModelsWalk ws k sp frameLo w)
    (hArg : callFixedIdxArg maxAcc cv tv valLe = some none ∨ callFixedIdxArg maxAcc cv tv valLe = some (some idx)) :
    tv.ModelsWalk ws idx sp frameLo w := by
  have hPtr0 : ∀ (h8 : (SpillVal.inputPtr 8 8).ModelsWalk ws k sp frameLo w), w = accPtr ACC_MEM_LO ws.accs 0 := by
    intro h8
    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at h8
    have hPtr : w = ACC_MEM_LO + 8 := by
      apply UInt64.toNat_inj.mp
      have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_add, hA, h8n, Nat.mod_eq_of_lt (by decide)]
      omega
    exact hPtr.trans (accWalk_zero ws.accs).symm
  rcases hArg with hN | hS
  · unfold callFixedIdxArg at hN
    split at hN
    · split at hN
      all_goals cases hN
    · split at hN
      · split at hN
        all_goals cases hN
      · split at hN
        all_goals cases hN
      · cases hN
    · split at hN
      · split at hN
        all_goals cases hN
      · cases hN
    · split at hN
      all_goals cases hN
    · split at hN
      · split at hN
        all_goals cases hN
      · cases hN
    · split at hN
      · rename_i hC
        simp only [Bool.and_eq_true] at hC
        exact modelsWalk_k_indep hC.1 (hValW _ _ hC.2 hM)
      · cases hN
  · unfold callFixedIdxArg at hS
    split at hS
    · split at hS
      · cases hS
        exact ⟨Nat.zero_le _, hPtr0 hM⟩
      · cases hS
        exact ⟨hM.1, hM.2.2.2⟩
      · cases hS
    · split at hS
      · split at hS
        · rename_i h0Lt
          cases hS
          exact ⟨Nat.lt_of_lt_of_le h0Lt hMax, hPtr0 hM⟩
        · cases hS
      · split at hS
        · rename_i hILt
          cases hS
          exact ⟨Nat.lt_of_lt_of_le hILt hMax, hM.2.2.2⟩
        · cases hS
      · cases hS
    · split at hS
      · split at hS
        · cases hS
          exact ⟨hM.2.2.1 rfl, hM.2.2.2⟩
        · cases hS
      · cases hS
    · split at hS
      · cases hS
        simp only [SpillVal.ModelsWalk] at hM ⊢
        exact ⟨⟨Nat.zero_le _, fun h => Bool.noConfusion h⟩, hM⟩
      · cases hS
        simp only [SpillVal.ModelsWalk] at hM ⊢
        exact ⟨⟨Nat.zero_le _, fun h => Bool.noConfusion h⟩, hM.2.1⟩
      · cases hS
        simp only [SpillVal.ModelsWalk] at hM ⊢
        exact ⟨⟨hM.1, fun h => Bool.noConfusion h⟩, hM.2.1⟩
      · cases hS
    · split at hS
      · split at hS
        · rename_i hC
          cases hS
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
          cases (show w = _ from hM)
          refine ⟨⟨hIdxLe, fun h => Bool.noConfusion h⟩, Nat.le_add_right _ _, ?_, hC.2⟩
          simp
        · cases hS
      · cases hS
    · split at hS
      · cases hS
      · cases hS
private theorem callFixedIdx_idx_le {ws : SpillWalkSpec} {k : Nat} {callerSp calleeSpInt frameLo : Int}
    {callerEnv : SpillEnv} {summary : SpillCallSummary} {args : Array VReg} {callerSt : IRState}
    {idx : Nat} {valLe : SpillVal → SpillVal → Bool}
    (hRegs : ∀ r, (callerEnv.get r).ModelsWalk ws k callerSp frameLo (callerSt.vregs r))
    (hFix : callFixedIdx? callerEnv summary args (callerSp - calleeSpInt) valLe = some idx) :
    idx ≤ ws.accs.length := by
  unfold callFixedIdx? at hFix
  dsimp only at hFix
  split at hFix
  · cases hFix
  · obtain ⟨⟨p, _, hP⟩, _⟩ := foldSingleOpt_inv hFix
    have hMax := callerEnv.maxAccCountGe_sound hRegs
    have hCeMod : ∀ r,
        ((callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSpInt) true).get r).ModelsWalk
        ws k calleeSpInt frameLo
        ((bindParallelVals { callerSt with vregs := fun _ => 0, stackPtr := 0 }
          (summary.calleeParams.toList.zip (args.toList.map callerSt.vregs))).vregs r) := by
      apply bindParallelVals_modelsWalk ws k calleeSpInt frameLo
        (fun r => rebaseCallArg (callerSp - calleeSpInt) true (callerEnv.get r))
        callerSt.vregs (fun r => rebaseCallArg_modelsWalk (hRegs r))
        summary.calleeParams.toList args.toList ⟨[], [], [], []⟩ { callerSt with vregs := fun _ => 0, stackPtr := 0 }
        (fun _ => trivial)
    exact callFixedIdxArg_idx_le hMax (hCeMod p.1) hP
private theorem callSomeAccArg_some_exists {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {r : VReg} {cv tv : SpillVal} {w : UInt64} {valLe : SpillVal → SpillVal → Bool}
    (hM : cv.ModelsWalk ws k sp frameLo w)
    (hArg : callSomeAccArg r cv tv valLe = some (some r)) :
    ∃ idx, idx ≤ ws.accs.length ∧ w = accPtr ACC_MEM_LO ws.accs idx ∧ tv.ModelsWalk ws idx sp frameLo w := by
  unfold callSomeAccArg at hArg
  split at hArg
  · split at hArg
    · obtain ⟨idx, hk, _, hW⟩ := hM
      exact ⟨idx, Nat.le_of_lt hk, hW, Nat.le_of_lt hk, hW⟩
    · cases hArg
  · split at hArg
    · obtain ⟨idx, hk, _, hW⟩ := hM
      exact ⟨idx, Nat.le_of_lt hk, hW, hk, hW⟩
    · cases hArg
  · split at hArg
    · obtain ⟨idx, hk, hNd, hW⟩ := hM
      exact ⟨idx, Nat.le_of_lt hk, hW, ⟨hk, hNd rfl⟩, hW⟩
    · cases hArg
  · split at hArg
    · cases hArg
    · cases hArg
private theorem callSomeAccArg_none_models {ws : SpillWalkSpec} {k idx : Nat} {sp frameLo : Int}
    {r : VReg} {cv tv : SpillVal} {w : UInt64} {valLe : SpillVal → SpillVal → Bool}
    (hValW : ∀ av bv, valLe av bv = true → av.ModelsWalk ws k sp frameLo w → bv.ModelsWalk ws k sp frameLo w)
    (hM : cv.ModelsWalk ws k sp frameLo w)
    (hArg : callSomeAccArg r cv tv valLe = some none) :
    tv.ModelsWalk ws idx sp frameLo w := by
  unfold callSomeAccArg at hArg
  split at hArg
  · split at hArg
    all_goals cases hArg
  · split at hArg
    all_goals cases hArg
  · split at hArg
    all_goals cases hArg
  · split at hArg
    · rename_i hC
      simp only [Bool.and_eq_true] at hC
      exact modelsWalk_k_indep hC.1 (hValW _ _ hC.2 hM)
    · cases hArg
private theorem callEntryExtra_of_slots {ws : SpillWalkSpec} {calleeSpInt frameLo : Int}
    {callerEnv tgt : SpillEnv} {params args : Array VReg} {delta : Int} {st : IRState}
    (hAff : tgt.affRels = [])
    (hSlotsOk : stackSlotsLe (callEntryEnv callerEnv params args delta true).stackSlots tgt.stackSlots = true)
    (hBoxesOk : boxSlotsLe (callEntryEnv callerEnv params args delta true).boxSlots tgt.boxSlots = true)
    (hSlotsC : ∀ sl ∈ rebaseStackSlots delta callerEnv.stackSlots,
      StackSlotModels calleeSpInt frameLo ws st sl.1 sl.2)
    (hBoxesC : ∀ bs ∈ callEntryBoxSlots callerEnv params args delta,
      BoxSlotModels calleeSpInt frameLo ws st bs.1 bs.2.1 bs.2.2) :
    SpillEnvExtra calleeSpInt frameLo tgt st ws :=
  ⟨(fun _ h => nomatch (hAff ▸ h)), stackSlotsLe_sound hSlotsOk hSlotsC, boxSlotsLe_sound hBoxesOk hBoxesC⟩
theorem spillCall_sound_walk (callerSp calleeSpInt frameLo : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) (callerSt : IRState)
    (calleeSp : UInt64) (callerWritten : List (Int × Int) := [])
    (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false) (accClean : Bool := true)
    (k? : Option Nat := none) {boxCtx? : Option BoxCallCtx}
    (hWalk : walk?.isSome = useWalk)
    (hEntryClean : useWalk = true → summary.entryClean = true → accClean = true)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt walk? accClean k?)
    (hCalleeSp : (calleeSp.toNat : Int) = calleeSpInt)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary
      callerWritten useWalk boxCtx? = true)
    (hBoxSp : ∀ ctx, boxCtx? = some ctx → ctx.1 + 4096 ≤ calleeSpInt ∧ calleeSpInt ≤ ctx.2.1 + 4096 := by
      intro _ h
      cases h) :
    let valLe := spillValLeCall boxCtx? callerWritten (if useWalk then callerEnv.maxAccCountGe else 0)
      (useWalk && callerEnv.hasAcc0NonDup)
    let calleeK? := if useWalk && summary.fixesWalkIdx then
      (callFixedIdx? callerEnv summary args (callerSp - calleeSpInt) valLe).orElse (fun _ => k?)
      else none
    SpillEnvModels calleeSpInt frameLo summary.calleeEntry
      (enterCallState callerSt summary.calleeParams args calleeSp) walk?
      (if useWalk then summary.entryClean else true)
      calleeK? := by
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    simpa [checkSpillCallSummary] using
      spillCall_sound callerSp calleeSpInt frameLo callerEnv postEnv dst? args summary callerSt
        calleeSp callerWritten hCaller hCalleeSp hCheck hBoxSp
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    let valLe := spillValLeCall boxCtx? callerWritten callerEnv.maxAccCountGe callerEnv.hasAcc0NonDup
    simp only [checkSpillCallSummary, Bool.and_eq_true, Bool.true_and, Bool.or_eq_true, ↓reduceIte] at hCheck
    obtain ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩ := hCaller
    have hMaxAcc := callerEnv.maxAccCountGe_sound hRegs
    have hAcc0 := callerEnv.hasAcc0NonDup_sound hRegs
    let fnArg := fun r => rebaseCallArg (callerSp - calleeSpInt) true (callerEnv.get r)
    have hArgMod : ∀ r, (fnArg r).ModelsWalk ws k calleeSpInt frameLo (callerSt.vregs r) := fun r =>
      rebaseCallArg_modelsWalk (hRegs r)
    have hSpC : ((enterCallState callerSt summary.calleeParams args calleeSp).stackPtr.toNat : Int) =
        calleeSpInt := by
      simpa [enterCallState, bindParallelVals_stackPtr] using hCalleeSp
    have hMemC : summary.entryClean = true → ∀ a : UInt64, IsWalkHeaderByte ws a →
        (enterCallState callerSt summary.calleeParams args calleeSp).mem a = ws.initMem a := by
      intro hEC a ha
      rw [enterCallState, bindParallelVals_mem]
      exact hMem (hEntryClean rfl hEC) a ha
    have hSlotsC : ∀ sl ∈ rebaseStackSlots (callerSp - calleeSpInt) callerEnv.stackSlots,
        StackSlotModels calleeSpInt frameLo ws
          (enterCallState callerSt summary.calleeParams args calleeSp) sl.1 sl.2 :=
      rebaseStackSlots_sound (by simp [enterCallState]) hExtra.2.1
    have hBoxesC : ∀ bs ∈ callEntryBoxSlots callerEnv summary.calleeParams args (callerSp - calleeSpInt),
        BoxSlotModels calleeSpInt frameLo ws
          (enterCallState callerSt summary.calleeParams args calleeSp) bs.1 bs.2.1 bs.2.2 :=
      callEntryBoxSlots_sound hRegs hExtra.2.1 hExtra.2.2
    have hCeRegs : ∀ r,
        ((callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSpInt) true).get r).ModelsWalk
          ws k calleeSpInt frameLo ((enterCallState callerSt summary.calleeParams args calleeSp).vregs r) :=
      bindParallelVals_modelsWalk ws k calleeSpInt frameLo fnArg callerSt.vregs hArgMod
        summary.calleeParams.toList args.toList ⟨[], [], [], []⟩ _ (fun _ => trivial)
    have hAffC : ∀ rel ∈ callEntryAffRels callerEnv summary.calleeParams args,
        rel.Models (enterCallState callerSt summary.calleeParams args calleeSp) := by
      intro rel hRel
      unfold callEntryAffRels at hRel
      dsimp only at hRel
      split at hRel
      · rename_i hNd
        have hMapArg : ∀ r p,
            (match (summary.calleeParams.toList.zip args.toList).find? (·.2 == r) with
              | some (p0, _) => some p0 | none => none) = some p →
            (enterCallState callerSt summary.calleeParams args calleeSp).vregs p = callerSt.vregs r := by
          intro r p hM
          cases hF : (summary.calleeParams.toList.zip args.toList).find? (·.2 == r) with
          | none =>
            rw [hF] at hM
            cases hM
          | some pa =>
            rw [hF] at hM
            rcases Option.some.inj hM with rfl
            have hMem := List.mem_of_find?_eq_some hF
            have hEq := beq_iff_eq.mp (List.find?_some (p := fun (x : VReg × VReg) => x.2 == r) hF)
            exact bindParallelVals_vregs_nodup _ summary.calleeParams.toList (args.toList.map callerSt.vregs)
              hNd pa.1 (callerSt.vregs r) (mem_zip_map_snd (hEq ▸ hMem))
        obtain ⟨rel0, hRel0Mem, hIn⟩ := List.mem_flatMap.mp hRel
        cases rel0 with
        | accSpan b o? rem pad =>
          dsimp only at hIn
          cases hB : (match (summary.calleeParams.toList.zip args.toList).find? (·.2 == b) with
              | some (p0, _) => some p0 | none => none) with
          | none =>
            rw [hB] at hIn
            cases hIn
          | some b' =>
            cases hRm : (match (summary.calleeParams.toList.zip args.toList).find? (·.2 == rem) with
                | some (p0, _) => some p0 | none => none) with
            | none =>
              rw [hB, hRm] at hIn
              cases hIn
            | some rem' =>
              rw [hB, hRm] at hIn
              have hVB := hMapArg b b' hB
              have hVR := hMapArg rem rem' hRm
              have h0 := hExtra.1 (.accSpan b o? rem pad) hRel0Mem
              cases o? with
              | none =>
                rcases List.mem_cons.mp hIn with rfl | hProm
                · simp only [AffRel.Models, hVB, hVR] at h0 ⊢
                  exact h0
                · obtain ⟨⟨pCur, aCur⟩, hPairMem, hSome⟩ := List.mem_filterMap.mp hProm
                  cases hG : callerEnv.get aCur with
                  | const c =>
                    rw [hG] at hSome
                    dsimp only at hSome
                    by_cases hLeC : c.toNat ≤ pad
                    · simp only [hLeC, ↓reduceIte] at hSome
                      rcases Option.some.inj hSome with rfl
                      have hVC : (enterCallState callerSt summary.calleeParams args calleeSp).vregs pCur =
                          callerSt.vregs aCur :=
                        bindParallelVals_vregs_nodup { callerSt with vregs := fun _ => 0, stackPtr := calleeSp }
                          summary.calleeParams.toList (args.toList.map callerSt.vregs) hNd pCur
                          (callerSt.vregs aCur) (mem_zip_map_snd hPairMem)
                      have hModC := hRegs aCur
                      rw [hG] at hModC
                      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hModC
                      simp only [AffRel.Models, Option.elim, hVB, hVR, hVC, hModC] at h0 ⊢
                      exact ⟨h0.1, by omega⟩
                    · simp only [hLeC, ↓reduceIte] at hSome
                      cases hSome
                  | _ =>
                    rw [hG] at hSome
                    cases hSome
              | some o =>
                dsimp only at hIn
                cases hO : (match (summary.calleeParams.toList.zip args.toList).find? (·.2 == o) with
                    | some (p0, _) => some p0 | none => none) with
                | none =>
                  rw [hO] at hIn
                  cases hIn
                | some o' =>
                  rw [hO] at hIn
                  rcases List.mem_singleton.mp hIn with rfl
                  have hVO := hMapArg o o' hO
                  simp only [AffRel.Models, Option.elim, hVB, hVR, hVO] at h0 ⊢
                  exact h0
        | _ => cases hIn
      · cases hRel
    cases hFix : callFixedIdx? callerEnv summary args (callerSp - calleeSpInt) valLe with
    | none =>
      rcases hCheck.1.1.2 with hLe | hOr
      · have hCeExtra : SpillEnvExtra calleeSpInt frameLo
            (callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSpInt) true)
            (enterCallState callerSt summary.calleeParams args calleeSp) ws :=
          ⟨hAffC, hSlotsC, hBoxesC⟩
        simpa [valLe, hFix] using spillEnv_leWith_sound_walk calleeSpInt frameLo valLe _ summary.calleeEntry _
          (some ws) summary.entryClean (if summary.fixesWalkIdx then k? else none)
          (fun h => nomatch h) (fun ws' hEq => by
            cases Option.some.inj hEq
            exact fun _ _ _ _ => spillValLeCall_modelsWalk hMaxAcc hAcc0 hBoxSp) hLe
          ⟨hSpC, hMemC, hCeExtra, k, by
            cases summary.fixesWalkIdx
            · exact trivial
            · exact hKEq, hk, hCeRegs⟩
      · have hBindSome : (callSomeAccBind? callerEnv summary args (callerSp - calleeSpInt) valLe).isSome = true :=
          hOr.resolve_left (by simp [valLe, hFix])
        obtain ⟨r0, hBind⟩ := Option.isSome_iff_exists.mp hBindSome
        unfold callSomeAccBind? at hBind
        dsimp only at hBind
        split at hBind
        · cases hBind
        · rename_i hNotBad
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
            List.isEmpty_iff] at hNotBad
          obtain ⟨⟨p0, _, hP0⟩, hAll⟩ := foldSingleOpt_inv hBind
          have hP0Eq : p0.1 = r0 := by
            unfold callSomeAccArg at hP0
            split at hP0
            · split at hP0
              · exact Option.some.inj (Option.some.inj hP0)
              · cases hP0
            · split at hP0
              · exact Option.some.inj (Option.some.inj hP0)
              · cases hP0
            · split at hP0
              · exact Option.some.inj (Option.some.inj hP0)
              · cases hP0
            · split at hP0
              · cases hP0
              · cases hP0
          rw [hP0Eq] at hP0
          obtain ⟨idx0, hIdx0Le, _, hR0Mod⟩ := callSomeAccArg_some_exists (hCeRegs r0) hP0
          have hExCal := callEntryExtra_of_slots hNotBad.1.1.2 hNotBad.1.2 hNotBad.2 hSlotsC hBoxesC
          simpa [valLe, hFix, hNotBad.1.1.1] using (show SpillEnvModels calleeSpInt frameLo summary.calleeEntry
              (enterCallState callerSt summary.calleeParams args calleeSp) (some ws)
              summary.entryClean none from
            ⟨hSpC, hMemC, hExCal, idx0, trivial, hIdx0Le, fun r => by
              by_cases hEq : r = r0
              · subst hEq
                exact hR0Mod
              · by_cases hMemE : ∃ v, (r, v) ∈ summary.calleeEntry.entries
                · rcases hMemE with ⟨v, hv⟩
                  rcases hAll (r, v) hv with hN | hS
                  · exact callSomeAccArg_none_models (fun _ _ => spillValLeCall_modelsWalk hMaxAcc hAcc0 hBoxSp)
                      (hCeRegs r) hN
                  · exfalso
                    apply hEq
                    unfold callSomeAccArg at hS
                    split at hS
                    · split at hS
                      · exact Option.some.inj (Option.some.inj hS)
                      · cases hS
                    · split at hS
                      · exact Option.some.inj (Option.some.inj hS)
                      · cases hS
                    · split at hS
                      · exact Option.some.inj (Option.some.inj hS)
                      · cases hS
                    · split at hS
                      · cases hS
                      · cases hS
                · simp [SpillEnv.get, getList_none r summary.calleeEntry.entries (fun v hv => hMemE ⟨v, hv⟩),
                    SpillVal.ModelsWalk, SpillVal.Models, spillAddr]⟩)
    | some idx =>
      have hIdxLe := callFixedIdx_idx_le hRegs hFix
      have hFixDef := hFix
      unfold callFixedIdx? at hFixDef
      dsimp only at hFixDef
      split at hFixDef
      · cases hFixDef
      · rename_i hNotBad
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
          List.isEmpty_iff] at hNotBad
        have hAll := (foldSingleOpt_inv hFixDef).2
        have hExCal := callEntryExtra_of_slots hNotBad.1.1 hNotBad.1.2 hNotBad.2 hSlotsC hBoxesC
        simpa [valLe, hFix] using (show SpillEnvModels calleeSpInt frameLo summary.calleeEntry
            (enterCallState callerSt summary.calleeParams args calleeSp) (some ws)
            summary.entryClean (if summary.fixesWalkIdx then some idx else none) from
          ⟨hSpC, hMemC, hExCal, idx, by
            cases summary.fixesWalkIdx
            · exact trivial
            · rfl, hIdxLe, fun r => by
            by_cases hMemE : ∃ v, (r, v) ∈ summary.calleeEntry.entries
            · rcases hMemE with ⟨v, hv⟩
              exact callFixedIdxArg_models (fun _ _ => spillValLeCall_modelsWalk hMaxAcc hAcc0 hBoxSp)
                hMaxAcc hIdxLe (hCeRegs r) (hAll (r, v) hv)
            · simp [SpillEnv.get, getList_none r summary.calleeEntry.entries (fun v hv => hMemE ⟨v, hv⟩),
                SpillVal.ModelsWalk, SpillVal.Models, spillAddr]⟩)
theorem spillCall_entry_callerBox_le (callerSp calleeSpInt frameLo : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) (callerSt : IRState)
    (calleeSp : UInt64) (callerWritten : List (Int × Int) := [])
    (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false) (accClean : Bool := true)
    {boxCtx? : Option BoxCallCtx}
    (hWalk : walk?.isSome = useWalk)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt walk? accClean)
    (hCalleeSp : (calleeSp.toNat : Int) = calleeSpInt)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary
      callerWritten useWalk boxCtx? = true) :
    let ce := callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSpInt) useWalk
    let calSt := enterCallState callerSt summary.calleeParams args calleeSp
    let valLe := spillValLeCall boxCtx? callerWritten (if useWalk then callerEnv.maxAccCountGe else 0)
      (useWalk && callerEnv.hasAcc0NonDup)
    (∀ sl ∈ summary.calleeEntry.stackSlots, sl.2.isCallerBox = false) ∧
    (∀ bs ∈ summary.calleeEntry.boxSlots, bs.2.2.isCallerBox = false) ∧
    (∀ r clean n ba, summary.calleeEntry.get r = .callerBox clean n ba →
      valLe (ce.get r) (.callerBox clean n ba) = true ∧
      match walk? with
      | none => (ce.get r).Models calleeSpInt frameLo (calSt.vregs r)
      | some ws => ∃ k ≤ ws.accs.length, (ce.get r).ModelsWalk ws k calleeSpInt frameLo (calSt.vregs r)) := by
  let ce := callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSpInt) useWalk
  let calSt := enterCallState callerSt summary.calleeParams args calleeSp
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    simp only [checkSpillCallSummary, Bool.and_eq_true, Bool.false_and, Bool.or_false,
      SpillEnv.leWith_eq, List.all_eq_true] at hCheck
    have hReb : ∀ r, (rebaseSpillVal (callerSp - calleeSpInt) (callerEnv.get r)).Models calleeSpInt frameLo
        (callerSt.vregs r) := fun r => rebaseSpillVal_models (hCaller.2 r)
    have hCeM : SpillEnvModels calleeSpInt frameLo ce calSt :=
      bindParallel_models calleeSpInt frameLo _ callerSt.vregs hReb
        summary.calleeParams.toList args.toList ⟨[], [], [], []⟩ _ ⟨hCalleeSp, fun _ => trivial⟩
    refine ⟨stackSlotsLe_noCallerBox hCheck.1.1.2.1.2, boxSlotsLe_noCallerBox hCheck.1.1.2.2,
      fun r clean n ba hGet => ?_⟩
    by_cases hMem : ∃ v, (r, v) ∈ summary.calleeEntry.entries
    · rcases hMem with ⟨v, hv⟩
      have hVL := hCheck.1.1.2.1.1.1 (r, v) hv
      rw [hGet] at hVL
      exact ⟨hVL, hCeM.2 r⟩
    · have hU : summary.calleeEntry.get r = .unknown :=
        getList_none r summary.calleeEntry.entries (fun v hv => hMem ⟨v, hv⟩)
      rw [hU] at hGet
      exact SpillVal.noConfusion hGet
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    simp only [checkSpillCallSummary, Bool.and_eq_true, Bool.true_and, Bool.or_eq_true, ↓reduceIte] at hCheck
    obtain ⟨_, _, _, k, _, hk, hRegs⟩ := hCaller
    let fnArg := fun r => rebaseCallArg (callerSp - calleeSpInt) true (callerEnv.get r)
    have hArgMod : ∀ r, (fnArg r).ModelsWalk ws k calleeSpInt frameLo (callerSt.vregs r) := fun r =>
      rebaseCallArg_modelsWalk (hRegs r)
    have hCeRegs : ∀ r, (ce.get r).ModelsWalk ws k calleeSpInt frameLo (calSt.vregs r) :=
      bindParallelVals_modelsWalk ws k calleeSpInt frameLo fnArg callerSt.vregs hArgMod
        summary.calleeParams.toList args.toList ⟨[], [], [], []⟩ _ (fun _ => trivial)
    rcases hCheck.1.1.2 with hLe | hFixOrBind
    · simp only [SpillEnv.leWith_eq, Bool.and_eq_true, List.all_eq_true] at hLe
      refine ⟨stackSlotsLe_noCallerBox hLe.1.2, boxSlotsLe_noCallerBox hLe.2,
        fun r clean n ba hGet => ?_⟩
      by_cases hMem : ∃ v, (r, v) ∈ summary.calleeEntry.entries
      · rcases hMem with ⟨v, hv⟩
        have hVL := hLe.1.1.1 (r, v) hv
        rw [hGet] at hVL
        exact ⟨hVL, k, hk, hCeRegs r⟩
      · have hU : summary.calleeEntry.get r = .unknown :=
          getList_none r summary.calleeEntry.entries (fun v hv => hMem ⟨v, hv⟩)
        rw [hU] at hGet
        exact SpillVal.noConfusion hGet
    · rcases hFixOrBind with hFixSome | hBindSome
      · obtain ⟨idx, hFix⟩ := Option.isSome_iff_exists.mp hFixSome
        unfold callFixedIdx? at hFix
        dsimp only at hFix
        split at hFix
        · cases hFix
        · rename_i hNotBad
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
            List.isEmpty_iff] at hNotBad
          have hAll := (foldSingleOpt_inv hFix).2
          refine ⟨stackSlotsLe_noCallerBox hNotBad.1.2, boxSlotsLe_noCallerBox hNotBad.2,
            fun r clean n ba hGet => ?_⟩
          by_cases hMem : ∃ v, (r, v) ∈ summary.calleeEntry.entries
          · rcases hMem with ⟨v, hv⟩
            have hArg := hAll (r, v) hv
            rw [hGet] at hArg
            simp only [callFixedIdxArg] at hArg
            split at hArg
            · rename_i hC
              exact ⟨(Bool.and_eq_true _ _ |>.mp hC).2, k, hk, hCeRegs r⟩
            · rcases hArg with h1 | h2
              · cases h1
              · cases h2
          · have hU : summary.calleeEntry.get r = .unknown :=
              getList_none r summary.calleeEntry.entries (fun v hv => hMem ⟨v, hv⟩)
            rw [hU] at hGet
            exact SpillVal.noConfusion hGet
      · obtain ⟨r0, hBind⟩ := Option.isSome_iff_exists.mp hBindSome
        unfold callSomeAccBind? at hBind
        dsimp only at hBind
        split at hBind
        · cases hBind
        · rename_i hNotBad
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
            List.isEmpty_iff] at hNotBad
          have hAll := (foldSingleOpt_inv hBind).2
          refine ⟨stackSlotsLe_noCallerBox hNotBad.1.2, boxSlotsLe_noCallerBox hNotBad.2,
            fun r clean n ba hGet => ?_⟩
          by_cases hMem : ∃ v, (r, v) ∈ summary.calleeEntry.entries
          · rcases hMem with ⟨v, hv⟩
            have hArg := hAll (r, v) hv
            rw [hGet] at hArg
            simp only [callSomeAccArg] at hArg
            split at hArg
            · rename_i hC
              exact ⟨(Bool.and_eq_true _ _ |>.mp hC).2, k, hk, hCeRegs r⟩
            · rcases hArg with h1 | h2
              · cases h1
              · cases h2
          · have hU : summary.calleeEntry.get r = .unknown :=
              getList_none r summary.calleeEntry.entries (fun v hv => hMem ⟨v, hv⟩)
            rw [hU] at hGet
            exact SpillVal.noConfusion hGet
/-- `rebaseReturnVal` of what models a callee's value models it in the caller. -/
private theorem rebaseReturnVal_models {callerSp calleeSpInt calleeFrameLo frameLo : Int} {v : SpillVal} {b : UInt64}
    (hFrame : frameLo ≤ calleeFrameLo) (h : v.Models calleeSpInt calleeFrameLo b) :
    (rebaseReturnVal (calleeSpInt - callerSp) v).Models callerSp frameLo b := by
  cases v
  all_goals simp only [SpillVal.Models, spillAddr] at h
  case regionPtr bl bh l h' =>
    simp [rebaseReturnVal, SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.Models, spillAddr]
    omega
  case stackPtr bl bh l h' =>
    simp only [rebaseReturnVal]
    split
    · simp only [SpillVal.Models, spillAddr]
      omega
    · simp only [SpillVal.Models, spillAddr]
  all_goals simp only [rebaseReturnVal, SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.Models, spillAddr]
  all_goals try exact trivial
  all_goals try exact h

/-- The second result of a call, without the account walk. -/
theorem callSiteWordVal_sound {callerSp calleeSpInt calleeFrameLo frameLo : Int} {v : SpillVal} {b : UInt64}
    (hFrame : frameLo ≤ calleeFrameLo) (h : v.Models calleeSpInt calleeFrameLo b) :
    (callSiteWordVal false v (calleeSpInt - callerSp)).Models callerSp frameLo b := by
  unfold callSiteWordVal callRetVal
  simp only [Bool.false_eq_true, ite_false]
  split
  · simpa using rebaseReturnVal_models hFrame h
  · exact trivial

/-- The second result of a call, with the account walk: whatever the walk index of the caller. -/
theorem callSiteWordVal_sound_walk {ws : SpillWalkSpec} {k kr : Nat}
    {callerSp calleeSpInt calleeFrameLo frameLo : Int} {v : SpillVal} {b : UInt64}
    (hFrame : frameLo ≤ calleeFrameLo) (h0 : v.ModelsWalk ws kr calleeSpInt calleeFrameLo b) :
    (callSiteWordVal true v (calleeSpInt - callerSp)).ModelsWalk ws k callerSp frameLo b := by
  have h := anyAccount_models h0
  unfold callSiteWordVal callRetVal
  simp only [ite_true]
  generalize anyAccount v = v at h ⊢
  split
  · rename_i hFree
    by_cases hIsW : (true && v.isWalk && !v.isCallerBox) = true
    · simp only [hIsW, ↓reduceIte]
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hIsW
      exact modelsWalk_sp_indep hIsW.1 hIsW.2 (modelsWalk_k_indep hFree h)
    · simp only [hIsW]
      have hSan : (rebaseReturnVal (calleeSpInt - callerSp) v).Models callerSp frameLo b := by
        cases v
        all_goals simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at h
        case regionPtr bl bh l h' =>
          simp [rebaseReturnVal, SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.Models, spillAddr]
          omega
        case stackPtr bl bh l h' =>
          simp only [rebaseReturnVal]
          split
          · simp only [SpillVal.Models, spillAddr]
            omega
          · simp only [SpillVal.Models, spillAddr]
        all_goals simp only [rebaseReturnVal, SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.Models, spillAddr]
        all_goals try exact trivial
        all_goals try exact h
      exact modelsWalk_of_models (rebaseReturnVal_isWalk _ _) hSan
  · exact trivial

theorem spillReturn_sound_walk (callerSp calleeSpInt calleeFrameLo frameLo : Int)
    (callerEnv postEnv : SpillEnv) (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerSt : IRState) (retVal : UInt64) (retMem : UInt64 → UInt8)
    (callerWritten : List (Int × Int) := []) (walk? : Option SpillWalkSpec := none)
    (useWalk : Bool := false) (accClean : Bool := true) (k? : Option Nat := none)
    {boxCtx? : Option BoxCallCtx}
    (hWalk : walk?.isSome = useWalk)
    (hEntryClean : useWalk = true → summary.entryClean = true → accClean = true)
    (hFrame : frameLo ≤ calleeFrameLo := by omega)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt walk? accClean k?)
    (hRet : match walk? with
      | none => summary.calleeRetVal.Models calleeSpInt calleeFrameLo retVal
      | some ws =>
        let valLe := spillValLeCall boxCtx? callerWritten callerEnv.maxAccCountGe callerEnv.hasAcc0NonDup
        let calleeK? := if summary.fixesWalkIdx then
          (callFixedIdx? callerEnv summary args (callerSp - calleeSpInt) valLe).orElse (fun _ => k?)
          else none
        (summary.preservesAccClean = true → accClean = true →
          ∀ a : UInt64, IsWalkHeaderByte ws a → retMem a = ws.initMem a) ∧
        ∃ kr ≤ ws.accs.length,
          (summary.fixesWalkIdx = true → calleeK? = some kr) ∧
          summary.calleeRetVal.ModelsWalk ws kr calleeSpInt calleeFrameLo retVal)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary
      callerWritten useWalk boxCtx? = true) :
    let keepClean := useWalk && summary.preservesAccClean
    SpillEnvModels callerSp frameLo postEnv
      (returnToCallerState callerSt dst? retVal retMem) walk?
      (if useWalk && !keepClean then false else accClean) k? := by
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    exact spillReturn_sound callerSp calleeSpInt calleeFrameLo frameLo callerEnv postEnv dst? args
      summary callerSt retVal retMem callerWritten hFrame hCaller hRet hCheck
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    let valLe := spillValLeCall boxCtx? callerWritten callerEnv.maxAccCountGe callerEnv.hasAcc0NonDup
    simp only [checkSpillCallSummary, Bool.and_eq_true, Bool.true_and, ↓reduceIte] at hCheck
    obtain ⟨hSp, _, hExtra, k, hKEq, hk, hRegs⟩ := hCaller
    obtain ⟨hRetMem, kr, hkr, hKrEq, hRetW⟩ := hRet
    let rvAbs := callSiteRetVal true callerEnv summary args (calleeSpInt - callerSp) valLe
    have hRvMod : rvAbs.ModelsWalk ws k callerSp frameLo retVal := by
      dsimp only [rvAbs, callSiteRetVal]
      simp only [↓reduceIte]
      have hNeg : -(calleeSpInt - callerSp) = callerSp - calleeSpInt := by omega
      rw [hNeg]
      have hNonWalk : ∀ (v : SpillVal), v.ModelsWalk ws kr calleeSpInt calleeFrameLo retVal →
          (rebaseReturnVal (calleeSpInt - callerSp) v).ModelsWalk ws k callerSp frameLo retVal := by
        intro v hV
        have hSan : (rebaseReturnVal (calleeSpInt - callerSp) v).Models callerSp frameLo retVal := by
          cases v
          all_goals simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hV
          case regionPtr bl bh l h =>
            simp [rebaseReturnVal, SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.Models, spillAddr]
            omega
          case stackPtr bl bh l h =>
            simp only [rebaseReturnVal]
            split
            · simp only [SpillVal.Models, spillAddr]
              omega
            · simp only [SpillVal.Models, spillAddr]
          all_goals simp only [rebaseReturnVal, SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.Models, spillAddr]
          all_goals try exact trivial
          all_goals try exact hV
        exact modelsWalk_of_models (rebaseReturnVal_isWalk _ _) hSan
      cases hFix : summary.fixesWalkIdx with
      | false =>
        dsimp only [callRetVal]
        by_cases hIsW : (true && summary.calleeRetVal.isWalk && !summary.calleeRetVal.isCallerBox) = true
        · simp only [hIsW, ↓reduceIte]
          simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hIsW
          cases hFree : summary.calleeRetVal.isWalkIdxFree with
          | true => exact modelsWalk_sp_indep hIsW.1 hIsW.2 (modelsWalk_k_indep hFree hRetW)
          | false =>
            exact absurd (by
              simp [SpillCallSummary.fixesWalkIdx, hFree] at hFix) (fun x => x)
        · simp only [hIsW]
          exact hNonWalk _ hRetW
      | true =>
        simp only [↓reduceIte]
        cases hFIdx : callFixedIdx? callerEnv summary args (callerSp - calleeSpInt) valLe with
        | some idx =>
          dsimp only
          split
          · rename_i hRetEq
            have hKr : idx = kr := by
              have hEq := hKrEq hFix
              simp [valLe, hFix, hFIdx] at hEq
              exact hEq
            subst hKr
            rw [beq_iff_eq.mp hRetEq] at hRetW
            exact ⟨hRetW.1, callerEnv.minIx_sound hRegs, fun h => Bool.noConfusion h, hRetW.2.2⟩
          · exact trivial
        | none =>
          dsimp only [callRetVal]
          by_cases hIsW : (true && summary.calleeRetVal.isWalk && !summary.calleeRetVal.isCallerBox) = true
          · simp only [hIsW, ↓reduceIte]
            simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hIsW
            have hKSome := hKrEq hFix
            simp [valLe, hFix, hFIdx] at hKSome
            rw [hKSome] at hKEq
            rw [hKEq]
            exact modelsWalk_sp_indep hIsW.1 hIsW.2 hRetW
          · simp only [hIsW]
            exact hNonWalk _ hRetW
    let afterRet0 := match dst? with | some d => callerEnv.set d rvAbs | none => callerEnv
    let afterRet : SpillEnv := ⟨afterRet0.entries, afterRet0.affRels, [], []⟩
    have hAfterRegs : ∀ r, (afterRet.get r).ModelsWalk ws k callerSp frameLo
        ((returnToCallerState callerSt dst? retVal retMem).vregs r) := fun r => by
      cases dst? with
      | none => exact hRegs r
      | some d =>
        by_cases hrd : r = d
        · subst hrd
          simpa [afterRet, afterRet0, returnToCallerState, SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hRvMod
        · simp only [afterRet, afterRet0, returnToCallerState, SpillEnv.set, SpillEnv.get, SpillEnv.getList,
            beq_false_of_ne (Ne.symm hrd), Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne _ d r retVal hrd]
          exact hRegs r
    have hAfterAff : ∀ rel ∈ afterRet.affRels,
        rel.Models (returnToCallerState callerSt dst? retVal retMem) := by
      intro rel hRel
      cases dst? with
      | none => exact hExtra.1 rel hRel
      | some d =>
        have h0 := (spillEnvExtra_setVReg (ws := ws) (sp := callerSp) (frameLo := frameLo)
          (av := rvAbs) (cv := retVal) hExtra).1 rel hRel
        cases rel
        all_goals simpa [AffRel.Models, returnToCallerState, IRState.setMem, IRState.setVReg] using h0
    have hSpR : ((returnToCallerState callerSt dst? retVal retMem).stackPtr.toNat : Int) = callerSp := by
      cases dst?
      all_goals simpa [returnToCallerState] using hSp
    apply spillEnv_le_sound_walk callerSp frameLo afterRet postEnv
      (returnToCallerState callerSt dst? retVal retMem) (some ws) _ k? hCheck.2
    cases hPres : summary.preservesAccClean
    · simp only [Bool.and_false, Bool.not_false, Bool.and_true, ↓reduceIte]
      exact ⟨hSpR, fun hF => Bool.noConfusion hF,
        ⟨hAfterAff, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩, k, hKEq, hk, hAfterRegs⟩
    · simp only [Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hSpR, fun hAC a ha => by
        cases dst?
        all_goals simpa [returnToCallerState] using hRetMem hPres hAC a ha,
        ⟨hAfterAff, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩, k, hKEq, hk, hAfterRegs⟩
/-! ## 6. Concrete Multi-Block IR Witness and Negative Tests -/
/-- Concrete pointer equals a valid non-duplicate account header in `ws`. -/
def IsNonDupAccPtr (ws : SpillWalkSpec) (w : UInt64) : Prop :=
  ∃ j : Nat, ∃ hj : j < ws.accs.length,
    (ws.accs[j]'hj).isDup = false ∧ w = accPtr ACC_MEM_LO ws.accs j

def _root_.LeanSVM.Compiler.SpillVal.isNonDupAcc : SpillVal → Bool
  | .accWalk false .nonDup | .accWalk false (.fixed _ _ true) | .accWalk false (.someAcc true) => true
  | _ => false

theorem isNonDupAcc_modelsWalk {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64} (hNd : v.isNonDupAcc = true)
    (hMod : v.ModelsWalk ws k sp frameLo w) : IsNonDupAccPtr ws w := by
  cases v with
  | accWalk step kind =>
    cases step with
    | true => cases hNd
    | false =>
      cases kind with
      | nonDup => exact ⟨k, hMod.1.1, hMod.1.2, hMod.2⟩
      | fixed idx m nd =>
        cases nd with
        | false => cases hNd
        | true =>
          obtain ⟨_, _, hF, hW⟩ := hMod
          obtain ⟨hk, hIs⟩ := hF rfl
          exact ⟨idx, hk, hIs, hW⟩
      | someAcc nd =>
        cases nd with
        | false => cases hNd
        | true =>
          obtain ⟨idx, hk, hIs, hW⟩ := hMod
          exact ⟨idx, hk, hIs rfl, hW⟩
      | _ => cases hNd
  | _ => cases hNd

theorem accPtr_inj_le_nonDup {ws : SpillWalkSpec} {i j : Nat}
    (hi : i ≤ ws.accs.length) (hj : j < ws.accs.length)
    (hNd : (ws.accs[j]'hj).isDup = false)
    (heq : accPtr ACC_MEM_LO ws.accs i = accPtr ACC_MEM_LO ws.accs j) : i = j := by
  by_cases hLt : i < ws.accs.length
  · exact ws.valid.accPtr_inj hLt hj heq
  · exfalso
    have hEqLen : i = ws.accs.length := by omega
    subst hEqLen
    have hRoom := accOffsetNat_nonDup_dataLen_room hj hNd
    have hpi := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
    have hpj := ws.valid.accPtr_toNat (Nat.le_of_lt hj)
    have hLenOff : LeanSVM.Verify.accOffsetNat ws.accs ws.accs.length = LeanSVM.Verify.totalAccsBytes ws.accs := by
      simp [LeanSVM.Verify.totalAccsBytes]
    have heqNat := congrArg UInt64.toNat heq
    omega

def _root_.LeanSVM.Compiler.SpillVal.upgradeFixedNonDup (idx : Nat) : SpillVal → SpillVal
  | .accWalk false (.fixed i m false) =>
      if i == idx then .accWalk false (.fixed i m true) else .accWalk false (.fixed i m false)
  | .accWalkOff (.fixed i m false) off =>
      if i == idx then .accWalkOff (.fixed i m true) off else .accWalkOff (.fixed i m false) off
  | v => v

def _root_.LeanSVM.Compiler.SpillVal.upgradeWalkNonDup : SpillVal → SpillVal
  | .accWalk false .any | .accWalk false .inBounds => .accWalk false .nonDup
  | .accWalkOff .any off | .accWalkOff .inBounds off => .accWalkOff .nonDup off
  | v => v

def SpillEnv.upgradeFixedNonDupEnv (idx : Nat) (env : SpillEnv) : SpillEnv :=
  ⟨env.entries.map fun p => (p.1, p.2.upgradeFixedNonDup idx),
   env.affRels,
   env.stackSlots.map fun sl => (sl.1, sl.2.upgradeFixedNonDup idx),
   env.boxSlots.map fun bs => (bs.1, bs.2.1, bs.2.2.upgradeFixedNonDup idx)⟩

def SpillEnv.refineNonDupOne (env : SpillEnv) (r : VReg) : SpillEnv :=
  match env.get r with
  | .accWalk false (.fixed idx _ false) => env.upgradeFixedNonDupEnv idx
  | .inputPtr lo hi =>
      if lo == 8 && hi == 8 then (env.upgradeFixedNonDupEnv 0).setValOnly r (.accWalk false (.fixed 0 0 true))
      else env
  | .accWalk false .any | .accWalk false .inBounds =>
      ⟨env.entries.map fun p => (p.1, p.2.upgradeWalkNonDup), env.affRels, env.stackSlots, env.boxSlots⟩
  | .accWalk false (.someAcc false) => env.setValOnly r (.accWalk false (.someAcc true))
  | _ => env

def SpillEnv.refineNonDup (env : SpillEnv) (rs : List VReg) : SpillEnv :=
  rs.foldl SpillEnv.refineNonDupOne env

def SpillEnv.refineAcc0NonDup (env : SpillEnv) (d : VReg) : SpillEnv :=
  (env.upgradeFixedNonDupEnv 0).setValOnly d (.acc0 (.state 0 true))

private theorem upgradeFixedNonDup_modelsWalk {ws : SpillWalkSpec} {k idx : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64}
    (hNd : ∃ hk : idx < ws.accs.length, (ws.accs[idx]'hk).isDup = false)
    (hMod : v.ModelsWalk ws k sp frameLo w) :
    (v.upgradeFixedNonDup idx).ModelsWalk ws k sp frameLo w := by
  cases v with
  | accWalk step kind =>
    cases step with
    | true => exact hMod
    | false =>
      cases kind with
      | fixed i m nd =>
        cases nd with
        | true => exact hMod
        | false =>
          dsimp only [SpillVal.upgradeFixedNonDup]
          split
          · rename_i hEq
            have hI : i = idx := beq_iff_eq.mp hEq
            subst hI
            exact ⟨hMod.1, hMod.2.1, fun _ => hNd, hMod.2.2.2⟩
          · exact hMod
      | _ => exact hMod
  | accWalkOff kind off =>
    cases kind with
    | fixed i m nd =>
      cases nd with
      | true => exact hMod
      | false =>
        dsimp only [SpillVal.upgradeFixedNonDup]
        split
        · rename_i hEq
          have hI : i = idx := beq_iff_eq.mp hEq
          subst hI
          obtain ⟨h1, h2, _, h4, h5, h6⟩ := hMod
          refine ⟨h1, h2, fun _ => hNd, h4, ?_, h6⟩
          simp only [WalkKind.maxOff, Bool.false_eq_true, ↓reduceIte] at h5 ⊢
          omega
        · exact hMod
    | _ => exact hMod
  | _ => exact hMod

private theorem upgradeFixedNonDup_idxFree (idx : Nat) (v : SpillVal)
    (hF : v.isWalkIdxFree = true) : (v.upgradeFixedNonDup idx).isWalkIdxFree = true := by
  cases v with
  | accWalk step kind =>
    cases step with
    | true => exact hF
    | false =>
      cases kind with
      | fixed i m nd =>
        cases nd with
        | true => exact hF
        | false =>
          dsimp only [SpillVal.upgradeFixedNonDup]
          split
          all_goals rfl
      | _ => exact hF
  | accWalkOff kind off =>
    cases kind with
    | fixed i m nd =>
      cases nd with
      | true => exact hF
      | false =>
        dsimp only [SpillVal.upgradeFixedNonDup]
        split
        all_goals rfl
    | _ => exact hF
  | _ => exact hF

private theorem upgradeWalkNonDup_modelsWalk {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64}
    (hNd : ∃ hk : k < ws.accs.length, (ws.accs[k]'hk).isDup = false)
    (hMod : v.ModelsWalk ws k sp frameLo w) :
    v.upgradeWalkNonDup.ModelsWalk ws k sp frameLo w := by
  cases v with
  | accWalk step kind =>
    cases step with
    | true => exact hMod
    | false =>
      cases kind with
      | any | inBounds => exact ⟨hNd, hMod.2⟩
      | _ => exact hMod
  | accWalkOff kind off =>
    cases kind with
    | any | inBounds =>
      obtain ⟨_, h0, hMax, hW⟩ := hMod
      refine ⟨hNd, h0, ?_, hW⟩
      simp only [WalkKind.maxOff] at hMax ⊢
      omega
    | _ => exact hMod
  | _ => exact hMod

private theorem spillEnv_upgradeFixedNonDupEnv_sound_walk {ws : SpillWalkSpec} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {accClean : Bool} {k? : Option Nat} {idx : Nat}
    (hMod : SpillEnvModels sp frameLo env st (some ws) accClean k?)
    (hIdxNd : ∃ hk0 : idx < ws.accs.length, (ws.accs[idx]'hk0).isDup = false) :
    SpillEnvModels sp frameLo (env.upgradeFixedNonDupEnv idx) st (some ws) accClean k? := by
  obtain ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩ := hMod
  refine ⟨hSp, hMem, ⟨hAff, fun sl hSl => ?_, fun bs hBs => ?_⟩, k, hK, hk, fun r' => ?_⟩
  · obtain ⟨sl0, hSl0, rfl⟩ := List.mem_map.mp hSl
    obtain ⟨hA, hB, hF, hS⟩ := hSlots sl0 hSl0
    exact ⟨hA, hB, upgradeFixedNonDup_idxFree idx sl0.2 hF, upgradeFixedNonDup_modelsWalk hIdxNd hS⟩
  · obtain ⟨bs0, hBs0, rfl⟩ := List.mem_map.mp hBs
    obtain ⟨hO, hA, hB, hC, hF, hS⟩ := hBoxes bs0 hBs0
    exact ⟨hO, hA, hB, hC, upgradeFixedNonDup_idxFree idx bs0.2.2 hF,
      upgradeFixedNonDup_modelsWalk hIdxNd hS⟩
  · change (SpillEnv.getList (env.entries.map fun p => (p.1, p.2.upgradeFixedNonDup idx)) r').ModelsWalk
      ws k sp frameLo (st.vregs r')
    rw [getList_mapVals _ rfl]
    exact upgradeFixedNonDup_modelsWalk hIdxNd (hRegs r')

theorem spillEnv_refineAcc0NonDup_sound_walk {ws : SpillWalkSpec} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {accClean : Bool} {k? : Option Nat} {d : VReg}
    (hMod : SpillEnvModels sp frameLo env st (some ws) accClean k?)
    (h0Nd : ∃ hk0 : 0 < ws.accs.length, (ws.accs[0]'hk0).isDup = false) :
    SpillEnvModels sp frameLo (env.refineAcc0NonDup d) st (some ws) accClean k? := by
  obtain ⟨hSp, hMem, hExtra, k, hK, hk, hRegs⟩ := spillEnv_upgradeFixedNonDupEnv_sound_walk hMod h0Nd
  refine ⟨hSp, hMem, hExtra, k, hK, hk, fun r' => ?_⟩
  dsimp only [SpillEnv.refineAcc0NonDup, SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList]
  split
  · exact h0Nd
  · exact hRegs r'

theorem spillEnv_refineNonDupOne_sound_walk {ws : SpillWalkSpec} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {accClean : Bool} {k? : Option Nat} {r : VReg}
    (hMod : SpillEnvModels sp frameLo env st (some ws) accClean k?)
    (hNd : IsNonDupAccPtr ws (st.vregs r)) :
    SpillEnvModels sp frameLo (env.refineNonDupOne r) st (some ws) accClean k? := by
  obtain ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩ := hMod
  obtain ⟨j, hj, hjNd, hW⟩ := hNd
  have hModR := hRegs r
  dsimp only [SpillEnv.refineNonDupOne]
  cases hG : env.get r with
  | accWalk step kind =>
    cases step with
    | true => exact ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩
    | false =>
      cases kind with
      | fixed idx m nd =>
        cases nd with
        | true => exact ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩
        | false =>
          rw [hG] at hModR
          have hEq : idx = j := accPtr_inj_le_nonDup hModR.1 hj hjNd (hModR.2.2.2.symm.trans hW)
          exact spillEnv_upgradeFixedNonDupEnv_sound_walk
            ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩ (hEq ▸ ⟨hj, hjNd⟩)
      | any | inBounds =>
        rw [hG] at hModR
        have hEq : k = j := accPtr_inj_le_nonDup hk hj hjNd (hModR.2.symm.trans hW)
        have hKNd : ∃ hk0 : k < ws.accs.length, (ws.accs[k]'hk0).isDup = false := hEq ▸ ⟨hj, hjNd⟩
        refine ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, fun r' => ?_⟩
        change (SpillEnv.getList (env.entries.map fun p => (p.1, p.2.upgradeWalkNonDup)) r').ModelsWalk
          ws k sp frameLo (st.vregs r')
        rw [getList_mapVals _ rfl]
        exact upgradeWalkNonDup_modelsWalk hKNd (hRegs r')
      | someAcc nd =>
        cases nd with
        | true => exact ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩
        | false =>
          refine ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, fun r' => ?_⟩
          dsimp only [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList]
          split
          · rename_i hRR
            have hEqR : r = r' := beq_iff_eq.mp hRR
            subst hEqR
            exact ⟨j, hj, fun _ => hjNd, hW⟩
          · exact hRegs r'
      | _ => exact ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩
  | inputPtr lo hi =>
    dsimp only
    split
    · rename_i h8
      simp only [Bool.and_eq_true, beq_iff_eq] at h8
      rcases h8 with ⟨rfl, rfl⟩
      rw [hG] at hModR
      have hW8 : st.vregs r = accPtr ACC_MEM_LO ws.accs 0 := by
        simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hModR
        rw [accWalk_zero]
        have hLo8 : (ACC_MEM_LO + 8).toNat = 0x400000008 := rfl
        exact UInt64.toNat_inj.mp (by omega)
      have hEq : 0 = j := accPtr_inj_le_nonDup (Nat.zero_le _) hj hjNd (hW8.symm.trans hW)
      have h0Nd : ∃ hk0 : 0 < ws.accs.length, (ws.accs[0]'hk0).isDup = false := hEq ▸ ⟨hj, hjNd⟩
      obtain ⟨hSp1, hMem1, hExtra1, k1, hK1, hk1, hRegs1⟩ :=
        spillEnv_upgradeFixedNonDupEnv_sound_walk
          ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩ h0Nd
      refine ⟨hSp1, hMem1, hExtra1, k1, hK1, hk1, fun r' => ?_⟩
      dsimp only [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList]
      split
      · rename_i hRR
        have hEqR : r = r' := beq_iff_eq.mp hRR
        subst hEqR
        exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ => h0Nd, hW8⟩
      · exact hRegs1 r'
    · exact ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩
  | _ => exact ⟨hSp, hMem, ⟨hAff, hSlots, hBoxes⟩, k, hK, hk, hRegs⟩

theorem spillEnv_refineNonDup_sound_walk {ws : SpillWalkSpec} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {accClean : Bool} {k? : Option Nat} {rs : List VReg}
    (hMod : SpillEnvModels sp frameLo env st (some ws) accClean k?)
    (hNd : ∀ r ∈ rs, IsNonDupAccPtr ws (st.vregs r)) :
    SpillEnvModels sp frameLo (env.refineNonDup rs) st (some ws) accClean k? := by
  induction rs generalizing env with
  | nil => exact hMod
  | cons r rest ih =>
    exact ih (spillEnv_refineNonDupOne_sound_walk hMod (hNd r (List.mem_cons_self ..)))
      (fun r' hr' => hNd r' (List.mem_cons_of_mem _ hr'))

private def wE0 : SpillEnv := { entries := [(0, .inputPtr 0 0)] }
private def wJ : SpillEnv := { entries := [(4, .inputPtr 0 16), (1, .const 16)] }
private def wP : SpillEnv := { entries := [(5, .range 0 100), (4, .inputPtr 0 16), (1, .const 16)] }
private def wSum : SpillCallSummary :=
  ⟨#[10], { entries := [(10, .inputPtr 0 16)] }, .range 0 100, [], [], false, false, .unknown, .unknown⟩
/-- Multi-block witness: pointer arithmetic + 2-way branch join + spill-disjoint store + call/return,
    with non-tautological `frameLo = STACK_MEM_HI = 0x300000000`. -/
theorem witness_multiblock_sound (st0 st1 st2 st3 : IRState) (takeLeft : Bool)
    (retVal : UInt64) (retMem : UInt64 → UInt8) (h0 : SpillEnvModels 0x200001000 0x300000000 wE0 st0)
    (hS1 : evalIRStmt (.constImm 1 16) st0 = some st1) (hS2 : evalIRStmt (.binOp .add64 2 0 1) st1 = some st2)
    (hStore : evalIRStmt (.store .b8 4 0 1) (bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2) = some st3)
    (hRet : wSum.calleeRetVal.Models 0x200002000 0x300000000 retVal) :
    let stJ := bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2
    SpillEnvModels 0x200001000 0x300000000 wP (returnToCallerState st3 (some 5) retVal retMem) ∧
    spillRegionDisjointFromSpills 0x200001000 0x300000000 (stJ.vregs 4 + signExt16 0) 8 := by
  have hE1 : SpillEnvModels 0x200001000 0x300000000 { entries := [(1, .const 16), (0, .inputPtr 0 0)] } st1 :=
    spillTransfer_sound _ _ 64 wE0 _ _ _ _ h0 hS1 (by decide)
  have h2 : SpillEnvModels 0x200001000 0x300000000
      { entries := [(2, .inputPtr 16 16), (1, .const 16), (0, .inputPtr 0 0)] } st2 :=
    spillTransfer_sound _ _ 64 _ _ _ _ _ hE1 hS2 (by decide)
  have hJ : SpillEnvModels 0x200001000 0x300000000 wJ (bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2) := by
    cases takeLeft
    · exact spillBlockEntry_sound _ _ _ _ #[4] #[0] st2 h2 (by decide)
    · exact spillBlockEntry_sound _ _ _ _ #[4] #[2] st2 h2 (by decide)
  exact ⟨spillReturn_sound (boxCtx? := none) 0x200001000 0x200002000 0x300000000 0x300000000 wJ wP (some 5)
      #[4] wSum st3 retVal retMem [] (Int.le_refl _)
      (spillTransfer_sound _ _ 64 wJ wJ _ _ _ hJ hStore (by decide)) hRet (by decide),
    spillStore_disjoint_spills _ _ 64 wJ wJ .b8 4 1 0 _ (by omega) hJ (by decide)⟩
/-- Negative tests: unsound join narrowing, unsafe store, invalid transfer, syscall invalidation/writes,
    and unsound call return. -/
theorem negative_unsound_rejected :
    checkSpillEdge { entries := [(0, .inputPtr 0 16)] } { entries := [(4, .inputPtr 8 16)] } #[4] #[0] = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 { entries := [(0, .unknown)] } { entries := [(0, .unknown)] }
      (.store .b8 0 0 0) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 { entries := [] } { entries := [(1, .range 0 3)] }
      (.constImm 1 5) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 { entries := [(0, .inputPtr 0 0)] } { entries := [(0, .inputPtr 0 0)] }
      (.syscall (some 0) "sol_log_64_" #[]) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 { entries := [(0, .unknown), (2, .const 8)] } { entries := [] }
      (.syscall none "sol_memcpy_" #[0, 1, 2]) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 { entries := [] } { entries := [] }
      (.syscall none "sol_invoke_signed_c" #[]) = false ∧
    checkSpillCallSummary 0x200001000 0x200002000 { entries := [] } { entries := [(5, .range 0 10)] } (some 5) #[]
      ⟨#[], { entries := [] }, .unknown, [], [], false, false, .unknown, .unknown⟩ = false := by decide
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillTransfer.")
end LeanSVM.Compiler.SpillTransfer
