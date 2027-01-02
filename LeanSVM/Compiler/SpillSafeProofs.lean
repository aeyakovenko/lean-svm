/- Local facts about the spill-write abstraction. No whole-interpreter simulation is claimed. -/
import LeanSVM.Compiler.SpillSafe
import LeanSVM.Verify.Layout
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler

open LeanSVM LeanSVM.Verify

/-- Integer addresses describe half-open regions without silently wrapping the endpoint. -/
def spillRegionDisjointFromSpills (_sp frameLo : Int) (addr : UInt64) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → (addr.toNat : Int) + i < 0x200000000 ∨
    frameLo ≤ (addr.toNat : Int) + i

/-- Where the frames of 32 nested calls end, the most the certifier supports: every frame lies below it and every
buffer of `alloc` above it, so an address at or above it is private to no frame (`framesEnd_eq_frameTop`). -/
notation "framesEnd" => (0x200021000)

/-- Frame coordinates are relative to `sp`. A box must start above the caller's spill region.
    Unknown values impose no constraint. Account provenance is projected by `spillAddr`.
    Walk-domain constructors require a validated serialized input (`ModelsWalk`). -/
def SpillVal.Models (sp frameLo : Int) (v : SpillVal) (w : UInt64) : Prop :=
  match spillAddr v with
  | .bot | .accCount | .accCountGe .. | .accRem .. | .accIxLen | .acc0 _ | .ixBound ..
  | .accIdx .. | .accDupByte | .accWalkDataLen | .accWalkStride .. => False
  | .accWalk false (.accRead rem) => 0x400000000 ≤ w.toNat ∧ w.toNat + rem < 2 ^ 64
  | .accWalkOff (.accRead rem) off => 0 ≤ off ∧ off < (rem : Int) ∧
      0x400000000 ≤ w.toNat ∧ w.toNat + (rem - off.toNat) < 2 ^ 64
  | .accWalk .. | .accWalkOff .. => False
  | .const c => w = c
  | .inputPtr l h => 0x400000000 + l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ 0x400000000 + h
  | .stackPtr bl bh l h => frameLo ≤ sp + bl ∧ bl ≤ l ∧ h ≤ bh ∧
      sp + l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ sp + h
  -- Offsets from the entry frame's `r10`: the address does not depend on the depth.
  | .regionPtr bl bh l h => frameLo ≤ 0x200001000 + bl ∧ bl ≤ l ∧ h ≤ bh ∧
      0x200001000 + l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ 0x200001000 + h
  | .purePtrBox n => frameLo ≤ (w.toNat : Int) ∧ (w.toNat : Int) + n ≤ 2^64
  -- `n` bytes that hold no private byte: below the callee's frames, in the input, or inside the alloc region.
  | .callerBox _ n z => 0x200000000 ≤ (w.toNat : Int) ∧ (w.toNat : Int) + (n : Int) ≤ 2 ^ 64 ∧
      ((w.toNat : Int) + (n : Int) ≤ sp - 4096 ∨ 0x300000000 ≤ (w.toNat : Int) ∨
        (frameLo ≤ (w.toNat : Int) ∧ framesEnd ≤ (w.toNat : Int) ∧ (w.toNat : Int) + (n : Int) ≤ 0x20003FFF8)) ∧
      (z = .belowAcc → (w.toNat : Int) + (n : Int) ≤ 0x400000000)
  | .range l h | .header _ _ l h | .numAccsSub _ l h | .stride _ _ _ l h =>
      l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h
  | .modRange neg hi => neg + hi < 2 ^ 64 ∧ (w.toNat ≤ hi ∨ 2 ^ 64 - neg ≤ w.toNat)
  | .bits l h mask value => l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h ∧
      w &&& mask = value &&& mask
  | .numAccs l h => l ≤ w.toNat ∧ w.toNat ≤ h
  | .noFrame floor room => ∀ i : Nat, i < room →
      (w.toNat + i) % 2 ^ 64 < 0x200000000 ∨ 0x400000000 ≤ (w.toNat + i) % 2 ^ 64 ∨
        (0x200001000 + floor ≤ (((w.toNat + i) % 2 ^ 64 : Nat) : Int) ∧ (w.toNat + i) % 2 ^ 64 < 0x20003FFF8)
  | _ => True

/-- Validated serialized-input witness backing loop-invariant account-walk values. -/
structure SpillWalkSpec where
  s0    : SvmState
  accs  : List SerializedAccSpec
  ixLen : UInt64
  valid : ValidSerializedInput s0 ACC_MEM_LO accs ixLen

abbrev SpillWalkSpec.initMem (ws : SpillWalkSpec) : UInt64 → UInt8 := ws.s0.mem

/-- Account-walk header metadata bytes: `accCount`, each account's `dupByte`,
    each non-dup account's `dataLen`, and `ixLen`. -/
def IsWalkHeaderByte (ws : SpillWalkSpec) (a : UInt64) : Prop :=
  (ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat + 8) ∨
  (∃ i, ∃ hi : i < ws.accs.length,
    a.toNat = (accPtr ACC_MEM_LO ws.accs i).toNat ∨
    ((ws.accs[i]'hi).isDup = false ∧
      (accPtr ACC_MEM_LO ws.accs i).toNat + 80 ≤ a.toNat ∧
      a.toNat < (accPtr ACC_MEM_LO ws.accs i).toNat + 88)) ∨
  ((accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat ≤ a.toNat ∧
    a.toNat < (accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat + 8)

theorem IsWalkHeaderByte.ge_accLo {ws : SpillWalkSpec} {a : UInt64}
    (h : IsWalkHeaderByte ws a) : ACC_MEM_LO.toNat ≤ a.toNat := by
  rcases h with ⟨hLo, _⟩ | ⟨i, hi, hEq | ⟨_, hLo, _⟩⟩ | ⟨hLo, _⟩
  · exact hLo
  · have := ws.valid.accPtr_toNat (Nat.le_of_lt hi)
    omega
  · have := ws.valid.accPtr_toNat (Nat.le_of_lt hi)
    omega
  · have := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
    omega

theorem belowAcc_not_walkHeader {ws : SpillWalkSpec} {w : UInt64} {n : Nat}
    (hHi : (w.toNat : Int) + (n : Int) ≤ 0x400000000) :
    ∀ j < n, ¬ IsWalkHeaderByte ws (w + UInt64.ofNat j) := by
  intro j hj ha
  have hGe := ha.ge_accLo
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hAdd : (w + UInt64.ofNat j).toNat = w.toNat + j := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def WalkKind.Satisfies (ws : SpillWalkSpec) (k : Nat) : WalkKind → Prop
  | .any      => k ≤ ws.accs.length
  | .inBounds => k < ws.accs.length
  | .nonDup   => ∃ hk : k < ws.accs.length, (ws.accs[k]'hk).isDup = false
  | .dup      => ∃ hk : k < ws.accs.length, (ws.accs[k]'hk).isDup = true
  | .atEnd    => k = ws.accs.length
  | .atEndIx m => k = ws.accs.length ∧ m ≤ ws.ixLen.toNat
  | .fixed idx m nd => k = idx ∧ idx ≤ ws.accs.length ∧ m ≤ ws.ixLen.toNat ∧
      (nd = true → ∃ hk : idx < ws.accs.length, (ws.accs[idx]'hk).isDup = false)
  | .someAcc _ | .nonDupOr _ | .progId | .ixSpan _ | .accRead _ => True

def WalkKind.le : WalkKind → WalkKind → Bool
  | .accRead r1, .accRead r2 => decide (r2 ≤ r1)
  | k1, .accRead r2 => decide ((r2 : Int) ≤ k1.maxOff)
  | .atEndIx m1, .atEndIx m2 => decide (m2 ≤ m1)
  | .atEndIx _, .atEnd => true
  | .atEnd, .atEnd => true
  | .fixed i1 m1 nd1, .fixed i2 m2 nd2 => decide (i1 = i2 ∧ m2 ≤ m1 ∧ (nd2 = true → nd1 = true))
  | .someAcc nd1, .someAcc nd2 => decide (nd2 = true → nd1 = true)
  | .fixed _ _ true, .someAcc _ => true
  | .nonDup, .someAcc _ => true
  | .inBounds, .someAcc false | .dup, .someAcc false => true
  | .nonDupOr i1, .nonDupOr i2 => decide (i1 = i2)
  | .fixed i1 _ false, .nonDupOr i2 => decide (i1 = i2)
  | .fixed _ _ true, .nonDupOr _ | .nonDup, .nonDupOr _ | .someAcc true, .nonDupOr _ => true
  | .progId, .progId => true
  | .ixSpan r1, .ixSpan r2 => decide (r2 ≤ r1)
  | .atEnd, _ | _, .atEnd | .atEndIx _, _ | _, .atEndIx _ | .fixed _ _ _, _ | _, .fixed _ _ _
  | .someAcc _, _ | _, .someAcc _ | .nonDupOr _, _ | _, .nonDupOr _
  | .progId, _ | _, .progId | .ixSpan _, _ | _, .ixSpan _ | .accRead _, _ => false
  | a, b => a == b || b == .any || (b == .inBounds && (a == .nonDup || a == .dup))

def SpillVal.isWalkStep : SpillVal → Bool
  | .accWalk .. | .accWalkOff .. | .accIdx .. | .accDupByte
  | .accWalkDataLen | .accWalkStride .. => true
  | _ => false

def SpillVal.isWalk (v : SpillVal) : Bool :=
  v.isWalkStep || match v with
    | .accCount | .accCountGe .. | .accRem .. | .accIxLen | .acc0 _ | .ixBound ..
    | .callerBox _ _ .hdrSafe => true
    | _ => false

def SpillVal.isWalkIdxFree : SpillVal → Bool
  | .accCount | .accCountGe .. | .accRem .. | .accIxLen | .acc0 _ | .ixBound ..
  | .callerBox ..
  | .accWalk false .atEnd | .accWalk false (.atEndIx _) | .accWalk false (.fixed _ _ _)
  | .accWalk false (.someAcc _) | .accWalk false (.nonDupOr _) | .accWalk false .progId
  | .accWalk false (.ixSpan _) | .accWalk false (.accRead _)
  | .accWalkOff .atEnd _ | .accWalkOff (.atEndIx _) _ | .accWalkOff (.fixed _ _ _) _
  | .accWalkOff (.someAcc _) _ | .accWalkOff (.nonDupOr _) _ | .accWalkOff .progId _
  | .accWalkOff (.ixSpan _) _ | .accWalkOff (.accRead _) _ => true
  | v => !v.isWalk

/-- The word of a loop counter in the walk's step at account `k`, of `len` accounts. -/
def WalkDir.Holds (len k : Nat) (w : UInt64) : WalkDir → Prop
  | .down => w = UInt64.ofNat (len - k)
  | .up base hi => base ≤ k ∧ w = UInt64.ofNat (k - base) ∧ w.toNat ≤ hi

theorem WalkDir.le_sound {d1 d2 : WalkDir} {len k : Nat} {w : UInt64} (le : d1.le d2 = true)
    (holds : d1.Holds len k w) : d2.Holds len k w := by
  cases d1
  all_goals cases d2
  all_goals try exact Bool.noConfusion le
  · exact holds
  · simp only [WalkDir.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at le
    exact ⟨le.1 ▸ holds.1, le.1 ▸ holds.2.1, Nat.le_trans holds.2.2 le.2⟩

def SpillVal.ModelsWalk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (v : SpillVal) (w : UInt64) : Prop :=
  match v with
  | .accCount => w = UInt64.ofNat ws.accs.length
  | .accCountGe m hi => m ≤ ws.accs.length ∧ w = UInt64.ofNat ws.accs.length ∧ w.toNat ≤ hi
  | .accRem idx hi => idx ≤ ws.accs.length ∧ w = UInt64.ofNat (ws.accs.length - idx) ∧ w.toNat ≤ hi
  | .accIxLen => w = ws.ixLen
  | .acc0 .dupByte => ∃ _hk : 0 < ws.accs.length,
      w = UInt64.ofNat (ws.initMem (accPtr ACC_MEM_LO ws.accs 0)).toNat
  | .acc0 (.state idx isNonDup) => ∃ hk : idx < ws.accs.length, (ws.accs[idx]'hk).isDup = !isNonDup
  | .acc0 .dataLen => ∃ hk : 0 < ws.accs.length,
      (ws.accs[0]'hk).isDup = false ∧ w = (ws.accs[0]'hk).dataLen
  | .acc0 (.stride idx aligned) => ∃ hk : idx < ws.accs.length,
      (ws.accs[idx]'hk).isDup = false ∧
      w = if aligned then (ws.accs[idx]'hk).stride else (ws.accs[idx]'hk).dataLen + ABI.accStrideRoundAdd
  | .acc0 (.fixedDup idx) => ∃ _hk : idx < ws.accs.length,
      w = UInt64.ofNat (ws.initMem (accPtr ACC_MEM_LO ws.accs idx)).toNat
  | .acc0 (.fixedDataLen idx minLen) => ∃ hk : idx < ws.accs.length,
      (ws.accs[idx]'hk).isDup = false ∧ minLen ≤ (ws.accs[idx]'hk).dataLen.toNat ∧
      w = (ws.accs[idx]'hk).dataLen
  | .acc0 (.fixedDataBound idx slack below) => ∃ hk : idx < ws.accs.length,
      (ws.accs[idx]'hk).isDup = false ∧ w.toNat + slack ≤ (ws.accs[idx]'hk).dataLen.toNat ∧ w.toNat ≤ below
  | .ixBound base step lo hi =>
      0 ≤ lo ∧ lo ≤ hi ∧ lo ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ hi ∧
      base + w.toNat * step ≤ ws.ixLen.toNat
  | .accWalk false .atEnd => w = accPtr ACC_MEM_LO ws.accs ws.accs.length
  | .accWalk false (.atEndIx m) => m ≤ ws.ixLen.toNat ∧ w = accPtr ACC_MEM_LO ws.accs ws.accs.length
  | .accWalk false (.fixed idx m nd) => idx ≤ ws.accs.length ∧ m ≤ ws.ixLen.toNat ∧
      (nd = true → ∃ hk : idx < ws.accs.length, (ws.accs[idx]'hk).isDup = false) ∧
      w = accPtr ACC_MEM_LO ws.accs idx
  | .accWalk false (.someAcc nd) => ∃ idx : Nat, ∃ hk : idx < ws.accs.length,
      (nd = true → (ws.accs[idx]'hk).isDup = false) ∧
      w = accPtr ACC_MEM_LO ws.accs idx
  | .accWalk false (.nonDupOr idx) =>
      (∃ j : Nat, ∃ hj : j < ws.accs.length, (ws.accs[j]'hj).isDup = false ∧
        w = accPtr ACC_MEM_LO ws.accs j) ∨
      (idx ≤ ws.accs.length ∧ w = accPtr ACC_MEM_LO ws.accs idx)
  | .accWalk false .progId => w = accPtr ACC_MEM_LO ws.accs ws.accs.length + 8 + ws.ixLen
  | .accWalk false (.ixSpan rem) => ∃ baseOff : Nat, baseOff + rem ≤ 40 + ws.ixLen.toNat ∧
      w = accPtr ACC_MEM_LO ws.accs ws.accs.length + UInt64.ofNat baseOff
  | .accWalk false (.accRead rem) => 0x400000000 ≤ w.toNat ∧ w.toNat + rem < 2 ^ 64
  | .accWalk false kind => kind.Satisfies ws k ∧ w = accPtr ACC_MEM_LO ws.accs k
  | .accWalk true kind => k + 1 ≤ ws.accs.length ∧ kind = .any ∧
      w = accPtr ACC_MEM_LO ws.accs (k + 1)
  | .accWalkOff .atEnd off => 0 ≤ off ∧ off < 40 ∧
      w = accPtr ACC_MEM_LO ws.accs ws.accs.length + UInt64.ofNat off.toNat
  | .accWalkOff (.atEndIx m) off => m ≤ ws.ixLen.toNat ∧ 0 ≤ off ∧ off < 40 + (m : Int) ∧
      w = accPtr ACC_MEM_LO ws.accs ws.accs.length + UInt64.ofNat off.toNat
  | .accWalkOff (.fixed idx m nd) off => idx ≤ ws.accs.length ∧ m ≤ ws.ixLen.toNat ∧
      (nd = true → ∃ hk : idx < ws.accs.length, (ws.accs[idx]'hk).isDup = false) ∧
      0 ≤ off ∧ off < WalkKind.maxOff (.fixed idx m nd) ∧
      w = accPtr ACC_MEM_LO ws.accs idx + UInt64.ofNat off.toNat
  | .accWalkOff (.someAcc nd) off => 0 ≤ off ∧ off < WalkKind.maxOff (.someAcc nd) ∧
      ∃ idx : Nat, ∃ hk : idx < ws.accs.length,
        (nd = true → (ws.accs[idx]'hk).isDup = false) ∧
        w = accPtr ACC_MEM_LO ws.accs idx + UInt64.ofNat off.toNat
  | .accWalkOff (.nonDupOr idx) off => 0 ≤ off ∧ off < 8 ∧
      ((∃ j : Nat, ∃ hj : j < ws.accs.length, (ws.accs[j]'hj).isDup = false ∧
          w = accPtr ACC_MEM_LO ws.accs j + UInt64.ofNat off.toNat) ∨
       (idx ≤ ws.accs.length ∧ w = accPtr ACC_MEM_LO ws.accs idx + UInt64.ofNat off.toNat))
  | .accWalkOff .progId off => 0 ≤ off ∧ off < 32 ∧
      w = accPtr ACC_MEM_LO ws.accs ws.accs.length + 8 + ws.ixLen + UInt64.ofNat off.toNat
  | .accWalkOff (.ixSpan rem) off => 0 ≤ off ∧ off < (rem : Int) ∧
      ∃ totalOff : Nat, totalOff + (rem - off.toNat) ≤ 40 + ws.ixLen.toNat ∧
        w = accPtr ACC_MEM_LO ws.accs ws.accs.length + UInt64.ofNat totalOff
  | .accWalkOff (.accRead rem) off => 0 ≤ off ∧ off < (rem : Int) ∧
      0x400000000 ≤ w.toNat ∧ w.toNat + (rem - off.toNat) < 2 ^ 64
  | .accWalkOff kind off => kind.Satisfies ws k ∧ 0 ≤ off ∧
      off < kind.maxOff ∧
      w = accPtr ACC_MEM_LO ws.accs k + UInt64.ofNat off.toNat
  | .accIdx dir next inBounds =>
      (if next then k + 1 ≤ ws.accs.length ∧ !inBounds
       else k ≤ ws.accs.length ∧ (inBounds → k < ws.accs.length)) ∧
      dir.Holds ws.accs.length (if next then k + 1 else k) w
  | .accDupByte => ∃ _hk : k < ws.accs.length,
      w = UInt64.ofNat (ws.initMem (accPtr ACC_MEM_LO ws.accs k)).toNat
  | .accWalkDataLen => ∃ hk : k < ws.accs.length,
      (ws.accs[k]'hk).isDup = false ∧ w = (ws.accs[k]'hk).dataLen
  | .accWalkStride aligned => ∃ hk : k < ws.accs.length,
      (ws.accs[k]'hk).isDup = false ∧
      w = if aligned then (ws.accs[k]'hk).stride else (ws.accs[k]'hk).dataLen + ABI.accStrideRoundAdd
  | .callerBox cl n .hdrSafe =>
      (SpillVal.callerBox cl n .hdrSafe).Models sp frameLo w ∧
      ∀ j < n, ¬ IsWalkHeaderByte ws (w + UInt64.ofNat j)
  | _ => v.Models sp frameLo w

namespace SpillSafeProofs

/-- An address at or above the input base has `2^32` bytes outside every frame: a wrapped sum
    ends below `2^32`, under the stack. -/
theorem noFrame_of_input (sp frameLo : Int) (w : UInt64) (f : Int) (r : Nat)
    (hW : 0x400000000 ≤ w.toNat) (hr : r ≤ 4294967296) :
    (SpillVal.noFrame f r).Models sp frameLo w := by
  intro i hi
  have := w.toNat_lt
  by_cases h : w.toNat + i < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]; omega
  · omega

theorem noFrame_mono (sp frameLo : Int) (w : UInt64) {f f' : Int} {r r' : Nat} (hf : f ≤ f') (hr : r ≤ r')
    (m : (SpillVal.noFrame f' r').Models sp frameLo w) : (SpillVal.noFrame f r).Models sp frameLo w := by
  intro i hi
  rcases m i (Nat.lt_of_lt_of_le hi hr) with h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨by omega, h2⟩)

theorem noFrame_add (sp frameLo : Int) (w : UInt64) (f : Int) (r k : Nat) (hk : k ≤ r)
    (m : (SpillVal.noFrame f r).Models sp frameLo w) :
    (SpillVal.noFrame f (r - k)).Models sp frameLo (w + UInt64.ofNat k) := by
  intro i hi
  have hA : ((w + UInt64.ofNat k).toNat + i) % 2 ^ 64 = (w.toNat + (k + i)) % 2 ^ 64 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  rw [hA]
  exact m (k + i) (by omega)

theorem asNoFrame_models (sp frameLo : Int) (a : SpillVal) (w : UInt64) (f : Int) (r : Nat)
    (hA : asNoFrame a = some (f, r)) (m : a.Models sp frameLo w) :
    (SpillVal.noFrame f r).Models sp frameLo w := by
  unfold asNoFrame at hA
  split at hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    exact m
  · rename_i kind
    simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨_, rfl⟩ := hA
    cases kind <;> simp only [SpillVal.Models, spillAddr] at m
    exact noFrame_of_input sp frameLo w _ _ m.1 (Nat.le_refl _)
  · rename_i kind off
    simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨_, rfl⟩ := hA
    cases kind <;> simp only [SpillVal.Models, spillAddr] at m
    exact noFrame_of_input sp frameLo w _ _ m.2.2.1 (Nat.le_refl _)
  · rename_i bl bh l h
    split at hA
    case isFalse => cases hA
    rename_i hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    simp only [SpillVal.Models, spillAddr] at m
    have hTop : regionTop = 258040 := rfl
    intro i hi
    have := w.toNat_lt
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · split at hA
    case h_2 => cases hA
    rename_i l h hv
    split at hA
    case isFalse => cases hA
    rename_i hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨_, rfl⟩ := hA
    unfold SpillVal.Models at m
    rw [hv] at m
    exact noFrame_of_input sp frameLo w _ _ (by omega) (by omega)

/-- Accepted input offsets lie strictly above the entire SVM stack mapping. -/
theorem spillInput_disjoint_stack (l h : Int) (w : UInt64)
    (safe : spillInput l h = true)
    (bounds : 0x400000000 + l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ 0x400000000 + h) :
    0x300000000 < (w.toNat : Int) := by
  simp only [spillInput, Bool.and_eq_true, decide_eq_true_eq] at safe
  omega

/-- A checked writable region cannot overlap any caller spill slot. -/
theorem spillWritable_disjoint_spills (sp frameLo : Int) (p : SpillVal) (w : UInt64) (n : Nat)
    (frame : frameLo ≤ 0x300000000) (model : p.Models sp frameLo w)
    (safe : spillWritable p n = true) : spillRegionDisjointFromSpills sp frameLo w n := by
  unfold SpillVal.Models at model
  unfold spillWritable at safe
  cases hv : spillAddr p
  all_goals rw [hv] at model safe
  case noFrame f r =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, inputFloor] at safe
    obtain ⟨hf', hr⟩ := safe
    have hf : (8589930496 : Int) ≤ f := of_decide_eq_true hf'
    intro i hi
    have h := model i (Nat.lt_of_lt_of_le hi hr)
    have := w.toNat_lt
    by_cases hw : w.toNat + i < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw] at h
      omega
    · omega
  all_goals simp_all [spillRegionDisjointFromSpills, spillInput]
  all_goals omega

/-- Bounded addition is ordinary integer addition whenever its upper endpoint cannot wrap. -/
theorem spillBin_bounded_sound (sp frameLo l h : Int) (c w : UInt64)
    (lo : 0 ≤ l) (_order : l ≤ h) (hi : h + c.toNat < 2^64)
    (model : (SpillVal.range l h).Models sp frameLo w) :
    (spillBin .add64 (.range l h) (.const c)).Models sp frameLo (w + c) := by
  have bounds : l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h := model
  have wrap : w.toNat + c.toNat < 2^64 := by omega
  have good : 0 ≤ l + c.toNat ∧ l + c.toNat ≤ h + c.toNat ∧
      h + c.toNat < 18446744073709551616 := by omega
  have result : spillBin .add64 (.range l h) (.const c) = .range (l + c.toNat) (h + c.toNat) := by
    simp [spillBin, spillRange, good, show (BinOp.add64 == BinOp.add64) = true from rfl]
  rw [result]
  change l + c.toNat ≤ ((w + c).toNat : Int) ∧ ((w + c).toNat : Int) ≤ h + c.toNat
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt wrap]
  omega

/-- Singleton comparisons agree with the concrete evaluator, including signed comparisons. -/
theorem spillCmp_const_sound (op : CmpOp) (a b : UInt64) :
    spillCmp op (.const a) (.const b) = some (op.evalU64 a b) := by
  simp [spillCmp, spillRange]

/-- Every modeled word lies in the scalar projection, including pointer constructors. -/
theorem spillRange_models (sp frameLo : Int) (v : SpillVal) (w : UInt64)
    (model : v.Models sp frameLo w) :
    (spillRange v).1 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ (spillRange v).2 := by
  have size := w.toNat_lt
  cases v
  all_goals simp_all [SpillVal.Models, spillRange, spillAddr]
  all_goals omega

/-- Interval decisions are valid for every pair of concrete words in those intervals.
    `none` deliberately makes no claim about the comparison. -/
theorem spillCmp_sound (sp frameLo : Int) (op : CmpOp) (a b : SpillVal) (w z : UInt64) (r : Bool)
    (modelA : a.Models sp frameLo w) (modelB : b.Models sp frameLo z)
    (result : spillCmp op a b = some r) : op.evalU64 w z = r := by
  have ha := spillRange_models sp frameLo a w modelA
  have hb := spillRange_models sp frameLo b z modelB
  unfold spillCmp at result
  dsimp only at result
  split at result
  · rename_i single
    simp only [Bool.and_eq_true, beq_iff_eq] at single
    have aw : (spillRange a).1 = (w.toNat : Int) := by omega
    have bz : (spillRange b).1 = (z.toNat : Int) := by omega
    simpa [aw, bz] using result
  · cases op
    all_goals simp only [CmpOp.evalU64] at result ⊢
    all_goals try split at result
    all_goals try simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    all_goals try split at result
    all_goals try simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    all_goals try
      have hc : (CmpOp.eq == CmpOp.ne) = false := rfl
      rw [hc] at result
    all_goals try
      have hc : (CmpOp.ne == CmpOp.ne) = true := rfl
      rw [hc] at result
    all_goals try simp_all [← UInt64.toNat_inj]
    all_goals omega

/-- Joining two scalar intervals includes both original intervals. -/
theorem spillVal_join_sound (sp frameLo l h x y : Int) (w : UInt64)
    (model : (SpillVal.range l h).Models sp frameLo w ∨
      (SpillVal.range x y).Models sp frameLo w) :
    ((SpillVal.range l h).join (.range x y)).Models sp frameLo w := by
  by_cases same : l = x ∧ h = y
  · rcases same with ⟨rfl, rfl⟩
    simpa [SpillVal.join] using model
  · have neq : (SpillVal.range l h == SpillVal.range x y) = false := by simp_all
    simp only [SpillVal.join, neq]
    simp [SpillVal.Models, spillAddr, spillRange] at model ⊢
    omega

/-- What `spillRefine` reads from `.numAccsSub k l h`: the word is the account count minus `k` (it wraps
    when the count is below `k`), and lies in `[l, h]`. `SpillVal.Models` keeps only the interval. -/
def SpillVal.HoldsNumAccsSub (numAccs : UInt64) (k : Nat) (l h : Int) (w : UInt64) : Prop :=
  w = numAccs - UInt64.ofNat k ∧ l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h

/-- Joining two differences with the same `k` keeps the meaning, with and without widening. -/
theorem spillVal_join_numAccsSub_sound (numAccs w : UInt64) (k : Nat) (x y l h : Int) (widen : Bool)
    (model : SpillVal.HoldsNumAccsSub numAccs k x y w ∨ SpillVal.HoldsNumAccsSub numAccs k l h w) :
    ∃ lo hi, (SpillVal.numAccsSub k x y).join (.numAccsSub k l h) widen = .numAccsSub k lo hi ∧
      SpillVal.HoldsNumAccsSub numAccs k lo hi w := by
  have size := w.toNat_lt
  unfold SpillVal.HoldsNumAccsSub at model ⊢
  by_cases same : x = l ∧ y = h
  · rcases same with ⟨rfl, rfl⟩
    exact ⟨x, y, by simp [SpillVal.join], model.elim id id⟩
  · have neq : (SpillVal.numAccsSub k x y == SpillVal.numAccsSub k l h) = false := by simp_all
    refine ⟨if widen && decide (l < x) then 0 else min x l,
      if widen && decide (h > y) then 18446744073709551615 else max y h, ?_, ?_⟩
    · simp [SpillVal.join, neq, spillAddr]
    · refine ⟨by rcases model with m | m <;> exact m.1, ?_, ?_⟩ <;> split <;>
        rcases model with m | m <;> omega

/-- The wrap case: a refinement uses the meaning only when `k` accounts are already known to exist,
    and then the difference is exact, so at least `k + l` accounts exist. -/
theorem spillNumAccsSub_bound (numAccs w : UInt64) (k minAccounts : Nat) (l h : Int)
    (model : SpillVal.HoldsNumAccsSub numAccs k l h w)
    (known : k ≤ minAccounts) (le : minAccounts ≤ numAccs.toNat) : k + l.toNat ≤ numAccs.toNat := by
  obtain ⟨rfl, lo, _⟩ := model
  have size := numAccs.toNat_lt
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hk] at lo
  omega

/-- Once `k` accounts are known to exist, the difference is at least the known number minus `k`. So an interval that
    ends below that describes no run, and `spillRefine` may drop the state. -/
theorem spillNumAccsSub_atLeast (numAccs w : UInt64) (k minAccounts : Nat) (l h : Int)
    (model : SpillVal.HoldsNumAccsSub numAccs k l h w)
    (known : k ≤ minAccounts) (le : minAccounts ≤ numAccs.toNat) :
    ((minAccounts - k : Nat) : Int) ≤ (w.toNat : Int) ∧ ((minAccounts - k : Nat) : Int) ≤ h := by
  obtain ⟨rfl, _, hi⟩ := model
  have size := numAccs.toNat_lt
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hk] at hi ⊢
  omega

/-- Empty writes are disjoint even when the destination is an arbitrary word. -/
theorem emptyRegion_disjoint (sp frameLo : Int) (w : UInt64) :
    spillRegionDisjointFromSpills sp frameLo w 0 := by
  intro i hi
  omega

theorem walkKind_le_sound {ws : SpillWalkSpec} {k : Nat} {a b : WalkKind}
    (hLe : WalkKind.le a b = true) (hSat : a.Satisfies ws k) : b.Satisfies ws k := by
  cases a
  case fixed i1 m1 nd1 =>
    cases b with
    | fixed i2 m2 nd2 =>
      simp only [WalkKind.le, decide_eq_true_eq] at hLe
      exact ⟨hLe.1 ▸ hSat.1, hLe.1 ▸ hSat.2.1, Nat.le_trans hLe.2.1 hSat.2.2.1,
        fun hNd2 => hLe.1 ▸ hSat.2.2.2 (hLe.2.2 hNd2)⟩
    | accRead _ => trivial
    | someAcc _ => trivial
    | nonDupOr _ => trivial
    | _ => simp [WalkKind.le] at hLe
  all_goals cases b
  all_goals simp_all [WalkKind.le, WalkKind.Satisfies]
  all_goals first | exact Nat.le_of_lt hSat | exact Nat.le_of_lt hSat.1 | exact hSat.1 | omega

theorem modelsWalk_of_not_walkStep {ws : SpillWalkSpec} {k k' : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64} (hNo : v.isWalkStep = false)
    (hMod : v.ModelsWalk ws k sp frameLo w) : v.ModelsWalk ws k' sp frameLo w := by
  cases v
  case acc0 v0 =>
    cases v0
    all_goals exact hMod
  case callerBox _ _ z =>
    cases z
    all_goals exact hMod
  all_goals first | exact hMod | simp_all [SpillVal.isWalkStep]

theorem modelsWalk_of_models {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64} (hNo : v.isWalk = false)
    (hMod : v.Models sp frameLo w) : v.ModelsWalk ws k sp frameLo w := by
  cases v with
  | callerBox cl n z =>
    cases z
    all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
  | _ => simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]

theorem accWalk_zero (accs : List SerializedAccSpec) :
    accPtr ACC_MEM_LO accs 0 = ACC_MEM_LO + 8 := by
  unfold accPtr
  have h0 : accOffsetNat accs 0 = 0 := by
    cases accs
    · rfl
    · rfl
  simp [h0]

theorem accWalk_next_of_dup {ws : SpillWalkSpec} {k : Nat}
    (hk : k < ws.accs.length) (hDup : (ws.accs[k]'hk).isDup = true) :
    accPtr ACC_MEM_LO ws.accs k + 8 = accPtr ACC_MEM_LO ws.accs (k + 1) := by
  have hStride : (ws.accs[k]'hk).stride = 8 := by simp [SerializedAccSpec.stride, hDup]
  have hOff := accOffsetNat_succ hk
  have hTot := accOffsetNat_add_stride_le_total hk
  have hNW := ws.valid.noWrap
  have hpk := ws.valid.accPtr_toNat (Nat.le_of_lt hk)
  have hpk1 := ws.valid.accPtr_toNat (Nat.succ_le_of_lt hk)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  apply UInt64.toNat_inj.mp
  rw [hpk1, hOff, hStride]
  have hSumLt : (accPtr ACC_MEM_LO ws.accs k).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
    rw [hpk, h8]
    rw [hStride, h8] at hTot
    omega
  rw [u64_add_toNat_noWrap hSumLt, hpk, h8]
  omega

theorem accWalk_next_of_nonDup {ws : SpillWalkSpec} {k : Nat}
    (hk : k < ws.accs.length) (hNd : (ws.accs[k]'hk).isDup = false) :
    accPtr ACC_MEM_LO ws.accs k + (ws.accs[k]'hk).stride = accPtr ACC_MEM_LO ws.accs (k + 1) := by
  have hStride : (ws.accs[k]'hk).stride =
      ((ws.accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hNd]
  have hOff := accOffsetNat_succ hk
  have hTot := accOffsetNat_add_stride_le_total hk
  have hNW := ws.valid.noWrap
  have hpk := ws.valid.accPtr_toNat (Nat.le_of_lt hk)
  have hpk1 := ws.valid.accPtr_toNat (Nat.succ_le_of_lt hk)
  apply UInt64.toNat_inj.mp
  have hSumLt : (accPtr ACC_MEM_LO ws.accs k).toNat + (ws.accs[k]'hk).stride.toNat < 2 ^ 64 := by
    rw [hpk]
    omega
  rw [hpk1, hOff, u64_add_toNat_noWrap hSumLt, hpk]
  omega

theorem modelsWalk_k_indep {ws : SpillWalkSpec} {k1 k2 : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64} (hFree : v.isWalkIdxFree = true)
    (hMod : v.ModelsWalk ws k1 sp frameLo w) : v.ModelsWalk ws k2 sp frameLo w := by
  cases v
  case accWalk next kind =>
    cases next
    · cases kind
      all_goals simp [SpillVal.isWalkIdxFree, SpillVal.isWalk, SpillVal.isWalkStep] at hFree
      all_goals exact hMod
    · simp [SpillVal.isWalkIdxFree, SpillVal.isWalk, SpillVal.isWalkStep] at hFree
  case accWalkOff kind off =>
    cases kind
    all_goals simp [SpillVal.isWalkIdxFree, SpillVal.isWalk, SpillVal.isWalkStep] at hFree
    all_goals exact hMod
  case acc0 v0 =>
    cases v0
    all_goals exact hMod
  case callerBox _ _ z =>
    cases z
    all_goals exact hMod
  all_goals try simp [SpillVal.isWalkIdxFree, SpillVal.isWalk, SpillVal.isWalkStep] at hFree
  all_goals exact hMod

theorem accOffsetNat_nonDup_dataLen_room {ws : SpillWalkSpec} {k : Nat}
    (hk : k < ws.accs.length) (hNd : (ws.accs[k]'hk).isDup = false) :
    accOffsetNat ws.accs k + 88 + (ws.accs[k]'hk).dataLen.toNat + 10248 ≤ totalAccsBytes ws.accs := by
  have hSlot := ws.valid.slotsValid k hk
  unfold ValidAccSlot at hSlot
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hStr := (accStride_bounds (ws.accs[k]'hk).dataLen hSlot.2.2.2.2.2.2.2.2).1
  have hStrideEq : (ws.accs[k]'hk).stride =
      ((ws.accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hNd]
  have hAddTot := accOffsetNat_add_stride_le_total hk
  have hMaxPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [hStrideEq] at hAddTot
  omega

private theorem accOffsetNat_nonDup_room {ws : SpillWalkSpec} {k : Nat}
    (hk : k < ws.accs.length) (hNd : (ws.accs[k]'hk).isDup = false) :
    accOffsetNat ws.accs k + 10336 ≤ totalAccsBytes ws.accs := by
  have := accOffsetNat_nonDup_dataLen_room hk hNd
  omega

theorem accWalkOff_bounds {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {kind : WalkKind} {off : Int} {w : UInt64} {n : Nat}
    (hn : 0 < n) (hMod : (SpillVal.accWalkOff kind off).ModelsWalk ws k sp frameLo w)
    (hRange : 0 ≤ off ∧ off + (n : Int) ≤ kind.maxOff) :
    w.toNat + n < 2 ^ 64 ∧ 0x400000000 ≤ w.toNat := by
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hNW := ws.valid.noWrap
  cases kind with
  | atEnd =>
    rcases hMod with ⟨hOff0, hOffHi, rfl⟩
    have hpk := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
    have hOffTot := accOffsetNat_le_total (Nat.le_refl ws.accs.length)
    have hMaxOff : off.toNat + n ≤ 40 := by
      simp [WalkKind.maxOff] at hRange
      omega
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  | atEndIx m =>
    rcases hMod with ⟨hm, hOff0, hOffHi, rfl⟩
    have hpk := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
    have hOffTot := accOffsetNat_le_total (Nat.le_refl ws.accs.length)
    have hMaxOff : off.toNat + n ≤ 40 + m := by
      simp [WalkKind.maxOff] at hRange
      omega
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  | fixed idx m nd =>
    rcases hMod with ⟨hIdx, hm, hNd, hOff0, hOffHi, rfl⟩
    have hpk := ws.valid.accPtr_toNat hIdx
    have hOffTot := accOffsetNat_le_total hIdx
    cases nd with
    | false =>
      have hMaxOff : off.toNat + n ≤ 40 + m := by
        simp [WalkKind.maxOff] at hRange
        omega
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    | true =>
      obtain ⟨hk, hIsNd⟩ := hNd rfl
      have hRoom := accOffsetNat_nonDup_room hk hIsNd
      have hMaxOff : off.toNat + n ≤ max 10336 (40 + m) := by
        simp [WalkKind.maxOff] at hRange
        omega
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
  | someAcc nd =>
    rcases hMod with ⟨hOff0, hOffHi, idx, hk, hNd, rfl⟩
    have hpk := ws.valid.accPtr_toNat (Nat.le_of_lt hk)
    have hOffTot := accOffsetNat_le_total (Nat.le_of_lt hk)
    have hRoom : off.toNat + n ≤ totalAccsBytes ws.accs - accOffsetNat ws.accs idx + 40 := by
      cases nd with
      | false =>
        simp [WalkKind.maxOff] at hRange
        omega
      | true =>
        have := accOffsetNat_nonDup_room hk (hNd rfl)
        simp [WalkKind.maxOff] at hRange
        omega
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  | nonDupOr idx =>
    rcases hMod with ⟨hOff0, hOffHi, ⟨j, hj, _, rfl⟩ | ⟨hIdx, rfl⟩⟩
    · have hpk := ws.valid.accPtr_toNat (Nat.le_of_lt hj)
      have hOffTot := accOffsetNat_le_total (Nat.le_of_lt hj)
      have hMaxOff : off.toNat + n ≤ 8 := by
        simp [WalkKind.maxOff] at hRange
        omega
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    · have hpk := ws.valid.accPtr_toNat hIdx
      have hOffTot := accOffsetNat_le_total hIdx
      have hMaxOff : off.toNat + n ≤ 8 := by
        simp [WalkKind.maxOff] at hRange
        omega
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
  | progId =>
    rcases hMod with ⟨hOff0, hOffHi, rfl⟩
    have hpk := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
    have hOffTot := accOffsetNat_le_total (Nat.le_refl ws.accs.length)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMaxOff : off.toNat + n ≤ 32 := by
      simp [WalkKind.maxOff] at hRange
      omega
    have hP8 : (accPtr ACC_MEM_LO ws.accs ws.accs.length + 8).toNat =
        (accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), h8]
    have hPIx : (accPtr ACC_MEM_LO ws.accs ws.accs.length + 8 + ws.ixLen).toNat =
        (accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat + 8 + ws.ixLen.toNat := by
      rw [u64_add_toNat_noWrap (by
        rw [hP8]
        omega), hP8]
    rw [u64_add_ofNat_toNat_noWrap (by
      rw [hPIx]
      omega), hPIx]
    omega
  | ixSpan rem =>
    rcases hMod with ⟨hOff0, hOffHi, totalOff, hTotOff, rfl⟩
    have hpk := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
    have hOffTot := accOffsetNat_le_total (Nat.le_refl ws.accs.length)
    have hMaxOff : off.toNat + n ≤ rem := by
      simp [WalkKind.maxOff] at hRange
      omega
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  | accRead rem =>
    rcases hMod with ⟨hOff0, hOffHi, hLo, hHi⟩
    have hMaxOff : off.toNat + n ≤ rem := by
      simp [WalkKind.maxOff] at hRange
      omega
    omega
  | nonDup =>
    rcases hMod with ⟨⟨hk, hNd⟩, hOff0, hOffHi, rfl⟩
    have hpk := ws.valid.accPtr_toNat (Nat.le_of_lt hk)
    have hRoom := accOffsetNat_nonDup_room hk hNd
    have hMaxOff : off.toNat + n ≤ 10336 := by
      simp [WalkKind.maxOff] at hRange
      omega
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  | any | inBounds | dup =>
    rcases hMod with ⟨hSat, hOff0, hOffHi, rfl⟩
    have hkLe : k ≤ ws.accs.length := by
      first
      | exact hSat
      | exact Nat.le_of_lt hSat
      | exact Nat.le_of_lt hSat.1
    have hpk := ws.valid.accPtr_toNat hkLe
    have hOffTot := accOffsetNat_le_total hkLe
    have hMaxOff : off.toNat + n ≤ 8 := by
      simp [WalkKind.maxOff] at hRange
      omega
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega

theorem accWalk_accRead_of_kind {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {kind : WalkKind} {w : UInt64} {r : Nat}
    (hMod : (SpillVal.accWalk false kind).ModelsWalk ws k sp frameLo w)
    (hLe : (r : Int) ≤ kind.maxOff) :
    0x400000000 ≤ w.toNat ∧ w.toNat + r < 2 ^ 64 := by
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hNW := ws.valid.noWrap
  have hFromOff0 : (0 : Int) < kind.maxOff →
      (SpillVal.accWalkOff kind 0).ModelsWalk ws k sp frameLo w →
      0x400000000 ≤ w.toNat ∧ w.toNat + r < 2 ^ 64 := by
    intro hPos hOff0
    by_cases hr : 0 < r
    · have hBd := accWalkOff_bounds hr hOff0 ⟨Int.le_refl _, by omega⟩
      exact ⟨hBd.2, hBd.1⟩
    · have hBd := accWalkOff_bounds (n := 1) (by omega) hOff0 ⟨Int.le_refl _, by omega⟩
      have hLt := w.toNat_lt
      exact ⟨hBd.2, by omega⟩
  cases kind with
  | accRead r1 =>
    rcases hMod with ⟨hLo, hHi⟩
    simp [WalkKind.maxOff] at hLe
    exact ⟨hLo, by omega⟩
  | ixSpan r1 =>
    rcases hMod with ⟨bOff, hbOff, rfl⟩
    have hpk := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
    have hOffTot := accOffsetNat_le_total (Nat.le_refl ws.accs.length)
    simp [WalkKind.maxOff] at hLe
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  | any | inBounds | nonDup | dup =>
    refine hFromOff0 (by simp [WalkKind.maxOff]) ?_
    exact ⟨hMod.1, Int.le_refl _, by simp [WalkKind.maxOff], by simpa using hMod.2⟩
  | atEnd =>
    dsimp only [SpillVal.ModelsWalk] at hMod
    refine hFromOff0 (by simp [WalkKind.maxOff]) ?_
    exact ⟨Int.le_refl _, by omega, by simpa using hMod⟩
  | atEndIx m =>
    refine hFromOff0 (by
      simp [WalkKind.maxOff]
      omega) ?_
    exact ⟨hMod.1, Int.le_refl _, by omega, by simpa using hMod.2⟩
  | fixed idx m nd =>
    refine hFromOff0 (by
      cases nd
      all_goals simp [WalkKind.maxOff]
      all_goals omega) ?_
    exact ⟨hMod.1, hMod.2.1, hMod.2.2.1, Int.le_refl _, by
      cases nd
      all_goals simp [WalkKind.maxOff]
      all_goals omega, by simpa using hMod.2.2.2⟩
  | someAcc nd =>
    obtain ⟨idx, hk, hNd, hW⟩ := hMod
    refine hFromOff0 (by
      cases nd
      all_goals simp [WalkKind.maxOff]) ?_
    exact ⟨Int.le_refl _, by
      cases nd
      all_goals simp [WalkKind.maxOff], idx, hk, hNd, by simpa using hW⟩
  | nonDupOr idx =>
    refine hFromOff0 (by simp [WalkKind.maxOff]) ?_
    rcases hMod with ⟨j, hj, hNd, hW⟩ | ⟨hIdx, hW⟩
    · exact ⟨Int.le_refl _, by omega, Or.inl ⟨j, hj, hNd, by simpa using hW⟩⟩
    · exact ⟨Int.le_refl _, by omega, Or.inr ⟨hIdx, by simpa using hW⟩⟩
  | progId =>
    dsimp only [SpillVal.ModelsWalk] at hMod
    refine hFromOff0 (by simp [WalkKind.maxOff]) ?_
    exact ⟨Int.le_refl _, by omega, by simpa using hMod⟩

theorem spillRange_modelsWalk {ws : SpillWalkSpec} {k : Nat} (sp frameLo : Int)
    (v : SpillVal) (w : UInt64) (model : v.ModelsWalk ws k sp frameLo w) :
    (spillRange v).1 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ (spillRange v).2 := by
  have size := w.toNat_lt
  have hByte : ∀ b : UInt8, (UInt64.ofNat b.toNat).toNat < 256 := fun b => by
    have h8 := UInt8.toNat_lt b
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h8 (by decide))]
    exact h8
  cases v
  case accDupByte =>
    rcases model with ⟨_, rfl⟩
    have _ := hByte (ws.initMem (accPtr ACC_MEM_LO ws.accs k))
    simp only [spillRange]
    omega
  case acc0 v0 =>
    cases v0 with
    | dupByte =>
      rcases model with ⟨_, rfl⟩
      have _ := hByte (ws.initMem (accPtr ACC_MEM_LO ws.accs 0))
      simp only [spillRange]
      omega
    | fixedDup idx =>
      rcases model with ⟨_, rfl⟩
      have _ := hByte (ws.initMem (accPtr ACC_MEM_LO ws.accs idx))
      simp only [spillRange]
      omega
    | fixedDataLen idx m =>
      rcases model with ⟨_, _, hm, rfl⟩
      simp only [spillRange]
      omega
    | state _ _ | dataLen | stride _ _ =>
      simp only [spillRange]
      omega
    | fixedDataBound idx slack below =>
      rcases model with ⟨_, _, _, hb⟩
      simp only [spillRange]
      omega
  case ixBound base step lo hi =>
    simp only [spillRange]
    exact ⟨model.2.2.1, model.2.2.2.1⟩
  case accCountGe m hi =>
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr model.2.2⟩
  case accRem idx hi =>
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr model.2.2⟩
  case accIdx dir next inB =>
    cases dir
    · simp only [spillRange]
      omega
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr model.2.2.2⟩
  all_goals try (simp only [SpillVal.ModelsWalk] at model
                 exact spillRange_models sp frameLo _ w model)
  all_goals simp only [spillRange]
  all_goals omega

private theorem accOffsetNat_lt_step {accs : List SerializedAccSpec} {i j : Nat}
    (hij : i < j) (hj : j ≤ accs.length) :
    accOffsetNat accs i + (accs[i]'(Nat.lt_of_lt_of_le hij hj)).stride.toNat ≤ accOffsetNat accs j := by
  rw [← accOffsetNat_succ (Nat.lt_of_lt_of_le hij hj)]
  exact accOffsetNat_mono hij hj

private theorem nonDup_stride_ge_10336 {ws : SpillWalkSpec} {k : Nat}
    (hk : k < ws.accs.length) (hNd : (ws.accs[k]'hk).isDup = false) :
    10336 ≤ (ws.accs[k]'hk).stride.toNat := by
  have hSlot := ws.valid.slotsValid k hk
  unfold ValidAccSlot at hSlot
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hStr := (accStride_bounds (ws.accs[k]'hk).dataLen hSlot.2.2.2.2.2.2.2.2).1
  have hStrideEq : (ws.accs[k]'hk).stride =
      ((ws.accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hNd]
  have hMaxPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [hStrideEq]
  omega

/-- Bytes inside a non-dup account's non-header fields (`+1..+79` or `+88..+10335`) are
    disjoint from every account-walk metadata header byte. -/
theorem nonDupBody_not_walkHeader {ws : SpillWalkSpec} {j : Nat}
    (hj : j < ws.accs.length) (hNd : (ws.accs[j]'hj).isDup = false) {a : UInt64}
    (hBody :
      ((accPtr ACC_MEM_LO ws.accs j).toNat + 1 ≤ a.toNat ∧
        a.toNat < (accPtr ACC_MEM_LO ws.accs j).toNat + 80) ∨
      ((accPtr ACC_MEM_LO ws.accs j).toNat + 88 ≤ a.toNat ∧
        a.toNat < (accPtr ACC_MEM_LO ws.accs j).toNat + 10336)) :
    ¬ IsWalkHeaderByte ws a := by
  have hpj := ws.valid.accPtr_toNat (Nat.le_of_lt hj)
  have hStrJ := nonDup_stride_ge_10336 hj hNd
  intro hHdr
  rcases hHdr with ⟨_, hHi⟩ | ⟨i, hi, hEq | ⟨hNdI, hLoI, hHiI⟩⟩ | ⟨hLoE, _⟩
  · omega
  · have hpi := ws.valid.accPtr_toNat (Nat.le_of_lt hi)
    by_cases hlt : i < j
    · have hStep := accOffsetNat_lt_step hlt (Nat.le_of_lt hj)
      omega
    · by_cases hgt : j < i
      · have hStep := accOffsetNat_lt_step hgt (Nat.le_of_lt hi)
        omega
      · have hEqIJ : i = j := by omega
        subst hEqIJ
        omega
  · have hpi := ws.valid.accPtr_toNat (Nat.le_of_lt hi)
    by_cases hlt : i < j
    · have hStep := accOffsetNat_lt_step hlt (Nat.le_of_lt hj)
      have hStrI := nonDup_stride_ge_10336 hi hNdI
      omega
    · by_cases hgt : j < i
      · have hStep := accOffsetNat_lt_step hgt (Nat.le_of_lt hi)
        omega
      · have hEqIJ : i = j := by omega
        subst hEqIJ
        omega
  · have hpE := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
    have hStep := accOffsetNat_lt_step hj (Nat.le_refl ws.accs.length)
    omega

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillSafeProofs.")

end SpillSafeProofs

end LeanSVM.Compiler
