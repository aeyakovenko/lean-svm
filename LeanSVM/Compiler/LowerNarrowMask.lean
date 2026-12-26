import LeanSVM.Compiler.LowerRegFacts
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerNarrowMask

open LeanSVM SBPF Compiler Proofs LowerProofs LowerIRBridge LowerCertificate LowerRegFacts

/-- Extended register and stack-pack mask assertions, orthogonal to `LowerRegFacts`. -/
inductive NarrowFact where
  | reg (f : RegFact)
  | stackBase (r : VReg) (base : Int16)
  | stackSlot (off : Int16) (mask : UInt64)
  | packSlot (ptr : VReg) (off : Int16) (mask : UInt64)
  | ptrSlot (ptr : VReg) (mask : UInt64)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def NarrowFact.reg? : NarrowFact → Option VReg
  | .reg f => f.reg?
  | .stackBase r _ => some r
  | .stackSlot _ _ => none
  | .packSlot ptr _ _ => some ptr
  | .ptrSlot ptr _ => some ptr

def NarrowFact.isMem : NarrowFact → Bool
  | .reg f => f.isMem
  | .stackSlot _ _ | .packSlot _ _ _ | .ptrSlot _ _ => true
  | _ => false

def NarrowFact.asReg? : NarrowFact → Option RegFact
  | .reg f => some f
  | _ => none

def inFrame8 (off : Int16) : Bool :=
  Nat.ble 61440 off.toUInt16.toNat && Nat.ble off.toUInt16.toNat 65528

theorem inFrame8_sound {off : Int16} (h : inFrame8 off = true) :
    -4096 ≤ off.toInt ∧ off.toInt ≤ -8 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hlo : 61440 ≤ off.toUInt16.toNat := Nat.le_of_ble_eq_true h1
  have hhi : off.toUInt16.toNat ≤ 65528 := Nat.le_of_ble_eq_true h2
  have htoInt : off.toInt = (off.toUInt16.toNat : Int) - 65536 := by
    rw [Int16.toInt, BitVec.toInt]
    have hlt : ¬(2 * off.toBitVec.toNat < 2 ^ 16) := by
      have : off.toBitVec.toNat = off.toUInt16.toNat := rfl
      omega
    simp only [hlt, ↓reduceIte]
    rfl
  omega

def NarrowFact.Holds (f : NarrowFact) (st : IRState) : Prop :=
  match f with
  | .reg rf => rf.Holds st
  | .stackBase r base => st.vregs r = st.stackPtr + signExt16 base
  | .stackSlot off mask =>
    loadBytes st.mem (st.stackPtr + signExt16 off) .b8 &&& mask =
      loadBytes st.mem (st.stackPtr + signExt16 off) .b8
  | .packSlot ptr off mask =>
    loadBytes st.mem (st.vregs ptr + signExt16 off) .b8 &&& mask =
      loadBytes st.mem (st.vregs ptr + signExt16 off) .b8 ∧
    ∃ cOff : Int16, -4096 ≤ cOff.toInt ∧ cOff.toInt ≤ -8 ∧
      st.vregs ptr + signExt16 off = (st.stackPtr - 4096) + signExt16 cOff
  | .ptrSlot ptr mask =>
    loadBytes st.mem (st.vregs ptr) .b8 &&& mask =
      loadBytes st.mem (st.vregs ptr) .b8

def NarrowFactsHold (fs : List NarrowFact) (st : IRState) : Prop :=
  ∀ f ∈ fs, f.Holds st

def narrowToRegFacts (fs : List NarrowFact) : List RegFact :=
  fs.filterMap NarrowFact.asReg?

theorem narrowToRegFacts_sound {fs : List NarrowFact} {st : IRState}
    (h : NarrowFactsHold fs st) : FactsHold (narrowToRegFacts fs) st := by
  intro rf hrf
  obtain ⟨nf, hmem, has⟩ := List.mem_filterMap.mp hrf
  cases nf with
  | reg f =>
    simp only [NarrowFact.asReg?, Option.some.injEq] at has
    subst has
    exact h (.reg f) hmem
  | stackBase _ _ => simp [NarrowFact.asReg?] at has
  | stackSlot _ _ => simp [NarrowFact.asReg?] at has
  | packSlot _ _ _ => simp [NarrowFact.asReg?] at has
  | ptrSlot _ _ => simp [NarrowFact.asReg?] at has

def hasMaskNarrow (fs : List NarrowFact) (r : VReg) (m : UInt64) : Bool :=
  fs.any fun
    | .reg (.masked r' m') => r' == r && (m' &&& m == m')
    | .reg (.eqImm r' w) => r' == r && (w &&& m == w)
    | .reg (.isBit r') => r' == r && (1 &&& m == 1)
    | _ => false

theorem hasMaskNarrow_sound {fs r m st} (hf : NarrowFactsHold fs st)
    (hm : hasMaskNarrow fs r m = true) : st.vregs r &&& m = st.vregs r := by
  obtain ⟨f, hmem, hm⟩ := List.any_eq_true.mp hm
  have hh := hf f hmem
  cases f with
  | reg rf =>
    cases rf with
    | masked a w =>
      obtain ⟨rfl, hw⟩ : a = r ∧ w &&& m = w := by simpa [hasMaskNarrow] using hm
      exact mask_widen hh hw
    | eqImm a w =>
      obtain ⟨rfl, hw⟩ : a = r ∧ w &&& m = w := by simpa [hasMaskNarrow] using hm
      change st.vregs a = w at hh
      simpa [hh] using hw
    | isBit a =>
      obtain ⟨rfl, hw⟩ : a = r ∧ (1 : UInt64) &&& m = 1 := by simpa [hasMaskNarrow] using hm
      rcases hh with hh | hh
      · simp [hh]
      · simpa [hh] using hw
    | neZero _ | stackPtrOff _ _ | stackSlotMask _ _ | packMask _ _ _ => simp at hm
  | stackBase _ _ => simp at hm
  | stackSlot _ _ => simp at hm
  | packSlot _ _ _ => simp at hm
  | ptrSlot _ _ => simp at hm

def hasStackSlotMask (fs : List NarrowFact) (off : Int16) (m : UInt64) : Bool :=
  fs.any fun
    | .stackSlot off' m' => off' == off && (m' &&& m == m')
    | _ => false

theorem hasStackSlotMask_sound {fs off m st} (hf : NarrowFactsHold fs st)
    (hm : hasStackSlotMask fs off m = true) :
    loadBytes st.mem (st.stackPtr + signExt16 off) .b8 &&& m =
      loadBytes st.mem (st.stackPtr + signExt16 off) .b8 := by
  obtain ⟨f, hmem, hm⟩ := List.any_eq_true.mp hm
  have hh := hf f hmem
  cases f with
  | stackSlot o w =>
    obtain ⟨rfl, hw⟩ : o = off ∧ w &&& m = w := by simpa [hasStackSlotMask] using hm
    exact mask_widen hh hw
  | _ => simp at hm

def stackSlotMasks (fs : List NarrowFact) (off : Int16) : List UInt64 :=
  fs.filterMap fun
    | .stackSlot o m => if o == off then some m else none
    | _ => none

def hasPtrSlotMask (fs : List NarrowFact) (ptr : VReg) (m : UInt64) : Bool :=
  fs.any fun
    | .ptrSlot p m' => p == ptr && (m' &&& m == m')
    | _ => false

theorem hasPtrSlotMask_sound {fs ptr m st} (hf : NarrowFactsHold fs st)
    (hm : hasPtrSlotMask fs ptr m = true) :
    loadBytes st.mem (st.vregs ptr) .b8 &&& m = loadBytes st.mem (st.vregs ptr) .b8 := by
  obtain ⟨f, hmem, hm⟩ := List.any_eq_true.mp hm
  have hh := hf f hmem
  cases f with
  | ptrSlot p w =>
    obtain ⟨rfl, hw⟩ : p = ptr ∧ w &&& m = w := by simpa [hasPtrSlotMask] using hm
    exact mask_widen hh hw
  | _ => simp at hm

def stackBaseOffs (fs : List NarrowFact) (r : VReg) : List Int16 :=
  fs.filterMap fun
    | .stackBase r' off => if r' == r then some off else none
    | _ => none

def packSlotMasks (fs : List NarrowFact) (ptr : VReg) (off : Int16) : List UInt64 :=
  fs.filterMap fun
    | .packSlot p o m => if p == ptr && o == off then some m else none
    | _ => none

theorem bit_of_mask1 {w : UInt64} (h : w &&& 1 = w) : w = 0 ∨ w = 1 := by
  grind

theorem bit_ne_zero_eq_one {w : UInt64} (h : w &&& 1 = w) (hne : w ≠ 0) : w = 1 := by
  rcases bit_of_mask1 h with rfl | rfl
  · exact absurd rfl hne
  · rfl

def entailsNarrowFact (fs : List NarrowFact) : NarrowFact → Bool
  | .reg (.masked r m) => hasMaskNarrow fs r m
  | .reg (.isBit r) => hasMaskNarrow fs r 1
  | .stackSlot off m => hasStackSlotMask fs off m
  | f => fs.contains f

theorem entailsNarrowFact_sound {fs : List NarrowFact} {st : IRState} {f : NarrowFact}
    (hf : NarrowFactsHold fs st) (he : entailsNarrowFact fs f = true) : f.Holds st := by
  cases f with
  | reg rf =>
    cases rf with
    | masked r m =>
      exact hasMaskNarrow_sound hf he
    | isBit r =>
      exact bit_of_mask1 (hasMaskNarrow_sound hf he)
    | eqImm _ _ | neZero _ | stackPtrOff _ _ | stackSlotMask _ _ | packMask _ _ _ =>
      exact hf _ (List.contains_iff_mem.mp he)
  | stackBase r base => exact hf _ (List.contains_iff_mem.mp he)
  | stackSlot off m => exact hasStackSlotMask_sound hf he
  | packSlot ptr off m => exact hf _ (List.contains_iff_mem.mp he)
  | ptrSlot ptr m => exact hf _ (List.contains_iff_mem.mp he)

def narrowKnown (r : VReg) (w : UInt64) : List NarrowFact :=
  (known r w).map NarrowFact.reg

theorem narrowKnown_sound {r w st} (h : st.vregs r = w) : NarrowFactsHold (narrowKnown r w) st := by
  intro f hf
  obtain ⟨rf, hrf, rfl⟩ := List.mem_map.mp hf
  exact known_sound h rf hrf

def narrowAndFacts (d : VReg) (p : UInt64 → Bool) : List NarrowFact :=
  (andFacts d p).map NarrowFact.reg

theorem narrowAndFacts_sound {d p st} (h : ∀ m, p m = true → st.vregs d &&& m = st.vregs d) :
    NarrowFactsHold (narrowAndFacts d p) st := by
  intro f hf
  obtain ⟨rf, hrf, rfl⟩ := List.mem_map.mp hf
  exact andFacts_sound h rf hrf

def strongestMask (p : UInt64 → Bool) : Option UInt64 :=
  ([1, 0xff, 0xffff, 0xffffffff] : List UInt64).find? p

def killNarrow (d : Option VReg) (fs : List NarrowFact) : List NarrowFact :=
  fs.filter fun f =>
    match d, f.reg? with
    | some r, some r' => r != r'
    | _, _ => true

/-- `killNarrow` for every register a statement writes. -/
def killDefsNarrow (ds : List VReg) (fs : List NarrowFact) : List NarrowFact :=
  fs.filter fun f =>
    match f.reg? with
    | some r => !ds.contains r
    | none => true

def killMemNarrow (d : Option VReg) (fs : List NarrowFact) : List NarrowFact :=
  (killNarrow d fs).filter fun f => !f.isMem

def copyNarrowFacts (fs : List NarrowFact) (d s : VReg) : List NarrowFact :=
  fs.filterMap fun
    | .reg f => if f.reg? == some s then some (.reg (f.atReg d)) else none
    | .stackBase r base => if r == s then some (.stackBase d base) else none
    | .packSlot ptr off m => if ptr == s then some (.packSlot d off m) else none
    | .ptrSlot ptr m => if ptr == s then some (.ptrSlot d m) else none
    | .stackSlot _ _ => none

def keepStackStore8 (off : Int16) (fs : List NarrowFact) : List NarrowFact :=
  fs.filter fun
    | .reg f => !f.isMem
    | .stackSlot o _ => Nat.ble 8 (Int.natAbs (o.toInt - off.toInt))
    | .packSlot _ _ _ => inFrame8 off
    | .ptrSlot _ _ => false
    | _ => true

/-- Verified helper out-slot postcondition `(helperLabel, outParamIdx, mask)`. -/
abbrev OutSlotSummary := String × Nat × UInt64

def regUnmodified (f : Func) (r : VReg) : Bool :=
  f.blocks.toList.all fun b =>
    !b.params.toList.contains r &&
      b.stmts.toList.all fun s => !s.defRegs.contains r

def callOutSlotFacts (outs : List OutSlotSummary) (fs : List NarrowFact)
    (lbl : String) (args : Array VReg) : List NarrowFact :=
  outs.flatMap fun (l, outIdx, m) =>
    if l == lbl then
      match args.toList[outIdx]? with
      | none => []
      | some ar => (stackBaseOffs fs ar).map fun off => .stackSlot off m
    else []

def transferNarrowStmtWith (outs : List OutSlotSummary) (fs : List NarrowFact)
    (s : Stmt) : List NarrowFact :=
  let kept := killDefsNarrow s.defRegs fs
  match s with
  | .constImm d w => kept ++ narrowKnown d w
  | .mov d r => kept ++ copyNarrowFacts fs d r
  | .cmp _ d _ _ => kept ++ [.reg (.isBit d)]
  | .stackAddr d off => kept ++ [.stackBase d off]
  | .load .b8 d ptr off =>
    kept ++ (packSlotMasks fs ptr off).map (fun m => .reg (.masked d m))
  | .loadStack .b8 d off =>
    kept ++ (stackSlotMasks fs off).map (fun m => .reg (.masked d m))
  | .load sz d _ _ | .loadStack sz d _ =>
    kept ++ (loadMask sz).toList.map (fun m => .reg (.masked d m))
  | .storeStack .b8 off src =>
    keepStackStore8 off fs ++
      (strongestMask (hasMaskNarrow fs src)).toList.map (.stackSlot off)
  | .storeStackImm .b8 off imm =>
    let v := signExt32 imm
    keepStackStore8 off fs ++
      (strongestMask (fun m => v &&& m == v)).toList.map (.stackSlot off)
  | .store .b8 ptr off src =>
    killMemNarrow none fs ++
      if off == 0 then (strongestMask (hasMaskNarrow fs src)).toList.map (.ptrSlot ptr)
      else []
  | .storeStack _ _ _ | .storeStackImm _ _ _ | .store _ _ _ _ | .storeImm _ _ _ _ =>
    killMemNarrow none fs
  | .syscall d _ _ =>
    killMemNarrow d fs
  | .alloc d _ =>
    killMemNarrow (some d) fs
  | .call d lbl args =>
    killMemNarrow d fs ++ callOutSlotFacts outs fs lbl args
  | .callTagWord t w _ _ => killDefsNarrow [t, w] (killMemNarrow none fs)
  | .binImm .and64 d _ imm =>
    kept ++ narrowAndFacts d (fun m => signExt32 imm == m)
  | .binImm op d _ _ =>
    if op.is32 then kept ++ [.reg (.masked d 0xffffffff)] else kept
  | .binOp .and64 d l r =>
    kept ++ narrowAndFacts d (fun m => hasMaskNarrow fs l m || hasMaskNarrow fs r m)
  | .binOp .or64 d l r =>
    kept ++ narrowAndFacts d (fun m => hasMaskNarrow fs l m && hasMaskNarrow fs r m)
  | .binOp .xor64 d l r =>
    kept ++ narrowAndFacts d (fun m => hasMaskNarrow fs l m && hasMaskNarrow fs r m)
  | .binOp op d _ _ =>
    if op.is32 then kept ++ [.reg (.masked d 0xffffffff)] else kept
  | _ => kept

def transferNarrowStmt (fs : List NarrowFact) (s : Stmt) : List NarrowFact :=
  transferNarrowStmtWith [] fs s

def transferNarrowBlockWith (outs : List OutSlotSummary) (fs : List NarrowFact)
    (ss : List Stmt) : List NarrowFact :=
  ss.foldl (transferNarrowStmtWith outs) fs

def transferNarrowBlock (fs : List NarrowFact) (ss : List Stmt) : List NarrowFact :=
  transferNarrowBlockWith [] fs ss

private theorem signExt16_eq_ofInt (o : Int16) : signExt16 o = UInt64.ofInt o.toInt := by
  apply UInt64.toNat_inj.mp
  simp [signExt16, Int64.ofInt, UInt64.ofInt, BitVec.toNat_ofInt]
  have hlo := Int.emod_nonneg o.toInt (show (18446744073709551616 : Int) ≠ 0 by decide)
  have hhi := Int.emod_lt_of_pos o.toInt (show (0 : Int) < 18446744073709551616 by decide)
  omega

private theorem signExt16_add_exact {a b s : Int16} (h : s.toInt = a.toInt + b.toInt) :
    signExt16 a + signExt16 b = signExt16 s := by
  rw [signExt16_eq_ofInt, signExt16_eq_ofInt, signExt16_eq_ofInt, h, UInt64.ofInt_add]

private theorem uint64_add_cancel_left {a x y : UInt64} (h : a + x = a + y) : x = y := by
  have h1 := congrArg (fun z => z - a) h
  have hc : ∀ u : UInt64, (a + u) - a = u := fun u => by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, UInt64.toNat_add]
    have := a.toNat_lt
    have := u.toNat_lt
    omega
  simpa [hc] using h1

private theorem uint64_ofInt_toNat (a : Int) :
    (UInt64.ofInt a).toNat = (a % 18446744073709551616).toNat := by
  simp only [UInt64.ofInt]
  have hlo := Int.emod_nonneg a (show (18446744073709551616 : Int) ≠ 0 by decide)
  have hhi := Int.emod_lt_of_pos a (show (0 : Int) < 18446744073709551616 by decide)
  change (a % 18446744073709551616).toNat % 18446744073709551616 = (a % 18446744073709551616).toNat
  omega

private theorem uint64_ofInt_inj_small {a b : Int}
    (ha : -10000 ≤ a ∧ a ≤ 10000) (hb : -10000 ≤ b ∧ b ≤ 10000)
    (he : UInt64.ofInt a = UInt64.ofInt b) : a = b := by
  have hnat := congrArg UInt64.toNat he
  rw [uint64_ofInt_toNat, uint64_ofInt_toNat] at hnat
  have h1 : 0 ≤ a % (18446744073709551616 : Int) := Int.emod_nonneg a (by decide)
  have h2 : 0 ≤ b % (18446744073709551616 : Int) := Int.emod_nonneg b (by decide)
  have heq : a % (18446744073709551616 : Int) = b % (18446744073709551616 : Int) := by omega
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · rw [Int.emod_eq_of_lt ha0 (by omega), Int.emod_eq_of_lt hb0 (by omega)] at heq
      exact heq
    · rw [Int.emod_eq_of_lt ha0 (by omega)] at heq
      have hbm : b % (18446744073709551616 : Int) = b + 18446744073709551616 := by
        rw [Int.emod_eq_add_self_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
  · by_cases hb0 : 0 ≤ b
    · rw [Int.emod_eq_of_lt hb0 (by omega)] at heq
      have ham : a % (18446744073709551616 : Int) = a + 18446744073709551616 := by
        rw [Int.emod_eq_add_self_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · have ham : a % (18446744073709551616 : Int) = a + 18446744073709551616 := by
        rw [Int.emod_eq_add_self_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hbm : b % (18446744073709551616 : Int) = b + 18446744073709551616 := by
        rw [Int.emod_eq_add_self_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega

private theorem loadBytes_storeBytes_b8_caller_frame
    (mem : UInt64 → UInt8) (sp : UInt64) (cOff kOff : Int16) (val : UInt64)
    (hc : -4096 ≤ cOff.toInt ∧ cOff.toInt ≤ -8)
    (hk : -4096 ≤ kOff.toInt ∧ kOff.toInt ≤ -8) :
    loadBytes (storeBytes mem (sp + signExt16 kOff) .b8 val) ((sp - 4096) + signExt16 cOff) .b8 =
      loadBytes mem ((sp - 4096) + signExt16 cOff) .b8 := by
  let sp0 := sp - 4096
  have hsp : sp = sp0 + UInt64.ofInt 4096 := by
    change sp = (sp - 4096) + 4096
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_sub]
    have := sp.toNat_lt
    have h4 : (4096 : UInt64).toNat = 4096 := rfl
    rw [h4]
    omega
  have hsep : ∀ (i j : Nat), i < 8 → j < 8 →
      sp0 + signExt16 cOff + UInt64.ofNat i ≠ sp + signExt16 kOff + UInt64.ofNat j := by
    intro i j hi hj heq
    have hnat : ∀ n : Nat, n < 8 → UInt64.ofNat n = UInt64.ofInt (n : Int) := fun n hn => by
      apply UInt64.toNat_inj.mp
      rw [uint64_ofInt_toNat]
      have hsz : UInt64.size = 18446744073709551616 := rfl
      have h1 : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by omega)
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [hsp, signExt16_eq_ofInt, signExt16_eq_ofInt, hnat i hi, hnat j hj] at heq
    have heq' : sp0 + UInt64.ofInt (cOff.toInt + (i : Int)) =
        sp0 + UInt64.ofInt (4096 + kOff.toInt + (j : Int)) := by
      simpa [UInt64.add_assoc, UInt64.ofInt_add] using heq
    have hci := uint64_ofInt_inj_small (by omega) (by omega) (uint64_add_cancel_left heq')
    omega
  have hbyte : ∀ (i : Nat), i < 8 →
      storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff + UInt64.ofNat i) =
        mem (sp0 + signExt16 cOff + UInt64.ofNat i) := by
    intro i hi
    apply Proofs.storeBytes_b8_preserves_disjoint_byte
    · simpa using hsep i 0 hi (by omega)
    · simpa using hsep i 1 hi (by omega)
    · simpa using hsep i 2 hi (by omega)
    · simpa using hsep i 3 hi (by omega)
    · simpa using hsep i 4 hi (by omega)
    · simpa using hsep i 5 hi (by omega)
    · simpa using hsep i 6 hi (by omega)
    · simpa using hsep i 7 hi (by omega)
  have h0 : storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff) =
      mem (sp0 + signExt16 cOff) := by
    simpa using hbyte 0 (by omega)
  have h1 : storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff + 1) =
      mem (sp0 + signExt16 cOff + 1) := hbyte 1 (by omega)
  have h2 : storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff + 2) =
      mem (sp0 + signExt16 cOff + 2) := hbyte 2 (by omega)
  have h3 : storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff + 3) =
      mem (sp0 + signExt16 cOff + 3) := hbyte 3 (by omega)
  have h4 : storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff + 4) =
      mem (sp0 + signExt16 cOff + 4) := hbyte 4 (by omega)
  have h5 : storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff + 5) =
      mem (sp0 + signExt16 cOff + 5) := hbyte 5 (by omega)
  have h6 : storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff + 6) =
      mem (sp0 + signExt16 cOff + 6) := hbyte 6 (by omega)
  have h7 : storeBytes mem (sp + signExt16 kOff) .b8 val (sp0 + signExt16 cOff + 7) =
      mem (sp0 + signExt16 cOff + 7) := hbyte 7 (by omega)
  simp only [loadBytes, sp0, h0, h1, h2, h3, h4, h5, h6, h7]

theorem appendNarrow_sound {xs ys : List NarrowFact} {st : IRState}
    (hx : NarrowFactsHold xs st) (hy : NarrowFactsHold ys st) :
    NarrowFactsHold (xs ++ ys) st := by
  intro f hf
  exact (List.mem_append.mp hf).elim (hx f) (hy f)

theorem killNarrow_sound {fs : List NarrowFact} {a b : IRState} {d : Option VReg}
    (h : NarrowFactsHold fs a)
    (hv : ∀ r, d ≠ some r → b.vregs r = a.vregs r)
    (hm : b.mem = a.mem) (hsp : b.stackPtr = a.stackPtr) :
    NarrowFactsHold (killNarrow d fs) b := by
  intro f hf
  obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hf
  have hh := h f hmem
  cases f with
  | reg rf =>
    have hreg : ∀ r, rf.reg? = some r → b.vregs r = a.vregs r := by
      intro r hr
      apply hv r
      cases d with
      | none => simp
      | some dr =>
        have : dr ≠ r := by simpa [NarrowFact.reg?, hr] using hkeep
        simp [this]
    exact (holds_congr hreg (fun _ => hm) hsp).mpr hh
  | stackBase r base =>
    have hne : d ≠ some r := by
      cases d with
      | none => simp
      | some dr =>
        have : dr ≠ r := by simpa [NarrowFact.reg?] using hkeep
        simp [this]
    simpa [NarrowFact.Holds, hv r hne, hsp] using hh
  | stackSlot off mask =>
    simpa [NarrowFact.Holds, hm, hsp] using hh
  | packSlot ptr off mask =>
    have hne : d ≠ some ptr := by
      cases d with
      | none => simp
      | some dr =>
        have : dr ≠ ptr := by simpa [NarrowFact.reg?] using hkeep
        simp [this]
    simpa [NarrowFact.Holds, hv ptr hne, hm, hsp] using hh
  | ptrSlot ptr mask =>
    have hne : d ≠ some ptr := by
      cases d with
      | none => simp
      | some dr =>
        have : dr ≠ ptr := by simpa [NarrowFact.reg?] using hkeep
        simp [this]
    simpa [NarrowFact.Holds, hv ptr hne, hm] using hh

theorem killDefsNarrow_sound {fs : List NarrowFact} {a b : IRState} {ds : List VReg}
    (h : NarrowFactsHold fs a) (hv : ∀ r, r ∉ ds → b.vregs r = a.vregs r)
    (hm : b.mem = a.mem) (hsp : b.stackPtr = a.stackPtr) :
    NarrowFactsHold (killDefsNarrow ds fs) b := by
  intro f hf
  obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hf
  have hh := h f hmem
  have keep : ∀ r, f.reg? = some r → b.vregs r = a.vregs r := by
    intro r hr
    rw [hr] at hkeep
    exact hv r (by simpa using hkeep)
  cases f with
  | reg rf => exact (holds_congr (fun r hr => keep r hr) (fun _ => hm) hsp).mpr hh
  | stackBase r base => simpa [NarrowFact.Holds, keep r rfl, hsp] using hh
  | stackSlot off mask => simpa [NarrowFact.Holds, hm, hsp] using hh
  | packSlot ptr off mask => simpa [NarrowFact.Holds, keep ptr rfl, hm, hsp] using hh
  | ptrSlot ptr mask => simpa [NarrowFact.Holds, keep ptr rfl, hm] using hh

theorem killMemNarrow_sound {fs : List NarrowFact} {a b : IRState} {d : Option VReg}
    (h : NarrowFactsHold fs a)
    (hv : ∀ r, d ≠ some r → b.vregs r = a.vregs r)
    (hsp : b.stackPtr = a.stackPtr) :
    NarrowFactsHold (killMemNarrow d fs) b := by
  intro f hf
  obtain ⟨hk, hnm⟩ := List.mem_filter.mp hf
  obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hk
  have hh := h f hmem
  cases f with
  | reg rf =>
    have hreg : ∀ r, rf.reg? = some r → b.vregs r = a.vregs r := by
      intro r hr
      apply hv r
      cases d with
      | none => simp
      | some dr =>
        have : dr ≠ r := by simpa [NarrowFact.reg?, hr] using hkeep
        simp [this]
    have hmem : rf.isMem = true → b.mem = a.mem := by
      intro hmem
      simp [NarrowFact.isMem, hmem] at hnm
    exact (holds_congr hreg hmem hsp).mpr hh
  | stackBase r base =>
    have hne : d ≠ some r := by
      cases d with
      | none => simp
      | some dr =>
        have : dr ≠ r := by simpa [NarrowFact.reg?] using hkeep
        simp [this]
    simpa [NarrowFact.Holds, hv r hne, hsp] using hh
  | stackSlot _ _ => simp [NarrowFact.isMem] at hnm
  | packSlot _ _ _ => simp [NarrowFact.isMem] at hnm
  | ptrSlot _ _ => simp [NarrowFact.isMem] at hnm

theorem copyNarrow_sound {fs : List NarrowFact} {a b : IRState} {d s : VReg}
    (h : NarrowFactsHold fs a) (he : b.vregs d = a.vregs s)
    (hm : b.mem = a.mem) (hsp : b.stackPtr = a.stackPtr) :
    NarrowFactsHold (copyNarrowFacts fs d s) b := by
  intro f hf
  obtain ⟨g, hg, hmap⟩ := List.mem_filterMap.mp hf
  have hh := h g hg
  cases g with
  | reg rf =>
    dsimp only at hmap
    split at hmap
    next hs =>
      injection hmap with hmap
      subst hmap
      cases rf
      all_goals simp_all [NarrowFact.Holds, RegFact.Holds, RegFact.reg?, RegFact.atReg]
    next => simp at hmap
  | stackBase r base =>
    dsimp only at hmap
    split at hmap
    next hs =>
      injection hmap with hmap
      subst hmap
      have hs : r = s := by simpa using hs
      subst hs
      simpa [NarrowFact.Holds, he, hsp] using hh
    next => simp at hmap
  | packSlot ptr off m =>
    dsimp only at hmap
    split at hmap
    next hs =>
      injection hmap with hmap
      subst hmap
      have hs : ptr = s := by simpa using hs
      subst hs
      simpa [NarrowFact.Holds, he, hm, hsp] using hh
    next => simp at hmap
  | ptrSlot ptr m =>
    dsimp only at hmap
    split at hmap
    next hs =>
      injection hmap with hmap
      subst hmap
      have hs : ptr = s := by simpa using hs
      subst hs
      simpa [NarrowFact.Holds, he, hm] using hh
    next => simp at hmap
  | stackSlot _ _ => simp at hmap

theorem keepStackStore8_sound {fs : List NarrowFact} {st : IRState} {off : Int16} {val : UInt64}
    (h : NarrowFactsHold fs st) :
    NarrowFactsHold (keepStackStore8 off fs)
      (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 off) .b8 val)) := by
  intro f hf
  obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hf
  have hh := h f hmem
  cases f with
  | reg rf =>
    cases rf with
    | eqImm _ _ | neZero _ | isBit _ | masked _ _ | stackPtrOff _ _ => exact hh
    | stackSlotMask _ _ | packMask _ _ _ => simp [RegFact.isMem] at hkeep
  | stackBase r base => exact hh
  | stackSlot o mask =>
    have hdisj : Int.natAbs (o.toInt - off.toInt) ≥ 8 := Nat.le_of_ble_eq_true hkeep
    have hload := Proofs.loadBytes_storeBytes_b8_nonOverlapping_stack
      st.mem st.stackPtr o off val hdisj
    simpa [NarrowFact.Holds, IRState.setMem, hload] using hh
  | packSlot ptr pOff mask =>
    have hk : -4096 ≤ off.toInt ∧ off.toInt ≤ -8 := inFrame8_sound hkeep
    obtain ⟨hmask, cOff, hc1, hc2, haddr⟩ := hh
    refine ⟨?_, cOff, hc1, hc2, haddr⟩
    simp only [IRState.setMem]
    rw [haddr, loadBytes_storeBytes_b8_caller_frame st.mem st.stackPtr cOff off val ⟨hc1, hc2⟩ hk]
    simpa [haddr] using hmask
  | ptrSlot _ _ => simp at hkeep

theorem hostNarrow_sound {fs : List NarrowFact} {st : IRState} {d rv mem}
    (h : NarrowFactsHold fs st) :
    NarrowFactsHold (killMemNarrow d fs) (hostResult st d rv mem) := by
  apply killMemNarrow_sound h
  · intro r hn
    cases d with
    | none => rfl
    | some dr =>
      have hd : r ≠ dr := by simpa [eq_comm] using hn
      simp [hostResult, IRState.setVReg, hd, IRState.setMem]
  · cases d
    all_goals rfl

/-- A call with two result words keeps the facts that are about neither memory nor the two registers. -/
theorem tagWordNarrow_sound {fs : List NarrowFact} {st : IRState} {t w : VReg} {a b : UInt64}
    {mem : UInt64 → UInt8} (h : NarrowFactsHold fs st) :
    NarrowFactsHold (killDefsNarrow [t, w] (killMemNarrow none fs))
      (((st.setMem mem).setVReg t a).setVReg w b) := by
  have hm : NarrowFactsHold (killMemNarrow none fs) (st.setMem mem) :=
    killMemNarrow_sound h (fun _ _ => rfl) rfl
  refine killDefsNarrow_sound hm (fun r hr => ?_) rfl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [IRState.setVReg_ne _ _ _ _ hr.2, IRState.setVReg_ne _ _ _ _ hr.1]

theorem evalIRStmt_stackPtr_eq (s : Stmt) (st st' : IRState) (he : evalIRStmt s st = some st') :
    st'.stackPtr = st.stackPtr := by
  cases s
  all_goals simp only [evalIRStmt] at he
  all_goals first
    | (cases he
       rfl)
    | (split at he
       · cases he
       · cases he
         rfl)
    | (split at he
       · cases he
       · split at he
         · cases he
         · cases he
           rfl)
    | (cases he)

private theorem evalIRStmt_mem_eq_nonStore (s : Stmt) (st st' : IRState)
    (he : evalIRStmt s st = some st')
    (hns : ∀ sz base off v, s ≠ .store sz base off v)
    (hnsi : ∀ sz base off imm, s ≠ .storeImm sz base off imm)
    (hnss : ∀ sz off v, s ≠ .storeStack sz off v)
    (hnssi : ∀ sz off imm, s ≠ .storeStackImm sz off imm)
    (hna : ∀ d n, s ≠ .alloc d n) :
    st'.mem = st.mem := by
  cases s with
  | store sz base off v => exact absurd rfl (hns sz base off v)
  | storeImm sz base off imm => exact absurd rfl (hnsi sz base off imm)
  | storeStack sz off v => exact absurd rfl (hnss sz off v)
  | storeStackImm sz off imm => exact absurd rfl (hnssi sz off imm)
  | alloc d n => exact absurd rfl (hna d n)
  | constImm _ _ | mov _ _ | neg64 _ _ | cmp _ _ _ _ | load _ _ _ _
  | loadStack _ _ _ | stackAddr _ _ | constRodata _ _ | rodataLoad _ _ _ _ _ =>
    cases he
    rfl
  | binOp op _ _ _ =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    · split at he
      · cases he
      · cases he
        rfl
  | binImm op _ _ _ =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    · split at he
      · cases he
      · cases he
        rfl
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp [evalIRStmt] at he

theorem transferNarrowWith_sound {outs : List OutSlotSummary}
    {fs : List NarrowFact} {s : Stmt} {st st' : IRState}
    (h : NarrowFactsHold fs st) (he : evalIRStmt s st = some st') :
    NarrowFactsHold (transferNarrowStmtWith outs fs s) st' := by
  have hsp : st'.stackPtr = st.stackPtr := evalIRStmt_stackPtr_eq s st st' he
  have hvr : ∀ r, r ∉ s.defRegs → st'.vregs r = st.vregs r :=
    fun r hn => evalIRStmt_vreg_of_defReg_ne s st st' r hn he
  cases s with
  | constImm d w =>
    cases he
    exact appendNarrow_sound (killDefsNarrow_sound h hvr rfl rfl)
      (narrowKnown_sound (IRState.setVReg_same ..))
  | mov d r =>
    cases he
    exact appendNarrow_sound (killDefsNarrow_sound h hvr rfl rfl)
      (copyNarrow_sound h (IRState.setVReg_same ..) rfl rfl)
  | cmp op d l r =>
    cases he
    apply appendNarrow_sound (killDefsNarrow_sound h hvr rfl rfl)
    intro f hf
    have hf : f = .reg (.isBit d) := List.mem_singleton.mp hf
    subst f
    simp only [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | stackAddr d off =>
    cases he
    apply appendNarrow_sound (killDefsNarrow_sound h hvr rfl rfl)
    intro f hf
    have hf : f = .stackBase d off := List.mem_singleton.mp hf
    subst f
    simp [NarrowFact.Holds, IRState.setVReg_same]
  | load sz d ptr off =>
    cases he
    cases sz with
    | b8 =>
      apply appendNarrow_sound (killDefsNarrow_sound h hvr rfl rfl)
      intro f hf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      obtain ⟨g, hg, hmap⟩ := List.mem_filterMap.mp hm
      cases g with
      | packSlot p o w =>
        dsimp only at hmap
        split at hmap
        next hpo =>
          injection hmap with hmap
          subst hmap
          obtain ⟨rfl, rfl⟩ : p = ptr ∧ o = off := by simpa using hpo
          simpa [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same] using
            (h (.packSlot p o w) hg).1
        next => simp at hmap
      | _ => simp at hmap
    | b1 | b2 | b4 =>
      apply appendNarrow_sound (killDefsNarrow_sound h hvr rfl rfl)
      intro f hf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      simpa only [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same] using
        load_mask (Option.mem_toList.mp hm) _ _
  | loadStack sz d off =>
    cases he
    cases sz with
    | b8 =>
      apply appendNarrow_sound (killDefsNarrow_sound h hvr rfl rfl)
      intro f hf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      obtain ⟨g, hg, hmap⟩ := List.mem_filterMap.mp hm
      cases g with
      | stackSlot o w =>
        dsimp only at hmap
        split at hmap
        next ho =>
          injection hmap with hmap
          subst hmap
          have ho : o = off := by simpa using ho
          subst ho
          simpa [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same] using
            h (.stackSlot o w) hg
        next => simp at hmap
      | _ => simp at hmap
    | b1 | b2 | b4 =>
      apply appendNarrow_sound (killDefsNarrow_sound h hvr rfl rfl)
      intro f hf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      simpa only [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same] using
        load_mask (Option.mem_toList.mp hm) _ _
  | storeStack sz off src =>
    cases he
    cases sz with
    | b8 =>
      apply appendNarrow_sound (keepStackStore8_sound h)
      intro f hf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      have hmask := List.find?_some (Option.mem_toList.mp hm)
      have hv := hasMaskNarrow_sound h hmask
      simp only [NarrowFact.Holds, IRState.setMem, Proofs.loadBytes_storeBytes_b8_same]
      exact hv
    | b1 | b2 | b4 =>
      exact killMemNarrow_sound h (fun r hn => hvr r (by simp_all [Stmt.defRegs])) rfl
  | storeStackImm sz off imm =>
    cases he
    cases sz with
    | b8 =>
      apply appendNarrow_sound (keepStackStore8_sound h)
      intro f hf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      have hmask : signExt32 imm &&& m = signExt32 imm := by
        simpa using List.find?_some (Option.mem_toList.mp hm)
      simp only [NarrowFact.Holds, IRState.setMem, Proofs.loadBytes_storeBytes_b8_same]
      exact hmask
    | b1 | b2 | b4 =>
      exact killMemNarrow_sound h (fun r hn => hvr r (by simp_all [Stmt.defRegs])) rfl
  | store sz ptr off src =>
    cases he
    cases sz with
    | b8 =>
      apply appendNarrow_sound (killMemNarrow_sound h (fun r hn => hvr r (by simp_all [Stmt.defRegs])) rfl)
      split
      next hoff =>
        have hoff0 : off = 0 := by simpa using hoff
        subst hoff0
        intro f hf
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
        have hmask := List.find?_some (Option.mem_toList.mp hm)
        have hv := hasMaskNarrow_sound h hmask
        have hz : signExt16 (0 : Int16) = 0 := rfl
        simpa [NarrowFact.Holds, IRState.setMem, hz,
          Proofs.loadBytes_storeBytes_b8_same] using hv
      next =>
        intro f hf
        cases hf
    | b1 | b2 | b4 =>
      exact killMemNarrow_sound h (fun r hn => hvr r (by simp_all [Stmt.defRegs])) rfl
  | storeImm _ _ _ _ =>
    cases he
    exact killMemNarrow_sound h (fun r hn => hvr r (by simp_all [Stmt.defRegs])) rfl
  | alloc d _ => exact killMemNarrow_sound h (fun r hn => hvr r (by simp_all [Stmt.defRegs, eq_comm])) hsp
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp [evalIRStmt] at he
  | neg64 _ _ | constRodata _ _ | rodataLoad _ _ _ _ _ =>
    cases he
    exact killDefsNarrow_sound h hvr rfl rfl
  | binImm op d a imm =>
    have hmem : st'.mem = st.mem :=
      evalIRStmt_mem_eq_nonStore _ _ _ he (by simp) (by simp) (by simp) (by simp) (by simp)
    have hk := killDefsNarrow_sound h hvr hmem hsp
    cases op
    all_goals first
      | (cases he
         apply appendNarrow_sound hk
         apply narrowAndFacts_sound
         intro m hm
         have hm : signExt32 imm = m := by simpa using hm
         simp [IRState.setVReg_same, evalBinImm, BinOp.is32, BinOp.toAluOp,
           evalAlu64, hm, UInt64.and_assoc])
      | (cases he
         apply appendNarrow_sound hk
         intro f hf
         have hf : f = .reg (.masked d 0xffffffff) := by simpa using hf
         subst hf
         simpa only [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same, evalBinImm,
           BinOp.is32, ↓reduceIte] using evalAlu32_masked _ _ _)
      | (simp only [evalIRStmt] at he
         split at he
         · cases he
         · split at he
           · cases he
           · cases he
             apply appendNarrow_sound hk
             intro f hf
             have hf : f = .reg (.masked d 0xffffffff) := by simpa using hf
             subst hf
             simpa only [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same, evalBinImm,
               BinOp.is32, ↓reduceIte] using evalAlu32_masked _ _ _)
      | exact hk
  | binOp op d l r =>
    have hmem : st'.mem = st.mem :=
      evalIRStmt_mem_eq_nonStore _ _ _ he (by simp) (by simp) (by simp) (by simp) (by simp)
    have hk := killDefsNarrow_sound h hvr hmem hsp
    cases op
    all_goals first
      | (cases he
         apply appendNarrow_sound hk
         apply narrowAndFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l &&& st.vregs r) &&& m = st.vregs l &&& st.vregs r
         rcases Bool.or_eq_true_iff.mp hm with hl | hr
         · rw [UInt64.and_comm (st.vregs l), UInt64.and_assoc, hasMaskNarrow_sound h hl]
         · rw [UInt64.and_assoc, hasMaskNarrow_sound h hr])
      | (cases he
         apply appendNarrow_sound hk
         apply narrowAndFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l ||| st.vregs r) &&& m = st.vregs l ||| st.vregs r
         rcases Bool.and_eq_true_iff.mp hm with ⟨hl, hr⟩
         exact masked_or (hasMaskNarrow_sound h hl) (hasMaskNarrow_sound h hr))
      | (cases he
         apply appendNarrow_sound hk
         apply narrowAndFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l ^^^ st.vregs r) &&& m = st.vregs l ^^^ st.vregs r
         rcases Bool.and_eq_true_iff.mp hm with ⟨hl, hr⟩
         exact masked_xor (hasMaskNarrow_sound h hl) (hasMaskNarrow_sound h hr))
      | (cases he
         apply appendNarrow_sound hk
         intro f hf
         have hf : f = .reg (.masked d 0xffffffff) := by simpa using hf
         subst hf
         simpa only [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same, evalBinOp,
           BinOp.is32, ↓reduceIte] using evalAlu32_masked _ _ _)
      | (simp only [evalIRStmt] at he
         split at he
         · cases he
         · split at he
           · cases he
           · cases he
             apply appendNarrow_sound hk
             intro f hf
             have hf : f = .reg (.masked d 0xffffffff) := by simpa using hf
             subst hf
             simpa only [NarrowFact.Holds, RegFact.Holds, IRState.setVReg_same, evalBinOp,
               BinOp.is32, ↓reduceIte] using evalAlu32_masked _ _ _)
      | exact hk

theorem transferNarrow_sound {fs : List NarrowFact} {s : Stmt} {st st' : IRState}
    (h : NarrowFactsHold fs st) (he : evalIRStmt s st = some st') :
    NarrowFactsHold (transferNarrowStmt fs s) st' :=
  transferNarrowWith_sound h he

/-- Edge transfer for terminators, including `isBit` + `br.eq 0` false-edge -> `eqImm r 1`. -/
structure NarrowEdge where
  target : BlockId
  args : Array VReg
  extra : List NarrowFact := []
  deriving Repr

private def narrowNeZeroExtra (fs : List NarrowFact) (r : VReg) : List NarrowFact :=
  .reg (.neZero r) :: (if hasMaskNarrow fs r 1 then narrowKnown r 1 else [])

private theorem narrowNeZeroExtra_sound {fs : List NarrowFact} {r : VReg} {st : IRState}
    (hf : NarrowFactsHold fs st) (hne : st.vregs r ≠ 0) :
    NarrowFactsHold (narrowNeZeroExtra fs r) st := by
  intro f hmem
  simp only [narrowNeZeroExtra, List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · exact hne
  · split at hmem
    next hbit =>
      exact narrowKnown_sound (bit_ne_zero_eq_one (hasMaskNarrow_sound hf hbit) hne) f hmem
    next => cases hmem

private def narrowCmpTrueExtra (fs : List NarrowFact) (op : CmpOp) (r : VReg) (k : Int32) :
    List NarrowFact :=
  match op with
  | .eq => narrowKnown r (signExt32 k)
  | .ne => if k == 0 then narrowNeZeroExtra fs r else []
  | _ => []

private def narrowCmpFalseExtra (fs : List NarrowFact) (op : CmpOp) (r : VReg) (k : Int32) :
    List NarrowFact :=
  match op with
  | .ne => narrowKnown r (signExt32 k)
  | .eq => if k == 0 then narrowNeZeroExtra fs r else []
  | _ => []

def narrowEdges (fs : List NarrowFact) : Term → List NarrowEdge
  | .jmp b a => [⟨b, a, []⟩]
  | .br r t ta e ea =>
    [⟨t, ta, narrowNeZeroExtra fs r⟩,
     ⟨e, ea, narrowKnown r 0⟩]
  | .brCmp _ _ _ t ta e ea => [⟨t, ta, []⟩, ⟨e, ea, []⟩]
  | .brCmpImm op r k t ta e ea =>
    [⟨t, ta, narrowCmpTrueExtra fs op r k⟩, ⟨e, ea, narrowCmpFalseExtra fs op r k⟩]
  | _ => []

theorem narrowEdge_sound {fs : List NarrowFact} {t : Term} {st : IRState} {b args}
    (hf : NarrowFactsHold fs st) (h : evalIRTerm t st = .jump b args) :
    ∃ edge ∈ narrowEdges fs t, edge.target = b ∧ edge.args = args ∧
      NarrowFactsHold edge.extra st := by
  have hn : NarrowFactsHold [] st := by simp [NarrowFactsHold]
  cases t with
  | retTagWord _ _ => simp [evalIRTerm] at h
  | jmp b a =>
    cases h
    exact ⟨⟨b, args, []⟩, by simp [narrowEdges], rfl, rfl, hn⟩
  | br r t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    next hne =>
      cases h
      refine ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
      exact narrowNeZeroExtra_sound hf (by simpa using hne)
    next hz =>
      cases h
      refine ⟨⟨b, args, narrowKnown r 0⟩, by simp [narrowEdges], rfl, rfl, ?_⟩
      have hz' : st.vregs r = 0 := by simpa using hz
      exact narrowKnown_sound hz'
  | brCmp op l r t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    all_goals cases h
    · exact ⟨_, List.mem_cons_self, rfl, rfl, hn⟩
    · exact ⟨⟨b, args, []⟩, by simp [narrowEdges], rfl, rfl, hn⟩
  | brCmpImm op r k t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    next hc =>
      cases h
      refine ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
      cases op with
      | eq =>
        exact narrowKnown_sound (by simpa [CmpOp.evalU64] using hc)
      | ne =>
        dsimp only [narrowCmpTrueExtra]
        split
        next hk0 =>
          have hk0 : k = 0 := eq_of_beq hk0
          subst hk0
          have hnz : st.vregs r ≠ 0 := by
            have h0 : signExt32 (0 : Int32) = 0 := by decide
            simpa [CmpOp.evalU64, h0] using hc
          exact narrowNeZeroExtra_sound hf hnz
        next => exact hn
      | _ => exact hn
    next hc =>
      cases h
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, ?_⟩
      cases op with
      | ne =>
        exact narrowKnown_sound (by simpa [CmpOp.evalU64] using hc)
      | eq =>
        dsimp only [narrowCmpFalseExtra]
        split
        next hk0 =>
          have hk0 : k = 0 := eq_of_beq hk0
          subst hk0
          have hnz : st.vregs r ≠ 0 := by
            have h0 : signExt32 (0 : Int32) = 0 := by decide
            simpa [CmpOp.evalU64, h0] using hc
          exact narrowNeZeroExtra_sound hf hnz
        next => exact hn
      | _ => exact hn
  | ret r => cases h
  | unreach => cases h

def paramNarrowFacts (fs : List NarrowFact) (ps args : Array VReg) : List NarrowFact :=
  (paramFacts (narrowToRegFacts fs) ps args).map NarrowFact.reg ++
    fs.filter fun
      | .stackSlot _ _ => true
      | _ => false

theorem paramNarrow_sound {fs : List NarrowFact} {st : IRState}
    (h : NarrowFactsHold fs st) (ps args : Array VReg) :
    NarrowFactsHold (paramNarrowFacts fs ps args) (bindBlockParams ps args st) := by
  intro f hf
  rcases List.mem_append.mp hf with hreg | hslot
  · obtain ⟨rf, hrf, rfl⟩ := List.mem_map.mp hreg
    exact param_sound (narrowToRegFacts_sound h) ps args rf hrf
  · obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hslot
    have hh := h f hmem
    cases f with
    | stackSlot off m =>
      have hbindMem : ∀ (s : IRState) (bs : List (VReg × UInt64)),
          (bindParallelVals s bs).mem = s.mem := by
        intro s bs
        induction bs generalizing s with
        | nil => rfl
        | cons p bs ih => exact ih (s.setVReg p.1 p.2)
      have hbindSp : ∀ (s : IRState) (bs : List (VReg × UInt64)),
          (bindParallelVals s bs).stackPtr = s.stackPtr := by
        intro s bs
        induction bs generalizing s with
        | nil => rfl
        | cons p bs ih => exact ih (s.setVReg p.1 p.2)
      have hm : (bindBlockParams ps args st).mem = st.mem := hbindMem st _
      have hsp : (bindBlockParams ps args st).stackPtr = st.stackPtr := hbindSp st _
      simpa [NarrowFact.Holds, hm, hsp] using hh
    | _ => simp at hkeep

abbrev NarrowFactsCert := List ((String × BlockId) × List NarrowFact)

def entryNarrowFacts (cert : NarrowFactsCert) (f : Func) (bid : BlockId) : List NarrowFact :=
  (LowerRegFacts.lookupBlock cert f.name bid).getD []

def useReachNarrow (cert : NarrowFactsCert) (f : Func) : Bool :=
  useReachFor (!cert.isEmpty) f

def checkHelperOutSummary (outs : List OutSlotSummary) (cert : NarrowFactsCert)
    (f : Func) (outIdx : Nat) (m : UInt64) : Bool :=
  let reach := reachableSet f
  let ur := useReachNarrow cert f
  listNoDup f.params.toList &&
    match f.params.toList[outIdx]? with
    | none => false
    | some outReg =>
      regUnmodified f outReg &&
        f.blocks.toList.all fun b =>
          (ur && !(reach[b.id]?.getD false)) ||
          match b.term with
          | .ret _ =>
            hasPtrSlotMask
              (transferNarrowBlockWith outs (entryNarrowFacts cert f b.id) b.stmts.toList)
              outReg m
          | _ => true

def proposeOutSummaries (p : Program) (cert : NarrowFactsCert) : List OutSlotSummary :=
  p.helpers.toList.filterMap fun f =>
    if f.params.isEmpty || !listNoDup f.params.toList then none
    else
      let reach := reachableSet f
      let outIdx := f.params.size - 1
      match f.params.toList[outIdx]? with
      | none => none
      | some outReg =>
        if !regUnmodified f outReg then none
        else
          let retBlocks := f.blocks.toList.filter fun b =>
            (reach[b.id]?.getD false) &&
            match b.term with | .ret _ => true | _ => false
          if retBlocks.isEmpty then none
          else
            let mask? := strongestMask fun m =>
              retBlocks.all fun b =>
                hasPtrSlotMask
                  (transferNarrowBlockWith [] (entryNarrowFacts cert f b.id) b.stmts.toList)
                  outReg m
            mask?.map fun m => (f.labelPrefix, outIdx, m)

def helperOutSummaries (p : Program) (cert : NarrowFactsCert) : List OutSlotSummary :=
  let raw := proposeOutSummaries p cert
  if raw.all fun (lbl, outIdx, m) =>
      match ProgramRefinement.findHelper? p.helpers.toList lbl with
      | some hf => checkHelperOutSummary raw cert hf outIdx m
      | none => false then raw else []

theorem helperOutSummaries_valid (p : Program) (cert : NarrowFactsCert) :
    ∀ s ∈ helperOutSummaries p cert,
      ∃ hf, ProgramRefinement.findHelper? p.helpers.toList s.1 = some hf ∧
        checkHelperOutSummary (helperOutSummaries p cert) cert hf s.2.1 s.2.2 = true := by
  unfold helperOutSummaries
  dsimp only
  split
  next h =>
    intro s hs
    have h1 := List.all_eq_true.mp h s hs
    cases hf : ProgramRefinement.findHelper? p.helpers.toList s.1 with
    | none => simp [hf] at h1
    | some f => exact ⟨f, rfl, by simpa [hf] using h1⟩
  next =>
    intro s hs
    cases hs

def atLocNarrowWith (outs : List OutSlotSummary) (p : Program) (cert : NarrowFactsCert)
    (loc : IRLoc) : List NarrowFact :=
  match loc.func? p with
  | none => []
  | some f =>
    match findBlock? f.blocks.toList loc.blockId with
    | none => []
    | some b =>
      transferNarrowBlockWith outs (entryNarrowFacts cert f loc.blockId)
        (b.stmts.toList.take loc.stmtIdx)

def atLocNarrow (p : Program) (cert : NarrowFactsCert) (loc : IRLoc) : List NarrowFact :=
  atLocNarrowWith (helperOutSummaries p cert) p cert loc

def regFactsAtLocNarrowWith (outs : List OutSlotSummary) (p : Program) (cert : NarrowFactsCert)
    (loc : IRLoc) : List RegFact :=
  narrowToRegFacts (atLocNarrowWith outs p cert loc)

def regFactsAtLocNarrow (p : Program) (cert : NarrowFactsCert) (loc : IRLoc) : List RegFact :=
  narrowToRegFacts (atLocNarrow p cert loc)

abbrev NarrowCallSite := String × Array VReg × List NarrowFact

def scanNarrowCallsWith (outs : List OutSlotSummary) (fs : List NarrowFact) :
    List Stmt → List NarrowCallSite
  | [] => []
  | s :: ss =>
    let tail := scanNarrowCallsWith outs (transferNarrowStmtWith outs fs s) ss
    match callee? s with
    | some (l, a) => (l, a, fs) :: tail
    | none => tail

def scanNarrowCalls (fs : List NarrowFact) : List Stmt → List NarrowCallSite :=
  scanNarrowCallsWith [] fs

def narrowSitesWith (outs : List OutSlotSummary) (p : Program) (C : NarrowFactsCert) :
    List NarrowCallSite :=
  (p.entry :: p.helpers.toList).flatMap fun f =>
    let reach := reachableSet f
    let ur := useReachNarrow C f
    f.blocks.toList.flatMap fun b =>
      if ur && !(reach[b.id]?.getD false) then []
      else scanNarrowCallsWith outs (entryNarrowFacts C f b.id) b.stmts.toList

def narrowSites (p : Program) (C : NarrowFactsCert) : List NarrowCallSite :=
  narrowSitesWith (helperOutSummaries p C) p C

def narrowCallsTo (S : List NarrowCallSite) (f : Func) : List NarrowCallSite :=
  S.filter (·.1 == f.labelPrefix)

def narrowArgOK (i : Nat) (m : UInt64) (a : Array VReg) (fs : List NarrowFact) : Bool :=
  a.toList[i]?.any fun r => hasMaskNarrow fs r m

def supportsMaskNarrow (ss : List NarrowCallSite) (f : Func) (r : VReg) (m : UInt64) : Bool :=
  !ss.isEmpty && listNoDup f.params.toList && f.params.toList.contains r &&
    ss.all fun (_, a, fs) =>
      a.size == f.params.size && narrowArgOK (f.params.toList.idxOf r) m a fs

def packArgOK (idx : Nat) (off : Int16) (m : UInt64) (a : Array VReg)
    (fs : List NarrowFact) : Bool :=
  match a.toList[idx]? with
  | none => false
  | some ar =>
    fs.any fun
      | .stackBase r base =>
        if r == ar then
          let slotOff : Int16 := base + off
          (slotOff.toInt == base.toInt + off.toInt) &&
            inFrame8 slotOff && hasStackSlotMask fs slotOff m
        else false
      | _ => false

def supportsPackSlotNarrow (ss : List NarrowCallSite) (f : Func)
    (ptr : VReg) (off : Int16) (m : UInt64) : Bool :=
  !ss.isEmpty && listNoDup f.params.toList && f.params.toList.contains ptr &&
    ss.all fun (_, a, fs) =>
      a.size == f.params.size && packArgOK (f.params.toList.idxOf ptr) off m a fs

def checkHelperEntryNarrow (S : List NarrowCallSite) (C : NarrowFactsCert) (f : Func) : Bool :=
  (entryNarrowFacts C f 0).all fun
    | .reg (.masked r m) => supportsMaskNarrow (narrowCallsTo S f) f r m
    | .packSlot ptr off m => supportsPackSlotNarrow (narrowCallsTo S f) f ptr off m
    | _ => false

def checkNarrowFuncWith (outs : List OutSlotSummary) (cert : NarrowFactsCert) (f : Func) : Bool :=
  let reach := reachableSet f
  let ur := useReachNarrow cert f
  f.blocks.toList.all fun b =>
    (ur && !(reach[b.id]?.getD false)) ||
    let after := transferNarrowBlockWith outs (entryNarrowFacts cert f b.id) b.stmts.toList
    (narrowEdges after b.term).all fun e =>
      match findBlock? f.blocks.toList e.target with
      | none => true
      | some tb =>
        let out := paramNarrowFacts (after ++ e.extra) tb.params e.args
        (entryNarrowFacts cert f e.target).all fun fact => entailsNarrowFact out fact

def checkNarrowFunc (cert : NarrowFactsCert) (f : Func) : Bool :=
  checkNarrowFuncWith [] cert f

def checkNarrowFacts (p : Program) (cert : NarrowFactsCert) : Bool :=
  let outs := helperOutSummaries p cert
  let sites := narrowSitesWith outs p cert
  ((entryNarrowFacts cert p.entry 0).isEmpty && checkNarrowFuncWith outs cert p.entry) &&
    p.helpers.toList.all fun f =>
      checkNarrowFuncWith outs cert f && checkHelperEntryNarrow sites cert f

/-! ## Untrusted fast worklist solver (independently validated by `checkNarrowFacts`) -/

private def uniqueNarrowFacts (fs : List NarrowFact) : List NarrowFact :=
  fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) [] |>.reverse

private def scanAndTransferNarrowAux (outs : List OutSlotSummary) (fs : List NarrowFact)
    (acc : List NarrowCallSite) :
    List Stmt → List NarrowFact × List NarrowCallSite
  | [] => (fs, acc.reverse)
  | s :: rest =>
    let acc' := match callee? s with
      | some (l, a) => (l, a, fs) :: acc
      | none => acc
    scanAndTransferNarrowAux outs (transferNarrowStmtWith outs fs s) acc' rest

private def scanAndTransferNarrow (outs : List OutSlotSummary) (fs0 : List NarrowFact)
    (ss : List Stmt) : List NarrowFact × List NarrowCallSite :=
  scanAndTransferNarrowAux outs fs0 [] ss

private def joinNarrowEdgeFacts (ins : List (List NarrowFact)) : List NarrowFact :=
  match ins with
  | [] => []
  | [only] => uniqueNarrowFacts only
  | first :: rest =>
    let exact := first.filter fun f => rest.all fun xs => xs.contains f
    let regs := ((first.filterMap NarrowFact.reg?).foldl
      (fun acc r => if acc.contains r then acc else r :: acc) []).reverse
    let widened := regs.flatMap fun r =>
      match strongestMask (fun m => hasMaskNarrow first r m && rest.all (fun xs => hasMaskNarrow xs r m)) with
      | some m =>
        if hasMaskNarrow exact r m then [] else [.reg (.masked r m)]
      | none => []
    uniqueNarrowFacts (exact ++ widened)

/-! A block of Core holds thousands of facts, and the three list scans below are quadratic in them.
The compiled solver looks facts up by hash. The definitions above stay: the kernel reduces them. -/

deriving instance Hashable for LeanSVM.Compiler.LowerRegFacts.RegFact
deriving instance Hashable for NarrowFact

/-- Keeps each element's first occurrence, like the folds it replaces. -/
private def firstSeen {α : Type} [BEq α] [Hashable α]
    (acc : List α × Std.HashSet α) (a : α) : List α × Std.HashSet α :=
  if acc.2.contains a then acc else (a :: acc.1, acc.2.insert a)

private theorem firstSeen_fold {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs acc : List α)
    (seen : Std.HashSet α) (h : ∀ a, seen.contains a = acc.contains a) :
    (xs.foldl firstSeen (acc, seen)).1 =
      xs.foldl (fun acc a => if acc.contains a then acc else a :: acc) acc := by
  induction xs generalizing acc seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hx : acc.contains x = true
    · have : firstSeen (acc, seen) x = (acc, seen) := by simp only [firstSeen, h x, hx, ↓reduceIte]
      rw [this, ite_eq_left hx]; exact ih acc seen h
    · have : firstSeen (acc, seen) x = (x :: acc, seen.insert x) := by
        simp only [firstSeen, h x, hx, Bool.false_eq_true, ↓reduceIte]
      rw [this, ite_eq_right hx]
      refine ih _ _ fun a => ?_
      rw [Std.HashSet.contains_insert, h a, List.contains_cons, BEq.comm]

private def uniqueNarrowFactsFast (fs : List NarrowFact) : List NarrowFact :=
  (fs.foldl firstSeen ([], ∅)).1.reverse

@[csimp] private theorem uniqueNarrowFacts_eq_fast :
    @uniqueNarrowFacts = @uniqueNarrowFactsFast := by
  funext fs
  unfold uniqueNarrowFacts uniqueNarrowFactsFast
  rw [firstSeen_fold fs [] ∅ (by simp)]

private def aboutReg (r : VReg) : NarrowFact → Bool
  | .reg f => f.reg? == some r
  | _ => false

private def factsOfReg (fs : List NarrowFact) : Std.HashMap VReg (List NarrowFact) :=
  fs.foldr (fun f m =>
    match f with
    | .reg rf => match rf.reg? with
      | some r => m.insert r (f :: m.getD r [])
      | none => m
    | _ => m) ∅

private theorem factsOfReg_getD (fs : List NarrowFact) (r : VReg) :
    (factsOfReg fs).getD r [] = fs.filter (aboutReg r) := by
  induction fs with
  | nil => simp [factsOfReg]
  | cons f fs ih =>
    have hstep : factsOfReg (f :: fs) = match f with
        | .reg rf => match rf.reg? with
          | some r => (factsOfReg fs).insert r (f :: (factsOfReg fs).getD r [])
          | none => factsOfReg fs
        | _ => factsOfReg fs := rfl
    rw [hstep]
    cases f with
    | reg rf =>
      cases hr : rf.reg? with
      | none => simp [ih, aboutReg, hr]
      | some q =>
        by_cases h : q = r
        · subst h; simp [ih, aboutReg, hr]
        · simp [Std.HashMap.getD_insert, ih, aboutReg, hr, h]
    | _ => simp [ih, aboutReg]

/-- One fact list, looked up by register. -/
private structure NarrowIdx where
  all : Std.HashSet NarrowFact
  regs : Std.HashMap VReg (List NarrowFact)
  slots : List NarrowFact

private def NarrowIdx.of (fs : List NarrowFact) : NarrowIdx where
  all := Std.HashSet.ofList fs
  regs := factsOfReg fs
  slots := fs.filter fun
    | .stackSlot _ _ => true
    | _ => false

private def NarrowIdx.mask (x : NarrowIdx) (r : VReg) (m : UInt64) : Bool :=
  hasMaskNarrow (x.regs.getD r []) r m

private theorem NarrowIdx.mask_of (fs : List NarrowFact) (r : VReg) (m : UInt64) :
    (NarrowIdx.of fs).mask r m = hasMaskNarrow fs r m := by
  unfold NarrowIdx.mask NarrowIdx.of hasMaskNarrow
  dsimp only
  rw [factsOfReg_getD, List.any_filter]
  congr 1
  funext f
  cases f with
  | reg rf => cases rf <;> simp [aboutReg, RegFact.reg?]
  | _ => simp [aboutReg]

private theorem NarrowIdx.contains_of (fs : List NarrowFact) (f : NarrowFact) :
    (NarrowIdx.of fs).all.contains f = fs.contains f :=
  Std.HashSet.contains_ofList

/-- `entailsNarrowFact` over an index. -/
private def NarrowIdx.entails (x : NarrowIdx) : NarrowFact → Bool
  | .reg (.masked r m) => x.mask r m
  | .reg (.isBit r) => x.mask r 1
  | .stackSlot off m => hasStackSlotMask x.slots off m
  | f => x.all.contains f

private theorem NarrowIdx.entails_of (fs : List NarrowFact) :
    (NarrowIdx.of fs).entails = entailsNarrowFact fs := by
  funext f
  have slot : ∀ off m, hasStackSlotMask (NarrowIdx.of fs).slots off m = hasStackSlotMask fs off m := by
    intro off m
    unfold NarrowIdx.of hasStackSlotMask
    dsimp only
    rw [List.any_filter]
    congr 1
    funext g
    cases g <;> simp
  unfold NarrowIdx.entails entailsNarrowFact
  split <;> simp only [NarrowIdx.mask_of, NarrowIdx.contains_of, slot]

private def entailsAllNarrow (facts out : List NarrowFact) : Bool :=
  facts.all fun fact => entailsNarrowFact out fact

private def entailsAllNarrowFast (facts out : List NarrowFact) : Bool :=
  facts.all (NarrowIdx.of out).entails

@[csimp] private theorem entailsAllNarrow_eq_fast : @entailsAllNarrow = @entailsAllNarrowFast := by
  funext facts out
  simp only [entailsAllNarrow, entailsAllNarrowFast, NarrowIdx.entails_of]

private def joinNarrowEdgeFactsFast (ins : List (List NarrowFact)) : List NarrowFact :=
  match ins with
  | [] => []
  | [only] => uniqueNarrowFacts only
  | first :: rest =>
    let firstIdx := NarrowIdx.of first
    let restIdx := rest.map NarrowIdx.of
    let exact := first.filter fun f => restIdx.all fun x => x.all.contains f
    let exactIdx := NarrowIdx.of exact
    let regs := ((first.filterMap NarrowFact.reg?).foldl firstSeen ([], ∅)).1.reverse
    let widened := regs.flatMap fun r =>
      match strongestMask (fun m => firstIdx.mask r m && restIdx.all (·.mask r m)) with
      | some m =>
        if exactIdx.mask r m then [] else [.reg (.masked r m)]
      | none => []
    uniqueNarrowFacts (exact ++ widened)

@[csimp] private theorem joinNarrowEdgeFacts_eq_fast :
    @joinNarrowEdgeFacts = @joinNarrowEdgeFactsFast := by
  funext ins
  match ins with
  | [] => rfl
  | [_] => rfl
  | first :: second :: rest =>
    unfold joinNarrowEdgeFacts joinNarrowEdgeFactsFast
    dsimp only
    rw [firstSeen_fold (first.filterMap NarrowFact.reg?) [] ∅ (by simp)]
    simp only [List.all_map, Function.comp_def, NarrowIdx.contains_of, NarrowIdx.mask_of]

private def bb0PackLoads (f : Func) : List (VReg × Int16) :=
  match findBlock? f.blocks.toList 0 with
  | none => []
  | some b =>
    b.stmts.toList.filterMap fun
      | .load .b8 _ ptr off => if f.params.toList.contains ptr then some (ptr, off) else none
      | _ => none

private def crossBlockRegsNarrow (f : Func) : Option (Array Bool) :=
  if f.blocks.size ≤ 8 then none
  else
    let stmtUses : Stmt → List VReg
      | .mov _ s | .binImm _ _ s _ | .storeStack _ _ s | .store .b8 _ _ s => [s]
      | .binOp _ _ l r => [l, r]
      | .cmp _ _ l r => [l, r]
      | .call _ _ args | .callTagWord _ _ _ args => args.toList
      | _ => []
    let termUses : Term → List VReg
      | .jmp _ args => args.toList
      | .br c _ tArgs _ eArgs => c :: (tArgs.toList ++ eArgs.toList)
      | .brCmp _ l r _ tArgs _ eArgs => l :: r :: (tArgs.toList ++ eArgs.toList)
      | .brCmpImm _ l _ _ tArgs _ eArgs => l :: (tArgs.toList ++ eArgs.toList)
      | .ret _ | .unreach | .retTagWord _ _ => []
    let maxReg := f.blocks.toList.foldl (fun mx b =>
      let mx1 := b.params.toList.foldl max mx
      let mx2 := b.stmts.toList.foldl (fun m s =>
        let m' := s.defRegs.foldl max m
        (stmtUses s).foldl max m') mx1
      (termUses b.term).foldl max mx2) (f.params.toList.foldl max 0)
    let init := Array.replicate (maxReg + 1) false
    let withFParams := f.params.toList.foldl (fun arr r => arr.set! r true) init
    some (f.blocks.toList.foldl (fun keep b =>
      let keep1 := b.params.toList.foldl (fun arr r => arr.set! r true) keep
      let (keep2, defs) := b.stmts.toList.foldl (fun (kp, defs) s =>
        let kp' := (stmtUses s).foldl (fun a u =>
          if defs.contains u then a else a.set! u true) kp
        let defs' := s.defRegs ++ defs
        (kp', defs')) (keep1, b.params.toList)
      (termUses b.term).foldl (fun a u =>
        if defs.contains u then a else a.set! u true) keep2) withFParams)

private def indexBlocksNarrow (f : Func) : Array (Option Block) :=
  let size := f.blocks.toList.foldl (fun sz b => max sz (b.id + 1)) 0
  f.blocks.toList.reverse.foldl (fun arr b => arr.set! b.id (some b)) (Array.replicate size none)

private def crossBlockLoadSlots (f : Func) : List Int16 :=
  f.blocks.toList.foldl (fun acc b =>
    b.stmts.toList.foldl (fun a s =>
      match s with
      | .loadStack .b8 _ off => if a.contains off then a else off :: a
      | _ => a) acc) []

private def filterOutNarrow (keepRegs : Option (Array Bool)) (loadSlots : List Int16)
    (fs : List NarrowFact) : List NarrowFact :=
  fs.filter fun fact =>
    match fact with
    | .reg rf =>
      let smallOk := match rf with
        | .eqImm _ w => w.toNat ≤ 65535
        | _ => true
      smallOk && match keepRegs with
        | none => true
        | some kr => kr[rf.reg]?.getD false
    | .stackSlot off _ => loadSlots.contains off
    | .stackBase _ _ | .packSlot _ _ _ | .ptrSlot _ _ => false

private def pushNarrowQ (inQ : Array Bool) (back : List Nat) (bid : Nat) :
    Array Bool × List Nat :=
  if inQ[bid]?.getD false then (inQ, back)
  else (inQ.set! bid true, bid :: back)

private def drainNarrowQ (outs : List OutSlotSummary)
    (blocks : Array (Option Block)) (keepRegs : Option (Array Bool)) (loadSlots : List Int16) :
    Nat → List Nat → List Nat → Array Bool → Array Bool → Array (List NarrowFact) →
    Array Bool × Array (List NarrowFact)
  | 0, _, _, _, visited, ent => (visited, ent)
  | fuel + 1, front, back, inQ, visited, ent =>
    let pop? := match front with
      | x :: xs => some (x, xs, back)
      | [] => match back.reverse with
        | x :: xs => some (x, xs, [])
        | [] => none
    match pop? with
    | none => (visited, ent)
    | some (bid, front', back') =>
      let inQ0 := inQ.set! bid false
      match blocks[bid]? with
      | some (some b) =>
        let after := transferNarrowBlockWith outs (ent[bid]?.getD []) b.stmts.toList
        let (inQ1, back1, visited1, ent1) := (narrowEdges after b.term).foldl
          (fun (iq, bk, vis, cur) edge =>
            if edge.target == 0 then (iq, bk, vis, cur)
            else match blocks[edge.target]? with
            | some (some tb) =>
              let rawOut := paramNarrowFacts (after ++ edge.extra) tb.params edge.args
              let out := filterOutNarrow keepRegs loadSlots rawOut
              if !(vis[edge.target]?.getD false) then
                let ufs := uniqueNarrowFacts out
                let (iq', bk') := pushNarrowQ iq bk edge.target
                (iq', bk', vis.set! edge.target true, cur.set! edge.target ufs)
              else
                let prev := cur[edge.target]?.getD []
                if entailsAllNarrow prev out then
                  (iq, bk, vis, cur)
                else
                  let merged := joinNarrowEdgeFacts [prev, out]
                  if merged != prev then
                    let (iq', bk') := pushNarrowQ iq bk edge.target
                    (iq', bk', vis, cur.set! edge.target merged)
                  else (iq, bk, vis, cur)
            | _ => (iq, bk, vis, cur))
          (inQ0, back', visited, ent)
        drainNarrowQ outs blocks keepRegs loadSlots fuel front' back1 inQ1 visited1 ent1
      | _ => drainNarrowQ outs blocks keepRegs loadSlots fuel front' back' inQ0 visited ent

private def solveFuncNarrow (outs : List OutSlotSummary) (f : Func)
    (blocks : Array (Option Block)) (keepRegs : Option (Array Bool))
    (bb0Facts : List NarrowFact) : Array (List NarrowFact) :=
  let sz := blocks.size
  let loadSlots := crossBlockLoadSlots f
  let ent0 := (Array.replicate sz []).set! 0 bb0Facts
  let vis0 := (Array.replicate sz false).set! 0 true
  let inQ0 := (Array.replicate sz false).set! 0 true
  let fuel := max 64 (sz * 12)
  (drainNarrowQ outs blocks keepRegs loadSlots fuel [0] [] inQ0 vis0 ent0).2

private def findLabelIdxAux (lbl : String) : Nat → List Func → Option Nat
  | _, [] => none
  | idx, f :: rest =>
    if f.labelPrefix == lbl then some idx else findLabelIdxAux lbl (idx + 1) rest

private def scanFuncCallsNarrow (outs : List OutSlotSummary) (funcs : List Func) (f : Func)
    (ent : Array (List NarrowFact)) : List (Nat × NarrowCallSite) :=
  let reach := reachableSet f
  f.blocks.toList.foldl (fun calls b =>
    if !(reach[b.id]?.getD false) then calls
    else
      let (_, cs) := scanAndTransferNarrow outs (ent[b.id]?.getD []) b.stmts.toList
      cs.foldl (fun acc site =>
        match findLabelIdxAux site.1 0 funcs with
        | some ci => (ci, site) :: acc
        | none => acc) calls) []

private def bb0IncomingNarrow (outs : List OutSlotSummary) (f : Func)
    (blocks : Array (Option Block)) (ent : Array (List NarrowFact)) : List (List NarrowFact) :=
  let reach := reachableSet f
  match blocks[0]? with
  | some (some b0) =>
    f.blocks.toList.foldl (fun acc pred =>
      if !(reach[pred.id]?.getD false) then acc
      else
        let after := transferNarrowBlockWith outs (ent[pred.id]?.getD []) pred.stmts.toList
        (narrowEdges after pred.term).foldl (fun acc0 edge =>
          if edge.target == 0 then
            paramNarrowFacts (after ++ edge.extra) b0.params edge.args :: acc0
          else acc0) acc) []
  | _ => []

private def computeHelperBb0Narrow (outs : List OutSlotSummary) (f : Func)
    (blocks : Array (Option Block)) (ent : Array (List NarrowFact))
    (incomingSites : List NarrowCallSite) (packLoads : List (VReg × Int16)) : List NarrowFact :=
  let ins := bb0IncomingNarrow outs f blocks ent
  let regEntry := f.params.toList.flatMap fun r =>
    (strongestMask fun m =>
      supportsMaskNarrow incomingSites f r m &&
        ins.all fun xs => hasMaskNarrow xs r m).toList.map fun m =>
      .reg (.masked r m)
  let packEntry := packLoads.flatMap fun (ptr, off) =>
    if !ins.isEmpty then []
    else
      (strongestMask fun m =>
        supportsPackSlotNarrow incomingSites f ptr off m).toList.map fun m =>
        .packSlot ptr off m
  uniqueNarrowFacts (regEntry ++ packEntry)

private def entriesToCert (funcs : Array Func) (entries : Array (Array (List NarrowFact))) :
    NarrowFactsCert :=
  (List.range funcs.size).flatMap fun fi =>
    match funcs[fi]? with
    | none => []
    | some f =>
      let ent := entries[fi]?.getD #[]
      f.blocks.toList.filterMap fun b =>
        let fs := ent[b.id]?.getD []
        if fs.isEmpty then none else some ((f.name, b.id), fs)

private def interprocNarrowLoop (outs : List OutSlotSummary) (funcs : Array Func)
    (blocksArr : Array (Array (Option Block))) (keepsArr : Array (Option (Array Bool)))
    (packLoadsArr : Array (List (VReg × Int16))) :
    Nat → Array (Array (List NarrowFact)) → Array (Array (List NarrowFact))
  | 0, entries => entries
  | fuel + 1, entries =>
    let funcList := funcs.toList
    let allCalls := (List.range funcs.size).flatMap fun fi =>
      match funcs[fi]? with
      | none => []
      | some f => scanFuncCallsNarrow outs funcList f (entries[fi]?.getD #[])
    let callsByFunc := allCalls.foldl
      (fun (arr : Array (List NarrowCallSite)) (ci, site) =>
        arr.set! ci (site :: arr[ci]?.getD []))
      (Array.replicate funcs.size [])
    let (nextEntries, changed) := (List.range funcs.size).foldl (fun (cur, ch) fi =>
      if fi == 0 then (cur, ch)
      else match funcs[fi]? with
      | none => (cur, ch)
      | some f =>
        let curFi := cur[fi]?.getD #[]
        let oldBb0 := curFi[0]?.getD []
        let blocksFi := blocksArr[fi]?.getD #[]
        let keepsFi := keepsArr[fi]?.getD none
        let newBb0 := computeHelperBb0Narrow outs f blocksFi curFi
          (callsByFunc[fi]?.getD []) (packLoadsArr[fi]?.getD [])
        if newBb0 != oldBb0 then
          let solved := solveFuncNarrow outs f blocksFi keepsFi newBb0
          (cur.set! fi solved, true)
        else (cur, ch)) (entries, false)
    if changed then
      interprocNarrowLoop outs funcs blocksArr keepsArr packLoadsArr fuel nextEntries
    else nextEntries

def inferNarrowFacts (p : Program) : NarrowFactsCert :=
  let funcList := p.entry :: p.helpers.toList
  let funcs := funcList.toArray
  let blocksArr := (funcList.map indexBlocksNarrow).toArray
  let keepsArr := (funcList.map crossBlockRegsNarrow).toArray
  let packLoadsArr := (funcList.map bb0PackLoads).toArray
  let init0 := ((List.range funcs.size).map fun fi =>
    match funcs[fi]? with
    | none => #[]
    | some f =>
      solveFuncNarrow [] f (blocksArr[fi]?.getD #[]) (keepsArr[fi]?.getD none) []).toArray
  let outs0 := helperOutSummaries p (entriesToCert funcs init0)
  let initEntries := if outs0.isEmpty then init0
    else ((List.range funcs.size).map fun fi =>
      match funcs[fi]? with
      | none => #[]
      | some f =>
        solveFuncNarrow outs0 f (blocksArr[fi]?.getD #[]) (keepsArr[fi]?.getD none) []).toArray
  let final := interprocNarrowLoop outs0 funcs blocksArr keepsArr packLoadsArr 6 initEntries
  entriesToCert funcs final

def computeNarrowFacts (p : Program) : NarrowFactsCert :=
  let proposed := inferNarrowFacts p
  if checkNarrowFacts p proposed then proposed else []

/-! ## Operational soundness and `StackSegs` preservation -/

theorem scanNarrowWith_mem {outs : List OutSlotSummary} {xs : List Stmt} {i : Nat} {s l a rest}
    (fs : List NarrowFact) (hc : callee? s = some (l, a)) (hd : xs.drop i = s :: rest) :
    (l, a, transferNarrowBlockWith outs fs (xs.take i)) ∈ scanNarrowCallsWith outs fs xs := by
  induction i generalizing xs fs with
  | zero =>
    simp only [List.drop_zero] at hd
    simp [hd, scanNarrowCallsWith, transferNarrowBlockWith, hc]
  | succ i ih =>
    cases xs with
    | nil => simp at hd
    | cons s xs =>
      have ht := ih (transferNarrowStmtWith outs fs s) (xs := xs) hd
      simp only [transferNarrowBlockWith, scanNarrowCallsWith, List.take_succ_cons, List.foldl_cons]
      split
      · exact List.mem_cons_of_mem _ ht
      · exact ht

theorem scanNarrow_mem {xs : List Stmt} {i : Nat} {s l a rest} (fs : List NarrowFact)
    (hc : callee? s = some (l, a)) (hd : xs.drop i = s :: rest) :
    (l, a, transferNarrowBlock fs (xs.take i)) ∈ scanNarrowCalls fs xs :=
  scanNarrowWith_mem fs hc hd

theorem narrowCallArg_mask_sound {c : IRCursor} {fs : List NarrowFact} {a : Array VReg} {i m}
    (hh : NarrowFactsHold fs c.st) (ha : narrowArgOK i m a fs = true) (hi : i < a.toList.length) :
    let v := (a.toList.map c.st.vregs)[i]'(by simpa using hi)
    v &&& m = v := by
  simp only [narrowArgOK, List.getElem?_eq_getElem hi, Option.any_some] at ha
  simpa only [List.getElem_map] using hasMaskNarrow_sound hh ha

theorem calleeInit_narrow_mask {c : IRCursor} {f : Func} {b : Block} {a : Array VReg} {r m fs}
    (hh : NarrowFactsHold fs c.st) (hn : listNoDup f.params.toList = true)
    (hr : r ∈ f.params.toList) (hz : (a.size == f.params.size) = true)
    (ha : narrowArgOK (f.params.toList.idxOf r) m a fs = true) :
    (NarrowFact.reg (.masked r m)).Holds (calleeInit c f b a).st := by
  have hi := List.idxOf_lt_length_iff.mpr hr
  have he : f.params.toList.length = (a.toList.map c.st.vregs).length := by
    simp [eq_of_beq hz]
  have hj := hi
  rw [he, List.length_map] at hj
  have hv := narrowCallArg_mask_sound (c := c) hh ha hj
  simp only [NarrowFact.Holds, RegFact.Holds, calleeInit, ProgramRefinement.initFuncIRState]
  rw [← List.getElem_idxOf hi, bindParallelVals_vregs_mem_nodup _ _ _ he hn _ hi]
  exact hv

private theorem bindParallelVals_mem (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).mem = st.mem := by
  induction bs generalizing st with
  | nil => rfl
  | cons p bs ih => exact ih (st.setVReg p.1 p.2)

private theorem bindParallelVals_stackPtr (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).stackPtr = st.stackPtr := by
  induction bs generalizing st with
  | nil => rfl
  | cons p bs ih => exact ih (st.setVReg p.1 p.2)

theorem calleeInit_narrow_packSlot {c : IRCursor} {f : Func} {b : Block} {a : Array VReg}
    {ptr off m fs}
    (hh : NarrowFactsHold fs c.st) (hn : listNoDup f.params.toList = true)
    (hr : ptr ∈ f.params.toList) (hz : (a.size == f.params.size) = true)
    (ha : packArgOK (f.params.toList.idxOf ptr) off m a fs = true) :
    (NarrowFact.packSlot ptr off m).Holds (calleeInit c f b a).st := by
  have hi := List.idxOf_lt_length_iff.mpr hr
  have he : f.params.toList.length = (a.toList.map c.st.vregs).length := by
    simp [eq_of_beq hz]
  have hj : f.params.toList.idxOf ptr < a.toList.length := by
    have hsz : a.toList.length = f.params.toList.length := by simp [eq_of_beq hz]
    omega
  simp only [packArgOK, List.getElem?_eq_getElem hj] at ha
  obtain ⟨nf, hnf, hcheck⟩ := List.any_eq_true.mp ha
  cases nf with
  | stackBase r base =>
    dsimp only at hcheck
    split at hcheck
    next har =>
      have har : r = a.toList[f.params.toList.idxOf ptr] := eq_of_beq har
      subst har
      obtain ⟨⟨hexact, hframe⟩, hslot⟩ := by
        simpa only [Bool.and_eq_true] using hcheck
      have hexact : (base + off).toInt = base.toInt + off.toInt := eq_of_beq hexact
      have hframe' := inFrame8_sound hframe
      have hbase : c.st.vregs a.toList[f.params.toList.idxOf ptr] =
          c.st.stackPtr + signExt16 base := hh _ hnf
      have hsm := hasStackSlotMask_sound hh hslot
      have hvreg : (calleeInit c f b a).st.vregs ptr =
          c.st.vregs a.toList[f.params.toList.idxOf ptr] := by
        simp only [calleeInit, ProgramRefinement.initFuncIRState]
        have hget : f.params.toList[f.params.toList.idxOf ptr] = ptr := List.getElem_idxOf hi
        have hbind := bindParallelVals_vregs_mem_nodup
          { vregs := fun _ => 0, mem := c.st.mem, stackPtr := c.st.stackPtr + 4096,
            rodataBase := c.st.rodataBase, rodataBytes := c.st.rodataBytes }
          f.params.toList (a.toList.map c.st.vregs) he hn (f.params.toList.idxOf ptr) hi
        rw [hget] at hbind
        simpa [List.getElem_map] using hbind
      have hmem : (calleeInit c f b a).st.mem = c.st.mem := by
        simp only [calleeInit, ProgramRefinement.initFuncIRState]
        exact bindParallelVals_mem _ _
      have hsp : (calleeInit c f b a).st.stackPtr = c.st.stackPtr + 4096 := by
        simp only [calleeInit, ProgramRefinement.initFuncIRState]
        exact bindParallelVals_stackPtr _ _
      have haddr : (calleeInit c f b a).st.vregs ptr + signExt16 off =
          c.st.stackPtr + signExt16 (base + off) := by
        rw [hvreg, hbase, UInt64.add_assoc, signExt16_add_exact hexact]
      have hsp0 : (calleeInit c f b a).st.stackPtr - 4096 = c.st.stackPtr := by
        rw [hsp]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub, UInt64.toNat_add]
        have := c.st.stackPtr.toNat_lt
        have h4 : (4096 : UInt64).toNat = 4096 := rfl
        rw [h4]
        omega
      refine ⟨?_, base + off, hframe'.1, hframe'.2, ?_⟩
      · rw [hmem, haddr]
        exact hsm
      · rw [haddr, hsp0]
    next => simp at hcheck
  | _ => simp at hcheck

def CursorNarrowFactsOk (p : Program) (cert : NarrowFactsCert) (c : IRCursor) : Prop :=
  let outs := helperOutSummaries p cert
  (c.func ∈ p.entry :: p.helpers.toList ∧ checkNarrowFuncWith outs cert c.func = true ∧
    (useReachNarrow cert c.func = true → (reachableSet c.func)[c.bid]?.getD false = true)) ∧
  ∃ b i,
    findBlock? c.func.blocks.toList c.bid = some b ∧
    c.stmts = b.stmts.toList.drop i ∧ i ≤ b.stmts.size ∧
    NarrowFactsHold
      (transferNarrowBlockWith outs (entryNarrowFacts cert c.func c.bid) (b.stmts.toList.take i))
      c.st

def StackLinkOk (p : Program) : List IRCursor → Prop
  | [] => True
  | [_] => True
  | ce :: c :: cs =>
    (∃ s lbl args rest, c.stmts = s :: rest ∧ callee? s = some (lbl, args) ∧
      ProgramRefinement.findHelper? p.helpers.toList lbl = some ce.func ∧
      (args.size == ce.func.params.size) = true ∧
      ∀ (i : Nat) (outReg ar : VReg),
        ce.func.params.toList[i]? = some outReg →
        args.toList[i]? = some ar →
        listNoDup ce.func.params.toList = true →
        regUnmodified ce.func outReg = true →
        ce.st.vregs outReg = c.st.vregs ar) ∧
    StackLinkOk p (c :: cs)

def StackNarrowFactsOk (p : Program) (cert : NarrowFactsCert) (cs : List IRCursor) : Prop :=
  (∀ c ∈ cs, CursorNarrowFactsOk p cert c) ∧ StackLinkOk p cs

theorem cursor_atLocNarrow {p cert loc c} (h : CursorNarrowFactsOk p cert c)
    (hf : loc.func? p = some c.func) (hb : c.bid = loc.blockId)
    {blk : Block} (hblk : findBlock? c.func.blocks.toList c.bid = some blk)
    (hs : c.stmts = blk.stmts.toList.drop loc.stmtIdx) :
    NarrowFactsHold (atLocNarrow p cert loc) c.st := by
  obtain ⟨_, b, i, hfind, hdrop, _, hh⟩ := h
  have he : b = blk := Option.some.inj (hfind.symm.trans hblk)
  subst b
  have hd := List.drop_eq_drop_iff.mp (hdrop.symm.trans hs)
  have ht : blk.stmts.toList.take i = blk.stmts.toList.take loc.stmtIdx :=
    List.take_eq_take_iff.mpr hd
  simpa [atLocNarrow, atLocNarrowWith, hf, ← hb, hblk, ht] using hh

theorem cursor_regFactsAtLocNarrow {p cert loc c} (h : CursorNarrowFactsOk p cert c)
    (hf : loc.func? p = some c.func) (hb : c.bid = loc.blockId)
    {blk : Block} (hblk : findBlock? c.func.blocks.toList c.bid = some blk)
    (hs : c.stmts = blk.stmts.toList.drop loc.stmtIdx) :
    FactsHold (regFactsAtLocNarrow p cert loc) c.st :=
  narrowToRegFacts_sound (cursor_atLocNarrow h hf hb hblk hs)

theorem prefixNarrowWith_step {outs : List OutSlotSummary} {xs : List Stmt} {i : Nat} {s rest}
    (h : xs.drop i = s :: rest) (fs : List NarrowFact) :
    transferNarrowBlockWith outs fs (xs.take (i + 1)) =
      transferNarrowStmtWith outs (transferNarrowBlockWith outs fs (xs.take i)) s := by
  simp [List.take_add, h, transferNarrowBlockWith, List.foldl_append]

theorem prefixNarrow_step {xs : List Stmt} {i : Nat} {s rest} (h : xs.drop i = s :: rest)
    (fs : List NarrowFact) :
    transferNarrowBlock fs (xs.take (i + 1)) =
      transferNarrowStmt (transferNarrowBlock fs (xs.take i)) s :=
  prefixNarrowWith_step h fs

theorem cursorNarrow_stmt {p cert c s rest st'} (h : CursorNarrowFactsOk p cert c)
    (hs : c.stmts = s :: rest)
    (htransfer : ∀ fs, NarrowFactsHold fs c.st →
      NarrowFactsHold (transferNarrowStmtWith (helperOutSummaries p cert) fs s) st') :
    CursorNarrowFactsOk p cert { c with stmts := rest, st := st' } := by
  obtain ⟨hc, b, i, hb, hdrop, _, hh⟩ := h
  have hd : b.stmts.toList.drop i = s :: rest := hdrop.symm.trans hs
  have hlen := congrArg List.length hd
  simp only [List.length_drop, Array.length_toList, List.length_cons] at hlen
  refine ⟨hc, b, i + 1, hb, ?_, by omega, ?_⟩
  · simp [List.drop_add_one_eq_tail_drop, hd]
  · rw [prefixNarrowWith_step hd]
    exact htransfer _ hh

private theorem narrowEdge_target_mem {fs : List NarrowFact} {t : Term} {e : NarrowEdge}
    (he : e ∈ narrowEdges fs t) : ∃ e' ∈ edges t, e'.target = e.target := by
  cases t
  all_goals simp only [narrowEdges, edges, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
  case jmp b a =>
    subst he
    exact ⟨_, rfl, rfl⟩
  case br r t ta e0 ea =>
    rcases he with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  case brCmp op l r t ta e0 ea =>
    rcases he with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  case brCmpImm op r k t ta e0 ea =>
    rcases he with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

theorem cursorNarrow_jump {p cert c blk tb tgt args} (h : CursorNarrowFactsOk p cert c)
    (hs : c.stmts = []) (hb : findBlock? c.func.blocks.toList c.bid = some blk)
    (he : evalIRTerm blk.term c.st = .jump tgt args)
    (ht : findBlock? c.func.blocks.toList tgt = some tb) :
    CursorNarrowFactsOk p cert { c with
      bid := tgt
      stmts := tb.stmts.toList
      st := LowerProofs.bindBlockParams tb.params args c.st } := by
  obtain ⟨hc, b, i, hf, hd, _, hh⟩ := h
  have hbb : b = blk := Option.some.inj (hf.symm.trans hb)
  subst b
  have hlen : blk.stmts.toList.length ≤ i := List.drop_eq_nil_iff.mp (hd.symm.trans hs)
  rw [List.take_of_length_le hlen] at hh
  obtain ⟨hmem, hid⟩ := findBlock_mem hb
  have hh' : NarrowFactsHold
      (transferNarrowBlockWith (helperOutSummaries p cert)
        (entryNarrowFacts cert c.func blk.id) blk.stmts.toList) c.st := by
    simpa [hid] using hh
  obtain ⟨edge, hedge, htarget, hargs, hextra⟩ := narrowEdge_sound hh' he
  have hchk := List.all_eq_true.mp hc.2.1 blk hmem
  have hv : (narrowEdges (transferNarrowBlockWith (helperOutSummaries p cert)
      (entryNarrowFacts cert c.func blk.id) blk.stmts.toList) blk.term).all (fun e =>
        match findBlock? c.func.blocks.toList e.target with
        | none => true
        | some tb =>
          let out := paramNarrowFacts (transferNarrowBlockWith (helperOutSummaries p cert)
            (entryNarrowFacts cert c.func blk.id) blk.stmts.toList ++ e.extra) tb.params e.args
          (entryNarrowFacts cert c.func e.target).all fun fact => entailsNarrowFact out fact) = true := by
    rcases Bool.or_eq_true_iff.mp hchk with hskip | hedges
    · obtain ⟨hur, hnot⟩ := Bool.and_eq_true_iff.mp hskip
      have hreach := hc.2.2 hur
      rw [hid, hreach] at hnot
      cases hnot
    · exact hedges
  have hv := List.all_eq_true.mp hv edge hedge
  rw [htarget, hargs, ht] at hv
  dsimp only at hv
  have hout := paramNarrow_sound (appendNarrow_sound hh' hextra) tb.params args
  refine ⟨⟨hc.1, hc.2.1, fun hur => ?_⟩, tb, 0, ht, rfl, Nat.zero_le _, ?_⟩
  · have hr0 : (reachableSet c.func)[blk.id]?.getD false = true := by
      simpa [hid] using hc.2.2 hur
    obtain ⟨edge', hedge', hteq⟩ := narrowEdge_target_mem hedge
    have ht' : edge'.target = tgt := hteq.trans htarget
    exact ht' ▸ useReachFor_step hur hmem hr0 hedge' (ht' ▸ ht)
  · intro fact hfact
    exact entailsNarrowFact_sound hout (List.all_eq_true.mp hv fact hfact)

private theorem regUnmodified_stmt_ne {f : Func} {b : Block} {s : Stmt} {r : VReg}
    (hu : regUnmodified f r = true) (hb : b ∈ f.blocks.toList) (hs : s ∈ b.stmts.toList) :
    r ∉ s.defRegs := by
  have h1 := List.all_eq_true.mp hu b hb
  obtain ⟨_, hstmts⟩ := Bool.and_eq_true_iff.mp h1
  have h2 := List.all_eq_true.mp hstmts s hs
  simpa using h2

private theorem regUnmodified_param_not_mem {f : Func} {b : Block} {r : VReg}
    (hu : regUnmodified f r = true) (hb : b ∈ f.blocks.toList) :
    r ∉ b.params.toList := by
  have h1 := List.all_eq_true.mp hu b hb
  obtain ⟨hp, _⟩ := Bool.and_eq_true_iff.mp h1
  intro hmem
  have hc : b.params.toList.contains r = true := List.contains_iff_mem.mpr hmem
  rw [hc] at hp
  cases hp

private theorem bindParallelVals_vreg_not_mem (st : IRState) (bs : List (VReg × UInt64)) (r : VReg)
    (hnot : ∀ p ∈ bs, p.1 ≠ r) :
    (bindParallelVals st bs).vregs r = st.vregs r := by
  induction bs generalizing st with
  | nil => rfl
  | cons p bs ih =>
    have hne : p.1 ≠ r := hnot p List.mem_cons_self
    have hrest : ∀ q ∈ bs, q.1 ≠ r := fun q hq => hnot q (List.mem_cons_of_mem _ hq)
    rw [bindParallelVals, ih (st.setVReg p.1 p.2) hrest]
    simp [IRState.setVReg, hne.symm]

private theorem bindBlockParams_vreg_not_mem (ps args : Array VReg) (st : IRState) (r : VReg)
    (hnot : r ∉ ps.toList) :
    (LowerProofs.bindBlockParams ps args st).vregs r = st.vregs r := by
  unfold LowerProofs.bindBlockParams
  apply bindParallelVals_vreg_not_mem
  intro p hp heq
  exact hnot (heq ▸ (List.of_mem_zip hp).1)

private theorem hostResult_vreg_ne (st : IRState) (d : Option VReg) (rv : UInt64)
    (mem : UInt64 → UInt8) (r : VReg) (hne : d ≠ some r) :
    (hostResult st d rv mem).vregs r = st.vregs r := by
  cases d with
  | none => rfl
  | some dr =>
    have hne' : dr ≠ r := fun he => hne (congrArg some he)
    simp [hostResult, IRState.setVReg, hne'.symm]

private theorem IRStep_func_eq {p c c'} (step : IRStep p c c') : c'.func = c.func := by
  cases step
  all_goals rfl

private theorem IRSegs_func_eq {p c c'} (segs : IRSegs p c c') : c'.func = c.func :=
  @IRSegs.rec p
    (fun c c' _ => c'.func = c.func)
    (fun c c' _ => c'.func = c.func)
    (fun _ _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ => rfl)
    (fun _ _ ih1 ih2 => ih2.trans ih1)
    c c' segs

private theorem IRStep_preserves_unmodified {p cert c c' r} (step : IRStep p c c')
    (h : CursorNarrowFactsOk p cert c) (hu : regUnmodified c.func r = true) :
    c'.st.vregs r = c.st.vregs r := by
  obtain ⟨_, b, i, hb, hdrop, _, _⟩ := h
  have hbm := (findBlock_mem hb).1
  cases step with
  | @plain _ s _ _ hs _ he =>
    have hmem : s ∈ b.stmts.toList := by
      have hd : b.stmts.toList.drop i = s :: _ := hdrop.symm.trans hs
      exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
    exact evalIRStmt_vreg_of_defReg_ne _ _ _ r (regUnmodified_stmt_ne hu hbm hmem) he
  | @syscall _ d sym args _ _ _ _ hs _ =>
    have hmem : Stmt.syscall d sym args ∈ b.stmts.toList := by
      have hd : b.stmts.toList.drop i = Stmt.syscall d sym args :: _ := hdrop.symm.trans hs
      exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
    exact hostResult_vreg_ne _ _ _ _ r (by simpa [Stmt.defRegs, eq_comm] using regUnmodified_stmt_ne hu hbm hmem)
  | @call _ d lbl args _ _ _ _ _ _ _ hs _ _ _ _ _ =>
    have hmem : Stmt.call d lbl args ∈ b.stmts.toList := by
      have hd : b.stmts.toList.drop i = Stmt.call d lbl args :: _ := hdrop.symm.trans hs
      exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
    exact hostResult_vreg_ne _ _ _ _ r (by simpa [Stmt.defRegs, eq_comm] using regUnmodified_stmt_ne hu hbm hmem)
  | @callTagWord _ t w lbl args _ _ _ _ _ _ _ _ hs _ _ _ _ _ =>
    have hmem : Stmt.callTagWord t w lbl args ∈ b.stmts.toList := by
      have hd : b.stmts.toList.drop i = Stmt.callTagWord t w lbl args :: _ := hdrop.symm.trans hs
      exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
    have hne := regUnmodified_stmt_ne hu hbm hmem
    simp only [Stmt.defRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    simp only [IRState.setVReg_ne _ _ _ _ hne.2, IRState.setVReg_ne _ _ _ _ hne.1]
    rfl
  | jump _ _ _ ht _ =>
    exact bindBlockParams_vreg_not_mem _ _ _ r (regUnmodified_param_not_mem hu (findBlock_mem ht).1)

private theorem callOutSlotFacts_sound {p : Program} {cert : NarrowFactsCert}
    {c ce : IRCursor} {d : Option VReg} {lbl : String} {args : Array VReg}
    {rv : UInt64} {mem' : UInt64 → UInt8} {env' : CompileProofs.SvmMeta} {fs : List NarrowFact}
    (hfs : NarrowFactsHold fs c.st)
    (hce : CursorNarrowFactsOk p cert ce)
    (hret : ce.Ret rv mem' env')
    (hfunc : ProgramRefinement.findHelper? p.helpers.toList lbl = some ce.func)
    (hunmod : ∀ (i : Nat) (outReg ar : VReg),
      ce.func.params.toList[i]? = some outReg →
      args.toList[i]? = some ar →
      listNoDup ce.func.params.toList = true →
      regUnmodified ce.func outReg = true →
      ce.st.vregs outReg = c.st.vregs ar) :
    NarrowFactsHold (callOutSlotFacts (helperOutSummaries p cert) fs lbl args)
      (hostResult c.st d rv mem') := by
  intro f hf
  obtain ⟨sum, hsum, hf'⟩ := List.mem_flatMap.mp hf
  rcases sum with ⟨l, outIdx, m⟩
  dsimp only at hf'
  split at hf'
  next hl =>
    have hl' : l = lbl := eq_of_beq hl
    subst hl'
    cases ha : args.toList[outIdx]? with
    | none => simp [ha] at hf'
    | some ar =>
      simp only [ha] at hf'
      obtain ⟨off, hoff, rfl⟩ := List.mem_map.mp hf'
      obtain ⟨bf, hbf, hbfmap⟩ := List.mem_filterMap.mp hoff
      cases bf with
      | stackBase r' off' =>
        dsimp only at hbfmap
        split at hbfmap
        next hr' =>
          injection hbfmap with hbfmap
          subst hbfmap
          have hr : r' = ar := eq_of_beq hr'
          subst hr
          have hbase : c.st.vregs r' = c.st.stackPtr + signExt16 off' := hfs _ hbf
          obtain ⟨hf0, hfind0, hchk⟩ := helperOutSummaries_valid p cert _ hsum
          have hfeq : hf0 = ce.func := Option.some.inj (hfind0.symm.trans hfunc)
          subst hfeq
          obtain ⟨hnodup, hchk2⟩ := Bool.and_eq_true_iff.mp hchk
          cases hp : ce.func.params.toList[outIdx]? with
          | none => simp [hp] at hchk2
          | some outReg =>
            simp only [hp, Bool.and_eq_true, List.all_eq_true] at hchk2
            obtain ⟨hu, hblks⟩ := hchk2
            obtain ⟨hceStmts, rblk, hrfind, hreval, hrmem, _⟩ := hret
            obtain ⟨hrmemBlk, hrid⟩ := findBlock_mem hrfind
            have hrb0 := hblks rblk hrmemBlk
            cases hterm : rblk.term with
            | ret rvReg =>
              obtain ⟨⟨_, _, hreachCe⟩, cblk, ci, hcfind, hcdrop, _, hchold⟩ := hce
              have hcbeq : cblk = rblk := Option.some.inj (hcfind.symm.trans hrfind)
              subst cblk
              have hrb : hasPtrSlotMask (transferNarrowBlockWith (helperOutSummaries p cert)
                  (entryNarrowFacts cert ce.func rblk.id) rblk.stmts.toList) outReg m = true := by
                rcases Bool.or_eq_true_iff.mp hrb0 with hskip | hok
                · obtain ⟨hur, hnot⟩ := Bool.and_eq_true_iff.mp hskip
                  have hrc := hreachCe hur
                  rw [hrid, hrc] at hnot
                  cases hnot
                · simpa [hterm] using hok
              have hclen : rblk.stmts.toList.length ≤ ci :=
                List.drop_eq_nil_iff.mp (hcdrop.symm.trans hceStmts)
              rw [List.take_of_length_le hclen] at hchold
              have hchold' : NarrowFactsHold
                  (transferNarrowBlockWith (helperOutSummaries p cert)
                    (entryNarrowFacts cert ce.func rblk.id) rblk.stmts.toList) ce.st := by
                simpa [hrid] using hchold
              have hptr := hasPtrSlotMask_sound hchold' hrb
              have hvEq : ce.st.vregs outReg = c.st.vregs r' :=
                hunmod outIdx outReg r' hp ha hnodup hu
              have hmemHost : (hostResult c.st d rv mem').mem = mem' := by
                cases d
                all_goals rfl
              have hspHost : (hostResult c.st d rv mem').stackPtr = c.st.stackPtr := by
                cases d
                all_goals rfl
              change loadBytes (hostResult c.st d rv mem').mem
                  ((hostResult c.st d rv mem').stackPtr + signExt16 off') .b8 &&& m =
                loadBytes (hostResult c.st d rv mem').mem
                  ((hostResult c.st d rv mem').stackPtr + signExt16 off') .b8
              rw [hmemHost, hspHost, ← hrmem, ← hbase, ← hvEq]
              exact hptr
            | jmp _ _ | unreach | retTagWord _ _ =>
              simp [hterm, evalIRTerm] at hreval
            | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ =>
              simp only [hterm, evalIRTerm] at hreval
              split at hreval
              all_goals cases hreval
        next => simp at hbfmap
      | _ => simp at hbfmap
  next => cases hf'

theorem checkHelperEntryNarrow_sound {p C c s l a rest f} (b : Block)
    (h : CursorNarrowFactsOk p C c) (hs : c.stmts = s :: rest) (hc : callee? s = some (l, a))
    (hf : ProgramRefinement.findHelper? p.helpers.toList l = some f)
    (hz : (a.size == f.params.size) = true)
    (hk : checkHelperEntryNarrow (narrowSites p C) C f = true) :
    NarrowFactsHold (entryNarrowFacts C f 0) (calleeInit c f b a).st := by
  obtain ⟨⟨hmem, _, hreach⟩, blk, i, hb, hd, _, hh⟩ := h
  obtain ⟨hm, hid⟩ := findBlock_mem hb
  have hl : f.labelPrefix = l := by simpa using List.find?_some hf
  subst l
  let fs := transferNarrowBlockWith (helperOutSummaries p C)
    (entryNarrowFacts C c.func c.bid) (blk.stmts.toList.take i)
  have ht : (f.labelPrefix, a, fs) ∈ narrowCallsTo (narrowSites p C) f := by
    simp only [narrowCallsTo, narrowSites, narrowSitesWith]
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hmem,
      List.mem_flatMap.mpr ⟨_, hm, ?_⟩⟩, by simp⟩
    split
    next hskip =>
      obtain ⟨hur, hnot⟩ := Bool.and_eq_true_iff.mp hskip
      have hrc := hreach hur
      rw [hid, hrc] at hnot
      cases hnot
    next =>
      rw [hid]
      exact scanNarrowWith_mem _ hc (hd.symm.trans hs)
  intro fact hfact
  have ok := List.all_eq_true.mp hk fact hfact
  cases fact with
  | reg rf =>
    cases rf with
    | masked r m =>
      change supportsMaskNarrow _ _ r m = true at ok
      simp only [supportsMaskNarrow, Bool.and_eq_true, List.all_eq_true] at ok
      exact calleeInit_narrow_mask (c := c) hh ok.1.1.2 (List.contains_iff_mem.mp ok.1.2) hz
        (ok.2 _ ht).2
    | _ => contradiction
  | packSlot ptr off m =>
    change supportsPackSlotNarrow _ _ ptr off m = true at ok
    simp only [supportsPackSlotNarrow, Bool.and_eq_true, List.all_eq_true] at ok
    exact calleeInit_narrow_packSlot (c := c) hh ok.1.1.2 (List.contains_iff_mem.mp ok.1.2) hz
      (ok.2 _ ht).2
  | _ => contradiction

theorem cursorNarrow_entry {p cert f blk st env} (hm : f ∈ p.entry :: p.helpers.toList)
    (hc : checkNarrowFuncWith (helperOutSummaries p cert) cert f = true)
    (hb : findBlock? f.blocks.toList 0 = some blk)
    (he : NarrowFactsHold (entryNarrowFacts cert f 0) st) :
    CursorNarrowFactsOk p cert ⟨f, 0, blk.stmts.toList, st, env⟩ :=
  ⟨⟨hm, hc, fun hu => useReachFor_zero hu⟩, blk, 0, hb, rfl, Nat.zero_le _, he⟩

private theorem calleeInit_param_eq (c : IRCursor) (f : Func) (b : Block) (a : Array VReg)
    (hz : (a.size == f.params.size) = true) (hnd : listNoDup f.params.toList = true)
    (i : Nat) (outReg ar : VReg)
    (hp : f.params.toList[i]? = some outReg) (ha : a.toList[i]? = some ar) :
    (calleeInit c f b a).st.vregs outReg = c.st.vregs ar := by
  have hi : i < f.params.toList.length := (List.getElem?_eq_some_iff.mp hp).1
  have hout : f.params.toList[i] = outReg := (List.getElem?_eq_some_iff.mp hp).2
  have har : a.toList[i]'(List.getElem?_eq_some_iff.mp ha).1 = ar :=
    (List.getElem?_eq_some_iff.mp ha).2
  have hlen : f.params.toList.length = (a.toList.map c.st.vregs).length := by
    simp [eq_of_beq hz]
  simp only [calleeInit, ProgramRefinement.initFuncIRState]
  rw [← hout, bindParallelVals_vregs_mem_nodup _ _ _ hlen hnd _ hi]
  simp [List.getElem_map, har]

private theorem IRStep_preserves_both {p cert c c'} (hc : checkNarrowFacts p cert = true)
    (step : IRStep p c c') :
    CursorNarrowFactsOk p cert c →
      CursorNarrowFactsOk p cert c' ∧
        ∀ r, regUnmodified c.func r = true → c'.st.vregs r = c.st.vregs r :=
  @IRStep.rec p
    (fun c c' _ =>
      CursorNarrowFactsOk p cert c →
        CursorNarrowFactsOk p cert c' ∧
          ∀ r, regUnmodified c.func r = true → c'.st.vregs r = c.st.vregs r)
    (fun c c' _ =>
      CursorNarrowFactsOk p cert c →
        CursorNarrowFactsOk p cert c' ∧
          ∀ r, regUnmodified c.func r = true → c'.st.vregs r = c.st.vregs r)
    (fun {_ _ _ _} hs hpl he h =>
      ⟨cursorNarrow_stmt h hs (fun _ hh => transferNarrowWith_sound hh he),
       fun _ hu => IRStep_preserves_unmodified (.plain hs hpl he) h hu⟩)
    (fun {_ _ _ _ _ _ _ _} hs hcall h =>
      ⟨cursorNarrow_stmt h hs (fun _ hh => hostNarrow_sound hh),
       fun _ hu => IRStep_preserves_unmodified (.syscall hs hcall) h hu⟩)
    (fun {c _ _ args _ hf blk0 ce _ _ _} hs hfind hsize hb hsegs hret ihSegs h =>
      have hfunc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ (findHelper_mem hfind)
      have hparts := Bool.and_eq_true_iff.mp hfunc
      have hce0 : CursorNarrowFactsOk p cert (calleeInit c hf blk0 args) :=
        cursorNarrow_entry (List.mem_cons_of_mem _ (findHelper_mem hfind)) hparts.1 hb
          (checkHelperEntryNarrow_sound blk0 h hs rfl hfind hsize hparts.2)
      have hcePair := ihSegs hce0
      have hfeq : ce.func = hf := IRSegs_func_eq hsegs
      ⟨cursorNarrow_stmt h hs (fun _ hh =>
        appendNarrow_sound (hostNarrow_sound hh)
          (callOutSlotFacts_sound hh hcePair.1 hret (hfeq ▸ hfind)
            (fun i outReg ar hp ha hnd hu =>
              (hcePair.2 outReg (hfeq ▸ hu)).trans
                (calleeInit_param_eq c hf blk0 args hsize (hfeq ▸ hnd) i outReg ar
                  (hfeq ▸ hp) ha)))),
       fun _ hu => IRStep_preserves_unmodified (.call hs hfind hsize hb hsegs hret) h hu⟩)
    (fun {_ _ _ _ _ _ _ _ _ _ _ _ _} hs hfind hsize hb hsegs hret _ h =>
      ⟨cursorNarrow_stmt h hs (fun _ hh => tagWordNarrow_sound hh),
       fun _ hu => IRStep_preserves_unmodified (.callTagWord hs hfind hsize hb hsegs hret) h hu⟩)
    (fun {_ _ _ _ _} hs hb he ht hsz h =>
      ⟨cursorNarrow_jump h hs hb he ht,
       fun _ hu => IRStep_preserves_unmodified (.jump hs hb he ht hsz) h hu⟩)
    (fun _ h => ⟨h, fun _ _ => rfl⟩)
    (fun {_ _ _} hstep _ ihStep ihRest h =>
      have h1 := ihStep h
      have h2 := ihRest h1.1
      have hf := IRStep_func_eq hstep
      ⟨h2.1, fun r hu => (h2.2 r (hf ▸ hu)).trans (h1.2 r hu)⟩)
    c c' step

theorem IRStep_preserves_narrowFacts {p cert c c'} (hc : checkNarrowFacts p cert = true)
    (step : IRStep p c c') (h : CursorNarrowFactsOk p cert c) :
    CursorNarrowFactsOk p cert c' :=
  (IRStep_preserves_both hc step h).1

theorem StackStep_preserves_narrowFacts {p cert a b} (hc : checkNarrowFacts p cert = true)
    (step : StackStep p a b) (h : StackNarrowFactsOk p cert a) :
    StackNarrowFactsOk p cert b := by
  obtain ⟨hcur, hlink⟩ := h
  cases step with
  | @«local» c c' cs step =>
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact IRStep_preserves_narrowFacts hc step (hcur _ List.mem_cons_self)
      · exact hcur _ (List.mem_cons_of_mem _ hm)
    · cases cs with
      | nil => simp [StackLinkOk]
      | cons caller rest =>
        obtain ⟨⟨s, lbl, args, rstmts, hcs, hcl, hfind, hsize, hunm⟩, htail⟩ := hlink
        have hfeq := IRStep_func_eq step
        refine ⟨⟨s, lbl, args, rstmts, hcs, hcl, hfeq.symm ▸ hfind, hfeq.symm ▸ hsize, ?_⟩, htail⟩
        intro i outReg ar hp ha hnd hu
        have hstepV := IRStep_preserves_unmodified step (hcur _ List.mem_cons_self) (hfeq ▸ hu)
        have hprev := hunm i outReg ar (hfeq ▸ hp) ha (hfeq ▸ hnd) (hfeq ▸ hu)
        exact hstepV.trans hprev
  | @push c cs d lbl args rest hf blk0 hs hfind hsize hb =>
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · have hfunc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ (findHelper_mem hfind)
        obtain ⟨hedge, hcheck⟩ := Bool.and_eq_true_iff.mp hfunc
        exact cursorNarrow_entry (List.mem_cons_of_mem _ (findHelper_mem hfind)) hedge hb
          (checkHelperEntryNarrow_sound blk0 (hcur _ List.mem_cons_self) hs rfl hfind hsize hcheck)
      · exact hcur _ hm
    · refine ⟨⟨_, lbl, args, rest, hs, rfl, hfind, hsize, ?_⟩, hlink⟩
      intro i outReg ar hp ha hnd _
      exact calleeInit_param_eq c hf blk0 args hsize hnd i outReg ar hp ha
  | @pushTagWord c cs tg wd lbl args rest hf blk0 hs hfind hsize hb =>
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · have hfunc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ (findHelper_mem hfind)
        obtain ⟨hedge, hcheck⟩ := Bool.and_eq_true_iff.mp hfunc
        exact cursorNarrow_entry (List.mem_cons_of_mem _ (findHelper_mem hfind)) hedge hb
          (checkHelperEntryNarrow_sound blk0 (hcur _ List.mem_cons_self) hs rfl hfind hsize hcheck)
      · exact hcur _ hm
    · refine ⟨⟨_, lbl, args, rest, hs, rfl, hfind, hsize, ?_⟩, hlink⟩
      intro i outReg ar hp ha hnd _
      exact calleeInit_param_eq c hf blk0 args hsize hnd i outReg ar hp ha
  | @pop ce c cs d lbl args rest rv mem' env' hs hret =>
    obtain ⟨⟨s', lbl', args', rest', hs', hcl, hfind, hsize, hunm⟩, htail⟩ := hlink
    have hceq := hs.symm.trans hs'
    injection hceq with hcall hrest
    subst s' rest'
    simp only [callee?, Option.some.injEq, Prod.mk.injEq] at hcl
    obtain ⟨rfl, rfl⟩ := hcl
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact cursorNarrow_stmt (hcur _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs
          (fun fs hh => appendNarrow_sound (hostNarrow_sound hh)
            (callOutSlotFacts_sound hh (hcur _ List.mem_cons_self) hret hfind hunm))
      · exact hcur _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    · cases cs with
      | nil => simp [StackLinkOk]
      | cons caller tail =>
        obtain ⟨⟨sc, lblc, argsc, rsc, hsc, hclc, hfindc, hsizec, hunmc⟩, htail2⟩ := htail
        refine ⟨⟨sc, lblc, argsc, rsc, hsc, hclc, hfindc, hsizec, ?_⟩, htail2⟩
        intro i outReg ar hp ha hnd hu
        have hcOk := hcur c (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨_, b, bi, hb, hdrop, _, _⟩ := hcOk
        have hbm := (findBlock_mem hb).1
        have hmem : Stmt.call d lbl args ∈ b.stmts.toList := by
          have hd' : b.stmts.toList.drop bi = Stmt.call d lbl args :: _ := hdrop.symm.trans hs
          exact List.mem_of_mem_drop (hd' ▸ List.mem_cons_self)
        have hne : d ≠ some outReg := by simpa [Stmt.defRegs, eq_comm] using regUnmodified_stmt_ne hu hbm hmem
        have hv : (callRet c d rest rv mem' env').st.vregs outReg = c.st.vregs outReg :=
          hostResult_vreg_ne c.st d rv mem' outReg hne
        exact hv.trans (hunmc i outReg ar hp ha hnd hu)
  | @popTagWord ce c cs tg wd lbl args rest va vb mem' env' hs hret =>
    obtain ⟨⟨s', lbl', args', rest', hs', hcl, hfind, hsize, hunm⟩, htail⟩ := hlink
    have hceq := hs.symm.trans hs'
    injection hceq with hcall hrest
    subst s' rest'
    simp only [callee?, Option.some.injEq, Prod.mk.injEq] at hcl
    obtain ⟨rfl, rfl⟩ := hcl
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact cursorNarrow_stmt (hcur _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs
          (fun _ hh => tagWordNarrow_sound hh)
      · exact hcur _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    · cases cs with
      | nil => simp [StackLinkOk]
      | cons caller tail =>
        obtain ⟨⟨sc, lblc, argsc, rsc, hsc, hclc, hfindc, hsizec, hunmc⟩, htail2⟩ := htail
        refine ⟨⟨sc, lblc, argsc, rsc, hsc, hclc, hfindc, hsizec, ?_⟩, htail2⟩
        intro i outReg ar hp ha hnd hu
        have hcOk := hcur c (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨_, b, bi, hb, hdrop, _, _⟩ := hcOk
        have hbm := (findBlock_mem hb).1
        have hmem : Stmt.callTagWord tg wd lbl args ∈ b.stmts.toList := by
          have hd' : b.stmts.toList.drop bi = Stmt.callTagWord tg wd lbl args :: _ := hdrop.symm.trans hs
          exact List.mem_of_mem_drop (hd' ▸ List.mem_cons_self)
        have hne := regUnmodified_stmt_ne hu hbm hmem
        have hv : (callRetTagWord c tg wd rest va vb mem' env').st.vregs outReg = c.st.vregs outReg :=
          tagWordResult_vreg_ne c.st tg wd va vb mem' outReg hne
        exact hv.trans (hunmc i outReg ar hp ha hnd hu)

theorem StackSegs_preserves_narrowFacts {p cert a b} (hc : checkNarrowFacts p cert = true)
    (steps : StackSegs p a b) (h : StackNarrowFactsOk p cert a) :
    StackNarrowFactsOk p cert b := by
  induction steps with
  | refl => exact h
  | step hs _ ih => exact ih (StackStep_preserves_narrowFacts hc hs h)

theorem emptyNarrow_checked (p : Program) : checkNarrowFacts p [] = true := by
  have hf : ∀ outs f, checkNarrowFuncWith outs [] f = true := by
    intro outs f
    simp only [checkNarrowFuncWith, useReachNarrow, useReachFor, List.isEmpty_nil, Bool.not_true,
      Bool.false_and, Bool.false_or, entryNarrowFacts, LowerRegFacts.lookupBlock, List.find?_nil, Option.map_none,
      Option.getD_none,
      List.all_eq_true]
    intro b _ e _
    split
    · rfl
    · simp
  simp [checkNarrowFacts, checkHelperEntryNarrow, entryNarrowFacts, LowerRegFacts.lookupBlock, hf]

theorem computeNarrow_checked (p : Program) :
    checkNarrowFacts p (computeNarrowFacts p) = true := by
  unfold computeNarrowFacts
  dsimp only
  split
  next h => exact h
  next => exact emptyNarrow_checked p

/-- Layer narrow mask and arg-pack facts onto any continuation protocol without touching `LowerRegFacts`. -/
def withNarrowFacts (K : KontSpec) : KontSpec := fun ctx n x ic k ks cs =>
  K ctx n x ic k ks cs ∧
    StackNarrowFactsOk ctx.target (computeNarrowFacts ctx.target) (ic :: cs)

theorem withNarrowFacts_rel {K ctx n ks x ms ic cs} :
    StateRelWith (withNarrowFacts K) ctx n ks x ms ic cs ↔
      StateRelWith K ctx n ks x ms ic cs ∧
        StackNarrowFactsOk ctx.target (computeNarrowFacts ctx.target) (ic :: cs) := by
  constructor
  · rintro ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩
    exact ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
  · rintro ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
    exact ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩

theorem withNarrowFacts_empty {K} (h : EmptyOK K) : EmptyOK (withNarrowFacts K) := by
  intro ctx n x ic ks cs hk
  exact h hk.1

theorem narrow_lift_simulation {K P ctx n}
    (hc : checkNarrowFacts ctx.target (computeNarrowFacts ctx.target) = true)
    (h : NodeSimulationWith K P ctx n) : NodeSimulationWith (withNarrowFacts K) P ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hf⟩ := withNarrowFacts_rel.mp hr
  obtain ⟨ht, hn⟩ := h ks x ms ic cs hr hp
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withNarrowFacts_rel.mpr ⟨hr', StackSegs_preserves_narrowFacts hc hseg hf⟩⟩

theorem narrow_lift_entry {K ctx}
    (hc : checkNarrowFacts ctx.target (computeNarrowFacts ctx.target) = true)
    (h : EntryRelWith K ctx) : EntryRelWith (withNarrowFacts K) ctx := by
  intro x code env k mc hm
  obtain ⟨blk, hb, n, hn, hr⟩ := h x code env k mc hm
  refine ⟨blk, hb, n, hn, withNarrowFacts_rel.mpr ⟨hr, ?_, by simp [StackLinkOk]⟩⟩
  intro c hm
  have he : c = initCursor ctx.target x blk := List.mem_singleton.mp hm
  subst c
  obtain ⟨hroot, _⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hempty, hfunc⟩ := Bool.and_eq_true_iff.mp hroot
  have hnil : entryNarrowFacts (computeNarrowFacts ctx.target) ctx.target.entry 0 = [] := by
    simpa using hempty
  exact cursorNarrow_entry List.mem_cons_self hfunc hb (by simp [hnil, NarrowFactsHold])

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerNarrowMask."

end LeanSVM.Compiler.LowerNarrowMask

#print axioms LeanSVM.Compiler.LowerNarrowMask.transferNarrow_sound
#print axioms LeanSVM.Compiler.LowerNarrowMask.narrowEdge_sound
#print axioms LeanSVM.Compiler.LowerNarrowMask.StackSegs_preserves_narrowFacts
#print axioms LeanSVM.Compiler.LowerNarrowMask.computeNarrow_checked
#print axioms LeanSVM.Compiler.LowerNarrowMask.narrow_lift_simulation
