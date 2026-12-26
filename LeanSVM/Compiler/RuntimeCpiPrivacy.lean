/-
  LeanSVM.Compiler.RuntimeCpiPrivacy — Support module for Milestone M12 (`#169` / `lean-svm#73`):
  Memory-visibility primitives and `defaultCpiHandler_respects_private` across all 10 opcodes
  (System Transfer/Allocate/Assign + SPL Token Transfer/TransferChecked/MintTo/Burn/SetAuthority/InitAccount3).
-/
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Compiler.ProgramCallRefinement
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.RuntimeCpiPrivacy
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LowerObservation LowerProofs LowerSyscallFraming ProgramRefinement

abbrev CpiHandler := (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)
abbrev CpiReturnDataHandler := (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)
def SpanVis (priv : Ptr → Prop) (p : UInt64) (n : Nat) : Prop := ∀ off < n, ¬ priv (p + UInt64.ofNat off)
def CpiInputsVisible (priv : Ptr → Prop) (m₁ m₂ : Memory) (inv : CpiInvocation) : Prop :=
  SpanVis priv inv.progKeyPtr 32 ∧ SpanVis priv inv.dataPtr inv.dataLen.toNat ∧
  SpanVis priv inv.metasPtr (inv.metasLen.toNat * 16) ∧
  (∀ m ∈ decodeCpiMetas m₁ inv.metasPtr inv.metasLen.toNat, SpanVis priv m.pubkeyPtr 32) ∧
  (∀ idx info, info ∈ inv.infos → cpiCalleeIsSigner m₁ inv idx info = cpiCalleeIsSigner m₂ inv idx info ∧
    cpiCalleeIsWritable m₁ inv idx info = cpiCalleeIsWritable m₂ inv idx info ∧ SpanVis priv info.keyPtr 32 ∧
    SpanVis priv info.ownerPtr 32 ∧ SpanVis priv info.lamportsPtr 8 ∧ SpanVis priv info.dataPtr info.dataLen.toNat) ∧
  (∀ cs ∈ inv.callerSlots, SpanVis priv cs.info.keyPtr 32 ∧
    (cs.isExecutable = true → ∀ idx,
      (∀ m ∈ decodeCpiMetas m₁ inv.metasPtr inv.metasLen.toNat,
        cpiCalleeIsSigner m₁ inv idx { cs.info with keyPtr := m.pubkeyPtr } =
          cpiCalleeIsSigner m₂ inv idx { cs.info with keyPtr := m.pubkeyPtr } ∧
        cpiCalleeIsWritable m₁ inv idx { cs.info with keyPtr := m.pubkeyPtr } =
          cpiCalleeIsWritable m₂ inv idx { cs.info with keyPtr := m.pubkeyPtr }) ∧
      SpanVis priv cs.info.ownerPtr 32 ∧ SpanVis priv cs.info.lamportsPtr 8 ∧
      SpanVis priv cs.info.dataPtr cs.info.dataLen.toNat))
def CpiHandlerRespectsPrivate (priv : Ptr → Prop) (h : CpiHandler) : Prop :=
  ∀ m₁ m₂ inv, MemAgreeOutside priv m₁ m₂ → CpiInputsVisible priv m₁ m₂ inv →
    (h m₁ inv).1 = (h m₂ inv).1 ∧ MemAgreeOutside priv (h m₁ inv).2 (h m₂ inv).2
def ReturnDataRespectsPrivate (priv : Ptr → Prop) (r : CpiReturnDataHandler) : Prop :=
  ∀ m₁ m₂ inv, MemAgreeOutside priv m₁ m₂ → CpiInputsVisible priv m₁ m₂ inv →
    r m₁ inv = r m₂ inv
structure HostRespectsPrivate (priv : Ptr → Prop) (h : CpiHandler) (r : CpiReturnDataHandler) : Prop where
  cpi : CpiHandlerRespectsPrivate priv h
  retData : ReturnDataRespectsPrivate priv r

theorem vsh {priv : Ptr → Prop} {p : UInt64} {n : Nat} (k : UInt64) (len : Nat) (h : SpanVis priv p n)
    (hb : k.toNat + len ≤ n := by decide) : SpanVis priv (p + k) len := fun off ho =>
  have hOf : ∀ m : Nat, (UInt64.ofNat m).toNat = m % 2 ^ 64 := fun _ => rfl
  (UInt64.toNat_inj.mp (by simp only [UInt64.toNat_add, hOf, Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.add_assoc]) : p + k + UInt64.ofNat off = p + UInt64.ofNat (k.toNat + off)) ▸ h (k.toNat + off) (by omega)
theorem vshD {priv : Ptr → Prop} {p : UInt64} {n : Nat} (k : UInt64) (kn len : Nat) (h : SpanVis priv p n)
    (hb : kn + len ≤ n := by omega) (hk : k.toNat = kn := by decide) : SpanVis priv (p + k) len :=
  vsh k len h (by omega)
theorem vsh0 {priv : Ptr → Prop} {p : UInt64} {n : Nat} (len : Nat) (h : SpanVis priv p n)
    (hb : len ≤ n := by omega) : SpanVis priv p len := fun off ho => h off (by omega)
theorem eqAt {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} {n : Nat} (k : UInt64)
    (hm : MemAgreeOutside priv m₁ m₂) (h : SpanVis priv p n) (hk : k.toNat < n := by decide) :
    m₁ (p + k) = m₂ (p + k) := hm _ (by simpa only [UInt64.ofNat_toNat] using h k.toNat hk)
theorem eqAtD {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} {n : Nat} (k : UInt64) (kn : Nat)
    (hm : MemAgreeOutside priv m₁ m₂) (h : SpanVis priv p n) (hb : kn < n := by omega)
    (hk : k.toNat = kn := by decide) : m₁ (p + k) = m₂ (p + k) := eqAt k hm h (by omega)
theorem eq0 {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} {n : Nat} (hm : MemAgreeOutside priv m₁ m₂)
    (h : SpanVis priv p n) (hn : 0 < n := by omega) : m₁ p = m₂ p := by
  simpa only [UInt64.add_zero] using eqAt 0 hm h (by simpa using hn)
theorem eqU32 {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} (hm : MemAgreeOutside priv m₁ m₂)
    (h : SpanVis priv p 4) : memReadU32 m₁ p = memReadU32 m₂ p := by
  simp only [memReadU32, eq0 hm h, eqAt 1 hm h, eqAt 2 hm h, eqAt 3 hm h]
theorem eqU64 {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} (hm : MemAgreeOutside priv m₁ m₂)
    (h : SpanVis priv p 8) : memReadU64 m₁ p = memReadU64 m₂ p := by
  simp only [memReadU64, eqU32 hm (vsh0 4 h), eqU32 hm (vsh 4 4 h)]
theorem eqZ32 {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} (hm : MemAgreeOutside priv m₁ m₂)
    (h : SpanVis priv p 32) : memIsZero32 m₁ p = memIsZero32 m₂ p := by
  simp only [memIsZero32, eqU64 hm (vsh0 8 h), eqU64 hm (vsh 8 8 h), eqU64 hm (vsh 16 8 h), eqU64 hm (vsh 24 8 h)]
theorem eq32 {priv : Ptr → Prop} {m₁ m₂ : Memory} {a b : UInt64} (hm : MemAgreeOutside priv m₁ m₂)
    (ha : SpanVis priv a 32) (hb : SpanVis priv b 32) : memEq32 m₁ a b = memEq32 m₂ a b := by
  simp only [memEq32, eqU64 hm (vsh0 8 ha), eqU64 hm (vsh0 8 hb), eqU64 hm (vsh 8 8 ha), eqU64 hm (vsh 16 8 ha),
    eqU64 hm (vsh 24 8 ha), eqU64 hm (vsh 8 8 hb), eqU64 hm (vsh 16 8 hb), eqU64 hm (vsh 24 8 hb)]
theorem eqAZ {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} {n : Nat} (hm : MemAgreeOutside priv m₁ m₂)
    (h : SpanVis priv p n) : memAllZero m₁ p n = memAllZero m₂ p n := by
  induction n generalizing p with | zero => rfl | succ k ih => simp only [memAllZero, eq0 hm h, ih (vshD 1 1 k h)]
theorem eqReadBytes {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} {n : Nat} (hm : MemAgreeOutside priv m₁ m₂)
    (h : SpanVis priv p n) : memReadBytes m₁ p n = memReadBytes m₂ p n := by
  induction n generalizing p with | zero => rfl | succ k ih => simp only [memReadBytes, eq0 hm h, ih (vshD 1 1 k h)]
theorem eqDecodeCpiMetas {priv : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} {n : Nat} (hm : MemAgreeOutside priv m₁ m₂)
    (h : SpanVis priv p (n * 16)) : decodeCpiMetas m₁ p n = decodeCpiMetas m₂ p n := by
  induction n generalizing p with | zero => rfl | succ k ih =>
    simp only [decodeCpiMetas, eqU64 hm (vsh0 8 h (by omega)), eqAtD 8 8 hm h (by omega),
      eqAtD 9 9 hm h (by omega), ih (vshD 16 16 (k * 16) h (by omega))]
private theorem eqResolveCpiMetaInfos {priv : Ptr → Prop} {m₁ m₂ : Memory} {infos : List CpiAccountInfo}
    {metas : List CpiAccountMeta} {callerSlots : List CpiCallerSlot} (hm : MemAgreeOutside priv m₁ m₂)
    (hI : ∀ info ∈ infos, SpanVis priv info.keyPtr 32)
    (_hS : ∀ cs ∈ callerSlots, SpanVis priv cs.info.keyPtr 32)
    (hM : ∀ m ∈ metas, SpanVis priv m.pubkeyPtr 32) :
    resolveCpiMetaInfos m₁ infos metas callerSlots = resolveCpiMetaInfos m₂ infos metas callerSlots := by
  induction metas with | nil => rfl | cons m ms ih =>
    have hFind : infos.find? (fun info => memEq32 m₁ info.keyPtr m.pubkeyPtr) =
        infos.find? (fun info => memEq32 m₂ info.keyPtr m.pubkeyPtr) := by
      clear ih
      induction infos with | nil => rfl | cons info rest ihr =>
        simp only [List.find?, eq32 hm (hI info List.mem_cons_self) (hM m List.mem_cons_self)]
        cases memEq32 m₂ info.keyPtr m.pubkeyPtr with
        | false => exact ihr fun x hx => hI x (List.mem_cons_of_mem _ hx) | true => rfl
    have hSlot : callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes m₁ m.pubkeyPtr 32) =
        callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes m₂ m.pubkeyPtr 32) := by
      rw [eqReadBytes hm (hM m List.mem_cons_self)]
    simp only [resolveCpiMetaInfos, hFind, hSlot, ih fun x hx => hM x (List.mem_cons_of_mem _ hx)]
private theorem resolveCpiMetaInfos_mem {mem : Memory} {infos : List CpiAccountInfo}
    {metas : List CpiAccountMeta} {callerSlots : List CpiCallerSlot}
    {resolved : List CpiAccountInfo} (h : resolveCpiMetaInfos mem infos metas callerSlots = some resolved) :
    ∀ info ∈ resolved, info ∈ infos ∨
      ∃ cs ∈ callerSlots, cs.isExecutable = true ∧ ∃ m ∈ metas, info = { cs.info with keyPtr := m.pubkeyPtr } := by
  induction metas generalizing resolved with
  | nil => exact fun _ hx => by cases h
                                cases hx
  | cons m ms ih =>
    unfold resolveCpiMetaInfos at h
    dsimp only at h
    cases hf : infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
    | some i =>
      simp only [hf] at h
      cases hr : resolveCpiMetaInfos mem infos ms callerSlots with | none => simp [hr] at h | some rest =>
        simp only [hr, Option.some.injEq] at h
        subst h
        exact fun x hx => (List.mem_cons.mp hx).elim
          (fun e => Or.inl (e ▸ List.mem_of_find?_eq_some hf)) (fun h => (ih hr x h).imp id fun ⟨cs, h1, h2, m, hm, e⟩ => ⟨cs, h1, h2, m, List.mem_cons_of_mem _ hm, e⟩)
    | none =>
      simp only [hf] at h
      cases hs : callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes mem m.pubkeyPtr 32) with
      | none => simp [hs] at h
      | some cs =>
        simp only [hs, Option.map_some] at h
        cases hr : resolveCpiMetaInfos mem infos ms callerSlots with | none => simp [hr] at h | some rest =>
          simp only [hr, Option.some.injEq] at h
          subst h
          have hCs := List.mem_of_find?_eq_some hs
          have hEx : cs.isExecutable = true :=
            ((Bool.and_eq_true _ _).mp (List.find?_some (p := fun cs : CpiCallerSlot =>
              cs.isExecutable && cs.key == memReadBytes mem m.pubkeyPtr 32) hs)).1
          exact fun x hx => (List.mem_cons.mp hx).elim
            (fun e => Or.inr ⟨cs, hCs, hEx, _, List.mem_cons_self, e⟩) (fun h => (ih hr x h).imp id fun ⟨cs, h1, h2, m, hm, e⟩ => ⟨cs, h1, h2, m, List.mem_cons_of_mem _ hm, e⟩)
theorem eqResolveDefaultCpiInfos {priv : Ptr → Prop} {m₁ m₂ : Memory} {inv : CpiInvocation}
    (hm : MemAgreeOutside priv m₁ m₂) (hMP : SpanVis priv inv.metasPtr (inv.metasLen.toNat * 16))
    (hMK : ∀ m ∈ decodeCpiMetas m₁ inv.metasPtr inv.metasLen.toNat, SpanVis priv m.pubkeyPtr 32)
    (hIK : ∀ info ∈ inv.infos, SpanVis priv info.keyPtr 32)
    (hSK : ∀ cs ∈ inv.callerSlots, SpanVis priv cs.info.keyPtr 32) :
    resolveDefaultCpiInfos m₁ inv = resolveDefaultCpiInfos m₂ inv :=
  if h : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = true then
    by simp only [resolveDefaultCpiInfos, h, ↓reduceIte]
  else by simp only [resolveDefaultCpiInfos, h, Bool.false_eq_true, ↓reduceIte, ← eqDecodeCpiMetas hm hMP,
    eqResolveCpiMetaInfos hm hIK hSK hMK]
theorem resolveDefaultCpiInfos_mem {mem : Memory} {inv : CpiInvocation} {resolved : List CpiAccountInfo}
    (h : resolveDefaultCpiInfos mem inv = some resolved) :
    ∀ info ∈ resolved, info ∈ inv.infos ∨ ∃ cs ∈ inv.callerSlots, cs.isExecutable = true ∧
      ∃ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat, info = { cs.info with keyPtr := m.pubkeyPtr } := by
  unfold resolveDefaultCpiInfos at h
  split at h
  · cases h
  · exact resolveCpiMetaInfos_mem h
private theorem wrU8 {priv : Ptr → Prop} {m₁ m₂ : Memory} (p : UInt64) (v : UInt8) (hm : MemAgreeOutside priv m₁ m₂) :
    MemAgreeOutside priv (memWriteU8 m₁ p v) (memWriteU8 m₂ p v) :=
  fun a ha => if h : a == p then by simp [memWriteU8, h] else by simp [memWriteU8, h, hm a ha]
private theorem wrU32 {priv : Ptr → Prop} {m₁ m₂ : Memory} (p : UInt64) (v : UInt32) (hm : MemAgreeOutside priv m₁ m₂) :
    MemAgreeOutside priv (memWriteU32 m₁ p v) (memWriteU32 m₂ p v) := wrU8 _ _ (wrU8 _ _ (wrU8 _ _ (wrU8 _ _ hm)))
private theorem wrU64 {priv : Ptr → Prop} {m₁ m₂ : Memory} (p v : UInt64) (hm : MemAgreeOutside priv m₁ m₂) :
    MemAgreeOutside priv (memWriteU64 m₁ p v) (memWriteU64 m₂ p v) :=
  wrU8 _ _ (wrU8 _ _ (wrU8 _ _ (wrU8 _ _ (wrU8 _ _ (wrU8 _ _ (wrU8 _ _ (wrU8 _ _ hm)))))))
private theorem wrZero {priv : Ptr → Prop} {m₁ m₂ : Memory} (p : UInt64) (n : Nat) (hm : MemAgreeOutside priv m₁ m₂) :
    MemAgreeOutside priv (memZeroBytes m₁ p n) (memZeroBytes m₂ p n) :=
  fun a ha =>
    if h : (a - p).toNat < n then by simp [memZeroBytes, memFillBytes, h]
    else by simp [memZeroBytes, memFillBytes, h, hm a ha]
private theorem wrCopy {priv : Ptr → Prop} {m₁ m₂ : Memory} (dst src : UInt64) (n : Nat)
    (hm : MemAgreeOutside priv m₁ m₂) (hs : SpanVis priv src n) :
    MemAgreeOutside priv (memCopyBytes m₁ dst src n) (memCopyBytes m₂ dst src n) :=
  fun a ha => if h : (a - dst).toNat < n then by
    have hE : m₁ (src + (a - dst)) = m₂ (src + (a - dst)) := hm _ (by simpa only [UInt64.ofNat_toNat] using hs _ h)
    simp [memCopyBytes, h, hE] else by simp [memCopyBytes, h, hm a ha]
private theorem ite_err {priv : Ptr → Prop} {m₁ m₂ : Memory} {c₁ c₂ : Bool} {rc : UInt64} {e₁ e₂ : UInt64 × Memory}
    (hc : c₁ = c₂) (hm : MemAgreeOutside priv m₁ m₂) (he : c₁ = false → e₁.1 = e₂.1 ∧ MemAgreeOutside priv e₁.2 e₂.2) :
    (if c₁ then (rc, m₁) else e₁).1 = (if c₂ then (rc, m₂) else e₂).1 ∧
      MemAgreeOutside priv (if c₁ then (rc, m₁) else e₁).2 (if c₂ then (rc, m₂) else e₂).2 := by
  cases h : c₁
  · rw [← hc, h]
    exact he h
  · rw [← hc, h]
    exact ⟨rfl, hm⟩
private theorem ite_errP {priv : Ptr → Prop} {m₁ m₂ : Memory} {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂]
    {rc : UInt64} {e₁ e₂ : UInt64 × Memory} (hp : p₁ ↔ p₂) (hm : MemAgreeOutside priv m₁ m₂)
    (he : ¬ p₁ → e₁.1 = e₂.1 ∧ MemAgreeOutside priv e₁.2 e₂.2) :
    (if p₁ then (rc, m₁) else e₁).1 = (if p₂ then (rc, m₂) else e₂).1 ∧
      MemAgreeOutside priv (if p₁ then (rc, m₁) else e₁).2 (if p₂ then (rc, m₂) else e₂).2 :=
  if h : p₁ then ⟨by simp [h, hp.mp h], by simpa [h, hp.mp h] using hm⟩
  else by have h2 : ¬ p₂ := fun h2 => h (hp.mpr h2)
          simpa [h, h2] using he h
private theorem ite_br {priv : Ptr → Prop} {c₁ c₂ : Bool} {t₁ t₂ e₁ e₂ : UInt64 × Memory} (hc : c₁ = c₂)
    (ht : c₁ = true → t₁.1 = t₂.1 ∧ MemAgreeOutside priv t₁.2 t₂.2)
    (he : c₁ = false → e₁.1 = e₂.1 ∧ MemAgreeOutside priv e₁.2 e₂.2) :
    (if c₁ then t₁ else e₁).1 = (if c₂ then t₂ else e₂).1 ∧
      MemAgreeOutside priv (if c₁ then t₁ else e₁).2 (if c₂ then t₂ else e₂).2 := by
  cases h : c₁
  · rw [← hc, h]
    exact he h
  · rw [← hc, h]
    exact ht h
private theorem dl_err {priv : Ptr → Prop} {m₁ m₂ : Memory} {dl k : UInt64} {e₁ e₂ : UInt64 × Memory}
    (kn : Nat) (hm : MemAgreeOutside priv m₁ m₂) (he : kn ≤ dl.toNat → e₁.1 = e₂.1 ∧ MemAgreeOutside priv e₁.2 e₂.2)
    (hk : k.toNat = kn := by decide) :
    (if dl < k then (1, m₁) else e₁).1 = (if dl < k then (1, m₂) else e₂).1 ∧
      MemAgreeOutside priv (if dl < k then (1, m₁) else e₁).2 (if dl < k then (1, m₂) else e₂).2 :=
  if h : dl < k then ⟨by simp [h], by simpa [h] using hm⟩
  else by simpa [h] using he (hk ▸ Nat.not_lt.mp fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
local macro "cpi_lv" h:ident s:ident v:term "," n:term : tactic =>
  `(tactic| (by_cases $h : $v = $n
             rotate_left
             simp only [beq_false_of_ne $h, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_false,
               Bool.false_and, ite_true, ite_false, ite_self]
             exact ⟨trivial, by assumption⟩
             have $s := (show ($n : UInt64).toNat = $n from rfl) ▸ ($h:term ▸ $s)))
local macro "cb" h:ident : tactic => `(tactic| refine ite_br (by simp only [$h:ident]) (fun _ => ?_) (fun _ => ?_))

private def splXferRun (inv : CpiInvocation) (src dst auth : CpiAccountInfo) (si di ai : Nat) (amt : UInt64)
    (mem : Memory) : UInt64 × Memory :=
  if !(cpiCalleeIsWritable mem inv si src && cpiCalleeIsWritable mem inv di dst && cpiCalleeIsSigner mem inv ai auth &&
    memEq32 mem src.ownerPtr inv.progKeyPtr && memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) &&
    (dst.dataLen == 165) && (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
    memEq32 mem src.dataPtr dst.dataPtr) then (1, mem)
  else if (memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0) then (1, mem)
  else if !(if memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr then
      decide (memReadU64 mem (src.dataPtr + 121) ≥ amt) else memEq32 mem (src.dataPtr + 32) auth.keyPtr) then (1, mem)
  else if memReadU64 mem (src.dataPtr + 64) < amt then (1, mem)
  else if memEq32 mem src.keyPtr dst.keyPtr then (0, mem)
  else
    let m0 := if memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
        memReadU64 mem (src.dataPtr + 121) ≥ amt then
      let newDel := memReadU64 mem (src.dataPtr + 121) - amt
      if newDel == 0 then memWriteU32 (memWriteU64 mem (src.dataPtr + 121) newDel) (src.dataPtr + 72) 0
      else memWriteU64 mem (src.dataPtr + 121) newDel else mem
    let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
    let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
    if dstAmt + amt < dstAmt then (1, mem)
    else
      let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
      if memReadU32 mem (src.dataPtr + 109) != 0 then
        let srcLam := memReadU64 m2 src.lamportsPtr
        let dstLam := memReadU64 m2 dst.lamportsPtr
        if srcLam < amt || dstLam + amt < dstLam then (1, mem)
        else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (srcLam - amt)) dst.lamportsPtr (dstLam + amt))
      else (0, m2)

private theorem splXfer {priv : Ptr → Prop} {m₁ m₂ : Memory} {inv : CpiInvocation}
    {src dst auth : CpiAccountInfo} {si di ai : Nat} {amt : UInt64} (hm : MemAgreeOutside priv m₁ m₂)
    (hP : SpanVis priv inv.progKeyPtr 32) (hW1 : cpiCalleeIsWritable m₁ inv si src = cpiCalleeIsWritable m₂ inv si src)
    (hW2 : cpiCalleeIsWritable m₁ inv di dst = cpiCalleeIsWritable m₂ inv di dst)
    (hS3 : cpiCalleeIsSigner m₁ inv ai auth = cpiCalleeIsSigner m₂ inv ai auth)
    (hSK : SpanVis priv src.keyPtr 32) (hSO : SpanVis priv src.ownerPtr 32) (hSL : SpanVis priv src.lamportsPtr 8)
    (hSD : SpanVis priv src.dataPtr src.dataLen.toNat) (hDK : SpanVis priv dst.keyPtr 32)
    (hDO : SpanVis priv dst.ownerPtr 32) (hDL : SpanVis priv dst.lamportsPtr 8)
    (hDD : SpanVis priv dst.dataPtr dst.dataLen.toNat) (hAK : SpanVis priv auth.keyPtr 32) :
    (splXferRun inv src dst auth si di ai amt m₁).1 = (splXferRun inv src dst auth si di ai amt m₂).1 ∧
      MemAgreeOutside priv (splXferRun inv src dst auth si di ai amt m₁).2
        (splXferRun inv src dst auth si di ai amt m₂).2 := by
  unfold splXferRun
  cpi_lv h1 hSD src.dataLen, 165
  cpi_lv h2 hDD dst.dataLen, 165
  refine ite_err (by simp only [hW1, hW2, hS3, eq32 hm hSO hP, eq32 hm hDO hP, eqAt 108 hm hSD, eqAt 108 hm hDD,
    eq32 hm (vsh0 32 hSD) (vsh0 32 hDD)]) hm fun _ => ?_
  have hN1 := eqU32 hm (vsh 109 4 hSD)
  refine ite_err (by simp only [hN1, eqU32 hm (vsh 109 4 hDD)]) hm fun _ => ?_
  have hDOp := eqU32 hm (vsh 72 4 hSD)
  have hDKy := eq32 hm (vsh 76 32 hSD) hAK
  have hDAm := eqU64 hm (vsh 121 8 hSD)
  refine ite_err (by simp only [eq32 hm (vsh 32 32 hSD) hAK, hDOp, hDKy, hDAm]) hm fun _ => ?_
  have hSA := eqU64 hm (vsh 64 8 hSD)
  refine ite_errP (by rw [hSA]) hm fun _ => ?_
  refine ite_err (by simp only [eq32 hm hSK hDK]) hm fun _ => ?_
  rw [← hDOp, ← hDKy, ← hDAm, ← hSA]
  let m0 (m : Memory) := if (memReadU32 m₁ (src.dataPtr + 72) == 1 && memEq32 m₁ (src.dataPtr + 76) auth.keyPtr &&
      decide (memReadU64 m₁ (src.dataPtr + 121) ≥ amt)) = true then
    if (memReadU64 m₁ (src.dataPtr + 121) - amt == 0) = true then
      memWriteU32 (memWriteU64 m (src.dataPtr + 121) (memReadU64 m₁ (src.dataPtr + 121) - amt)) (src.dataPtr + 72) 0
    else memWriteU64 m (src.dataPtr + 121) (memReadU64 m₁ (src.dataPtr + 121) - amt) else m
  have hm0 : MemAgreeOutside priv (m0 m₁) (m0 m₂) := by
    dsimp only [m0]
    split
    · split
      · exact wrU32 _ _ (wrU64 _ _ hm)
      · exact wrU64 _ _ hm
    · exact hm
  have hm1 := wrU64 (src.dataPtr + 64) (memReadU64 m₁ (src.dataPtr + 64) - amt) hm0
  dsimp only [m0] at hm1
  have hDA := eqU64 hm1 (vsh 64 8 hDD)
  refine ite_errP (by rw [hDA]) hm fun _ => ?_
  rw [← hDA]
  have hm2 := wrU64 (dst.dataPtr + 64)
    (memReadU64 (memWriteU64 (m0 m₁) (src.dataPtr + 64) (memReadU64 m₁ (src.dataPtr + 64) - amt))
      (dst.dataPtr + 64) + amt) hm1
  dsimp only [m0] at hm2
  refine ite_br (by simp only [hN1]) (fun _ => ?_) (fun _ => ⟨rfl, hm2⟩)
  have hSL' := eqU64 hm2 hSL
  have hDL' := eqU64 hm2 hDL
  refine ite_err (by simp only [hSL', hDL']) hm fun _ => ?_
  rw [← hSL', ← hDL']
  exact ⟨rfl, wrU64 _ _ (wrU64 _ _ hm2)⟩

theorem defaultCpiHandler_respects_private (priv : Ptr → Prop) :
    HostRespectsPrivate priv defaultCpiHandler (fun _ _ => none) := by
  refine ⟨?_, fun _ _ _ _ _ => rfl⟩
  intro m₁ m₂ inv hm ⟨hP, hD, hMP, hMK, hI, hS⟩
  unfold defaultCpiHandler
  rw [← eqResolveDefaultCpiInfos hm hMP hMK (fun info hi => (hI 0 info hi).2.2.1)
    (fun cs hc => (hS cs hc).1)]
  cases hRes : resolveDefaultCpiInfos m₁ inv with
  | none => exact ⟨rfl, hm⟩
  | some resolved =>
  have hI : ∀ idx info, info ∈ resolved → cpiCalleeIsSigner m₁ inv idx info = cpiCalleeIsSigner m₂ inv idx info ∧
      cpiCalleeIsWritable m₁ inv idx info = cpiCalleeIsWritable m₂ inv idx info ∧ SpanVis priv info.keyPtr 32 ∧
      SpanVis priv info.ownerPtr 32 ∧ SpanVis priv info.lamportsPtr 8 ∧
      SpanVis priv info.dataPtr info.dataLen.toNat := by
    intro idx info hi
    rcases resolveDefaultCpiInfos_mem hRes info hi with hiInfo | ⟨cs, hcs, hex, m, listed, rfl⟩
    · exact hI idx info hiInfo
    · obtain ⟨hKey, hRest⟩ := hS cs hcs
      obtain ⟨flags, hOwn, hLam, hDat⟩ := hRest hex idx
      exact ⟨(flags m listed).1, (flags m listed).2, hMK m listed, hOwn, hLam, hDat⟩
  have hW0 := eqU64 hm (vsh0 8 hP)
  have hW1 := eqU64 hm (vsh 8 8 hP)
  have hW2 := eqU64 hm (vsh 16 8 hP)
  have hW3 := eqU64 hm (vsh 24 8 hP)
  dsimp only
  refine ite_br (by simp only [hW0, hW1, hW2, hW3]) (fun _ => ?_) (fun _ => ?_)
  · refine dl_err 4 hm fun h4 => ?_
    have hOp := eqU32 hm (vsh0 4 hD)
    cb hOp
    · refine dl_err 12 hm fun h12 => ?_
      rcases hInf : resolved with _ | ⟨src, _ | ⟨dst, _⟩⟩
      all_goals try exact ⟨rfl, hm⟩
      obtain ⟨hS0, hW0', _, hSO, hSL, _⟩ := hI 0 src (by simp [hInf])
      obtain ⟨_, hW1', _, _, hDL, _⟩ := hI 1 dst (by simp [hInf])
      have hAmt := eqU64 hm (vshD 4 4 8 hD)
      have hSLv := eqU64 hm hSL
      refine ite_err (by simp only [hS0, hW0', hW1', eqZ32 hm hSO]) hm fun _ => ?_
      refine ite_errP (by rw [hAmt, hSLv]) hm fun _ => ?_
      rw [← hAmt, ← hSLv]
      have hm1 := wrU64 src.lamportsPtr (memReadU64 m₁ src.lamportsPtr - memReadU64 m₁ (inv.dataPtr + 4)) hm
      have hDLv := eqU64 hm1 hDL
      refine ite_errP (by rw [hDLv]) hm fun _ => ?_
      rw [← hDLv]
      exact ⟨rfl, wrU64 _ _ hm1⟩
    · cb hOp
      · refine dl_err 12 hm fun h12 => ?_
        rcases hInf : resolved with _ | ⟨acc, _⟩
        all_goals try exact ⟨rfl, hm⟩
        obtain ⟨hS0, hW0', _, hAO, _, _⟩ := hI 0 acc (by simp [hInf])
        have hSp := eqU64 hm (vshD 4 4 8 hD)
        refine ite_err (by simp only [hS0, hW0', eqZ32 hm hAO, hSp]) hm fun _ => ?_
        rw [← hSp]
        exact ⟨rfl, wrZero _ _ (wrU64 _ _ (wrU64 _ _ hm))⟩
      · refine ite_br (by simp only [hOp]) (fun _ => ?_) (fun _ => ⟨rfl, hm⟩)
        refine dl_err 36 hm fun h36 => ?_
        rcases hInf : resolved with _ | ⟨acc, _⟩
        all_goals try exact ⟨rfl, hm⟩
        obtain ⟨hS0, hW0', _, hAO, _, hAD⟩ := hI 0 acc (by simp [hInf])
        have hD32 := vshD 4 4 32 hD
        refine ite_err (by simp only [eq32 hm hAO hD32]) hm fun _ => ?_
        refine ite_err (by simp only [hS0, hW0', eqZ32 hm hAO, eqAZ hm hAD]) hm fun _ => ?_
        exact ⟨rfl, wrCopy _ _ 32 hm hD32⟩
  · refine ite_br (by simp only [hW0, hW1, hW2, hW3]) (fun _ => ?_) (fun _ => ⟨rfl, hm⟩)
    refine dl_err 1 hm fun h1 => ?_
    have hOp : m₁ inv.dataPtr = m₂ inv.dataPtr := eq0 hm hD
    cb hOp
    · refine dl_err 9 hm fun h9 => ?_
      rcases hInf : resolved with _ | ⟨src, _ | ⟨dst, _ | ⟨auth, _⟩⟩⟩
      all_goals try exact ⟨rfl, hm⟩
      obtain ⟨_, hW0', hSK, hSO, hSL, hSD⟩ := hI 0 src (by simp [hInf])
      obtain ⟨_, hW1', hDK, hDO, hDL, hDD⟩ := hI 1 dst (by simp [hInf])
      obtain ⟨hS2, _, hAK, _, _, _⟩ := hI 2 auth (by simp [hInf])
      rw [← eqU64 hm (vshD 1 1 8 hD)]
      exact splXfer (amt := memReadU64 m₁ (inv.dataPtr + 1)) hm hP hW0' hW1' hS2 hSK hSO hSL hSD hDK hDO hDL hDD hAK
    · cb hOp
      · refine dl_err 10 hm fun h10 => ?_
        rcases hInf : resolved with _ | ⟨src, _ | ⟨mint, _ | ⟨dst, _ | ⟨auth, _⟩⟩⟩⟩
        all_goals try exact ⟨rfl, hm⟩
        obtain ⟨_, hW0', hSK, hSO, hSL, hSD⟩ := hI 0 src (by simp [hInf])
        obtain ⟨_, _, hMK, hMO, _, hMD⟩ := hI 1 mint (by simp [hInf])
        obtain ⟨_, hW2', hDK, hDO, hDL, hDD⟩ := hI 2 dst (by simp [hInf])
        obtain ⟨hS3, _, hAK, _, _, _⟩ := hI 3 auth (by simp [hInf])
        cpi_lv hML hMD mint.dataLen, 82
        cpi_lv hSLen hSD src.dataLen, 165
        refine ite_err (by simp only [eq32 hm hMO hP, eqAt 45 hm hMD, eqAt 44 hm hMD, eqAtD 9 9 hm hD,
          eq32 hm (vsh0 32 hSD) hMK]) hm fun _ => ?_
        rw [← eqU64 hm (vshD 1 1 8 hD)]
        exact splXfer (amt := memReadU64 m₁ (inv.dataPtr + 1)) hm hP hW0' hW2' hS3 hSK hSO hSL
          (hSLen ▸ hSD) hDK hDO hDL hDD hAK
      · cb hOp
        · refine dl_err 9 hm fun h9 => ?_
          rcases hInf : resolved with _ | ⟨mint, _ | ⟨dst, _ | ⟨auth, _⟩⟩⟩
          all_goals try exact ⟨rfl, hm⟩
          obtain ⟨_, hW0', hMK, hMO, _, hMD⟩ := hI 0 mint (by simp [hInf])
          obtain ⟨_, hW1', _, hDO, _, hDD⟩ := hI 1 dst (by simp [hInf])
          obtain ⟨hS2, _, hAK, _, _, _⟩ := hI 2 auth (by simp [hInf])
          cpi_lv h1 hMD mint.dataLen, 82
          cpi_lv h2 hDD dst.dataLen, 165
          have hAmt := eqU64 hm (vshD 1 1 8 hD)
          have hSup := eqU64 hm (vsh 36 8 hMD)
          have hDst := eqU64 hm (vsh 64 8 hDD)
          refine ite_err (by simp only [hW0', hW1', hS2, eq32 hm hMO hP, eq32 hm hDO hP, eqAt 45 hm hMD,
            eqU32 hm (vsh0 4 hMD), eq32 hm (vsh 4 32 hMD) hAK, eqAt 108 hm hDD, eq32 hm (vsh0 32 hDD) hMK])
            hm fun _ => ?_
          refine ite_err (by simp only [hAmt, hSup, hDst]) hm fun _ => ?_
          rw [← hAmt, ← hSup, ← hDst]
          exact ⟨rfl, wrU64 _ _ (wrU64 _ _ hm)⟩
        · cb hOp
          · refine dl_err 9 hm fun h9 => ?_
            rcases hInf : resolved with _ | ⟨src, _ | ⟨mint, _ | ⟨auth, _⟩⟩⟩
            all_goals try exact ⟨rfl, hm⟩
            obtain ⟨_, hW0', _, hSO, _, hSD⟩ := hI 0 src (by simp [hInf])
            obtain ⟨_, hW1', hMK, hMO, _, hMD⟩ := hI 1 mint (by simp [hInf])
            obtain ⟨hS2, _, hAK, _, _, _⟩ := hI 2 auth (by simp [hInf])
            cpi_lv h1 hSD src.dataLen, 165
            cpi_lv h2 hMD mint.dataLen, 82
            have hAmt := eqU64 hm (vshD 1 1 8 hD)
            have hDOp := eqU32 hm (vsh 72 4 hSD)
            have hDKy := eq32 hm (vsh 76 32 hSD) hAK
            have hDAm := eqU64 hm (vsh 121 8 hSD)
            have hSA := eqU64 hm (vsh 64 8 hSD)
            have hSup := eqU64 hm (vsh 36 8 hMD)
            refine ite_err (by simp only [hW0', hW1', hS2, eq32 hm hSO hP, eq32 hm hMO hP, eqAt 45 hm hMD,
              eqAt 108 hm hSD, eqU32 hm (vsh 109 4 hSD), eq32 hm (vsh0 32 hSD) hMK]) hm fun _ => ?_
            refine ite_err (by simp only [hAmt, eq32 hm (vsh 32 32 hSD) hAK, hDOp, hDKy, hDAm]) hm fun _ => ?_
            refine ite_err (by simp only [hAmt, hSA, hSup]) hm fun _ => ?_
            rw [← hAmt, ← hDOp, ← hDKy, ← hDAm, ← hSA, ← hSup]
            refine ⟨rfl, wrU64 _ _ (wrU64 _ _ ?_)⟩
            split
            · split
              · exact wrU32 _ _ (wrU64 _ _ hm)
              · exact wrU64 _ _ hm
            · exact hm
          · cb hOp
            · refine dl_err 3 hm fun h3 => ?_
              rcases hInf : resolved with _ | ⟨tgt, _ | ⟨auth, _⟩⟩
              all_goals try exact ⟨rfl, hm⟩
              obtain ⟨_, hW0', _, hTO, _, hTD⟩ := hI 0 tgt (by simp [hInf])
              obtain ⟨hS1, _, hAK, _, _, _⟩ := hI 1 auth (by simp [hInf])
              have hAT := eqAtD 1 1 hm hD
              have hNO := eqAtD 2 2 hm hD
              refine ite_err (by simp only [hNO, hW0', hS1, eq32 hm hTO hP]) hm fun hLO => ?_
              have hLen35 : m₁ (inv.dataPtr + 2) = 1 → 35 ≤ inv.dataLen.toNat := fun h1 => by
                have hT := (Bool.or_eq_false_iff.mp hLO).1
                simp [h1] at hT
                rw [hT]
                decide
              have hSetOpt : ∀ off : UInt64, MemAgreeOutside priv
                  (let m1 := memWriteU32 m₁ (tgt.dataPtr + off) (m₁ (inv.dataPtr + 2)).toUInt32
                   if (m₁ (inv.dataPtr + 2) == 1) = true then
                     memCopyBytes m1 (tgt.dataPtr + off + 4) (inv.dataPtr + 3) 32 else m1)
                  (let m1 := memWriteU32 m₂ (tgt.dataPtr + off) (m₂ (inv.dataPtr + 2)).toUInt32
                   if (m₂ (inv.dataPtr + 2) == 1) = true then
                     memCopyBytes m1 (tgt.dataPtr + off + 4) (inv.dataPtr + 3) 32 else m1) :=
                fun off => by rw [← hNO]
                              split
                              · rename_i h1
                                have h35 := hLen35 (beq_iff_eq.mp h1)
                                exact wrCopy _ _ 32 (wrU32 _ _ hm) (vshD 3 3 32 hD)
                              · exact wrU32 _ _ hm
              cb hAT
              · cpi_lv hM hTD tgt.dataLen, 82
                exact ite_err (by simp only [eqAt 45 hm hTD, eqU32 hm (vsh0 4 hTD), eq32 hm (vsh 4 32 hTD) hAK])
                  hm fun _ => ⟨rfl, hSetOpt 0⟩
              · cb hAT
                · cpi_lv hM hTD tgt.dataLen, 82
                  exact ite_err (by simp only [eqAt 45 hm hTD, eqU32 hm (vsh 46 4 hTD),
                    eq32 hm (vsh 50 32 hTD) hAK]) hm fun _ => ⟨rfl, hSetOpt 46⟩
                · cb hAT
                  · cpi_lv hT hTD tgt.dataLen, 165
                    refine ite_err (by simp only [eqAt 108 hm hTD, eq32 hm (vsh 32 32 hTD) hAK, hNO]) hm fun hG => ?_
                    have h35 := hLen35 (by simpa [bne] using (Bool.or_eq_false_iff.mp hG).2)
                    have hm3 := wrU64 (tgt.dataPtr + 121) 0 (wrU32 (tgt.dataPtr + 72) 0
                      (wrCopy (tgt.dataPtr + 32) (inv.dataPtr + 3) 32 hm (vshD 3 3 32 hD)))
                    refine ⟨rfl, ?_⟩
                    rw [← eqU32 hm (vsh 109 4 hTD)]
                    split
                    · exact wrU32 _ _ hm3
                    · exact hm3
                  · refine ite_br (by simp only [hAT]) (fun _ => ?_) (fun _ => ⟨rfl, hm⟩)
                    cpi_lv hT hTD tgt.dataLen, 165
                    exact ite_err (by simp only [eqAt 108 hm hTD, eqU32 hm (vsh 129 4 hTD),
                      eq32 hm (vsh 133 32 hTD) hAK, eq32 hm (vsh 32 32 hTD) hAK]) hm fun _ => ⟨rfl, hSetOpt 129⟩
            · cb hOp
              rotate_left
              · refine ite_br (by simp only [hOp]) (fun _ => ?_) (fun _ => ⟨rfl, hm⟩)
                refine dl_err 2 hm fun h2 => ?_
                have hG := eqAtD 1 1 hm hD
                refine ite_err (by simp only [hG]) hm fun hForm => ?_
                rcases hInf : resolved with _ | ⟨src, _ | ⟨dst, _ | ⟨auth, _⟩⟩⟩
                all_goals try exact ⟨rfl, hm⟩
                obtain ⟨_, hW0', hSK, hSO, hSL, hSD⟩ := hI 0 src (by simp [hInf])
                obtain ⟨_, hW1', hDK, _, hDL, _⟩ := hI 1 dst (by simp [hInf])
                obtain ⟨hS2, _, hAK, _, _, _⟩ := hI 2 auth (by simp [hInf])
                cpi_lv h1 hSD src.dataLen, 165
                have hSA := eqU64 hm (vsh 64 8 hSD)
                have hAmt : (if (m₁ (inv.dataPtr + 1) == 0) = true then memReadU64 m₁ (src.dataPtr + 64)
                      else memReadU64 m₁ (inv.dataPtr + 2)) =
                    (if (m₂ (inv.dataPtr + 1) == 0) = true then memReadU64 m₂ (src.dataPtr + 64)
                      else memReadU64 m₂ (inv.dataPtr + 2)) := by
                  rw [← hG, ← hSA]
                  split
                  · rfl
                  · rename_i some_
                    refine eqU64 hm (vshD 2 2 8 hD (by
                      have h10 : ¬ inv.dataLen < 10 := fun short => by
                        rw [beq_iff_eq] at some_
                        simp [bne, some_, short] at hForm
                      have := Nat.not_lt.mp fun lt => h10 (UInt64.lt_iff_toNat_lt.mpr lt)
                      exact this))
                have hDOp := eqU32 hm (vsh 72 4 hSD)
                have hDKy := eq32 hm (vsh 76 32 hSD) hAK
                have hDAm := eqU64 hm (vsh 121 8 hSD)
                dsimp only
                rw [← hAmt]
                generalize (if (m₁ (inv.dataPtr + 1) == 0) = true then memReadU64 m₁ (src.dataPtr + 64)
                  else memReadU64 m₁ (inv.dataPtr + 2)) = amt
                refine ite_err (by simp only [hW0', hW1', hS2, eq32 hm hSO hP, eqAt 108 hm hSD,
                  eqU32 hm (vsh 109 4 hSD), hSA]) hm fun _ => ?_
                refine ite_err (by simp only [eq32 hm (vsh 32 32 hSD) hAK, hDOp, hDKy, hDAm]) hm fun _ => ?_
                rw [← hDOp, ← hDKy, ← hDAm, ← hSA]
                let m0 (m : Memory) := if (memReadU32 m₁ (src.dataPtr + 72) == 1 &&
                    memEq32 m₁ (src.dataPtr + 76) auth.keyPtr) = true then
                  if (memReadU64 m₁ (src.dataPtr + 121) - amt == 0) = true then
                    memWriteU32 (memWriteU64 m (src.dataPtr + 121) (memReadU64 m₁ (src.dataPtr + 121) - amt))
                      (src.dataPtr + 72) 0
                  else memWriteU64 m (src.dataPtr + 121) (memReadU64 m₁ (src.dataPtr + 121) - amt) else m
                have hm0 : MemAgreeOutside priv (m0 m₁) (m0 m₂) := by
                  dsimp only [m0]
                  split
                  · split
                    · exact wrU32 _ _ (wrU64 _ _ hm)
                    · exact wrU64 _ _ hm
                  · exact hm
                refine ite_br rfl (fun _ => ⟨rfl, hm0⟩) (fun _ => ?_)
                have hm1 := wrU64 (src.dataPtr + 64) (memReadU64 m₁ (src.dataPtr + 64) - amt) hm0
                dsimp only [m0] at hm1
                refine ite_br (by simp only [eq32 hm hSK hDK]) (fun _ => ⟨rfl, hm1⟩) (fun _ => ?_)
                have hSL' := eqU64 hm1 hSL
                have hDL' := eqU64 hm1 hDL
                refine ite_err (by simp only [hSL', hDL']) hm fun _ => ?_
                rw [← hSL', ← hDL']
                exact ⟨rfl, wrU64 _ _ (wrU64 _ _ hm1)⟩
              refine dl_err 33 hm fun h33 => ?_
              rcases hInf : resolved with _ | ⟨acc, _ | ⟨mint, _⟩⟩
              all_goals try exact ⟨rfl, hm⟩
              obtain ⟨_, hW0', _, hAO, hAL, hAD⟩ := hI 0 acc (by simp [hInf])
              obtain ⟨_, _, hMK, hMO, _, hMD⟩ := hI 1 mint (by simp [hInf])
              cpi_lv h1 hAD acc.dataLen, 165
              have hNM : isNativeMintKey m₁ mint.keyPtr = isNativeMintKey m₂ mint.keyPtr := by
                unfold isNativeMintKey
                simp only [eqU64 hm (vsh0 8 hMK), eqU64 hm (vsh 8 8 hMK),
                  eqU64 hm (vsh 16 8 hMK), eqU64 hm (vsh 24 8 hMK)]
              have hAL' := eqU64 hm hAL
              let mkMem (isN : Bool) (m : Ptr → UInt8) : Ptr → UInt8 :=
                let ma := memWriteU64 (memCopyBytes (memCopyBytes m acc.dataPtr mint.keyPtr 32)
                  (acc.dataPtr + 32) (inv.dataPtr + 1) 32) (acc.dataPtr + 64)
                  (if isN then
                    memReadU64 m acc.lamportsPtr - UInt64.ofNat (rentExemptMinBalance inv.rent 165)
                  else 0)
                let mb := memZeroBytes ma (acc.dataPtr + 72) 93
                let mc := if isN then memWriteU64 (memWriteU32 mb (acc.dataPtr + 109) 1)
                  (acc.dataPtr + 113) (UInt64.ofNat (rentExemptMinBalance inv.rent 165)) else mb
                memWriteU8 mc (acc.dataPtr + 108) 1
              have hWrite : ∀ (isN : Bool), MemAgreeOutside priv (mkMem isN m₁) (mkMem isN m₂) := by
                intro isN
                have hm2 := wrCopy (acc.dataPtr + 32) (inv.dataPtr + 1) 32
                  (wrCopy acc.dataPtr mint.keyPtr 32 hm hMK) (vshD 1 1 32 hD)
                dsimp only [mkMem]
                rw [← hAL']
                refine wrU8 _ 1 ?_
                cases isN
                · exact wrZero _ 93 (wrU64 _ _ hm2)
                · exact wrU64 _ _ (wrU32 _ _ (wrZero _ 93 (wrU64 _ _ hm2)))
              by_cases hNat : isNativeMintKey m₁ mint.keyPtr = true
              · have hNat2 : isNativeMintKey m₂ mint.keyPtr = true := hNM.symm.trans hNat
                refine ite_err (by simp only [hW0', eq32 hm hAO hP, eqAt 108 hm hAD,
                  eqAZ hm (vsh 64 101 hAD), hNat, hNat2, hAL', Bool.not_true, Bool.false_and,
                  Bool.or_false]) hm fun _ => ?_
                rw [hNat, hNat2]
                exact ⟨rfl, hWrite true⟩
              · have hNat1 : isNativeMintKey m₁ mint.keyPtr = false := Bool.eq_false_iff.mpr hNat
                have hNat2 : isNativeMintKey m₂ mint.keyPtr = false := hNM.symm.trans hNat1
                simp only [hNat1, hNat2, Bool.not_false, Bool.true_and]
                cpi_lv h2 hMD mint.dataLen, 82
                refine ite_err (by simp only [hW0', eq32 hm hAO hP, eq32 hm hMO hP,
                  eqAt 108 hm hAD, eqAt 45 hm hMD, eqAZ hm (vsh 64 101 hAD), hAL']) hm fun _ => ?_
                exact ⟨rfl, hWrite false⟩

/-- Any real return-data handler reading `inv.progKeyPtr` respects `priv` via `CpiInputsVisible`. -/
theorem progKeyReturnData_respects_private (priv : Ptr → Prop) (payload : List UInt8) :
    ReturnDataRespectsPrivate priv (fun mem inv => some (memReadBytes mem inv.progKeyPtr 32, payload)) :=
  fun _ _ _ hm hVis => by
    dsimp only
    rw [eqReadBytes hm hVis.1]

private theorem find?_eq_of_mem {α : Type} {p q : α → Bool} (l : List α) (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem findIdx?_eq_of_mem {α : Type} {p q : α → Bool} (l : List α) (h : ∀ x ∈ l, p x = q x) :
    l.findIdx? p = l.findIdx? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findIdx?_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Which infos the call keeps depends on the memory only at what `CpiInputsVisible` lists. -/
theorem eqActiveInfos {priv : Ptr → Prop} {m₁ m₂ : Memory} {inv : CpiInvocation}
    (hm : MemAgreeOutside priv m₁ m₂) (hv : CpiInputsVisible priv m₁ m₂ inv) :
    cpiActiveInfos m₁ inv = cpiActiveInfos m₂ inv := by
  obtain ⟨_, _, hMetasSpan, hKeys, hInfos, hSlots⟩ := hv
  have hMetas := eqDecodeCpiMetas hm hMetasSpan
  have hNonExec : cpiNonExecMetas m₁ inv = cpiNonExecMetas m₂ inv := by
    unfold cpiNonExecMetas
    rw [hMetas]
    split
    · rfl
    refine List.filter_congr fun m hmem => ?_
    have hKey : SpanVis priv m.pubkeyPtr 32 := hKeys m (hMetas ▸ hmem)
    have hLookup : cpiCallerSlotLookup m₁ inv m.pubkeyPtr = cpiCallerSlotLookup m₂ inv m.pubkeyPtr :=
      by unfold cpiCallerSlotLookup; rw [eqReadBytes hm hKey]
    simp only [cpiIsExecutableKey, hLookup]
  have hActive : cpiActiveInfos m₁ inv = cpiActiveInfos m₂ inv := by
    unfold cpiActiveInfos
    rw [hNonExec]
    dsimp only
    refine congrArg (fun f => List.filterMap f inv.infos.zipIdx) (funext fun x => ?_)
    obtain ⟨info, idx⟩ := x
    dsimp only
    have hAny : ((cpiNonExecMetas m₂ inv).any fun m =>
          inv.infos.findIdx? (fun j => memEq32 m₁ j.keyPtr m.pubkeyPtr) == some idx) =
        ((cpiNonExecMetas m₂ inv).any fun m =>
          inv.infos.findIdx? (fun j => memEq32 m₂ j.keyPtr m.pubkeyPtr) == some idx) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      refine exists_congr fun m => and_congr_right fun hmem => ?_
      have hKey : SpanVis priv m.pubkeyPtr 32 := by
        unfold cpiNonExecMetas at hmem
        split at hmem
        · cases hmem
        exact hKeys m (hMetas ▸ (List.mem_filter.mp hmem).1)
      rw [findIdx?_eq_of_mem inv.infos fun j hj => eq32 hm (hInfos 0 j hj).2.2.1 hKey]
    rw [hAny]
  exact hActive

/-- The record of a call does not depend on private memory. -/
theorem cpiCallOf_agree {priv : Ptr → Prop} {m₁ m₂ n₁ n₂ : Memory} {inv : CpiInvocation}
    (hm : MemAgreeOutside priv m₁ m₂)
    (hn : (cpiActiveInfos m₁ inv).map (cpiSnapshotLeft n₁) = (cpiActiveInfos m₂ inv).map (cpiSnapshotLeft n₂))
    (hv : CpiInputsVisible priv m₁ m₂ inv) : cpiCallOf m₁ n₁ inv = cpiCallOf m₂ n₂ inv := by
  obtain ⟨hPid, hData, hMetasSpan, hKeys, hInfos, hSlots⟩ := hv
  have hMetas := eqDecodeCpiMetas hm hMetasSpan
  have hActive := eqActiveInfos (inv := inv) hm ⟨hPid, hData, hMetasSpan, hKeys, hInfos, hSlots⟩
  have hAccounts : (decodeCpiMetas m₁ inv.metasPtr inv.metasLen.toNat).map
        (fun m => (memReadBytes m₁ m.pubkeyPtr 32, m.isWritable, m.isSigner)) =
      (decodeCpiMetas m₂ inv.metasPtr inv.metasLen.toNat).map
        (fun m => (memReadBytes m₂ m.pubkeyPtr 32, m.isWritable, m.isSigner)) := by
    rw [← hMetas]
    exact List.map_congr_left fun m hmem => by rw [eqReadBytes hm (hKeys m hmem)]
  have hSnap : ∀ {a b : Memory}, MemAgreeOutside priv a b →
      (cpiActiveInfos m₂ inv).map (cpiSnapshot a) = (cpiActiveInfos m₂ inv).map (cpiSnapshot b) := by
    intro a b hab
    refine List.map_congr_left fun info hi => ?_
    obtain ⟨_, _, hK, hO, hL, hD⟩ := hInfos 0 info (cpiActiveInfos_mem hi)
    simp only [cpiSnapshot, eqReadBytes hab hK, eqReadBytes hab hO, eqReadBytes hab hD, eqU64 hab hL]
  unfold cpiCallOf
  rw [hn, hActive, hAccounts, eqReadBytes hm hPid, eqReadBytes hm hData, hSnap hm]

end LeanSVM.Compiler.RuntimeCpiPrivacy

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.RuntimeCpiPrivacy."
