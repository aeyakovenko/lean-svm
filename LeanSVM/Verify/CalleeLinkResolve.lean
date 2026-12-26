/-
  LeanSVM.Verify.CalleeLinkResolve
  Agave `solana-program-runtime 4.3.2` (`translate_accounts_common`) CPI Account Key Resolution
  and Duplicate-Meta Canonicalization:

  1. Generic key-lookup resolution (`resolveKey`, `resolveKeys`) with Qwen4-verified lemmas.
  2. Agave CPI resolution (`resolveCpiInfo`, `resolveCpiInfos`, `cpiMetasResolveOk`):
     tolerable of reordered `inv.infos` and extra unused `inv.infos`; fails closed on missing keys
     or privilege escalation against the resolved canonical `AccountInfo`.
  3. Duplicate `SolAccountMeta` canonicalization (`cpiCalleeAccSpecsOf`, `cpiCalleeAccSpecs`):
     first occurrence is a non-duplicate `SerializedAccSpec` with merged flags; later occurrences
     are 8-byte duplicate aliases (`isDup = true`, `dupIdx = first occurrence index`).

  Pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only), 0 sorry, 0 warnings.
-/
import LeanSVM.Verify.InputCpiSpecs

namespace LeanSVM.Verify

open LeanSVM

/-! ===========================================================================
    SECTION 1: GENERIC KEY-LOOKUP RESOLUTION (`resolveKey` / `resolveKeys`)
    =========================================================================== -/

/-- Find the first element `a ∈ infos` whose `keyOf a` equals `k`. -/
def resolveKey {α κ : Type} [DecidableEq κ] (keyOf : α → κ) (infos : List α) (k : κ) : Option α :=
  infos.find? (fun a => keyOf a == k)

/-- Resolve every requested key in `ks` (in `ks` order) against `infos` using `resolveKey`. -/
def resolveKeys {α κ : Type} [DecidableEq κ] (keyOf : α → κ) (infos : List α) : List κ → Option (List α)
  | [] => some []
  | k :: ks =>
    match resolveKey keyOf infos k, resolveKeys keyOf infos ks with
    | some a, some rest => some (a :: rest)
    | _, _ => none

theorem cpi_find_none_iff_not_mem {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (k : κ) :
    resolveKey keyOf infos k = none ↔ ∀ a ∈ infos, keyOf a ≠ k := by
  constructor
  · intro h a ha hne; exact (List.find?_eq_none.mp h) a ha (by simp [hne])
  · intro h; rw [resolveKey, List.find?_eq_none]; intro a ha; simp [h a ha]

theorem cpi_find_some_mem_and_key {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (k : κ) (a : α)
    (h : resolveKey keyOf infos k = some a) :
    a ∈ infos ∧ keyOf a = k :=
  ⟨List.mem_of_find?_eq_some h,
   beq_iff_eq.mp (List.find?_some (p := fun x => keyOf x == k) (a := a) (l := infos) h)⟩

theorem cpi_resolveKeys_keys_eq {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) :
    ∀ (ks : List κ) (res : List α),
      resolveKeys keyOf infos ks = some res → res.map keyOf = ks := by
  intro ks
  induction ks with
  | nil => intro res h; simp [resolveKeys] at h; subst h; rfl
  | cons k ks ih =>
    intro res h
    cases hA : resolveKey keyOf infos k with
    | none => rw [resolveKeys, hA] at h; cases h
    | some a =>
      cases hB : resolveKeys keyOf infos ks with
      | none => rw [resolveKeys, hA, hB] at h; cases h
      | some rest =>
        rw [resolveKeys, hA, hB] at h
        have hEq : res = a :: rest := by cases h; rfl
        subst hEq
        have hHead := List.find?_some (p := fun x => keyOf x == k) hA
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨beq_iff_eq.mp hHead, ih rest hB⟩

theorem cpi_resolveKeys_length {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (ks : List κ) (res : List α)
    (h : resolveKeys keyOf infos ks = some res) :
    res.length = ks.length := by
  simpa using congrArg List.length (cpi_resolveKeys_keys_eq keyOf infos ks res h)

theorem cpi_resolveKeys_mem_subset {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (ks : List κ) (res : List α)
    (h : resolveKeys keyOf infos ks = some res) :
    ∀ a ∈ res, a ∈ infos := by
  induction ks generalizing res with
  | nil => simp [resolveKeys] at h; subst h; intro a ha; cases ha
  | cons k ks ih =>
    unfold resolveKeys at h
    cases hk : resolveKey keyOf infos k with
    | none => simp [hk] at h
    | some a =>
      cases hrest : resolveKeys keyOf infos ks with
      | none => simp [hk, hrest] at h
      | some rest =>
        simp only [hk, hrest, Option.some.injEq] at h; subst h
        intro x hx; cases hx with
        | head => exact List.mem_of_find?_eq_some hk
        | tail _ hb => exact ih rest hrest x hb

theorem nodup_map_keyOf_inj {α κ : Type} (keyOf : α → κ) :
    ∀ (l : List α) (x y : α), (l.map keyOf).Nodup → x ∈ l → y ∈ l → keyOf x = keyOf y → x = y := by
  intro l
  induction l with
  | nil => intro x y _ hx; cases hx
  | cons z zs ih =>
    intro x y hNd hx hy h
    rw [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hx with hx' | hx'
    · subst hx'
      rcases List.mem_cons.mp hy with hy' | hy'
      · exact hy'.symm
      · exact (hNd.1 (List.mem_map.mpr ⟨y, hy', h.symm⟩)).elim
    · rcases List.mem_cons.mp hy with hy' | hy'
      · subst hy'; exact (hNd.1 (List.mem_map.mpr ⟨x, hx', h⟩)).elim
      · exact ih x y hNd.2 hx' hy' h

private theorem find?_eq_some_of_unique {α κ : Type} [DecidableEq κ] (keyOf : α → κ) (a : α) (k : κ) :
    ∀ (l : List α), keyOf a = k → (∀ x ∈ l, keyOf x = k → x = a) → a ∈ l →
      l.find? (fun b => keyOf b == k) = some a := by
  intro l
  induction l with
  | nil => intro _ _ ha; cases ha
  | cons z zs ih =>
    intro hka hU ha
    cases hz : keyOf z == k with
    | true =>
      have hza : z = a := hU z List.mem_cons_self (beq_iff_eq.mp hz)
      rw [List.find?_cons, hz, hza]
    | false =>
      rw [List.find?_cons, hz]
      refine ih hka (fun x hx hxk => hU x (List.mem_cons_of_mem z hx) hxk) ?_
      rcases List.mem_cons.mp ha with h | h
      · subst h; rw [beq_iff_eq.mpr hka] at hz; cases hz
      · exact h

theorem cpi_resolveKey_eq_of_subset_unique {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos₁ infos₂ : List α) (k : κ) (a : α)
    (_hNd1 : (infos₁.map keyOf).Nodup) (hNd2 : (infos₂.map keyOf).Nodup)
    (hSub : ∀ x ∈ infos₁, x ∈ infos₂) (hRes : resolveKey keyOf infos₁ k = some a) :
    resolveKey keyOf infos₂ k = some a := by
  have ⟨hMem1, hka⟩ := cpi_find_some_mem_and_key keyOf infos₁ k a hRes
  have hMem2 : a ∈ infos₂ := hSub a hMem1
  exact find?_eq_some_of_unique keyOf a k infos₂ hka
    (fun x hx hxk => nodup_map_keyOf_inj keyOf infos₂ x a hNd2 hx hMem2 (hxk.trans hka.symm)) hMem2

theorem cpi_resolveKeys_eq_of_subset_unique {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos₁ infos₂ : List α) (ks : List κ) (res : List α)
    (hNd1 : (infos₁.map keyOf).Nodup) (hNd2 : (infos₂.map keyOf).Nodup)
    (hSub : ∀ x ∈ infos₁, x ∈ infos₂) (hRes : resolveKeys keyOf infos₁ ks = some res) :
    resolveKeys keyOf infos₂ ks = some res := by
  induction ks generalizing res with
  | nil => simpa [resolveKeys] using hRes
  | cons k ks ih =>
    unfold resolveKeys at hRes ⊢
    cases hk : resolveKey keyOf infos₁ k with
    | none => simp [hk] at hRes
    | some a =>
      cases hrest : resolveKeys keyOf infos₁ ks with
      | none => simp [hk, hrest] at hRes
      | some rest =>
        simp only [hk, hrest] at hRes
        rw [cpi_resolveKey_eq_of_subset_unique keyOf infos₁ infos₂ k a hNd1 hNd2 hSub hk, ih rest hrest]
        exact hRes

theorem cpi_resolveKeys_eq_of_perm_unique {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos₁ infos₂ : List α) (ks : List κ) (res : List α)
    (hNd1 : (infos₁.map keyOf).Nodup) (hPerm : infos₁.Perm infos₂)
    (hRes : resolveKeys keyOf infos₁ ks = some res) :
    resolveKeys keyOf infos₂ ks = some res :=
  cpi_resolveKeys_eq_of_subset_unique keyOf infos₁ infos₂ ks res hNd1
    ((hPerm.map keyOf).nodup_iff.mp hNd1) (fun _ hx => hPerm.mem_iff.mp hx) hRes

theorem cpi_resolveKeys_none_iff_exists_missing {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (ks : List κ) :
    resolveKeys keyOf infos ks = none ↔ ∃ k ∈ ks, ∀ a ∈ infos, keyOf a ≠ k := by
  induction ks with
  | nil => simp [resolveKeys]
  | cons k ks ih =>
    unfold resolveKeys
    cases hk : resolveKey keyOf infos k with
    | none =>
      exact ⟨fun _ => ⟨k, List.mem_cons_self, (cpi_find_none_iff_not_mem keyOf infos k).mp hk⟩, fun _ => rfl⟩
    | some a =>
      have ⟨hMem, hKey⟩ := cpi_find_some_mem_and_key keyOf infos k a hk
      cases hrest : resolveKeys keyOf infos ks with
      | none =>
        obtain ⟨k', hk', hMiss'⟩ := ih.mp hrest
        exact ⟨fun _ => ⟨k', List.mem_cons_of_mem k hk', hMiss'⟩, fun _ => rfl⟩
      | some rest =>
        constructor
        · intro h; cases h
        · rintro ⟨k', hk', hMiss'⟩
          rcases List.mem_cons.mp hk' with rfl | hk''
          · exact absurd hKey (hMiss' a hMem)
          · have hNone : resolveKeys keyOf infos ks = none := ih.mpr ⟨k', hk'', hMiss'⟩
            rw [hNone] at hrest; cases hrest

theorem cpi_resolveKeys_getElem {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (ks : List κ) (res : List α)
    (hRes : resolveKeys keyOf infos ks = some res) :
    ∀ (i : Nat) (hi : i < ks.length) (hri : i < res.length),
      resolveKey keyOf infos (ks[i]'hi) = some (res[i]'hri) := by
  induction ks generalizing res with
  | nil => intro i hi; simp at hi
  | cons k ks ih =>
    unfold resolveKeys at hRes
    cases hk : resolveKey keyOf infos k with
    | none => simp [hk] at hRes
    | some a =>
      cases hrest : resolveKeys keyOf infos ks with
      | none => simp [hk, hrest] at hRes
      | some rest =>
        simp only [hk, hrest, Option.some.injEq] at hRes; subst hRes
        intro i hi hri; cases i with
        | zero => exact hk
        | succ i' => exact ih rest hrest i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hri)

theorem cpi_resolveKeys_positional_of_nodup {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (hNd : (infos.map keyOf).Nodup) :
    resolveKeys keyOf infos (infos.map keyOf) = some infos := by
  have hAux : ∀ (sub : List α), (sub.map keyOf).Nodup → (∀ x ∈ sub, x ∈ infos) →
      resolveKeys keyOf infos (sub.map keyOf) = some sub := by
    intro sub hNdSub hSub
    induction sub with
    | nil => rfl
    | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hNdSub
      have haMem := hSub a List.mem_cons_self
      have hHead : resolveKey keyOf infos (keyOf a) = some a :=
        find?_eq_some_of_unique keyOf a (keyOf a) infos rfl
          (fun x hx hxk => nodup_map_keyOf_inj keyOf infos x a hNd hx haMem hxk) haMem
      simp [resolveKeys, hHead, ih hNdSub.2 (fun x hx => hSub x (List.mem_cons_of_mem a hx))]
  exact hAux infos hNd (fun _ hx => hx)

/-! ===========================================================================
    SECTION 2: AGAVE CPI ACCOUNT RESOLUTION & PRIVILEGE CHECKS
    =========================================================================== -/

theorem decodeCpiMetas_length (mem : UInt64 → UInt8) (metasPtr : UInt64) :
    ∀ n : Nat, (decodeCpiMetas mem metasPtr n).length = n
  | 0 => rfl
  | k + 1 => by simp [decodeCpiMetas, decodeCpiMetas_length mem (metasPtr + 16) k]

def cpiInfoKey (mem : UInt64 → UInt8) (info : CpiAccountInfo) : Pubkey := memReadPubkey mem info.keyPtr
def cpiMetaKey (mem : UInt64 → UInt8) (m : CpiAccountMeta) : Pubkey := memReadPubkey mem m.pubkeyPtr

/-- Comparing two keys in memory word by word is comparing their bytes. -/
theorem memEq32_eq_readBytes (mem : UInt64 → UInt8) (a b : UInt64) :
    memEq32 mem a b = (memReadBytes mem a 32 == memReadBytes mem b 32) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
  exact (memEq32_iff_readPubkey { SvmState.empty with mem := mem } a b).trans
    ⟨fun h => congrArg pubkeyToBytes h, fun h => pubkeyToBytes_injective h⟩

/-- The executable accounts that the metas name, as the resolution gives them: what was recorded of the account, its
key read where the meta points. -/
def cpiExecSlotInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) : List CpiAccountInfo :=
  (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).filterMap fun m =>
    (inv.callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes mem m.pubkeyPtr 32)).map
      fun cs => { cs.info with keyPtr := m.pubkeyPtr }

/-- Combined CPI resolution pool: `inv.infos` first, then the executable accounts without an info
    (matching Agave `translate_accounts_common` / `resolveDefaultCpiInfos`). -/
def cpiInfoPool (mem : UInt64 → UInt8) (inv : CpiInvocation) : List CpiAccountInfo :=
  inv.infos ++ cpiExecSlotInfos mem inv

/-- Locate the FIRST `info ∈ cpiInfoPool inv` (`inv.infos`, falling back to executable
    `inv.callerSlots`) whose pubkey matches `pkPtr`. -/
def resolveCpiInfo (mem : UInt64 → UInt8) (inv : CpiInvocation) (pkPtr : UInt64) : Option CpiAccountInfo :=
  match inv.infos.find? (fun info => memEq32 mem info.keyPtr pkPtr) with
  | some info => some info
  | none =>
    (inv.callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes mem pkPtr 32)).map
      fun cs => { cs.info with keyPtr := pkPtr }

/-- Resolve all decoded `SolAccountMeta`s in `inv` against `inv.infos` (or executable
    `inv.callerSlots`) by pubkey lookup. -/
def resolveCpiInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) : Option (List CpiAccountInfo) :=
  resolveCpiMetaInfos mem inv.infos (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat) inv.callerSlots

/-- Agave CPI resolution & privilege-escalation check (`cpiMetasResolveOk = cpiPrivilegesValid`). -/
def cpiMetasResolveOk (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  cpiPrivilegesValid mem inv

/-- The first info whose key in memory is the one at `p` is the first one with that key. -/
theorem find?_memEq32_eq_resolveKey (mem : UInt64 → UInt8) (infos : List CpiAccountInfo) (p : UInt64) :
    infos.find? (fun info => memEq32 mem info.keyPtr p) =
      resolveKey (cpiInfoKey mem) infos (memReadPubkey mem p) := by
  unfold resolveKey
  congr 1
  funext info
  apply Eq.symm
  apply Bool.eq_iff_iff.mpr
  have h1 := memEq32_iff_readPubkey { SvmState.empty with mem := mem } info.keyPtr p
  exact decide_eq_true_iff.trans h1.symm

/-- A key that a passed `SolAccountInfo` carries resolves to the first such info. -/
theorem resolveCpiInfo_of_find {mem : UInt64 → UInt8} {inv : CpiInvocation} {pkPtr : UInt64}
    {info : CpiAccountInfo} (found : inv.infos.find? (fun i => memEq32 mem i.keyPtr pkPtr) = some info) :
    resolveCpiInfo mem inv pkPtr = some info := by
  simp [resolveCpiInfo, found]

theorem resolveCpiInfo_eq_find? (mem : UInt64 → UInt8) (inv : CpiInvocation) (pkPtr : UInt64)
    (hEmp : inv.callerSlots = []) :
    resolveCpiInfo mem inv pkPtr = inv.infos.find? (fun info => memEq32 mem info.keyPtr pkPtr) := by
  unfold resolveCpiInfo
  rw [hEmp]
  cases inv.infos.find? (fun info => memEq32 mem info.keyPtr pkPtr) with
  | none => rfl
  | some _ => rfl

/-- What a key resolves to carries that key. -/
theorem resolveCpiInfo_key {mem : UInt64 → UInt8} {inv : CpiInvocation} {pkPtr : UInt64} {info : CpiAccountInfo}
    (h : resolveCpiInfo mem inv pkPtr = some info) : cpiInfoKey mem info = memReadPubkey mem pkPtr := by
  unfold resolveCpiInfo at h
  split at h
  · rename_i found
    cases h
    rw [find?_memEq32_eq_resolveKey] at found
    exact (cpi_find_some_mem_and_key (cpiInfoKey mem) _ _ _ found).2
  · obtain ⟨cs, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

/-- Metas with the same key resolve to the same account; only where its key is read may differ. -/
theorem resolveCpiInfo_same_key {mem : UInt64 → UInt8} {inv : CpiInvocation} {p q : UInt64}
    {a b : CpiAccountInfo} (same : memReadPubkey mem p = memReadPubkey mem q)
    (one : resolveCpiInfo mem inv p = some a) (two : resolveCpiInfo mem inv q = some b) :
    { b with keyPtr := a.keyPtr } = a := by
  have bytes : memReadBytes mem p 32 = memReadBytes mem q 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, same]
  unfold resolveCpiInfo at one two
  rw [find?_memEq32_eq_resolveKey, ← same, ← bytes, ← find?_memEq32_eq_resolveKey] at two
  split at one
  · rename_i found
    rw [found] at two
    cases one
    cases two
    rfl
  · rename_i none_
    rw [none_] at two
    obtain ⟨cs, found, rfl⟩ := Option.map_eq_some_iff.mp one
    rw [found] at two
    cases two
    rfl

theorem resolveCpiMetaInfos_cons (mem : UInt64 → UInt8) (inv : CpiInvocation) (m : CpiAccountMeta)
    (ms : List CpiAccountMeta) :
    resolveCpiMetaInfos mem inv.infos (m :: ms) inv.callerSlots =
      match resolveCpiInfo mem inv m.pubkeyPtr, resolveCpiMetaInfos mem inv.infos ms inv.callerSlots with
      | some info, some rest => some (info :: rest)
      | _, _ => none := by
  rw [resolveCpiMetaInfos]
  unfold resolveCpiInfo
  cases inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
  | some info => cases resolveCpiMetaInfos mem inv.infos ms inv.callerSlots <;> rfl
  | none =>
    cases inv.callerSlots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes mem m.pubkeyPtr 32) <;>
      cases resolveCpiMetaInfos mem inv.infos ms inv.callerSlots <;> rfl

private theorem metaInfos_length {mem : UInt64 → UInt8} {inv : CpiInvocation} :
    ∀ (ms : List CpiAccountMeta) (resolved : List CpiAccountInfo),
      resolveCpiMetaInfos mem inv.infos ms inv.callerSlots = some resolved →
      resolved.length = ms.length ∧
      resolved.map (cpiInfoKey mem) = ms.map (cpiMetaKey mem) ∧
      ∀ (i : Nat) (hm : i < ms.length) (hr : i < resolved.length),
        resolveCpiInfo mem inv (ms[i]'hm).pubkeyPtr = some (resolved[i]'hr)
  | [], resolved, h => by
    cases h
    exact ⟨rfl, rfl, fun i hm => absurd hm (Nat.not_lt_zero i)⟩
  | m :: ms, resolved, h => by
    rw [resolveCpiMetaInfos_cons] at h
    cases head : resolveCpiInfo mem inv m.pubkeyPtr with
    | none => simp [head] at h
    | some info =>
      cases tail : resolveCpiMetaInfos mem inv.infos ms inv.callerSlots with
      | none => simp [head, tail] at h
      | some rest =>
        simp only [head, tail, Option.some.injEq] at h
        subst h
        obtain ⟨len, keys, get⟩ := metaInfos_length ms rest tail
        refine ⟨congrArg (· + 1) len, ?_, fun i hm hr => ?_⟩
        · rw [List.map_cons, List.map_cons, keys, resolveCpiInfo_key head]
          rfl
        · cases i with
          | zero => exact head
          | succ j => exact get j (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hr)

theorem resolveCpiInfos_length {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved) :
    resolved.length = inv.metasLen.toNat :=
  (metaInfos_length _ resolved h).1.trans (decodeCpiMetas_length ..)

theorem resolveCpiInfos_keys_eq {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved) :
    resolved.map (cpiInfoKey mem) = (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) :=
  (metaInfos_length _ resolved h).2.1

theorem resolveCpiInfos_getElem {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved)
    {i : Nat} (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length) (hr : i < resolved.length) :
    resolveCpiInfo mem inv ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).pubkeyPtr = some (resolved[i]'hr) :=
  (metaInfos_length _ resolved h).2.2 i hm hr

/-- What a meta's key resolves to is in the pool. -/
theorem resolveCpiInfo_mem_pool {mem : UInt64 → UInt8} {inv : CpiInvocation} {m : CpiAccountMeta}
    (listed : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat) {info : CpiAccountInfo}
    (h : resolveCpiInfo mem inv m.pubkeyPtr = some info) : info ∈ cpiInfoPool mem inv := by
  unfold resolveCpiInfo at h
  unfold cpiInfoPool
  split at h
  · rename_i found
    cases h
    exact List.mem_append_left _ (List.mem_of_find?_eq_some found)
  · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨m, listed, h⟩)

theorem resolveCpiInfos_mem_subset {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved) :
    ∀ info ∈ resolved, info ∈ cpiInfoPool mem inv := by
  intro info among
  obtain ⟨i, hr, rfl⟩ := List.mem_iff_getElem.mp among
  have hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [decodeCpiMetas_length, ← resolveCpiInfos_length h]
    exact hr
  exact resolveCpiInfo_mem_pool (List.getElem_mem hm) (resolveCpiInfos_getElem h hm hr)

private theorem metaInfos_none_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ ms : List CpiAccountMeta,
      resolveCpiMetaInfos mem inv.infos ms inv.callerSlots = none ↔
        ∃ m ∈ ms, resolveCpiInfo mem inv m.pubkeyPtr = none
  | [] => by simp [resolveCpiMetaInfos]
  | m :: ms => by
    rw [resolveCpiMetaInfos_cons]
    have ih := metaInfos_none_iff mem inv ms
    cases head : resolveCpiInfo mem inv m.pubkeyPtr with
    | none => exact ⟨fun _ => ⟨m, List.mem_cons_self, head⟩, fun _ => rfl⟩
    | some info =>
      cases tail : resolveCpiMetaInfos mem inv.infos ms inv.callerSlots with
      | none =>
        obtain ⟨x, among, missing⟩ := ih.mp tail
        exact ⟨fun _ => ⟨x, List.mem_cons_of_mem _ among, missing⟩, fun _ => rfl⟩
      | some rest =>
        refine ⟨fun h => by simp at h, fun ⟨x, among, missing⟩ => ?_⟩
        rcases List.mem_cons.mp among with rfl | among
        · rw [head] at missing
          cases missing
        · rw [ih.mpr ⟨x, among, missing⟩] at tail
          cases tail

theorem resolveCpiInfos_none_iff_exists_missing (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    resolveCpiInfos mem inv = none ↔
      ∃ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat,
        ∀ info ∈ cpiInfoPool mem inv, memReadPubkey mem info.keyPtr ≠ memReadPubkey mem m.pubkeyPtr := by
  unfold resolveCpiInfos
  rw [metaInfos_none_iff]
  refine exists_congr fun m => and_congr_right fun listed => ?_
  refine ⟨fun missing info among same => ?_, fun none_ => ?_⟩
  · have bytes : ∀ q, memReadPubkey mem q = memReadPubkey mem m.pubkeyPtr →
        memReadBytes mem q 32 = memReadBytes mem m.pubkeyPtr 32 := fun q eq => by
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, eq]
    have noInfo : inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) = none := by
      unfold resolveCpiInfo at missing
      split at missing
      · cases missing
      · assumption
    have noSlot : inv.callerSlots.find? (fun cs =>
        cs.isExecutable && cs.key == memReadBytes mem m.pubkeyPtr 32) = none := by
      unfold resolveCpiInfo at missing
      rw [noInfo] at missing
      exact Option.map_eq_none_iff.mp missing
    rcases List.mem_append.mp among with passed | exec
    · rw [find?_memEq32_eq_resolveKey] at noInfo
      exact (cpi_find_none_iff_not_mem (cpiInfoKey mem) _ _).mp noInfo info passed same
    · obtain ⟨m', _, found⟩ := List.mem_filterMap.mp exec
      obtain ⟨cs, found, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [bytes m'.pubkeyPtr same] at found
      rw [noSlot] at found
      cases found
  · cases found : resolveCpiInfo mem inv m.pubkeyPtr with
    | none => rfl
    | some info => exact absurd (resolveCpiInfo_key found) (none_ info (resolveCpiInfo_mem_pool listed found))

/-- **Extra-Unused-Info Invariance (`resolveCpiInfos_eq_of_subset_unique`)**:
    Extending unique-key `inv₁.infos` to any unique-key superset `inv₂.infos` (whose extra
    accounts do not shadow executable caller slots) yields identical `resolveCpiInfos`. -/
theorem resolveCpiInfos_eq_of_subset_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (resolved : List CpiAccountInfo) (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr)
    (hMetasLen : inv₂.metasLen = inv₁.metasLen) (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup)
    (hNd2 : (inv₂.infos.map (cpiInfoKey mem)).Nodup) (hSub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos)
    (hSlots : inv₂.callerSlots = inv₁.callerSlots)
    (hNoShadow : ∀ info ∈ inv₂.infos, info ∉ inv₁.infos →
      ∀ cs ∈ cpiExecSlotInfos mem inv₁, cpiInfoKey mem info ≠ cpiInfoKey mem cs)
    (hRes : resolveCpiInfos mem inv₁ = some resolved) : resolveCpiInfos mem inv₂ = some resolved := by
  have head : ∀ m ∈ decodeCpiMetas mem inv₁.metasPtr inv₁.metasLen.toNat, ∀ a,
      resolveCpiInfo mem inv₁ m.pubkeyPtr = some a → resolveCpiInfo mem inv₂ m.pubkeyPtr = some a := by
    intro m listed a found
    have whole := found
    unfold resolveCpiInfo at found ⊢
    rw [hSlots]
    split at found
    · rename_i passed
      cases found
      rw [find?_memEq32_eq_resolveKey] at passed
      rw [find?_memEq32_eq_resolveKey,
        cpi_resolveKey_eq_of_subset_unique (cpiInfoKey mem) inv₁.infos inv₂.infos _ a hNd1 hNd2 hSub passed]
    · rename_i none_
      have no2 : inv₂.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) = none := by
        rw [find?_memEq32_eq_resolveKey, cpi_find_none_iff_not_mem]
        rw [find?_memEq32_eq_resolveKey, cpi_find_none_iff_not_mem] at none_
        intro x among same
        by_cases old : x ∈ inv₁.infos
        · exact none_ x old same
        · exact hNoShadow x among old a (List.mem_filterMap.mpr ⟨m, listed, found⟩)
            (same.trans (resolveCpiInfo_key whole).symm)
      rw [no2]
      exact found
  have all : ∀ ms : List CpiAccountMeta, (∀ m ∈ ms, m ∈ decodeCpiMetas mem inv₁.metasPtr inv₁.metasLen.toNat) →
      ∀ out, resolveCpiMetaInfos mem inv₁.infos ms inv₁.callerSlots = some out →
        resolveCpiMetaInfos mem inv₂.infos ms inv₂.callerSlots = some out := by
    intro ms
    induction ms with
    | nil => exact fun _ _ h => h
    | cons m ms ih =>
      intro inside out h
      rw [resolveCpiMetaInfos_cons] at h ⊢
      cases one : resolveCpiInfo mem inv₁ m.pubkeyPtr with
      | none => simp [one] at h
      | some a =>
        cases tail : resolveCpiMetaInfos mem inv₁.infos ms inv₁.callerSlots with
        | none => simp [one, tail] at h
        | some rest =>
          rw [head m (inside m List.mem_cons_self) a one,
            ih (fun x hx => inside x (List.mem_cons_of_mem _ hx)) rest tail]
          simpa [one, tail] using h
  unfold resolveCpiInfos at hRes ⊢
  rw [hMetasPtr, hMetasLen]
  exact all _ (fun _ h => h) resolved hRes

/-- **Permutation Invariance (`resolveCpiInfos_eq_of_perm_unique`)**:
    Reordering unique-key `inv₁.infos` with unchanged `callerSlots` yields identical
    `resolveCpiInfos`. -/
theorem resolveCpiInfos_eq_of_perm_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (resolved : List CpiAccountInfo) (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr)
    (hMetasLen : inv₂.metasLen = inv₁.metasLen) (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup)
    (hPerm : inv₁.infos.Perm inv₂.infos) (hSlots : inv₂.callerSlots = inv₁.callerSlots)
    (hRes : resolveCpiInfos mem inv₁ = some resolved) :
    resolveCpiInfos mem inv₂ = some resolved :=
  resolveCpiInfos_eq_of_subset_unique mem inv₁ inv₂ resolved hMetasPtr hMetasLen hNd1
    ((hPerm.map _).nodup_iff.mp hNd1) (fun _ hx => hPerm.mem_iff.mp hx) hSlots
    (fun _ h2 h1 => absurd (hPerm.mem_iff.mpr h2) h1) hRes

/-- Agave parity: `resolveCpiInfos` matches `resolveDefaultCpiInfos` on all valid meta bounds. -/
theorem resolveCpiInfos_eq_resolveDefaultCpiInfos (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hBounds : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false) :
    resolveCpiInfos mem inv = resolveDefaultCpiInfos mem inv := by
  unfold resolveDefaultCpiInfos
  rw [hBounds]
  rfl

private theorem metas_all_ok_iff_resolve (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (metas : List CpiAccountMeta) (hEmp : inv.callerSlots = []) :
    metas.all (fun m =>
      match inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
      | none => false
      | some info =>
        (!m.isWritable || (cpiCallerPrivileges inv.callerSlotPrivileges mem info).2) &&
        (!m.isSigner || (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 ||
          cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)) = true ↔
    ∃ resolved,
      resolveCpiMetaInfos mem inv.infos metas inv.callerSlots = some resolved ∧
      ∀ (i : Nat) (hm : i < metas.length) (hr : i < resolved.length),
        (!(metas[i]'hm).isWritable ||
          (cpiCallerPrivileges inv.callerSlotPrivileges mem (resolved[i]'hr)).2) = true ∧
        (!(metas[i]'hm).isSigner ||
          (cpiCallerPrivileges inv.callerSlotPrivileges mem (resolved[i]'hr)).1 ||
          cpiSignedBySeeds mem inv.callerProgramId (resolved[i]'hr).keyPtr inv.seedsPtr inv.seedsLen) = true := by
  induction metas with
  | nil => simp [resolveCpiMetaInfos]
  | cons m rest ih =>
    simp only [List.all_cons, resolveCpiMetaInfos_cons, Bool.and_eq_true]
    rw [← resolveCpiInfo_eq_find? mem inv m.pubkeyPtr hEmp]
    cases hHead : resolveCpiInfo mem inv m.pubkeyPtr with
    | none => exact ⟨fun h => by simp at h, fun ⟨_, hRes, _⟩ => by simp at hRes⟩
    | some info0 =>
      dsimp only; rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨hW0, hS0⟩, ⟨restRes, hTailRes, hTailPriv⟩⟩
        refine ⟨info0 :: restRes, by simp [hTailRes], fun i hm hr => ?_⟩
        cases i with
        | zero => exact ⟨hW0, hS0⟩
        | succ i' => exact hTailPriv i' (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hr)
      · rintro ⟨resolved, hRes, hPriv⟩
        cases hTail : resolveCpiMetaInfos mem inv.infos rest inv.callerSlots with
        | none => simp [hTail] at hRes
        | some restRes =>
          simp only [hTail, Option.some.injEq] at hRes; subst hRes
          exact ⟨⟨(hPriv 0 (by simp) (by simp)).1, (hPriv 0 (by simp) (by simp)).2⟩,
            restRes, rfl, fun i' hm' hr' => hPriv (i' + 1) (Nat.succ_lt_succ hm') (Nat.succ_lt_succ hr')⟩

private theorem metas_callerSlots_all_ok_iff (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (metas : List CpiAccountMeta) :
    metas.all (fun m =>
      match cpiCallerSlotLookup mem inv m.pubkeyPtr with
      | none => false
      | some cs =>
        (cs.isExecutable || (inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr)).isSome) &&
        (!m.isWritable || ((cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info).2 && !cs.isExecutable)) &&
        (!m.isSigner || (cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info).1 ||
          cpiSignedBySeeds mem inv.callerProgramId m.pubkeyPtr inv.seedsPtr inv.seedsLen)) = true ↔
    ∀ m ∈ metas,
      match cpiCallerSlotLookup mem inv m.pubkeyPtr with
      | none => False
      | some cs =>
        (cs.isExecutable = true ∨
          (inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr)).isSome = true) ∧
        (!m.isWritable ||
          ((cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info).2 && !cs.isExecutable)) = true ∧
        (!m.isSigner || (cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info).1 ||
          cpiSignedBySeeds mem inv.callerProgramId m.pubkeyPtr inv.seedsPtr inv.seedsLen) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h m hm
    have hm' := h m hm
    cases hLk : cpiCallerSlotLookup mem inv m.pubkeyPtr with
    | none =>
      rw [hLk] at hm'
      cases hm'
    | some cs =>
      rw [hLk] at hm'
      dsimp only at hm'
      simp only [Bool.and_eq_true] at hm'
      exact ⟨(Bool.or_eq_true _ _).mp hm'.1.1, hm'.1.2, hm'.2⟩
  · intro h m hm
    have hm' := h m hm
    cases hLk : cpiCallerSlotLookup mem inv m.pubkeyPtr with
    | none =>
      rw [hLk] at hm'
      exact False.elim hm'
    | some cs =>
      rw [hLk] at hm'
      dsimp only
      simp only [Bool.and_eq_true]
      exact ⟨⟨(Bool.or_eq_true _ _).mpr hm'.1, hm'.2.1⟩, hm'.2.2⟩

theorem cpiMetasResolveOk_eq_true_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    cpiMetasResolveOk mem inv = true ↔
      cpiSignerSeedsValid mem inv = true ∧
      inv.metasLen ≤ 255 ∧ (inv.metasLen ≠ 0 → inv.metasPtr ≠ 0) ∧
      (inv.metasLen ≠ 0 →
        cpiMetaFlagsValid mem inv.metasPtr inv.metasLen.toNat = true ∧
        if inv.callerSlots.isEmpty then
          ∃ resolved,
            resolveCpiInfos mem inv = some resolved ∧
            ∀ (i : Nat) (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
              (hr : i < resolved.length),
              (!((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isWritable ||
                (cpiCallerPrivileges inv.callerSlotPrivileges mem (resolved[i]'hr)).2) = true ∧
              (!((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isSigner ||
                (cpiCallerPrivileges inv.callerSlotPrivileges mem (resolved[i]'hr)).1 ||
                cpiSignedBySeeds mem inv.callerProgramId (resolved[i]'hr).keyPtr inv.seedsPtr inv.seedsLen) = true
        else
          ∀ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat,
            match cpiCallerSlotLookup mem inv m.pubkeyPtr with
            | none => False
            | some cs =>
              (cs.isExecutable = true ∨
                (inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr)).isSome = true) ∧
              (!m.isWritable ||
                ((cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info).2 && !cs.isExecutable)) = true ∧
              (!m.isSigner || (cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info).1 ||
                cpiSignedBySeeds mem inv.callerProgramId m.pubkeyPtr inv.seedsPtr inv.seedsLen) = true) := by
  by_cases hSeed : cpiSignerSeedsValid mem inv = true
  · by_cases hMeta : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = true
    · have hFalse : cpiMetasResolveOk mem inv = false := by
        simp [cpiMetasResolveOk, cpiPrivilegesValid, hSeed, hMeta]
      rw [hFalse]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hMeta
      exact Iff.intro (fun h => Bool.noConfusion h) fun ⟨_, h3, h4, _⟩ => hMeta.elim
        (fun hGt => absurd (UInt64.not_lt.mpr h3) (by simpa [GT.gt] using hGt))
        (fun ⟨hNe, hZ⟩ => absurd hZ (h4 hNe))
    · have hMetaB := hMeta
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
        not_or, not_and] at hMetaB
      have hMetaOk : inv.metasLen ≤ 255 ∧ (inv.metasLen ≠ 0 → inv.metasPtr ≠ 0) :=
        ⟨UInt64.not_lt.mp (by simpa [GT.gt] using hMetaB.1), hMetaB.2⟩
      by_cases hZ : (inv.metasLen == 0) = true
      · have hTrue : cpiMetasResolveOk mem inv = true := by
          simp [cpiMetasResolveOk, cpiPrivilegesValid, hSeed, hMeta, hZ]
        rw [hTrue]
        have hZEq : inv.metasLen = 0 := beq_iff_eq.mp hZ
        exact ⟨fun _ => ⟨hSeed, hMetaOk.1, hMetaOk.2, fun hNe => absurd hZEq hNe⟩, fun _ => rfl⟩
      · have hNe0 : inv.metasLen ≠ 0 := fun hz => hZ (beq_iff_eq.mpr hz)
        by_cases hFlags : cpiMetaFlagsValid mem inv.metasPtr inv.metasLen.toNat = true
        · cases hEmp : inv.callerSlots.isEmpty
          · have hLhs : cpiMetasResolveOk mem inv =
                (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).all (fun m =>
                  match cpiCallerSlotLookup mem inv m.pubkeyPtr with
                  | none => false
                  | some cs =>
                    (cs.isExecutable ||
                      (inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr)).isSome) &&
                    (!m.isWritable ||
                      ((cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info).2 && !cs.isExecutable)) &&
                    (!m.isSigner || (cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info).1 ||
                      cpiSignedBySeeds mem inv.callerProgramId m.pubkeyPtr inv.seedsPtr inv.seedsLen)) := by
              simp [cpiMetasResolveOk, cpiPrivilegesValid, hSeed, hMeta, hZ, hFlags, hEmp]
              rfl
            rw [hLhs, metas_callerSlots_all_ok_iff]
            constructor
            · intro h
              refine ⟨hSeed, hMetaOk.1, hMetaOk.2, fun _ => ⟨hFlags, ?_⟩⟩
              simpa [hEmp] using h
            · rintro ⟨_, _, _, hRest⟩
              have hS := (hRest hNe0).2
              simpa [hEmp] using hS
          · have hLhs : cpiMetasResolveOk mem inv =
                (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).all (fun m =>
                  match inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
                  | none => false
                  | some info =>
                    (!m.isWritable || (cpiCallerPrivileges inv.callerSlotPrivileges mem info).2) &&
                    (!m.isSigner || (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 ||
                      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)) := by
              simp [cpiMetasResolveOk, cpiPrivilegesValid, hSeed, hMeta, hZ, hFlags, hEmp]
              rfl
            rw [hLhs, metas_all_ok_iff_resolve mem inv _ (List.isEmpty_iff.mp hEmp)]
            change (∃ resolved, resolveCpiInfos mem inv = some resolved ∧ _) ↔ _
            constructor
            · intro h
              refine ⟨hSeed, hMetaOk.1, hMetaOk.2, fun _ => ⟨hFlags, ?_⟩⟩
              simpa [hEmp] using h
            · rintro ⟨_, _, _, hRest⟩
              have hS := (hRest hNe0).2
              simpa [hEmp] using hS
        · have hFalse : cpiMetasResolveOk mem inv = false := by
            simp [cpiMetasResolveOk, cpiPrivilegesValid, hSeed, hMeta, hZ, hFlags]
          rw [hFalse]
          exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, hRest⟩ => absurd (hRest hNe0).1 hFlags⟩
  · have hFalse : cpiMetasResolveOk mem inv = false := by
      simp [cpiMetasResolveOk, cpiPrivilegesValid, hSeed]
    rw [hFalse]
    exact ⟨fun h => Bool.noConfusion h, fun ⟨hS, _⟩ => absurd hS hSeed⟩

theorem resolveCpiInfos_isSome_of_resolveOk (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hOk : cpiMetasResolveOk mem inv = true) :
    ∃ resolved, resolveCpiInfos mem inv = some resolved := by
  by_cases hZ : inv.metasLen = 0
  · exact ⟨[], by simp [resolveCpiInfos, hZ, decodeCpiMetas, resolveCpiMetaInfos]⟩
  · obtain ⟨_, _, _, hRest⟩ := (cpiMetasResolveOk_eq_true_iff mem inv).mp hOk
    have hBody := (hRest hZ).2
    cases hEmp : inv.callerSlots.isEmpty
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hBody
      cases hRes : resolveCpiInfos mem inv with
      | some resolved => exact ⟨resolved, rfl⟩
      | none =>
        exfalso
        obtain ⟨m, hm, hMissing⟩ := (metaInfos_none_iff mem inv _).mp hRes
        have hmProp := hBody m hm
        cases hLk : cpiCallerSlotLookup mem inv m.pubkeyPtr with
        | none =>
          rw [hLk] at hmProp
          exact hmProp
        | some cs =>
          rw [hLk] at hmProp
          rcases hmProp.1 with hEx | hSome
          · have hKeyEq := List.find?_some hLk
            have some_ : (inv.callerSlots.find? (fun cs =>
                cs.isExecutable && cs.key == memReadBytes mem m.pubkeyPtr 32)).isSome = true :=
              List.find?_isSome.mpr ⟨cs, List.mem_of_find?_eq_some hLk, by simp [hEx, hKeyEq]⟩
            unfold resolveCpiInfo at hMissing
            split at hMissing
            · cases hMissing
            · rw [Option.map_eq_none_iff] at hMissing
              rw [hMissing] at some_
              cases some_
          · obtain ⟨info, hFind⟩ := Option.isSome_iff_exists.mp hSome
            rw [resolveCpiInfo_of_find hFind] at hMissing
            cases hMissing
    · simp only [hEmp, ↓reduceIte] at hBody
      exact ⟨hBody.choose, hBody.choose_spec.1⟩

theorem cpiMetasResolveOk_of_subset_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hCallerPriv : inv₂.callerSlotPrivileges = inv₁.callerSlotPrivileges)
    (hCallerSlots : inv₂.callerSlots = inv₁.callerSlots)
    (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup) (hNd2 : (inv₂.infos.map (cpiInfoKey mem)).Nodup)
    (hSub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos) (hOk : cpiMetasResolveOk mem inv₁ = true) :
    cpiMetasResolveOk mem inv₂ = true := by
  obtain ⟨hSeed, hM1, hM2, hRest⟩ := (cpiMetasResolveOk_eq_true_iff mem inv₁).mp hOk
  refine (cpiMetasResolveOk_eq_true_iff mem inv₂).mpr ?_
  have hSeed2 : cpiSignerSeedsValid mem inv₂ = true := by
    simpa [cpiSignerSeedsValid, hSeedsLen, hSeedsPtr, hCaller] using hSeed
  refine ⟨hSeed2, ?_, ?_, fun hNe => ?_⟩
  · rw [hMetasLen]
    exact hM1
  · rw [hMetasLen, hMetasPtr]
    exact hM2
  rw [hMetasLen] at hNe
  obtain ⟨hFlags, hBody⟩ := hRest hNe
  refine ⟨?_, ?_⟩
  · rw [hMetasPtr, hMetasLen]
    exact hFlags
  cases hEmp : inv₁.callerSlots.isEmpty
  · have hEmp2 : inv₂.callerSlots.isEmpty = false := by rw [hCallerSlots, hEmp]
    simp only [hEmp, hEmp2, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
    intro m hm
    rw [hMetasPtr, hMetasLen] at hm
    have hm1 := hBody m hm
    have hLkEq : cpiCallerSlotLookup mem inv₂ m.pubkeyPtr = cpiCallerSlotLookup mem inv₁ m.pubkeyPtr := by
      simp [cpiCallerSlotLookup, hCallerSlots]
    rw [hLkEq]
    cases hLk : cpiCallerSlotLookup mem inv₁ m.pubkeyPtr with
    | none =>
      rw [hLk] at hm1
      exact False.elim hm1
    | some cs =>
      rw [hLk] at hm1
      refine ⟨?_, ?_, ?_⟩
      · rcases hm1.1 with hEx | hSome
        · exact Or.inl hEx
        · right
          obtain ⟨i1, hi1⟩ := Option.isSome_iff_exists.mp hSome
          have hMem1 := List.mem_of_find?_eq_some hi1
          have hPred1 := List.find?_some hi1
          have hMem2 := hSub i1 hMem1
          cases hF2 : inv₂.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
          | none =>
            exact absurd hPred1 (by simp [List.find?_eq_none.mp hF2 i1 hMem2])
          | some _ => rfl
      · simpa [hCallerPriv] using hm1.2.1
      · simpa [hCallerPriv, hCaller, hSeedsPtr, hSeedsLen] using hm1.2.2
  · have hEmp2 : inv₂.callerSlots.isEmpty = true := by rw [hCallerSlots, hEmp]
    have hNil1 : inv₁.callerSlots = [] := List.isEmpty_iff.mp hEmp
    have hNil2 : inv₂.callerSlots = [] := hCallerSlots.trans hNil1
    simp only [hEmp, hEmp2, ↓reduceIte] at hBody ⊢
    obtain ⟨resolved, hRes1, hPriv⟩ := hBody
    have hRes2 := resolveCpiInfos_eq_of_subset_unique mem inv₁ inv₂ resolved hMetasPtr hMetasLen
      hNd1 hNd2 hSub hCallerSlots
      (fun _ _ _ cs hcs => by
        simp [cpiExecSlotInfos, hNil1] at hcs)
      hRes1
    refine ⟨resolved, hRes2, fun i hm hr => ?_⟩
    have hm1 : i < (decodeCpiMetas mem inv₁.metasPtr inv₁.metasLen.toNat).length := by
      simpa [hMetasPtr, hMetasLen] using hm
    have hP := hPriv i hm1 hr
    simpa [hMetasPtr, hMetasLen, hCallerPriv, hCaller, hSeedsPtr, hSeedsLen] using hP

theorem cpiMetasResolveOk_of_perm_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hCallerPriv : inv₂.callerSlotPrivileges = inv₁.callerSlotPrivileges)
    (hCallerSlots : inv₂.callerSlots = inv₁.callerSlots)
    (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup) (hPerm : inv₁.infos.Perm inv₂.infos)
    (hOk : cpiMetasResolveOk mem inv₁ = true) :
    cpiMetasResolveOk mem inv₂ = true :=
  cpiMetasResolveOk_of_subset_unique mem inv₁ inv₂ hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller
    hCallerPriv hCallerSlots hNd1 ((hPerm.map _).nodup_iff.mp hNd1) (fun _ hx => hPerm.mem_iff.mp hx) hOk

/-! ===========================================================================
    SECTION 3: PRIVILEGE MERGING & DUPLICATE-META CANONICALIZATION
    =========================================================================== -/

/-- Effective Agave callee signer privilege for `info` across `inv`'s `SolAccountMeta` table. -/
def cpiMetaAllowsSign (mem : UInt64 → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo) : Bool :=
  if inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    let auth := (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 ||
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen
    auth && (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isSigner && memEq32 mem info.keyPtr m.pubkeyPtr)

theorem cpiCalleeIsSigner_implies_cpiMetaAllowsSign (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (idx : Nat) (info : CpiAccountInfo)
    (h : cpiCalleeIsSigner mem inv idx info = true) :
    cpiMetaAllowsSign mem inv info = true := by
  unfold cpiCalleeIsSigner at h; unfold cpiMetaAllowsSign
  by_cases hBad : (inv.metasLen == 0 || inv.metasPtr == 0) = true
  · simp [hBad] at h
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hGet : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => simp [hGet] at h
    | some m =>
      rw [hGet] at h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1.2, h.2⟩

/-- Two resolved accounts with one key are one account, but for where the key is read. -/
theorem resolveCpiInfos_same_key {mem : UInt64 → UInt8} {inv : CpiInvocation} {resolved : List CpiAccountInfo}
    (h : resolveCpiInfos mem inv = some resolved) {a b : CpiAccountInfo} (ha : a ∈ resolved) (hb : b ∈ resolved)
    (same : cpiInfoKey mem b = cpiInfoKey mem a) : { b with keyPtr := a.keyPtr } = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have count : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = resolved.length := by
    rw [decodeCpiMetas_length, ← resolveCpiInfos_length h]
  have one := resolveCpiInfos_getElem h (i := i) (by omega) hi
  have two := resolveCpiInfos_getElem h (i := j) (by omega) hj
  exact resolveCpiInfo_same_key
    ((resolveCpiInfo_key one).symm.trans (same.symm.trans (resolveCpiInfo_key two))) one two

private theorem memEq32_of_key {mem : UInt64 → UInt8} {a b : CpiAccountInfo} (same : cpiInfoKey mem b = cpiInfoKey mem a)
    (p : UInt64) : memEq32 mem b.keyPtr p = memEq32 mem a.keyPtr p := by
  have bytes : memReadBytes mem b.keyPtr 32 = memReadBytes mem a.keyPtr 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
    exact congrArg pubkeyToBytes same
  rw [memEq32_eq_readBytes, memEq32_eq_readBytes, bytes]

private theorem cpiSignedBySeeds_of_key {mem : UInt64 → UInt8} {programId : List UInt8}
    {seedsPtr seedsLen : UInt64} {a b : CpiAccountInfo} (same : cpiInfoKey mem b = cpiInfoKey mem a) :
    cpiSignedBySeeds mem programId b.keyPtr seedsPtr seedsLen =
      cpiSignedBySeeds mem programId a.keyPtr seedsPtr seedsLen := by
  have bytes : memReadBytes mem b.keyPtr 32 = memReadBytes mem a.keyPtr 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
    exact congrArg pubkeyToBytes same
  have loop : ∀ n p, cpiSignedBySeedsLoop mem programId b.keyPtr p n =
      cpiSignedBySeedsLoop mem programId a.keyPtr p n := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ k ih => intro p; simp only [cpiSignedBySeedsLoop, bytes, ih]
  unfold cpiSignedBySeeds
  rw [loop]

/-- What the metas allow an account does not depend on where its key is read. -/
theorem cpiMetaAllowsWrite_same_key {mem : UInt64 → UInt8} {inv : CpiInvocation} {a b : CpiAccountInfo}
    (eq : { b with keyPtr := a.keyPtr } = a) (same : cpiInfoKey mem b = cpiInfoKey mem a) :
    cpiMetaAllowsWrite mem inv b = cpiMetaAllowsWrite mem inv a := by
  have keys := memEq32_of_key same
  have rights : cpiCallerPrivileges inv.callerSlotPrivileges mem b =
      cpiCallerPrivileges inv.callerSlotPrivileges mem a := by
    rw [← eq]
    rfl
  unfold cpiMetaAllowsWrite
  simp only [rights, keys]

theorem cpiMetaAllowsSign_same_key {mem : UInt64 → UInt8} {inv : CpiInvocation} {a b : CpiAccountInfo}
    (eq : { b with keyPtr := a.keyPtr } = a) (same : cpiInfoKey mem b = cpiInfoKey mem a) :
    cpiMetaAllowsSign mem inv b = cpiMetaAllowsSign mem inv a := by
  have keys := memEq32_of_key same
  have rights : cpiCallerPrivileges inv.callerSlotPrivileges mem b =
      cpiCallerPrivileges inv.callerSlotPrivileges mem a := by
    rw [← eq]
    rfl
  have seeds := cpiSignedBySeeds_of_key (mem := mem) (programId := inv.callerProgramId)
    (seedsPtr := inv.seedsPtr) (seedsLen := inv.seedsLen) same
  unfold cpiMetaAllowsSign
  simp only [rights, keys, seeds]

/-- Build the non-duplicate sBPF v1 `SerializedAccSpec` for one canonical resolved CPI `info`. -/
def cpiCalleeAccSpec (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) : SerializedAccSpec :=
  { isDup := false, dupIdx := ABI.nonDupMarker,
    isSigner := if cpiMetaAllowsSign mem inv info then 1 else 0,
    isWritable := if cpiMetaAllowsWrite mem inv info then 1 else 0,
    -- The executable flag belongs to the caller's serialized account header.
    isExecutable :=
      let slot := info.lamportsPtr - ABI.accLamportsOffset
      if slot ≥ ACC_MEM_LO + 8 && mem slot == ABI.nonDupMarker &&
          info.ownerPtr == slot + ABI.accOwnerOffset &&
          info.dataPtr == AccountView.dataPtr slot then
        if mem (slot + ABI.accIsExecutableOffset) == 0 then 0 else 1
      else 0,
    key := memReadPubkey mem info.keyPtr, owner := memReadPubkey mem info.ownerPtr,
    lamports := memReadU64 mem info.lamportsPtr, dataLen := info.dataLen }

/-- The callee's header of an account does not depend on where its key is read. -/
theorem cpiCalleeAccSpec_same_key {mem : UInt64 → UInt8} {inv : CpiInvocation} {a b : CpiAccountInfo}
    (eq : { b with keyPtr := a.keyPtr } = a) (same : cpiInfoKey mem b = cpiInfoKey mem a) :
    cpiCalleeAccSpec mem inv b = cpiCalleeAccSpec mem inv a := by
  have owner : b.ownerPtr = a.ownerPtr := by
    have h := congrArg CpiAccountInfo.ownerPtr eq
    exact h
  have lamports : b.lamportsPtr = a.lamportsPtr := by
    have h := congrArg CpiAccountInfo.lamportsPtr eq
    exact h
  have data : b.dataPtr = a.dataPtr := by
    have h := congrArg CpiAccountInfo.dataPtr eq
    exact h
  have size : b.dataLen = a.dataLen := by
    have h := congrArg CpiAccountInfo.dataLen eq
    exact h
  have key : memReadPubkey mem b.keyPtr = memReadPubkey mem a.keyPtr := same
  unfold cpiCalleeAccSpec
  simp only [cpiMetaAllowsSign_same_key eq same, cpiMetaAllowsWrite_same_key eq same, owner, lamports,
    data, size, key]

/-- Build `SerializedAccSpec`s over resolved CPI accounts with 8-byte duplicate aliases. -/
def cpiCalleeAccSpecsAux (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (seenRev : List Pubkey) : List CpiAccountInfo → List SerializedAccSpec
  | [] => []
  | info :: rest =>
    let k := cpiInfoKey mem info
    let spec : SerializedAccSpec :=
      match findKeyIdx k seenRev.reverse with
      | some j => { isDup := true, dupIdx := UInt8.ofNat j, key := k }
      | none   => cpiCalleeAccSpec mem inv info
    spec :: cpiCalleeAccSpecsAux mem inv (k :: seenRev) rest

def cpiCalleeAccSpecsOf (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) : List SerializedAccSpec :=
  cpiCalleeAccSpecsAux mem inv [] resolved

/-- Full list of marshaled callee `SerializedAccSpec`s for `(mem, inv)`. -/
def cpiCalleeAccSpecs (mem : UInt64 → UInt8) (inv : CpiInvocation) : List SerializedAccSpec :=
  match resolveCpiInfos mem inv with
  | none => []
  | some resolved => cpiCalleeAccSpecsOf mem inv resolved

theorem cpiCalleeAccSpecsAux_length (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (seenRev : List Pubkey) (infos : List CpiAccountInfo) :
    (cpiCalleeAccSpecsAux mem inv seenRev infos).length = infos.length := by
  induction infos generalizing seenRev with | nil => rfl | cons _ _ ih => simp [cpiCalleeAccSpecsAux, ih]

theorem cpiCalleeAccSpecsOf_length (mem : UInt64 → UInt8) (inv : CpiInvocation) (resolved : List CpiAccountInfo) :
    (cpiCalleeAccSpecsOf mem inv resolved).length = resolved.length := cpiCalleeAccSpecsAux_length mem inv [] resolved

theorem cpiCalleeAccSpecs_length {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved) :
    (cpiCalleeAccSpecs mem inv).length = resolved.length := by simp [cpiCalleeAccSpecs, h, cpiCalleeAccSpecsOf_length]

theorem findKeyIdx_eq_some_of_first (k : Pubkey) :
    ∀ (xs : List Pubkey) (i : Nat) (hi : i < xs.length),
      xs[i]'hi = k → (∀ (t : Nat) (ht : t < i), xs[t]'(by omega) ≠ k) → findKeyIdx k xs = some i := by
  intro xs; induction xs with
  | nil => intro i hi; simp at hi
  | cons x rest ih =>
    intro i hi hxi hfirst; cases i with
    | zero => simp only [List.getElem_cons_zero] at hxi; simp [findKeyIdx, hxi]
    | succ i' =>
      have hbf : (x == k) = false := beq_false_of_ne (hfirst 0 (Nat.zero_lt_succ i'))
      simp [findKeyIdx, hbf, ih i' (Nat.lt_of_succ_lt_succ hi) hxi (fun t ht => hfirst (t + 1) (Nat.succ_lt_succ ht))]

theorem findKeyIdx_eq_none_of_forall_ne (k : Pubkey) :
    ∀ (xs : List Pubkey), (∀ x ∈ xs, x ≠ k) → findKeyIdx k xs = none := by
  intro xs hne; induction xs with
  | nil => rfl
  | cons x rest ih => simp [findKeyIdx, beq_false_of_ne (hne x List.mem_cons_self), ih (fun y hy => hne y (List.mem_cons_of_mem x hy))]

theorem cpiCalleeAccSpecsAux_getElem (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ (seenRev : List Pubkey) (infos : List CpiAccountInfo) (k : Nat) (hk : k < infos.length),
      (cpiCalleeAccSpecsAux mem inv seenRev infos)[k]'(by rw [cpiCalleeAccSpecsAux_length]; exact hk) =
        let info := infos[k]'hk
        let prefixKeys := seenRev.reverse ++ List.take k (infos.map (cpiInfoKey mem))
        match findKeyIdx (cpiInfoKey mem info) prefixKeys with
        | some j => { isDup := true, dupIdx := UInt8.ofNat j, key := cpiInfoKey mem info }
        | none   => cpiCalleeAccSpec mem inv info := by
  intro seenRev infos; induction infos generalizing seenRev with
  | nil => intro k hk; simp at hk
  | cons info0 rest ih =>
    intro k hk; cases k with
    | zero => simp [cpiCalleeAccSpecsAux]
    | succ k' =>
      have hPref : (cpiInfoKey mem info0 :: seenRev).reverse ++ List.take k' (rest.map (cpiInfoKey mem)) =
          seenRev.reverse ++ List.take (k' + 1) ((info0 :: rest).map (cpiInfoKey mem)) := by simp [List.append_assoc]
      simpa [cpiCalleeAccSpecsAux, hPref] using ih (cpiInfoKey mem info0 :: seenRev) k' (Nat.lt_of_succ_lt_succ hk)

theorem cpiCalleeAccSpecsOf_getElem (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) {k : Nat} (hk : k < resolved.length) :
    (cpiCalleeAccSpecsOf mem inv resolved)[k]'(by rw [cpiCalleeAccSpecsOf_length]; exact hk) =
      match findKeyIdx (cpiInfoKey mem (resolved[k]'hk)) (List.take k (resolved.map (cpiInfoKey mem))) with
      | some j => { isDup := true, dupIdx := UInt8.ofNat j, key := cpiInfoKey mem (resolved[k]'hk) }
      | none   => cpiCalleeAccSpec mem inv (resolved[k]'hk) :=
  cpiCalleeAccSpecsAux_getElem mem inv [] resolved k hk

theorem cpiCalleeAccSpecsOf_dupIdx_ne_marker (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) (hLen : resolved.length ≤ 255)
    {k : Nat} (hk : k < (cpiCalleeAccSpecsOf mem inv resolved).length)
    (hDup : ((cpiCalleeAccSpecsOf mem inv resolved)[k]'hk).isDup = true) :
    ((cpiCalleeAccSpecsOf mem inv resolved)[k]'hk).dupIdx ≠ ABI.nonDupMarker := by
  have hkr : k < resolved.length := by simpa [cpiCalleeAccSpecsOf_length] using hk
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hkr] at hDup ⊢
  cases hf : findKeyIdx (cpiInfoKey mem (resolved[k]'hkr)) (List.take k (resolved.map (cpiInfoKey mem))) with
  | none => rw [hf] at hDup; cases hDup
  | some j =>
    have hj := findKeyIdx_lt hf
    have hlt255 : j < 255 := by simp only [List.length_take, List.length_map] at hj; omega
    intro heq
    have ht := congrArg UInt8.toNat heq
    have h255 : ABI.nonDupMarker.toNat = 255 := rfl
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h255] at ht; omega

theorem cpiCalleeAccSpecsOf_nonDup_eq (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) {k : Nat} (hk : k < resolved.length)
    (hNonDup : ((cpiCalleeAccSpecsOf mem inv resolved)[k]'(by
      rw [cpiCalleeAccSpecsOf_length]; exact hk)).isDup = false) :
    (cpiCalleeAccSpecsOf mem inv resolved)[k]'(by rw [cpiCalleeAccSpecsOf_length]; exact hk) =
      cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hk] at hNonDup ⊢
  cases hf : findKeyIdx (cpiInfoKey mem (resolved[k]'hk)) (List.take k (resolved.map (cpiInfoKey mem))) with
  | none => rfl
  | some j => rw [hf] at hNonDup; cases hNonDup

theorem cpiCalleeAccSpecsOf_eq_map_of_nodup (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) (hNd : (resolved.map (cpiInfoKey mem)).Nodup) :
    cpiCalleeAccSpecsOf mem inv resolved = resolved.map (cpiCalleeAccSpec mem inv) := by
  have hAux : ∀ (seenRev : List Pubkey) (infos : List CpiAccountInfo),
      (infos.map (cpiInfoKey mem)).Nodup → (∀ a ∈ infos, cpiInfoKey mem a ∉ seenRev.reverse) →
      cpiCalleeAccSpecsAux mem inv seenRev infos = infos.map (cpiCalleeAccSpec mem inv) := by
    intro seenRev infos hNdI hDisj
    induction infos generalizing seenRev with
    | nil => rfl
    | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hNdI
      have hNone : findKeyIdx (cpiInfoKey mem a) seenRev.reverse = none :=
        findKeyIdx_eq_none_of_forall_ne _ _ fun x hx heq => hDisj a List.mem_cons_self (heq ▸ hx)
      have hTail : ∀ b ∈ rest, cpiInfoKey mem b ∉ (cpiInfoKey mem a :: seenRev).reverse := by
        intro b hb hmem
        simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hDisj b (List.mem_cons_of_mem a hb) h
        · exact hNdI.1 (h ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
      simp [cpiCalleeAccSpecsAux, hNone, ih (cpiInfoKey mem a :: seenRev) hNdI.2 hTail]
  exact hAux [] resolved hNd (fun _ _ h => by cases h)

theorem cpiCalleeAccSpecs_keys_eq {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved) :
    (cpiCalleeAccSpecs mem inv).map (·.key) =
      (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) := by
  rw [← resolveCpiInfos_keys_eq hRes]
  unfold cpiCalleeAccSpecs; rw [hRes]
  apply List.ext_getElem (by simp [cpiCalleeAccSpecsOf_length])
  intro k hk1 _
  have hkr : k < resolved.length := by simpa [cpiCalleeAccSpecsOf_length] using hk1
  simp only [List.getElem_map]
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hkr]
  cases findKeyIdx (cpiInfoKey mem (resolved[k]'hkr)) (List.take k (resolved.map (cpiInfoKey mem))) <;> rfl

/-- What the runtime recorded of `acc` at serialization agrees with its memory now: the record at its lamports
holds its key, and its length word is at most 10 KiB over the recorded length (`InvalidRealloc`). A state that records
no accounts asks nothing. -/
def CallerRecorded (s : SvmState) (acc : AccountView) : Prop :=
  match cpiSlotAt s.callerSlots (acc + ABI.accLamportsOffset) with
  | some cs => cs.key = memReadBytes s.mem acc.keyPtr 32 ∧
      (s.readU64 (acc + ABI.accDataLenOffset)).toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat
  | none => s.callerSlots = []

theorem CallerRecorded.length {s : SvmState} {acc : AccountView} (h : CallerRecorded s acc) {cs : CpiCallerSlot}
    (found : cpiSlotAt s.callerSlots (acc + ABI.accLamportsOffset) = some cs) :
    (s.readU64 (acc + ABI.accDataLenOffset)).toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
  unfold CallerRecorded at h
  rw [found] at h
  exact h.2

/-- A state with the same record, key bytes and length word keeps the agreement. -/
theorem CallerRecorded.of_eq {s t : SvmState} {acc : AccountView} (h : CallerRecorded s acc)
    (slots : t.callerSlots = s.callerSlots)
    (keys : memReadBytes t.mem acc.keyPtr 32 = memReadBytes s.mem acc.keyPtr 32)
    (len : t.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset)) :
    CallerRecorded t acc := by
  unfold CallerRecorded at h ⊢
  rw [slots, keys, len]
  exact h

/-- A state with the same record and the same 88 header bytes of `acc` keeps the agreement. -/
theorem CallerRecorded.of_header {s t : SvmState} {acc : AccountView} (h : CallerRecorded s acc)
    (slots : t.callerSlots = s.callerSlots) (fits : acc.toNat + 88 ≤ 2 ^ 64)
    (same : ∀ x : UInt64, acc.toNat ≤ x.toNat → x.toNat < acc.toNat + 88 → t.mem x = s.mem x) :
    CallerRecorded t acc := by
  have h8 : (ABI.accKeyOffset : UInt64).toNat = 8 := rfl
  have h80 : (ABI.accDataLenOffset : UInt64).toNat = 80 := rfl
  have keyAt : (AccountView.keyPtr acc).toNat = acc.toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have lenAt : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by rw [h80]; omega), h80]
  refine h.of_eq slots ?_ ?_
  · rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
    exact congrArg pubkeyToBytes (readPubkey_eq_of_memEqRange (s1 := t) (s2 := s) (by rw [keyAt]; omega)
      fun x hx => by
        unfold inSpan at hx
        rw [keyAt, show (32 : UInt64).toNat = 32 from rfl] at hx
        exact same x (by omega) (by omega))
  · exact readU64_eq_of_memEqRange (s1 := t) (s2 := s) (by rw [lenAt]; omega) fun x hx => by
      unfold inSpan at hx
      rw [lenAt, show (8 : UInt64).toNat = 8 from rfl] at hx
      exact same x (by omega) (by omega)

/-- Every account of a serialized input agrees with the record. -/
theorem callerRecorded_of_table {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (table : s.callerSlots = callerSlotsOfSpecs input specs)
    {k : Nat} (hk : k < specs.length) (nd : (specs[k]'hk).isDup = false) :
    CallerRecorded s (accPtr input specs k) := by
  unfold CallerRecorded
  rw [table, hv.cpiSlotAt_accPtr hk nd]
  have slot := hv.slotsValid k hk
  unfold ValidAccSlot at slot
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at slot
  obtain ⟨-, -, -, -, key, -, -, len, -⟩ := slot
  refine ⟨?_, ?_⟩
  · rw [memReadBytes_32_eq_pubkeyToBytes_mem]
    exact (congrArg pubkeyToBytes key).symm
  · rw [len]
    exact Nat.le_add_right _ _

end LeanSVM.Verify
