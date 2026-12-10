/-
  Examples.PqKeyRegistry.Spec
  The key tree, key set and spend check of PROTOCOL.md v1 over byte lists, and the binding theorem:
  a spend the check accepts against an honestly registered root carries the committed key, or it
  exhibits two different inputs with the same hash. Everything here is generic in the hash function
  `H`; `Proofs.lean` shows the program computes `check Sha256.hash`.
-/
import Examples.PqKeyRegistry

open LeanSVM

namespace Examples.PqKeyRegistry.Spec

abbrev Bytes := List UInt8

/-! ### Encodings -/

/-- `tag(s) = len(s):u8 ‖ s` for an ASCII tag. -/
def tag (s : String) : Bytes := UInt8.ofNat s.length :: s.toList.map (fun c => UInt8.ofNat c.toNat)

def leafTag : Bytes := tag "solana-pq-key-registry/v1/leaf"
def nodeTag : Bytes := tag "solana-pq-key-registry/v1/node"
def rootTag : Bytes := tag "solana-pq-key-registry/v1/root"

/-- `x:u16`, little-endian. -/
def u16le (x : UInt16) : Bytes := [x.toUInt8, (x >>> 8).toUInt8]

/-- A `u16` from its two little-endian bytes. -/
def le16 (lo hi : UInt8) : UInt16 := lo.toUInt16 ||| (hi.toUInt16 <<< 8)

/-- The eight little-endian bytes of a word. -/
def u64le (w : UInt64) : Bytes :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

/-- The program's tag words spell the three tags: `TAG_LEN` bytes, little-endian. -/
theorem tag_words_encode :
    leafTag = u64le TAG_W0 ++ u64le TAG_W1 ++ u64le TAG_W2 ++ (u64le TAG_W3_LEAF).take 7 ∧
    nodeTag = u64le TAG_W0 ++ u64le TAG_W1 ++ u64le TAG_W2 ++ (u64le TAG_W3_NODE).take 7 ∧
    rootTag = u64le TAG_W0 ++ u64le TAG_W1 ++ u64le TAG_W2 ++ (u64le TAG_W3_ROOT).take 7 ∧
    leafTag.length = TAG_LEN.toNat := by
  decide

/-! ### Key tree -/

section Tree
variable (H : Bytes → Bytes)

/-- `leaf = H(tag(leaf) ‖ scheme_id:u16 ‖ key_index:u16 ‖ H(pk))`, given `H(pk)`. -/
def leafHash (scheme keyIndex : UInt16) (pkHash : Bytes) : Bytes :=
  H (leafTag ++ u16le scheme ++ u16le keyIndex ++ pkHash)

/-- `node = H(tag(node) ‖ left ‖ right)`. -/
def nodeHash (left right : Bytes) : Bytes := H (nodeTag ++ left ++ right)

/-- `root = H(tag(root) ‖ wallet ‖ key_set ‖ tree_root)`, the value registered on chain. -/
def registeredRoot (wallet keySet treeRoot : Bytes) : Bytes := H (rootTag ++ wallet ++ keySet ++ treeRoot)

/-- The tree root a node and its siblings lead to: bit `k` of `idx` set means the node at level `k`
    is a right child, so its sibling is on the left. -/
def treeRootFromProof : Bytes → Nat → List Bytes → Bytes
  | node, _, [] => node
  | node, idx, sib :: rest =>
    treeRootFromProof (if idx % 2 = 1 then nodeHash H sib node else nodeHash H node sib) (idx / 2) rest

/-- Node `j` of level `l` in the tree over `leaf` (level 0 holds the leaves). -/
def nodeAt (leaf : Nat → Bytes) : Nat → Nat → Bytes
  | 0, j => leaf j
  | l + 1, j => nodeHash H (nodeAt leaf l (2 * j)) (nodeAt leaf l (2 * j + 1))

end Tree

/-! ### Key sets -/

/-- The entries `scheme_id:u16 ‖ count:u8` of a key set body. -/
def entriesOf : Bytes → List (UInt16 × UInt8)
  | lo :: hi :: c :: rest => (le16 lo hi, c) :: entriesOf rest
  | _ => []

/-- Upstream `EncodedKeySet::parse` over the entries after `prev`, with `total` keys before them:
    v1 scheme IDs in strictly increasing order, non-zero counts, at most 32 keys in all. -/
def entriesOk : List (UInt16 × UInt8) → UInt16 → Nat → Bool
  | [], _, _ => true
  | (sid, c) :: es, prev, total =>
    (pkLen sid != 0 && prev < sid && c != 0 && total + c.toNat ≤ 32) && entriesOk es sid (total + c.toNat)

/-- Upstream `EncodedKeySet::leaf_index`: the first entry of `scheme` decides, and `offset` keys come
    before the entries. -/
def leafIndex (scheme keyIndex : UInt16) : List (UInt16 × UInt8) → Nat → Option Nat
  | [], _ => none
  | (sid, c) :: es, offset =>
    if sid = scheme then (if keyIndex.toNat < c.toNat then some (offset + keyIndex.toNat) else none)
    else leafIndex scheme keyIndex es (offset + c.toNat)

/-- `(scheme_id, key_index)` of every key the entries commit to, in leaf order. -/
def committed : List (UInt16 × UInt8) → List (UInt16 × UInt16)
  | [] => []
  | (sid, c) :: es => (List.range c.toNat).map (fun k => (sid, UInt16.ofNat k)) ++ committed es

/-! ### The check -/

/-- The spend check of PROTOCOL.md v1 ("After the restart") without the signature, over the values
    the program reads, with the program's error codes in the program's order: the registry account
    (owner, size, version), the instruction size, the scheme, the key set (canonical, lists the key),
    and the root rebuilt from the key and the proof. `keySet = n ‖ entries`. -/
def check (H : Bytes → Bytes) (ownerOk : Bool) (dataLen : UInt64) (version : UInt8) (ixLen : UInt64)
    (scheme keyIndex : UInt16) (n : UInt8) (keySet : Bytes) (proof : List Bytes)
    (pk wallet root : Bytes) : Except UInt64 Unit :=
  if !ownerOk then .error Err.illegalOwner
  else if dataLen ≠ ACCOUNT_LEN then .error Err.invalidAccountData
  else if version ≠ ACCOUNT_VERSION then .error Err.invalidAccountData
  else if ixLen.toNat < 5 then .error Err.invalidInstructionData
  else if pkLen scheme = 0 then .error ERR_SCHEME_NOT_ACCEPTED
  else if ixLen.toNat ≠ 4 + (1 + 3 * n.toNat) + 160 + (pkLen scheme).toNat then
    .error Err.invalidInstructionData
  else if n = 0 then .error ERR_BAD_KEY_SET
  else if !entriesOk (entriesOf keySet.tail) 0 0 then .error ERR_BAD_KEY_SET
  else match leafIndex scheme keyIndex (entriesOf keySet.tail) 0 with
    | none => .error ERR_KEY_NOT_LISTED
    | some i =>
      if registeredRoot H wallet keySet
          (treeRootFromProof H (leafHash H scheme keyIndex (H pk)) i proof) = root then .ok ()
      else .error ERR_ROOT_MISMATCH

/-! ### An honest registration -/

/-- Leaf `i` of the tree a wallet registers for `keySet`, with `pkOf` its public keys: the committed
    keys from leaf 0 in key-set order, then empty leaves `[0; 32]`. -/
def honestLeaf (H : Bytes → Bytes) (keySet : Bytes) (pkOf : UInt16 × UInt16 → Bytes) (i : Nat) : Bytes :=
  match (committed (entriesOf keySet.tail))[i]? with
  | some (sid, k) => leafHash H sid k (H (pkOf (sid, k)))
  | none => List.replicate 32 0

/-- The root a wallet registers: its 5-level tree root bound to the wallet and the key set. -/
def honestRoot (H : Bytes → Bytes) (wallet keySet : Bytes) (pkOf : UInt16 × UInt16 → Bytes) : Bytes :=
  registeredRoot H wallet keySet (nodeAt H (honestLeaf H keySet pkOf) 5 0)

/-- Two different inputs with the same hash. -/
def Collision (H : Bytes → Bytes) : Prop := ∃ x y, x ≠ y ∧ H x = H y

/-! ### Key set lemmas -/

theorem leafIndex_committed {scheme keyIndex : UInt16} :
    ∀ (es : List (UInt16 × UInt8)) (offset j : Nat), leafIndex scheme keyIndex es offset = some j →
      offset ≤ j ∧ (committed es)[j - offset]? = some (scheme, keyIndex)
  | [], _, _, h => by simp [leafIndex] at h
  | (sid, c) :: es, offset, j, h => by
    unfold leafIndex at h
    by_cases hs : sid = scheme
    · subst hs
      by_cases hk : keyIndex.toNat < c.toNat
      · simp only [hk, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨Nat.le_add_right _ _, ?_⟩
        rw [Nat.add_sub_cancel_left, committed, List.getElem?_append_left (by simpa using hk)]
        simp [hk]
      · simp [hk] at h
    · simp only [hs, ite_false] at h
      obtain ⟨hle, hj⟩ := leafIndex_committed es (offset + c.toNat) j h
      refine ⟨by omega, ?_⟩
      have hidx : j - offset = c.toNat + (j - (offset + c.toNat)) := by omega
      rw [committed, hidx, List.getElem?_append_right (by simp)]
      simpa using hj

theorem leafIndex_lt {scheme keyIndex : UInt16} :
    ∀ (es : List (UInt16 × UInt8)) (prev : UInt16) (total i : Nat), entriesOk es prev total = true →
      leafIndex scheme keyIndex es total = some i → i < 32
  | [], _, _, _, _, h => by simp [leafIndex] at h
  | (sid, c) :: es, prev, total, i, hok, h => by
    simp only [entriesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, hle⟩, hrest⟩ := hok
    unfold leafIndex at h
    by_cases hs : sid = scheme
    · subst hs
      by_cases hk : keyIndex.toNat < c.toNat
      · simp only [hk, ite_true, Option.some.injEq] at h; omega
      · simp [hk] at h
    · simp only [hs, ite_false] at h
      exact leafIndex_lt es sid (total + c.toNat) i hrest h

/-! ### Binding -/

section Binding
variable {H : Bytes → Bytes}

/-- One equation `H x = H y` either has equal inputs or is a collision. -/
theorem eq_or_collision {x y : Bytes} (h : H x = H y) : x = y ∨ Collision H := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr ⟨x, y, hxy, h⟩

theorem collision_or_eq {x y : Bytes} (h : H x = H y) : Collision H ∨ x = y :=
  (eq_or_collision h).symm

theorem treeRootFromProof_length (hlen : ∀ x, (H x).length = 32) :
    ∀ (proof : List Bytes) (node : Bytes) (j : Nat), node.length = 32 →
      (treeRootFromProof H node j proof).length = 32
  | [], _, _, h => h
  | _ :: rest, _, _, _ => by
    simp only [treeRootFromProof]
    exact treeRootFromProof_length hlen rest _ _ (by split <;> exact hlen _)

/-- The Merkle step: a 32-byte node at position `j` of level `l` whose climb through `proof` reaches
    the tree's node above is the tree's node at `(l, j)`, or there is a collision. -/
theorem climb_binding (hlen : ∀ x, (H x).length = 32) (leaf : Nat → Bytes)
    (hleaf : ∀ i, (leaf i).length = 32) :
    ∀ (proof : List Bytes) (node : Bytes) (l j : Nat), node.length = 32 →
      treeRootFromProof H node j proof = nodeAt H leaf (l + proof.length) (j / 2 ^ proof.length) →
      node = nodeAt H leaf l j ∨ Collision H := by
  have hnode : ∀ l j, (nodeAt H leaf l j).length = 32 := by
    intro l j; cases l with
    | zero => exact hleaf j
    | succ l => exact hlen _
  intro proof
  induction proof with
  | nil => intro node l j _ h; left; simpa [treeRootFromProof] using h
  | cons sib rest ih =>
    intro node l j hn h
    have hdiv : j / 2 ^ (rest.length + 1) = j / 2 / 2 ^ rest.length := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    have hl : l + (rest.length + 1) = l + 1 + rest.length := by omega
    simp only [treeRootFromProof, List.length_cons, hdiv, hl] at h
    have hlen' : (if j % 2 = 1 then nodeHash H sib node else nodeHash H node sib).length = 32 := by
      split <;> exact hlen _
    rcases ih _ (l + 1) (j / 2) hlen' h with heq | hc
    · rw [nodeAt] at heq
      by_cases hodd : j % 2 = 1
      · simp only [hodd, ↓reduceIte] at heq
        unfold nodeHash at heq
        rcases eq_or_collision heq with hin | hc
        · have hj : 2 * (j / 2) + 1 = j := by omega
          rw [hj] at hin
          exact Or.inl (List.append_inj' hin (by rw [hn, hnode])).2
        · exact Or.inr hc
      · simp only [hodd, ↓reduceIte] at heq
        unfold nodeHash at heq
        rcases eq_or_collision heq with hin | hc
        · have hj : 2 * (j / 2) = j := by omega
          rw [hj] at hin
          rw [List.append_assoc, List.append_assoc] at hin
          exact Or.inl (List.append_inj (List.append_cancel_left hin) (by rw [hn, hnode])).1
        · exact Or.inr hc
    · exact Or.inr hc

/-- **Binding.** If the check accepts a spend against the root a wallet registered for `keySet₀`
    with public keys `pkOf`, the spend uses that key set, a key it commits to, and that key's public
    key, or it exhibits a collision of `H`. With `H = Sha256.hash`, accepting any other key means
    two different inputs with the same SHA-256 digest. -/
theorem binding (hlen : ∀ x, (H x).length = 32) {ownerOk : Bool} {dataLen ixLen : UInt64}
    {version n : UInt8} {scheme keyIndex : UInt16} {keySet keySet₀ pk wallet : Bytes}
    {proof : List Bytes} {pkOf : UInt16 × UInt16 → Bytes} (hproof : proof.length = 5)
    (h : check H ownerOk dataLen version ixLen scheme keyIndex n keySet proof pk wallet
      (honestRoot H wallet keySet₀ pkOf) = .ok ()) :
    (keySet = keySet₀ ∧ (scheme, keyIndex) ∈ committed (entriesOf keySet₀.tail) ∧
      pk = pkOf (scheme, keyIndex)) ∨ Collision H := by
  unfold check at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hok
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hok
  split at h
  · cases h
  rename_i i hidx
  split at h
  rotate_left
  · cases h
  rename_i hroot
  have hi32 : i < 32 := leafIndex_lt _ 0 0 i (by simpa using hok) hidx
  have hleaf : ∀ i, (honestLeaf H keySet₀ pkOf i).length = 32 := by
    intro i; unfold honestLeaf; split
    · exact hlen _
    · simp
  unfold honestRoot registeredRoot at hroot
  rcases collision_or_eq hroot with hc | hin
  · exact Or.inr hc
  have hL : (leafHash H scheme keyIndex (H pk)).length = 32 := hlen _
  have hT : (treeRootFromProof H (leafHash H scheme keyIndex (H pk)) i proof).length =
      (nodeAt H (honestLeaf H keySet₀ pkOf) 5 0).length := by
    rw [treeRootFromProof_length hlen proof _ i hL]; exact (hlen _).symm
  obtain ⟨hpre, htree⟩ := List.append_inj' hin hT
  have hks : keySet = keySet₀ := List.append_cancel_left hpre
  subst hks
  have hclimb : treeRootFromProof H (leafHash H scheme keyIndex (H pk)) i proof =
      nodeAt H (honestLeaf H keySet pkOf) (0 + proof.length) (i / 2 ^ proof.length) := by
    rw [hproof, Nat.div_eq_of_lt (by simpa using hi32)]; exact htree
  rcases climb_binding hlen _ hleaf proof _ 0 i hL hclimb with hl | hc
  rotate_left
  · exact Or.inr hc
  obtain ⟨_, hcom⟩ := leafIndex_committed _ 0 i hidx
  rw [Nat.sub_zero] at hcom
  simp only [nodeAt, honestLeaf, hcom, leafHash] at hl
  rcases collision_or_eq hl with hc | hin
  · exact Or.inr hc
  have hpk : H pk = H (pkOf (scheme, keyIndex)) := (List.append_inj' hin (by rw [hlen, hlen])).2
  rcases eq_or_collision hpk with hpk | hc
  · exact Or.inl ⟨rfl, List.mem_of_getElem? hcom, hpk⟩
  · exact Or.inr hc

end Binding

end Examples.PqKeyRegistry.Spec
