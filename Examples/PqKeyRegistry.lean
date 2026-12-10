/-
  Examples.PqKeyRegistry
  The root check of Anza's post-quantum key registry
  (`solana-program/pq-key-registry`, `docs/PROTOCOL.md` v1, "After the restart"): given a wallet's
  registry account and a spend's `(scheme_id, key_index, key_set, proof, pk)`, accept only a key
  that the registered root commits to.

  1. The scheme is a v1 scheme ID and `pk` has that scheme's length.
  2. The key set is canonical and lists `(scheme_id, key_index)`; its position gives the leaf index.
  3. `leaf = H(tag(leaf) ‖ scheme_id ‖ key_index ‖ H(pk))`, five `node = H(tag(node) ‖ left ‖ right)`
     steps up the proof give `tree_root`, and `H(tag(root) ‖ wallet ‖ key_set ‖ tree_root)` must
     equal the root stored in the account. All eight hashes are `sol_sha256` syscalls.

  Verifying the post-quantum signature with `pk` is not part of this program: the spec fixes
  signature formats only once the patched runtime is specified.

  Domain tags use `solana-pq-key-registry/v1/…`, as in pq-key-registry PR #2 (the implementation,
  whose vectors the tests use). The spec merged on main says `pq-key-registry/v1/…`; switching is
  `TAG_LEN` and the four tag words, which `tag_words_encode` pins to the strings.

  Accounts:
    0. `[]` Registry account: owned by this program, 114 bytes, `account_version = 1`
       (`account_version u8 ‖ bump u8 ‖ wallet [32] ‖ root [32] ‖ lock_nonce [16] ‖ lock [32]`).

  Instruction data (integers little-endian, as in the spec):
    `scheme_id:u16 ‖ key_index:u16 ‖ key_set ‖ proof:[5 × 32] ‖ pk:[pk_len(scheme_id)]`
    `key_set = n:u8 ‖ n × (scheme_id:u16 ‖ count:u8)`
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM

namespace Examples.PqKeyRegistry

/-! ### Layout and errors -/

abbrev ACCOUNT_LEN : UInt64 := 114
abbrev ACCOUNT_VERSION : UInt8 := 1
abbrev WALLET_OFF : UInt64 := 2
abbrev ROOT_OFF : UInt64 := 34
abbrev TREE_HEIGHT : UInt64 := 5
abbrev NUM_LEAVES : UInt64 := 32
/-- Bytes of the instruction before the key set: `scheme_id:u16 ‖ key_index:u16`. -/
abbrev HEAD_LEN : UInt64 := 4
abbrev PROOF_LEN : UInt64 := 160

/-- `scheme_id` is not a v1 scheme ID. -/
abbrev ERR_SCHEME_NOT_ACCEPTED : UInt64 := Err.custom 1
/-- The key set is not canonical: empty, an unknown or repeated or unsorted scheme, a zero count,
    or more than 32 keys. -/
abbrev ERR_BAD_KEY_SET : UInt64 := Err.custom 2
/-- The key set does not list `(scheme_id, key_index)`. -/
abbrev ERR_KEY_NOT_LISTED : UInt64 := Err.custom 3
/-- The rebuilt root is not the registered root. -/
abbrev ERR_ROOT_MISMATCH : UInt64 := Err.custom 4

/-! ### Domain tags

`tag(s) = len(s):u8 ‖ s`, so `tag("solana-pq-key-registry/v1/leaf")` is 31 bytes. The three tags
share their first 24 bytes; the last word differs. -/

abbrev TAG_LEN : UInt64 := 31
abbrev TAG_W0 : UInt64 := 0x2d616e616c6f731e
abbrev TAG_W1 : UInt64 := 0x722d79656b2d7170
abbrev TAG_W2 : UInt64 := 0x2f79727473696765
abbrev TAG_W3_LEAF : UInt64 := 0x6661656c2f3176
abbrev TAG_W3_NODE : UInt64 := 0x65646f6e2f3176
abbrev TAG_W3_ROOT : UInt64 := 0x746f6f722f3176

/-! ### Scheme table -/

/-- Encoded public key length of each v1 scheme ID (PROTOCOL.md, "Signature schemes"), and `0` for
    every other ID, which the check refuses. -/
def pkLen (scheme : UInt16) : UInt64 :=
  if scheme == 0x0101 then 1312      -- ML-DSA-44
  else if scheme == 0x0102 then 1952 -- ML-DSA-65
  else if scheme == 0x0103 then 2592 -- ML-DSA-87
  else if scheme == 0x0201 then 897  -- FN-DSA-R3-512
  else if scheme == 0x0202 then 1793 -- FN-DSA-R3-1024
  else if scheme == 0x0301 then 32   -- SLH-DSA-SHA2-128s
  else if scheme == 0x0302 then 32   -- SLH-DSA-SHAKE-128s
  else if scheme == 0x0303 then 48   -- SLH-DSA-SHA2-192s
  else if scheme == 0x0304 then 48   -- SLH-DSA-SHAKE-192s
  else if scheme == 0x0305 then 64   -- SLH-DSA-SHA2-256s
  else if scheme == 0x0306 then 64   -- SLH-DSA-SHAKE-256s
  else 0

/-! ### Program -/

/-- `sol_sha256` over one slice `(a, la)`, digest to `out`, through the descriptor buffer `desc`. -/
@[inline] def hash1 (desc a la out : UInt64) : SolanaM Unit := do
  storeU64 desc 0 a
  storeU64 desc 8 la
  let rc ← sha256 desc 1 out
  SolanaM.require (rc == 0) Err.invalidArgument

/-- `sol_sha256` over three slices, digest to `out`. -/
@[inline] def hash3 (desc a la b lb c lc out : UInt64) : SolanaM Unit := do
  storeU64 desc 0 a
  storeU64 desc 8 la
  storeU64 desc 16 b
  storeU64 desc 24 lb
  storeU64 desc 32 c
  storeU64 desc 40 lc
  let rc ← sha256 desc 3 out
  SolanaM.require (rc == 0) Err.invalidArgument

/-- `sol_sha256` over four slices, digest to `out`. -/
@[inline] def hash4 (desc a la b lb c lc d ld out : UInt64) : SolanaM Unit := do
  storeU64 desc 0 a
  storeU64 desc 8 la
  storeU64 desc 16 b
  storeU64 desc 24 lb
  storeU64 desc 32 c
  storeU64 desc 40 lc
  storeU64 desc 48 d
  storeU64 desc 56 ld
  let rc ← sha256 desc 4 out
  SolanaM.require (rc == 0) Err.invalidArgument

/-- Walk key set entries `i..n` (entry `i` at `ks + 1 + 3 i`), checking the canonical encoding and
    finding the leaf of `(scheme, keyIndex)`. `prev` is the previous entry's scheme ID, `total` the
    number of keys before entry `i`, and `leaf` the leaf found so far (`NUM_LEAVES` for none). -/
def walkKeySet (ks : Ptr) (scheme keyIndex : UInt16) (i n : UInt64) (prev : UInt16)
    (total leaf : UInt64) : SolanaM UInt64 := do
  if _h : i < n then
    let sid ← loadU16 ks (1 + 3 * i)
    let cnt ← loadU8 ks (3 + 3 * i)
    let c := cnt.toUInt64
    SolanaM.require (pkLen sid != 0 && prev < sid && c != 0 && total + c <= NUM_LEAVES)
      ERR_BAD_KEY_SET
    let leaf' := if sid == scheme && keyIndex.toUInt64 < c then total + keyIndex.toUInt64 else leaf
    walkKeySet ks scheme keyIndex (i + 1) n sid (total + c) leaf'
  else
    pure leaf
termination_by n.toNat - i.toNat
decreasing_by
  have := LeanSVM.Verify.u64_succ_toNat _h
  have := UInt64.lt_iff_toNat_lt.mp _h
  omega

/-- Hash the node at `cur` with the proof's siblings `level..5` (sibling `k` at `proof + 32 k`):
    bit 0 of `idx` set means the node is a right child. Each step writes
    `H(tag(node) ‖ left ‖ right)` to `out`, and the two buffers swap. The tag buffer must hold
    `tag(node)`. -/
def climb (desc tag proof cur out idx level : UInt64) : SolanaM Unit := do
  if h : level < TREE_HEIGHT then
    let sib := proof + 32 * level
    let right := idx &&& 1 == 1
    hash3 desc tag TAG_LEN (if right then sib else cur) 32 (if right then cur else sib) 32 out
    climb desc tag proof out cur (idx >>> 1) (level + 1)
  else
    pure ()
termination_by TREE_HEIGHT.toNat - level.toNat
decreasing_by
  have := LeanSVM.Verify.u64_succ_toNat h
  have := UInt64.lt_iff_toNat_lt.mp h
  omega

/-- Rebuild the root for the key at `leaf` from the instruction (head at `ixPtr`, key set at `ks`,
    then the proof and `pk`) and compare it with the root stored in `reg`. -/
@[inline] def rootMatches (reg : AccountView) (ixPtr ks ksLen pkl leaf : UInt64) : SolanaM Unit := do
  let proof := ks + ksLen
  let pk := proof + PROOF_LEN
  -- Scratch: the domain tag, up to four slice descriptors, two node buffers, the memcmp result.
  let tag ← stackAlloc 32
  let desc ← stackAlloc 64
  let bufA ← stackAlloc 32
  let bufB ← stackAlloc 32
  let cmp ← stackAlloc 8
  storeU64 tag 0 TAG_W0
  storeU64 tag 8 TAG_W1
  storeU64 tag 16 TAG_W2
  -- H(pk) → bufB
  hash1 desc pk pkl bufB
  -- leaf = H(tag(leaf) ‖ scheme_id ‖ key_index ‖ H(pk)) → bufA
  storeU64 tag 24 TAG_W3_LEAF
  hash3 desc tag TAG_LEN ixPtr HEAD_LEN bufB 32 bufA
  -- Five levels: bufA → bufB → bufA → bufB → bufA → bufB, so tree_root ends in bufB.
  storeU64 tag 24 TAG_W3_NODE
  climb desc tag proof bufA bufB leaf 0
  -- root = H(tag(root) ‖ wallet ‖ key_set ‖ tree_root) → bufA, compared with the stored root.
  storeU64 tag 24 TAG_W3_ROOT
  hash4 desc tag TAG_LEN (AccountView.dataPtr reg + WALLET_OFF) 32 ks ksLen bufB 32 bufA
  sysMemcmp bufA (AccountView.dataPtr reg + ROOT_OFF) 32 cmp
  let diff ← loadU32 cmp 0
  SolanaM.require (diff == 0) ERR_ROOT_MISMATCH

/-- Check that `(scheme_id, key_index, pk)` is committed to by the root stored in `reg`. -/
@[inline] def checkKey (reg : AccountView) (progId ixPtr ixLen : UInt64) : SolanaM Unit := do
  -- The registry account: owned by this program, 114 bytes, initialized.
  let owned ← pubkeyEq (AccountView.ownerPtr reg) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen reg
  SolanaM.require (dlen == ACCOUNT_LEN) Err.invalidAccountData
  let version ← AccountView.readDataU8 reg 0
  SolanaM.require (version == ACCOUNT_VERSION) Err.invalidAccountData
  -- The spend, sized by the key set's entry count and the scheme's key length.
  SolanaM.require (ixLen >= HEAD_LEN + 1) Err.invalidInstructionData
  let scheme ← loadU16 ixPtr 0
  let keyIndex ← loadU16 ixPtr 2
  let n ← loadU8 ixPtr 4
  let pkl := pkLen scheme
  SolanaM.require (pkl != 0) ERR_SCHEME_NOT_ACCEPTED
  let ksLen := 1 + 3 * n.toUInt64
  SolanaM.require (ixLen == HEAD_LEN + ksLen + PROOF_LEN + pkl) Err.invalidInstructionData
  SolanaM.require (n != 0) ERR_BAD_KEY_SET
  let ks := ixPtr + HEAD_LEN
  let leaf ← walkKeySet ks scheme keyIndex 0 n.toUInt64 0 0 NUM_LEAVES
  SolanaM.require (leaf < NUM_LEAVES) ERR_KEY_NOT_LISTED
  rootMatches reg ixPtr ks ksLen pkl leaf

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (reg, ix, progId) ← Input.parse1 input
  checkKey reg progId ix.ptr ix.len

end Examples.PqKeyRegistry
