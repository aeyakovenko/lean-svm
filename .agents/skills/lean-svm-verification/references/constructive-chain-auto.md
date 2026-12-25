## §34. ConstructiveChainAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.ConstructiveChainAuto`. The module gives the facts of one
serialized transaction, from which a handler run is proved. Use `LocalTxSetup` when a theorem
bounds data only for the accounts in each transaction. Existing proofs with `ChainDataBounded` can use
`ChainTxSetup` or convert it with `S.toLocal`. Histories over several transactions are stated with
`HistoryPath` and `Reached` (`PromiseHistory`).

### Local transactions

- `LocalTxSetup c metas signers ix pid` takes the size bound for each `c.acctOrEmpty m.key` with
  `m ∈ metas`, the account count bound, packet size bound and distinct keys, in that order.
  `LocalTxSetup.ofLookups` accepts a size bound for each successful database lookup. An absent
  account contributes zero bytes. `S.bounds` synthesizes `AgaveTxBounds` and `S.slots` covers all metas.
  The slot facts, instruction readers, separation lemmas and SPL transfer helpers below work with either setup.
  `S.readArray` gives the pre-state elements of an array account.

### Forward dispatch combinators

| Helper | Input and result |
| --- | --- |
| `fwd_parseAccounts_N 6 S len` | Certifies `Input.parse6` and returns its slot pointers, instruction and program ID. |
| `fwd_parseAccounts_N 6 S len strict err` | Certifies the strict parser, discharging its nonduplicate checks. |
| `fwd_checkHeader state auth …` | Checks state owner, size, magic and writability, then the authority signature. |
| `fwd_read_bind read next` | Prepends a successful state-preserving action to a framed continuation. |
| `fwd_struct_load_store get store` | Combines a generated getter and setter and carries the exact updated record. |
| `fwd_array_scan_hit hit test` | Runs a pure first-match scan through the known hit and returns its exact index. |
| `fwd_checked_arith op s bound next` | Runs checked add, subtract or multiply and passes the result to `next`. |

The parser macro supports arities 1 through 8. The header action takes a state slot and a possibly
different signing authority. It runs `checkOwnedMagic`, `checkWritable` and `checkSigner`, in order.
Pass separately chosen account and signature error codes when the handler overrides the defaults.

The following six-account entrypoint checks a tag and a signed authority, then updates a typed field.
The proof uses the actual parser and setter. `dataFootprint` widens the setter's span to the dirty slot.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxCommitFrame

svm_struct Counter where
  | magic : u32 @ 0
  | value : u64 @ 8

private def bump (input : Ptr) : SolanaM Unit := do
  let (st, auth, _, _, _, _, ins, pid) ← Input.parseStrict6 input Err.invalidAccountData
  let tag ← loadU8 ins.ptr 0
  if tag == 1 then
    checkHeader st auth pid Counter.size 7
    let n ← Counter.get_value (AccountView.dataPtr st)
    Counter.set_value (AccountView.dataPtr st) (n + 1)
  else SolanaM.fail Err.invalidInstructionData

example {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (six : 6 ≤ ms.length) (h₀ : 0 < ms.length) (h₁ : 1 < ms.length)
    (owner : (S.slots.acct ⟨0, h₀⟩).owner = pid) (size : (S.slots.acct ⟨0, h₀⟩).data.size = Counter.size.toNat)
    (magic : byteArrayReadU32 (S.slots.acct ⟨0, h₀⟩).data 0 = 7) (wr : ms[0].isWritable = true)
    (sign : ms[1].key ∈ sg) (packet : 0 < ix.size) (tag : byteArrayRead ix 0 = 1) :
    ExecAuto.ExecFramed (bump ACC_MEM_LO) S.slots.sPre (dirtyData S.slots [⟨0, h₀⟩])
      (fun _ t => let base := AccountView.dataPtr (S.slots.slotPtr 0)
        Counter.read t base = { Counter.read S.slots.sPre base with
          value := (Counter.read S.slots.sPre base).value + 1 }) := by
  have f := S.facts 0 h₀
  have hdr := fwd_checkHeader (len := Counter.size) f (S.facts 1 h₁) owner size (by decide) magic
    (S.metaWritable ⟨0, h₀⟩ wr) sign
  let base := AccountView.dataPtr (S.slots.slotPtr 0)
  have span := f.spanValid (w := Counter.size) (Nat.le_of_eq size.symm)
  have get := (Counter.get_value_ok_iff base _ S.slots.sPre _).mpr ⟨rfl, rfl⟩
  unfold bump
  apply fwd_read_bind (fwd_parseAccounts_N 6 S six strict Err.invalidAccountData)
  apply fwd_read_bind (TxForward.fwd_loadU8 _ _ _)
  rw [ite_eq_left (S.ixTag 0 packet tag)]
  apply fwd_read_bind hdr
  apply ExecAuto.ExecFramed.weaken (fwd_struct_load_store (set := fun n => Counter.set_value base (n + 1))
    get (Counter.set_value_succeeds _ _ _ span))
  exact S.dataFootprint (i := ⟨0, h₀⟩) List.mem_cons_self (Nat.le_of_eq size.symm)
```

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify ConstructiveChainAuto

example {a b : UInt64} {s : SvmState} {k : UInt64 → SolanaM Unit} {W : Ptr → Prop}
    {Q : Unit → SvmState → Prop} (fits : a.toNat + b.toNat < 2 ^ 64)
    (next : ExecAuto.ExecFramed (k (a + b)) s W Q) :
    ExecAuto.ExecFramed (checkedAdd64 a b >>= k) s W Q :=
  fwd_checked_arith (checkedAdd64 a b) s fits next

example {L : TypedArrayAuto.ArrayLayout} {base : Ptr} {k : Nat} {s : SvmState}
    {pred : UInt64 → Ptr → SolanaM Bool} (hit : k < L.cap)
    (test : ∀ i ≤ k, pred (UInt64.ofNat i) (L.elemPtr base i) s = .ok (decide (i = k)) s) :
    TypedArrayAuto.arrayFindFirst L base pred s = .ok (UInt64.ofNat k) s :=
  (fwd_array_scan_hit hit test).run
```

### Chain-wide setup

- `ChainTxSetup c metas signers ix progId` holds only input facts: `ChainDataBounded c`,
  `metas.length ≤ MAX_TX_ACCOUNTS`, `ix.size ≤ PACKET_DATA_SIZE` and distinct meta keys.
  Everything else is derived:
  - `S.slots` is the full `TxSlotBundle`. Every `nonDup` is `rfl`.
  - `S.bounds`, `S.valid`, `S.env`, `S.room` and `S.progIdRead` give the serialized-input facts.
  - `S.facts k hk : SlotFacts S.slots k hk` gives the marker, key, owner, lamports, length,
    signer and writable bits, span validity and the data bytes of slot `k`.
  - `S.dataDisjoint`, `S.slotSpanDisjoint`, `S.key_data_disjoint`, `S.slotDisjoint` and
    `S.regions_disjoint` give pairwise separation. `S.regions_disjoint` returns an
    `AccountFrameAuto.DisjointSpans` list.
  - `S.ixByte`, `S.ixWord`, `S.ixTag`, `S.ixTag_ne` and `S.ixLen` read the instruction.
  - `S.acct_eq i key` names a pre-state account by its plain key.
- `SlotFacts` readers: `readU8/16/32/64`, `readPubkey`, `readStruct`, `splAmount`, `splMint`,
  `splOwner` and `splState`. Also `field`, `spanValid`, `keySpan`, `signer_ne`, `writable_ne`
  and `owned`, which are the facts that `svm_fwd` checks.
```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify ConstructiveChainAuto

#check @ChainTxSetup.slots
#check @ChainTxSetup.facts
#check @ChainTxSetup.env
#check @ChainTxSetup.regions_disjoint
#check @ChainTxSetup.dataDisjoint
#check @ChainTxSetup.key_data_disjoint
#check @ChainTxSetup.ixTag
#check @ChainTxSetup.ixWord
#check @ChainTxSetup.acct_eq
#check @SlotFacts.readU64
#check @SlotFacts.readStruct
#check @SlotFacts.splAmount
#check @SlotFacts.field

private def twoMetas (a b : Pubkey) : List TxAccMeta := [⟨a, false⟩, ⟨b, true⟩]

-- One step: validity, environment, per-slot facts and pairwise disjointness of the data regions.
example {c : Chain} {a b pid : Pubkey} {ix : ByteArray} (S : ChainTxSetup c (twoMetas a b) [a] ix pid) :
    S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsSignerOffset) ≠ 0 ∧
      S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 ∧
      AccountFrameAuto.DisjointSpans ((List.finRange 2).map fun (i : Fin 2) =>
        (AccountView.dataPtr (S.slots.slotPtr i), UInt64.ofNat (S.slots.acct i).data.size)) :=
  ⟨(S.facts 0 (by simp [twoMetas])).signer_ne (List.mem_singleton_self _),
    (S.facts 1 (by simp [twoMetas])).writable_ne (S.metaWritable ⟨1, by simp [twoMetas]⟩ rfl),
    S.regions_disjoint (List.finRange _) (List.nodup_finRange _) _
      (fun _ _ => Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _))⟩
```

### Forward execution from a serialized pre-state

`svm_chain_fwd S using [rules]` first makes `S.slots.sPre` and the instruction slice opaque, then
runs `svm_fwd`. Without this, branch and guard selection unfold `serializeTx`, which ends in a
`whnf` timeout. The `S.facts` readers and `S.ixTag` are stated in the spellings that `svm_fwd`
looks for. Instantiate rules such as `TxForward.fwd_parse6 S.slots _` as hypotheses before the call,
so they are made opaque along with the goal. `svm_fwd` needs a guard of a skipped `if op == w` arm
in the form `¬ (… == w) = true` (from `S.ixTag_ne`).

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify TxCommitFrame ConstructiveChainAuto

private def initProg (input : Ptr) : SolanaM Unit := do
  let (state, _user, ix, _pid) ← Input.parse2 input
  let op ← loadU8 ix.ptr 0
  if op == 7 then storeU64 (AccountView.dataPtr state) 0 42 else SolanaM.fail Err.invalidInstructionData

private def initMetas (user state : Pubkey) : List TxAccMeta := [⟨state, true⟩, ⟨user, false⟩]

example {c : Chain} {user state pid : Pubkey} {ix : ByteArray}
    (S : ChainTxSetup c (initMetas user state) [user] ix pid) (tag : byteArrayRead ix 0 = 7)
    (packet : 1 ≤ ix.size) (size : 8 ≤ (S.slots.acct ⟨0, by simp [initMetas]⟩).data.size) :
    ExecAuto.ExecFramed (initProg ACC_MEM_LO) S.slots.sPre (dirtyData S.slots [⟨0, by simp [initMetas]⟩])
      (fun _ t => t = S.slots.sPre.writeU64 (AccountView.dataPtr (S.slots.slotPtr 0) + 0) 42) := by
  have f := S.facts 0 (by simp [initMetas])
  have g := f.field (off := 0) (w := 8) (by
    change 0 + 8 ≤ _
    omega)
  have op := S.ixTag 0 (by
    change 0 < _
    omega) tag
  have hp := TxForward.fwd_parse2 S.slots (by simp [initMetas])
  unfold initProg
  svm_chain_fwd S using [hp]
```

`ExecFramed` requires the stack pointer to be restored. An arm that issues a CPI produces a
`TxExecution` with the CPI's own footprint. In the self-test SPL arm, the slot pointers are also
made opaque (`generalize S.slots.slotPtr k = aₖ at *`) and the footprint stays exactly
`transferBalanceWrites`. `S.transferWrites_dirty` widens that footprint to the dirty slots.

### SPL Token transfers from chain facts

`SplTransferFacts src mint dst mintKey authKey amount decimals` holds the chain-level SPL facts:
owners, sizes, the mint's `initialized` byte and decimals, `state`, mint links, non-native
`is_native`, the source authority, and debit and credit bounds. `S.transferInputs` turns them into
`ConstructiveAuto.TransferInputs` on the serialized pre-state, which is the input of the
`tokenTransferChecked*` forward rules. It needs four distinct slots for source, mint, destination
and authority. Accounts and keys are passed as equations (`S.slots.acct i = srcA`, keys `rfl` by
default), so callers never rewrite inside the bundle. Rewriting `S.slots.acct ⟨2, _⟩` in a goal that
also mentions other slots makes the unifier unfold `commitTx`.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify ConstructiveChainAuto

#check @SplTransferFacts
#check @ChainTxSetup.transferInputs
#check @ChainTxSetup.transferWrites_dirty
```

`svm_slots_writable` closes a `∀ i ∈ [⟨k, _⟩, …], metaIsWritable metas (S.slots.key i) = true` goal
for literal metas.

### Raw-write frames

Offset-table handlers often end in a nested `writeU8/16/32/64`/`writePubkey` term instead of
`svm_struct` setters. `MemStackOr.write*` and `StepFrame.write*` frame each write. `svm_dirty_frame`
peels a whole chain over the pre-state and closes each footprint with `svm_wall_sub`.
`svm_raw_close` names every inline write chain (`sRaw = s.writeU64 p v`) so that `svm_frame_close`
can read through it. `svm_frame_close` alone rejects inline write chains.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify TxCommitFrame ConstructiveChainAuto

example {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas signers ix pid 2) (nd : ∀ i, b.nonDup i = true)
    (size₀ : 16 ≤ (b.acct 0).data.size) (size₁ : 40 ≤ (b.acct 1).data.size) (v : UInt64) (w : UInt8) :
    MemStackOr b.sPre ((b.sPre.writeU64 (b.dataPtr 0 + 8) v).writeU8 (b.dataPtr 1) w)
      (dirtyData b [0, 1]) := by
  have nd₀ := nd 0
  have nd₁ := nd 1
  svm_dirty_frame

example {s : SvmState} {p : Ptr} {v : UInt64} {w : UInt8} (hv : SpanValid p 16) :
    ((s.writeU64 p v).writeU8 (p + 8) w).readU64 p = v := by
  have g := hv.field_noWrap (off := 8) (w := 1) (by decide)
  have g₀ := hv.field_noWrap (off := 0) (w := 8) (by decide)
  simp only [u64_add_0] at g₀
  svm_raw_close

example {s : SvmState} {p q : Ptr} {v : UInt64} {w : UInt8} :
    AccountFrameAuto.StepFrame (fun x => SymExec.WSpan p 8 x ∨ SymExec.WSpan q 1 x) 0 s
      ((s.writeU64 p v).writeU8 q w) := by
  have h₁ := StepFrame.writeU64 s p v
  have h₂ := StepFrame.writeU8 (s.writeU64 p v) q w
  svm_step_compose
```

### Practice notes

- Keep one spelling per pointer: `S.slots.slotPtr k` and `AccountView.dataPtr (S.slots.slotPtr k)`.
  `omega` and `rw` treat abbreviations and `⟨k, _⟩.val` as different atoms.
- State a long handler run as a state equation (`t = s.writeU64 …`) and derive reads afterwards
  with `readU64_writeU64_same'` and `readU64_writeU64_disjoint_span`. Some automatic read closers
  produce terms that the kernel cannot check.
- Split a transaction into a handler-run lemma, a frame lemma and an `entrypoint` lemma. Pass the
  handler run to `svm_chain_fwd … using [hp, run]`. Each declaration then stays inside the default
  heartbeat budget.

### Benchmarks (module self-tests)

- The six-account dispatch (strict parse, opcode dispatch, five header checks and a typed field update)
  fails the build at 1,500 heartbeats.
- Eight-account setup: validity, environment, all slot facts, pairwise disjointness of all data
  regions and SPL `amount`/`mint`/`owner` readbacks take about 360 heartbeats. The self-test fails
  above 2,500.

A handler-only lemma needs no dirty-slot footprint. Making the slot pointers
opaque there as well (`generalize S.slots.slotPtr k = aₖ at *`) cut its cost from about 130,000
to about 35,000 heartbeats.
