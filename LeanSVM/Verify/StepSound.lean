import LeanSVM.Verify.StepSpike
import LeanSVM.Verify.QueryDecode
import LeanSVM.Verify.TypedCodec
import LeanSVM.Verify.MemBytes

/-!
# Meaning of the steps (lean-svm#191, item 5)

`Sound m safe Runs` says what a success of the compiled step `m` implies, about the account values only.
It is a statement about `m.run`, so the compiled program is the same with or without it. This file has
`bind`, `look`, `write`, `onlyIf` and `choose`; no calls yet. A proof takes a success apart one step at a
time with `Step.next` (linear in the handler); `step_runs` on a whole handler is exponential.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepSpike

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.TxForward LeanSVM.Verify.MemBytes

variable {ι α β : Type} [DecidableEq ι] {l : Nat}

/-- Two address ranges do not meet. -/
def Sep (a n b m : Nat) : Prop := a + n ≤ b ∨ b + m ≤ a

/-- Where things sit: what a write to one account's data cannot touch. Addresses only, nothing about
memory contents. -/
structure Apart (p : Cursor ι) (x : Inputs ι) : Prop where
  span : ∀ i, SpanValid (AccountView.dataPtr (p.slot i)) (UInt64.ofNat (x.acct i).data.size)
  size : ∀ i, (x.acct i).data.size < 2 ^ 64
  header : ∀ i j, Sep (AccountView.dataPtr (p.slot i)).toNat (x.acct i).data.size (p.slot j).toNat 88
  headerFits : ∀ j, (p.slot j).toNat + 88 < 2 ^ 64
  data : ∀ i j, i ≠ j → Sep (AccountView.dataPtr (p.slot i)).toNat (x.acct i).data.size
    (AccountView.dataPtr (p.slot j)).toNat (x.acct j).data.size
  pid : ∀ i, Sep (AccountView.dataPtr (p.slot i)).toNat (x.acct i).data.size p.pid.toNat 32
  pidFits : p.pid.toNat + 32 < 2 ^ 64
  ix : ∀ i, Sep (AccountView.dataPtr (p.slot i)).toNat (x.acct i).data.size p.ix.ptr.toNat x.ix.size
  ixFits : p.ix.ptr.toNat + x.ix.size < 2 ^ 64

structure Rel (l : Nat) (p : Cursor ι) (x : Inputs ι) (s : SvmState) : Prop where
  decodes : Decodes l x p s
  apart : Apart p x
  len : l ≤ x.ix.size

/-- What a success of `m` implies. -/
def Sound (l : Nat) (m : Step ι α) (safe : Inputs ι → Prop) (Runs : Inputs ι → α → Inputs ι → Prop) : Prop :=
  ∀ (p : Cursor ι) (sc : Ptr) (x : Inputs ι) (s : SvmState) (a : α) (s' : SvmState),
    Rel l p x s → safe x → m.run p sc s = .ok a s' → ∃ x', Runs x a x' ∧ Rel l p x' s'

theorem Sound.use {m : Step ι α} {safe R} (h : Sound l m safe R) {p : Cursor ι} {sc : Ptr} {x : Inputs ι}
    {s s' : SvmState} {a : α} (r : Rel l p x s) (ok : safe x) (run : m.run p sc s = .ok a s') :
    ∃ x', R x a x' ∧ Rel l p x' s' :=
  h p sc x s a s' r ok run

/-! ### Writing -/

def patch (d : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  ⟨Array.ofFn fun k : Fin d.size =>
    if off ≤ k.val ∧ k.val < off + 8 then (v >>> UInt64.ofNat (8 * (k.val - off))).toUInt8 else d[k]⟩

theorem patch_size (d : ByteArray) (off : Nat) (v : UInt64) : (patch d off v).size = d.size := by
  unfold patch ByteArray.size
  exact Array.size_ofFn

theorem patch_read (d : ByteArray) (off : Nat) (v : UInt64) {k : Nat} (hk : k < d.size) :
    byteArrayRead (patch d off v) k =
      if off ≤ k ∧ k < off + 8 then (v >>> UInt64.ofNat (8 * (k - off))).toUInt8 else byteArrayRead d k := by
  have hk' : k < (patch d off v).size := by rw [patch_size]; exact hk
  unfold byteArrayRead
  rw [dif_pos hk', dif_pos hk]
  show (patch d off v).data[k]'hk' = _
  simp only [patch, Array.getElem_ofFn]
  rfl

def setWord (x : Inputs ι) (i : ι) (off : Nat) (v : UInt64) : Inputs ι :=
  { x with acct := fun j => if j = i then { x.acct i with data := patch (x.acct i).data off v } else x.acct j }

theorem setWord_size (x : Inputs ι) (i j : ι) (off : Nat) (v : UInt64) :
    ((setWord x i off v).acct j).data.size = (x.acct j).data.size := by
  unfold setWord
  dsimp only
  split
  · rename_i h; subst h; exact patch_size ..
  · rfl

theorem setWord_owner (x : Inputs ι) (i j : ι) (off : Nat) (v : UInt64) :
    ((setWord x i off v).acct j).owner = (x.acct j).owner := by
  unfold setWord
  dsimp only
  split
  · rename_i h; subst h; rfl
  · rfl

theorem setWord_acct_same (x : Inputs ι) (i : ι) (off : Nat) (v : UInt64) :
    ((setWord x i off v).acct i).data = patch (x.acct i).data off v := by
  simp only [setWord, if_true]

theorem setWord_acct_ne (x : Inputs ι) (i j : ι) (off : Nat) (v : UInt64) (ne : j ≠ i) :
    (setWord x i off v).acct j = x.acct j := by
  simp only [setWord, if_neg ne]

theorem Apart.setWord {p : Cursor ι} {x : Inputs ι} (h : Apart p x) (i : ι) (off : Nat) (v : UInt64) :
    Apart p (setWord x i off v) :=
  { span := fun a => by rw [setWord_size]; exact h.span a
    size := fun a => by rw [setWord_size]; exact h.size a
    header := fun a b => by rw [setWord_size]; exact h.header a b
    headerFits := h.headerFits
    data := fun a b ne => by rw [setWord_size, setWord_size]; exact h.data a b ne
    pid := fun a => by rw [setWord_size]; exact h.pid a
    pidFits := h.pidFits
    ix := fun a => by rw [setWord_size]; exact h.ix a
    ixFits := h.ixFits }

/-- One word written inside account `i`'s data. -/
theorem Rel.store {p : Cursor ι} {x : Inputs ι} {s : SvmState} (r : Rel l p x s) (i : ι) (off v : UInt64)
    (fit : off.toNat + 8 ≤ (x.acct i).data.size) :
    Rel l p (setWord x i off.toNat v) (s.writeU64 (AccountView.dataPtr (p.slot i) + off) v) := by
  refine ⟨?_, r.apart.setWord i _ _, r.len⟩
  have d := r.decodes
  have g := r.apart
  have dataNat : ∀ j, (UInt64.ofNat (x.acct j).data.size).toNat = (x.acct j).data.size := fun j => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (g.size j)
  have spanNat : ∀ j, (AccountView.dataPtr (p.slot j)).toNat + (x.acct j).data.size < 2 ^ 64 := fun j => by
    have := (g.span j).2; rwa [dataNat] at this
  have wNat : (AccountView.dataPtr (p.slot i) + off).toNat = (AccountView.dataPtr (p.slot i)).toNat + off.toNat := by
    have := spanNat i
    exact u64_add_toNat_noWrap (by omega)
  have wFit : (AccountView.dataPtr (p.slot i) + off).toNat + 8 ≤ 2 ^ 64 := by
    have := spanNat i; omega
  -- every byte of every account's data, after the write
  have mem : ∀ j (k : Nat), k < (x.acct j).data.size →
      byteArrayRead ((setWord x i off.toNat v).acct j).data k =
        (s.writeU64 (AccountView.dataPtr (p.slot i) + off) v).mem (AccountView.dataPtr (p.slot j) + UInt64.ofNat k) := by
    intro j k hk
    have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (g.size j)
    have kNat : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hk64
    have aNat : (AccountView.dataPtr (p.slot j) + UInt64.ofNat k).toNat = (AccountView.dataPtr (p.slot j)).toNat + k := by
      have := spanNat j
      rw [u64_add_toNat_noWrap (by omega), kNat]
    have old : byteArrayRead (x.acct j).data k = s.mem (AccountView.dataPtr (p.slot j) + UInt64.ofNat k) := by
      have h := d.byte j (UInt64.ofNat k) (by
        unfold Fits AccountRegion.fits; rw [dataNat, kNat]; omega)
      rw [(fwd_loadU8 ..).run, kNat] at h
      injection h with h
      exact h.symm
    have outside : (j ≠ i ∨ k < off.toNat ∨ off.toNat + 8 ≤ k) →
        (s.writeU64 (AccountView.dataPtr (p.slot i) + off) v).mem (AccountView.dataPtr (p.slot j) + UInt64.ofNat k) =
          s.mem (AccountView.dataPtr (p.slot j) + UInt64.ofNat k) := by
      intro out
      refine readU8_writeU64_disj s _ _ v wFit ?_
      rw [aNat, wNat]
      rcases out with ne | out
      · rcases g.data j i ne with h | h <;> omega
      · by_cases ji : j = i
        · subst ji; omega
        · rcases g.data j i ji with h | h <;> omega
    by_cases ji : j = i
    · subst ji
      have : ((setWord x j off.toNat v).acct j).data = patch (x.acct j).data off.toNat v := by
        simp only [setWord, if_true]
      rw [this, patch_read _ _ _ hk]
      split
      · rename_i inside
        have addr : AccountView.dataPtr (p.slot j) + UInt64.ofNat k =
            (AccountView.dataPtr (p.slot j) + off) + UInt64.ofNat (k - off.toNat) := by
          apply UInt64.toNat_inj.mp
          have := spanNat j
          rw [aNat, u64_add_toNat_noWrap (a := AccountView.dataPtr (p.slot j) + off), wNat] <;>
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] <;> omega
        rw [addr, writeU64_mem_byte _ _ _ (by omega)]
      · rename_i out
        rw [outside (.inr (by omega)), old]
    · have : ((setWord x i off.toNat v).acct j).data = (x.acct j).data := by
        simp only [setWord, if_neg ji]
      rw [this, outside (.inl ji), old]
  -- headers, program id and instruction bytes are outside the written word
  have headSep : ∀ j (o n : Nat), o + n ≤ 88 →
      (p.slot j).toNat + o + n ≤ (AccountView.dataPtr (p.slot i) + off).toNat ∨
        (AccountView.dataPtr (p.slot i) + off).toNat + 8 ≤ (p.slot j).toNat + o := by
    intro j o n h
    rw [wNat]
    rcases g.header i j with h' | h' <;> omega
  have headNat : ∀ j (o : UInt64), o.toNat ≤ 88 → (p.slot j + o).toNat = (p.slot j).toNat + o.toNat :=
    fun j o h => by
      have := g.headerFits j
      exact u64_add_toNat_noWrap (by omega)
  have head8 : ∀ j (o : UInt64), o.toNat + 1 ≤ 88 →
      (s.writeU64 (AccountView.dataPtr (p.slot i) + off) v).readU8 (p.slot j + o) = s.readU8 (p.slot j + o) :=
    fun j o h => by
      refine readU8_writeU64_disj s _ _ v wFit ?_
      rw [headNat j o (by omega)]
      exact headSep j o.toNat 1 h
  have head32 : ∀ j (o : UInt64), o.toNat + 32 ≤ 88 →
      readPubkey (s.writeU64 (AccountView.dataPtr (p.slot i) + off) v) (p.slot j + o) = readPubkey s (p.slot j + o) :=
    fun j o h => by
      have := g.headerFits j
      refine readPubkey_writeU64_disj s _ _ v wFit (by rw [headNat j o (by omega)]; omega) ?_
      rw [headNat j o (by omega)]
      exact headSep j o.toNat 32 h
  have ixSep : ∀ (o : UInt64) (n : Nat), o.toNat + n ≤ x.ix.size →
      (p.ix.ptr + o).toNat = p.ix.ptr.toNat + o.toNat ∧
      ((p.ix.ptr + o).toNat + n ≤ (AccountView.dataPtr (p.slot i) + off).toNat ∨
        (AccountView.dataPtr (p.slot i) + off).toNat + 8 ≤ (p.ix.ptr + o).toNat) := by
    intro o n h
    have := g.ixFits
    have e : (p.ix.ptr + o).toNat = p.ix.ptr.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    refine ⟨e, ?_⟩
    rw [e, wNat]
    rcases g.ix i with h' | h' <;> omega
  have span : ∀ j, SpanValid (AccountView.dataPtr (p.slot j)) (UInt64.ofNat (x.acct j).data.size) := g.span
  have mem' : ∀ j (k : Nat), k < (UInt64.ofNat (x.acct j).data.size).toNat →
      byteArrayRead ((setWord x i off.toNat v).acct j).data k =
        (s.writeU64 (AccountView.dataPtr (p.slot i) + off) v).mem (AccountView.dataPtr (p.slot j) + UInt64.ofNat k) :=
    fun j k hk => mem j k (by rwa [dataNat] at hk)
  have fits' : ∀ {j : ι} {o : UInt64} {n : Nat}, Fits (setWord x i off.toNat v) j o n →
      o.toNat + n ≤ (UInt64.ofNat (x.acct j).data.size).toNat := by
    intro j o n h
    unfold Fits AccountRegion.fits at h
    rwa [setWord_size] at h
  have argRead : ∀ o : UInt64, o.toNat + 8 ≤ x.ix.size →
      loadU64 p.ix.ptr o s = .ok (byteArrayReadU64 x.ix o.toNat) s →
      loadU64 p.ix.ptr o (s.writeU64 (AccountView.dataPtr (p.slot i) + off) v) =
        .ok (byteArrayReadU64 x.ix o.toNat) (s.writeU64 (AccountView.dataPtr (p.slot i) + off) v) := by
    intro o h old
    rw [(fwd_loadU64 ..).run] at old ⊢
    have ⟨e, sep⟩ := ixSep o 8 h
    have := g.ixFits
    rw [readU64_writeU64_disj s _ _ v wFit (by rw [e]; omega) sep]
    injection old with old
    rw [old]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, d.ixLen, ?_, ?_⟩
  · intro key fit
    cases key with
    | program =>
      have := g.pidFits
      refine (readPubkey_writeU64_disj s _ _ v wFit (by change p.pid.toNat + 32 ≤ _; omega) ?_).trans
        (d.key .program fit)
      change p.pid.toNat + 32 ≤ _ ∨ _ ≤ p.pid.toNat
      rw [wNat]
      rcases g.pid i with h | h <;> omega
    | account j => exact (head32 j ABI.accKeyOffset (by decide)).trans (d.key (.account j) fit)
    | owner j =>
      refine (head32 j ABI.accOwnerOffset (by decide)).trans ((d.key (.owner j) fit).trans ?_)
      exact (setWord_owner x i j _ v).symm
    | field j o =>
      exact (rb_pubkey_of_mem (mem' j) (span j) (fits' fit)).symm
  · intro j
    have h := d.writable j
    rw [(fwd_isWritable ..).run] at h ⊢
    rw [head8 j ABI.accIsWritableOffset (by decide)]
    injection h with h
    rw [h]; rfl
  · intro j
    have h := d.signer j
    rw [(fwd_isSigner ..).run] at h ⊢
    rw [head8 j ABI.accIsSignerOffset (by decide)]
    injection h with h
    rw [h]; rfl
  · intro j
    have h := d.size j
    rw [(fwd_dataLen ..).run] at h ⊢
    have := g.headerFits j
    have o : ABI.accDataLenOffset.toNat + 8 ≤ 88 := by decide
    rw [readU64_writeU64_disj s _ _ v wFit (by rw [headNat j _ (by omega)]; omega)
      (by rw [headNat j _ (by omega)]; exact headSep j _ 8 o), setWord_size]
    injection h with h
    rw [h]
  · intro j o fit
    rw [(fwd_loadU8 ..).run]
    exact congrArg (fun a => SvmStep.ok a _) (rb_u8_of_mem (mem' j) (fits' fit)).symm
  · intro j o fit
    rw [(fwd_loadU32 ..).run]
    exact congrArg (fun a => SvmStep.ok a _) (rb_u32_of_mem (mem' j) (span j) (fits' fit)).symm
  · intro j o fit
    rw [(fwd_loadU64 ..).run]
    exact congrArg (fun a => SvmStep.ok a _) (rb_u64_of_mem (mem' j) (span j) (fits' fit)).symm
  · intro o h
    exact argRead o (Nat.le_trans h r.len) (d.arg o h)
  · intro o h
    have old := d.argByteAt o h
    rw [(fwd_loadU8 ..).run] at old ⊢
    have ⟨e, sep⟩ := ixSep o 1 h
    rw [readU8_writeU64_disj s _ _ v wFit sep]
    injection old with old
    exact congrArg (fun a => SvmStep.ok a _) old
  · intro o h
    exact argRead o h (d.argAt o h)

/-! ### The steps -/

theorem Sound.pure (a : α) : Sound l (Pure.pure a : Step ι α) (fun _ => True)
    (fun x b x' => b = a ∧ x' = x) := by
  intro p sc x s b s' r _ ok
  injection ok with h1 h2
  exact ⟨x, ⟨h1.symm, rfl⟩, h2 ▸ r⟩

/-- The whole-chain rule. -/
theorem Sound.bind {m : Step ι α} {k : α → Step ι β} {safe R} {safe' : α → Inputs ι → Prop}
    {R' : α → Inputs ι → β → Inputs ι → Prop} (h : Sound l m safe R) (h' : ∀ a, Sound l (k a) (safe' a) (R' a)) :
    Sound l (m >>= k) (fun x => safe x ∧ ∀ a x', R x a x' → safe' a x')
      (fun x b x'' => ∃ a x', R x a x' ∧ R' a x' b x'') := by
  intro p sc x s b s' r ok run
  change SolanaM.bind (m.run p sc) (fun a => (k a).run p sc) s = .ok b s' at run
  unfold SolanaM.bind at run
  split at run
  · rename_i a s1 first
    obtain ⟨x1, R1, r1⟩ := h p sc x s a s1 r ok.1 first
    obtain ⟨x2, R2, r2⟩ := h' a p sc x1 s1 b s' r1 (ok.2 a x1 R1) run
    exact ⟨x2, ⟨a, x1, R1, R2⟩, r2⟩
  · cases run

theorem Sound.look (q : Query ι 16 α) : Sound 16 (Step.look q) q.bounded
    (fun x a x' => q.eval x = .ok a ∧ x' = x) := by
  intro p sc x s a s' r ok run
  change q.run p s = _ at run
  rw [q.valid r.decodes ok] at run
  cases e : q.eval x with
  | error _ => rw [e] at run; cases run
  | ok b =>
    rw [e] at run
    injection run with h1 h2
    exact ⟨x, ⟨h1 ▸ e, rfl⟩, h2 ▸ r⟩

def setWords (x : Inputs ι) (i : ι) : List (UInt64 × UInt64) → Inputs ι
  | [] => x
  | w :: rest => setWords (setWord x i w.1.toNat w.2) i rest

theorem stores_sound {p : Cursor ι} (i : ι) :
    ∀ (words : List (UInt64 × UInt64)) (x : Inputs ι) (s s' : SvmState), Rel l p x s →
      (∀ w ∈ words, w.1.toNat + 8 ≤ (x.acct i).data.size) →
      wordStores (AccountView.dataPtr (p.slot i)) words (Pure.pure ()) s = .ok () s' →
      Rel l p (setWords x i words) s'
  | [], x, s, s', r, _, run => by
    injection run with _ h
    exact h ▸ r
  | (off, v) :: rest, x, s, s', r, fit, run => by
    have here : off.toNat + 8 ≤ (x.acct i).data.size := fit _ List.mem_cons_self
    have addr : (AccountView.dataPtr (p.slot i) + off).toNat + 8 ≤ 2 ^ 64 := by
      have h := (r.apart.span i).2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (r.apart.size i)] at h
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    have one := (fwd_storeU64 (AccountView.dataPtr (p.slot i)) off v s addr).run
    change (storeU64 (AccountView.dataPtr (p.slot i)) off v >>= fun _ =>
      wordStores (AccountView.dataPtr (p.slot i)) rest (Pure.pure ())) s = _ at run
    simp only [Bind.bind, SolanaM.bind, one] at run
    exact stores_sound i rest _ _ s' (r.store i off v here)
      (fun w h => by rw [setWord_size]; exact fit w (List.mem_cons_of_mem _ h)) run

/-- Writing: the account must be writable and ours, and the words inside its data. The model's stores
never fail, so this is asked for here and not read off the success. -/
theorem Sound.write (i : ι) (ws : LeanSVM.Writes) : Sound l (Step.write i ws)
    (fun x => x.writable i = true ∧ (x.acct i).owner = x.pid ∧
      ∀ w ∈ ws.words, w.1.toNat + 8 ≤ (x.acct i).data.size)
    (fun x _ x' => x' = setWords x i ws.words) := by
  intro p sc x s _ s' r ok run
  change ws.emit (AccountView.dataPtr (p.slot i)) (Pure.pure ()) s = _ at run
  rw [ws.valid] at run
  exact ⟨_, rfl, stores_sound i ws.words x s s' r ok.2.2 run⟩

theorem Sound.ite {c : Prop} [Decidable c] {m n : Step ι α} {safe safe' R R'}
    (h : Sound l m safe R) (h' : Sound l n safe' R') :
    Sound l (if c then m else n) (fun x => if c then safe x else safe' x)
      (fun x a x' => if c then R x a x' else R' x a x') := by
  by_cases hc : c
  · simp only [if_pos hc]; exact h
  · simp only [if_neg hc]; exact h'

theorem Sound.onlyIf {b : Bool} {m : Step ι α} {d : α} {safe R} (h : Sound l m safe R) :
    Sound l (Step.onlyIf b m d) (fun x => b = true → safe x)
      (fun x a x' => if b then R x a x' else a = d ∧ x' = x) := by
  intro p sc x s a s' r ok run
  cases b with
  | true => exact h p sc x s a s' r (ok rfl) run
  | false =>
    injection run with h1 h2
    exact ⟨x, ⟨h1.symm, rfl⟩, h2 ▸ r⟩

theorem Sound.choose {b : Bool} {m n : Step ι α} {safe safe' R R'}
    (h : Sound l m safe R) (h' : Sound l n safe' R') :
    Sound l (Step.choose b m n) (fun x => if b then safe x else safe' x)
      (fun x a x' => if b then R x a x' else R' x a x') := by
  cases b with
  | true => exact h
  | false => exact h'

/-! ### Reading `safe` and `Runs` off a handler -/

/-- The meaning of a step, found by instance search over its shape. -/
class Meaning (m : Step ι α) where
  safe : Inputs ι → Prop
  Runs : Inputs ι → α → Inputs ι → Prop
  sound : Sound 16 m safe Runs

namespace Meaning

@[reducible] instance pure (a : α) : Meaning (Pure.pure a : Step ι α) := ⟨_, _, Sound.pure a⟩
@[reducible] instance bind (m : Step ι α) (k : α → Step ι β) [h : Meaning m] [h' : ∀ a, Meaning (k a)] :
    Meaning (m >>= k) := ⟨_, _, Sound.bind h.sound fun a => (h' a).sound⟩
@[reducible] instance ite (c : Prop) [Decidable c] (m n : Step ι α) [h : Meaning m] [h' : Meaning n] :
    Meaning (if c then m else n) := ⟨_, _, Sound.ite h.sound h'.sound⟩
@[reducible] instance onlyIf (b : Bool) (m : Step ι α) (d : α) [h : Meaning m] :
    Meaning (Step.onlyIf b m d) := ⟨_, _, Sound.onlyIf h.sound⟩
@[reducible] instance choose (b : Bool) (m n : Step ι α) [h : Meaning m] [h' : Meaning n] :
    Meaning (Step.choose b m n) := ⟨_, _, Sound.choose h.sound h'.sound⟩
@[reducible] instance look (q : Query ι 16 α) : Meaning (Step.look q) := ⟨_, _, Sound.look q⟩
@[reducible] instance require (q : Query ι 16 Bool) (e : UInt64) : Meaning (Step.require q e) := ⟨_, _, Sound.look _⟩
@[reducible] instance guard (b : Bool) (e : UInt64) : Meaning (Step.guard (ι := ι) b e) := ⟨_, _, Sound.look _⟩
@[reducible] instance word (i : ι) (off : UInt64) : Meaning (Step.word i off) := ⟨_, _, Sound.look _⟩
@[reducible] instance byte (i : ι) (off : UInt64) : Meaning (Step.byte i off) := ⟨_, _, Sound.look _⟩
@[reducible] instance arg0 : Meaning (Step.arg0 (ι := ι)) := ⟨_, _, Sound.look _⟩
@[reducible] instance arg8 : Meaning (Step.arg8 (ι := ι)) := ⟨_, _, Sound.look _⟩
@[reducible] instance writable (i : ι) : Meaning (Step.writable i) := ⟨_, _, Sound.look _⟩
@[reducible] instance write (i : ι) (ws : LeanSVM.Writes) : Meaning (Step.write i ws) := ⟨_, _, Sound.write i ws⟩

end Meaning

/-! ### What a look returns -/

theorem eval_bind (q : Query ι l α) (f : α → Query ι l β) (x : Inputs ι) :
    (q >>= f).eval x = q.eval x >>= fun a => (f a).eval x := rfl
theorem eval_word (i : ι) (o : UInt64) (x : Inputs ι) :
    (Query.word (l := l) i o).eval x = .ok (byteArrayReadU64 (x.acct i).data o.toNat) := rfl
theorem eval_arg (o : UInt64) (fit : o.toNat + 8 ≤ l) (x : Inputs ι) :
    (Query.arg (ι := ι) (l := l) o fit).eval x = .ok (byteArrayReadU64 x.ix o.toNat) := rfl
theorem eval_writable (i : ι) (x : Inputs ι) : (Query.writable (l := l) i).eval x = .ok (x.writable i) := rfl
theorem eval_same (a b : Key ι) (x : Inputs ι) :
    (Query.same (l := l) a b).eval x = .ok (decide (a.get x = b.get x)) := rfl
theorem eval_check (b : Bool) (e : UInt64) (u : Unit) (x : Inputs ι) :
    (Query.check (ι := ι) (l := l) b e).eval x = .ok u ↔ b = true := by
  cases b
  · exact ⟨fun h => (nomatch (show (Except.error e : Except UInt64 Unit) = .ok u from h)), fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem ok_bind (a : α) (f : α → Except UInt64 β) : (Except.ok a >>= f) = f a := rfl

theorem setWords_one (x : Inputs ι) (i : ι) (o v : UInt64) :
    setWords x i (LeanSVM.Writes.put o v .nil).words = setWord x i o.toNat v := rfl

theorem words_put (o v : UInt64) : (LeanSVM.Writes.put o v .nil).words = [(o, v)] := rfl
theorem setWord_writable (x : Inputs ι) (i j : ι) (off : Nat) (v : UInt64) :
    (setWord x i off v).writable j = x.writable j := rfl
theorem setWord_pid (x : Inputs ι) (i : ι) (off : Nat) (v : UInt64) : (setWord x i off v).pid = x.pid := rfl
theorem Fits_setWord (x : Inputs ι) (i j : ι) (off : Nat) (v : UInt64) (o : UInt64) (w : Nat) :
    Fits (setWord x i off v) j o w ↔ Fits x j o w := by
  unfold Fits
  rw [setWord_size]

theorem forall_look (C : α → Prop) (x : Inputs ι) (P : α → Inputs ι → Prop) :
    (∀ a x', C a ∧ x' = x → P a x') ↔ ∀ a, C a → P a x :=
  ⟨fun h a ha => h a x ⟨ha, rfl⟩, fun h a _ ⟨ha, hx⟩ => hx ▸ h a ha⟩
theorem forall_onlyIf (c : Prop) [Decidable c] (C : α → Prop) (d : α) (x : Inputs ι) (P : α → Inputs ι → Prop) :
    (∀ a x', (if c then C a ∧ x' = x else a = d ∧ x' = x) → P a x') ↔ if c then ∀ a, C a → P a x else P d x := by
  split
  · exact forall_look C x P
  · exact ⟨fun h => h d x ⟨rfl, rfl⟩, fun h a _ ⟨ha, hx⟩ => ha ▸ hx ▸ h⟩
theorem forall_after (y : Inputs ι) (P : Unit → Inputs ι → Prop) :
    (∀ a x', x' = y → P a x') ↔ P () y :=
  ⟨fun h => h () y rfl, fun h _ _ hx => hx ▸ h⟩
theorem ite_ok_unit (c : Prop) [Decidable c] (e : UInt64) (u : Unit) :
    (if c then (Except.ok () : Except UInt64 Unit) else .error e) = .ok u ↔ c := by
  by_cases h : c <;> simp [h]

/-- Turn the `safe` of a handler into one obligation per access, about the accounts at entry. -/
macro "step_safe" : tactic =>
  `(tactic| simp only [Meaning.safe, Meaning.Runs, forall_look, forall_onlyIf, forall_after, eval_bind, ok_bind, eval_word,
      eval_arg, eval_writable, eval_same, eval_check, Except.ok.injEq, ite_ok_unit, forall_apply_eq_imp_iff, forall_eq', forall_const,
      setWords, Except.bind, words_put, List.mem_singleton, forall_eq, decide_eq_true_eq, Query.word, Query.arg,
      Query.writable, Query.same, Query.check, Bind.bind, Query.bind, Fits_setWord, setWord_size, setWord_owner,
      setWord_writable, setWord_pid, UInt64.reduceToNat, true_and, implies_true, and_true])

/-- Turn the `Runs` of a handler into one line per step. -/
macro "step_runs" " at " h:ident : tactic =>
  `(tactic| simp only [Meaning.Runs, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_const,
    eval_bind, ok_bind, eval_word, eval_arg, eval_writable, eval_same, eval_check, Except.ok.injEq,
    setWords_one, setWord_acct_same, setWord_acct_ne, decide_eq_true_eq, ne_eq, not_false_eq_true,
    Fin.reduceEq, UInt64.reduceToNat] at $h:ident)

/-! ### Reading back what was written -/

theorem readU64_of_bytes (d : ByteArray) (off : Nat) (v : UInt64)
    (h : ∀ k < 8, byteArrayRead d (off + k) = (v >>> UInt64.ofNat (8 * k)).toUInt8) :
    byteArrayReadU64 d off = v := by
  let base : UInt64 := STACK_MEM_HI
  let st : SvmState := (serializeTx (LengthModel.chain 0) [] [] ByteArray.empty LengthModel.pid).writeU64 base v
  let ba : ByteArray := ⟨Array.ofFn fun k : Fin 8 => (v >>> UInt64.ofNat (8 * k.val)).toUInt8⟩
  have hb : ∀ k < 8, byteArrayRead ba k = (v >>> UInt64.ofNat (8 * k)).toUInt8 := fun k hk => by
    have : k < ba.size := by simpa [ba, ByteArray.size] using hk
    simp only [byteArrayRead, dif_pos this]
    show ba.data[k]'this = _
    simp only [ba, Array.getElem_ofFn]
  have same : byteArrayReadU64 d off = byteArrayReadU64 ba 0 := by
    simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.zero_add, Nat.reduceAdd]
    rw [show byteArrayRead d off = byteArrayRead d (off + 0) from rfl]
    simp only [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega), hb 0 (by omega), hb 1 (by omega), hb 2 (by omega),
      hb 3 (by omega), hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  have mem : ∀ k : Nat, k < (8 : UInt64).toNat → byteArrayRead ba k = st.mem (base + UInt64.ofNat k) :=
    fun k hk => by rw [hb k hk, writeU64_mem_byte _ _ _ hk]
  have := rb_u64_of_mem (off := 0) mem ⟨by decide, by decide⟩ (by decide)
  rw [same, show (0 : Nat) = (0 : UInt64).toNat from rfl, this]
  show st.readU64 (base + 0) = v
  rw [UInt64.add_zero]
  exact readU64_writeU64_self _ _ _

theorem readU64_patch_self (d : ByteArray) (off : Nat) (v : UInt64) (fit : off + 8 ≤ d.size) :
    byteArrayReadU64 (patch d off v) off = v :=
  readU64_of_bytes _ _ _ fun k hk => by
    rw [patch_read d off v (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem readU64_patch_ne (d : ByteArray) (off off' : Nat) (v : UInt64) (sep : off + 8 ≤ off' ∨ off' + 8 ≤ off)
    (fit : off' + 8 ≤ d.size) : byteArrayReadU64 (patch d off v) off' = byteArrayReadU64 d off' := by
  have h : ∀ k < 8, byteArrayRead (patch d off v) (off' + k) = byteArrayRead d (off' + k) := fun k hk => by
    rw [patch_read d off v (by omega), if_neg (by omega)]
  have h0 : byteArrayRead (patch d off v) off' = byteArrayRead d off' := h 0 (by omega)
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd, h0, h 1 (by omega),
    h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-! ### One step at a time

`Meaning` of a whole handler is found by instance search and substituted by simp. Both grow
exponentially with the handler. Taking the success apart one step at a time does not. -/

theorem run_bind_ok {m : Step ι α} {k : α → Step ι β} {p : Cursor ι} {sc : Ptr} {s s' : SvmState} {b : β}
    (h : (m >>= k).run p sc s = .ok b s') : ∃ a t, m.run p sc s = .ok a t ∧ (k a).run p sc t = .ok b s' := by
  change (match m.run p sc s with
    | .ok a t => (k a).run p sc t
    | .err e t => .err e t) = .ok b s' at h
  split at h
  next a t first => exact ⟨a, t, first, h⟩
  next => cases h

/-- The first step of a successful handler: what it needs, what it gives, and the rest of the run. -/
theorem Step.next {m : Step ι α} [meaning : Meaning m] {k : α → Step ι β} {p : Cursor ι} {sc : Ptr}
    {x : Inputs ι} {s s' : SvmState} {b : β} (r : Rel 16 p x s) (run : (m >>= k).run p sc s = .ok b s')
    (safe : meaning.safe x) :
    ∃ a x' t, meaning.Runs x a x' ∧ Rel 16 p x' t ∧ (k a).run p sc t = .ok b s' := by
  obtain ⟨a, t, first, rest⟩ := run_bind_ok run
  obtain ⟨x', runs, r'⟩ := meaning.sound p sc x s a t r safe first
  exact ⟨a, x', t, runs, r', rest⟩

end LeanSVM.Verify.StepSpike
