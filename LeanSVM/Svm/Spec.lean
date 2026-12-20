/-!
# LeanSVM.Svm.Spec

Minimal, kernel-pure audited SVM account-database specification layer (zero external imports).
Provides little-endian byte fields, account database, instructions, declared handlers (`V`/`C`/`E`/`H`),
the foreign-program ownership rule (`OwnRule`/`Prog`/`World`), single-step and multi-step world traces
(`Step`/`Reach`), and core readback/frame lemmas.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

abbrev Key := BitVec 256

structure Acct where
  owner : Key
  lamports : Nat
  data : ByteArray

abbrev Db := Key → Acct

structure Ix where
  prog : Key
  keys : Array Key
  signer : Array Bool
  writable : Array Bool
  data : ByteArray
  slot : Nat

abbrev Ix.isSigner (ix : Ix) : Array Bool := ix.signer
abbrev Ix.isWritable (ix : Ix) : Array Bool := ix.writable

def Ix.key (ix : Ix) (i : Nat) : Key :=
  ix.keys.getD i 0

/-- Account `k` signed instruction `ix`. -/
def Ix.signs (ix : Ix) (k : Key) : Prop :=
  ∃ i : Nat, ix.keys[i]? = some k ∧ ix.signer[i]? = some true

abbrev W64 : Nat := 2 ^ 64

/-- Wrapping 64-bit unsigned subtraction on arbitrary natural numbers. -/
def sub64 (a b : Nat) : Nat :=
  (a % W64 + W64 - b % W64) % W64

/-- Byte at index `i` (0 when out of range). -/
def bt (d : ByteArray) (i : Nat) : Nat :=
  (d.data.getD i 0).toNat

/-- Little-endian `w`-byte unsigned integer at offset `o`. -/
def rd (d : ByteArray) (o : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => bt d o + 256 * rd d (o + 1) w

/-- Write `v mod 256^w` as a `w`-byte little-endian integer at offset `o`. -/
def wr (d : ByteArray) (o : Nat) : Nat → Nat → ByteArray
  | 0, _ => d
  | w + 1, v => wr (d.set! o (.ofNat v)) (o + 1) w (v / 256)

/-- Zero-initialized `n`-byte buffer with `(offset, width, value)` fields written in order. -/
def bytesOf (n : Nat) (fs : List (Nat × Nat × Nat)) : ByteArray :=
  fs.foldl (fun d f => wr d f.1 f.2.1 f.2.2) ⟨Array.replicate n 0⟩

def u64At (a : Acct) (o : Nat) : Nat :=
  rd a.data o 8

def keyOf (n : Nat) : Key :=
  BitVec.ofNat 256 n

def keyAt (a : Acct) (o : Nat) : Key :=
  keyOf (rd a.data o 32)

/-- Floor of `a * b / c` (0 when `c = 0`). -/
def mulDiv (a b c : Nat) : Nat :=
  a * b / c

/-- Ceiling of `a * b / c` (0 when `c = 0` and `a * b % c = 0`). -/
def mulDivC (a b c : Nat) : Nat :=
  if a * b % c = 0 then a * b / c else a * b / c + 1

mutual
/-- Pre-state and instruction value expressions with wrapping 64-bit arithmetic. -/
inductive V where
  | lit (n : Nat)
  | fld (i o w : Nat)
  | lam (i : Nat)
  | owner (i : Nat)
  | dlen (i : Nat)
  | arg (o w : Nat)
  | ixlen
  | key (i : Nat)
  | prog
  | slot
  | add (a b : V)
  | sub (a b : V)
  | mulDiv (a b c : V)
  | mulDivC (a b c : V)
  | half (a : V)
  | odd (a : V)
  | ite (c : C) (a b : V)
  | kfld (k : V) (o w : Nat)
  | kowner (k : V)
  | klen (k : V)

/-- Boolean guard checks on pre-state and instruction metadata. -/
inductive C where
  | signer (i : Nat)
  | writable (i : Nat)
  | nodup (n : Nat)
  | nAccsGe (n : Nat)
  | noCarry (a b : V)
  | mdFits (a b c : V)
  | mdcFits (a b c : V)
  | le (a b : V)
  | eq (a b : V)
  | not (c : C)
  | and (c d : C)
  | or (c d : C)
  | inTrail (k : V) (i : Nat)
end

mutual
def eval (ix : Ix) (db : Db) : V → Nat
  | .lit n => n
  | .fld i o w => rd (db (ix.key i)).data o w
  | .lam i => (db (ix.key i)).lamports
  | .owner i => (db (ix.key i)).owner.toNat
  | .dlen i => (db (ix.key i)).data.size
  | .arg o w => rd ix.data o w
  | .ixlen => ix.data.size
  | .key i => (ix.key i).toNat
  | .prog => ix.prog.toNat
  | .slot => ix.slot
  | .add a b => (eval ix db a + eval ix db b) % W64
  | .sub a b => sub64 (eval ix db a) (eval ix db b)
  | .mulDiv a b c => mulDiv (eval ix db a) (eval ix db b) (eval ix db c) % W64
  | .mulDivC a b c => mulDivC (eval ix db a) (eval ix db b) (eval ix db c) % W64
  | .half a => eval ix db a / 2
  | .odd a => eval ix db a % 2
  | .ite c a b => if evalC ix db c then eval ix db a else eval ix db b
  | .kfld k o w => rd (db (keyOf (eval ix db k))).data o w
  | .kowner k => (db (keyOf (eval ix db k))).owner.toNat
  | .klen k => (db (keyOf (eval ix db k))).data.size

def evalC (ix : Ix) (db : Db) : C → Bool
  | .signer i => ix.signer.getD i false
  | .writable i => ix.writable.getD i false
  | .nodup n =>
      (List.range n).all fun i => (List.range n).all fun j => i == j || ix.key i != ix.key j
  | .nAccsGe n => decide (n ≤ ix.keys.size)
  | .noCarry a b => decide (eval ix db a + eval ix db b < W64)
  | .mdFits a b c => decide (mulDiv (eval ix db a) (eval ix db b) (eval ix db c) < W64)
  | .mdcFits a b c => decide (mulDivC (eval ix db a) (eval ix db b) (eval ix db c) < W64)
  | .le a b => decide (eval ix db a ≤ eval ix db b)
  | .eq a b => eval ix db a == eval ix db b
  | .not c => !evalC ix db c
  | .and c d => evalC ix db c && evalC ix db d
  | .or c d => evalC ix db c || evalC ix db d
  | .inTrail k i => (ix.keys.toList.drop i).any fun x => x == keyOf (eval ix db k)
end

/-- Declared handler effects: data-field write or lamport update. -/
inductive E where
  | put (i o w : Nat) (v : V)
  | lam (i : Nat) (v : V)

/-- Declared handler: ordered checks, effects evaluated on pre-state, and optional CPI. -/
structure H where
  checks : List (C × Nat)
  effs : List E
  cpi : Option (C × Nat × List Nat × Nat × List (Nat × Nat × V)) := none

def firstFail (ix : Ix) (db : Db) : List (C × Nat) → Option Nat
  | [] => none
  | (c, e) :: cs => if evalC ix db c then firstFail ix db cs else some e

def upd (db : Db) (k : Key) (f : Acct → Acct) : Db :=
  fun k' => if k' = k then f (db k) else db k'

def ap1 (ix : Ix) (db0 : Db) : E → Db → Db
  | .put i o w v, db => upd db (ix.key i) fun a => { a with data := wr a.data o w (eval ix db0 v) }
  | .lam i v, db => upd db (ix.key i) fun a => { a with lamports := eval ix db0 v }

def applyE (ix : Ix) (db0 : Db) : List E → Db → Db
  | [], db => db
  | e :: es, db => applyE ix db0 es (ap1 ix db0 e db)

def cpiIx (ix : Ix) (db : Db) (t : Nat) (accs : List Nat) (n : Nat)
    (ds : List (Nat × Nat × V)) : Ix :=
  { prog := ix.key t
    keys := (accs.map ix.key).toArray
    signer := (accs.map fun i => ix.signer.getD i false).toArray
    writable := (accs.map fun i => ix.writable.getD i false).toArray
    data := bytesOf n (ds.map fun d => (d.1, d.2.1, eval ix db d.2.2))
    slot := ix.slot }

/-- Runtime ownership rule for program `q`: accounts not owned by `q` keep their owner and data,
    and any account whose owner changes ends with zeroed data. -/
def OwnRule (q : Key) (db post : Db) : Prop :=
  ∀ k, ((db k).owner ≠ q → (post k).owner = (db k).owner ∧ (post k).data = (db k).data) ∧
       ((post k).owner ≠ (db k).owner → ∀ j, bt (post k).data j = 0)

/-- Any program transition respecting the runtime ownership rule for `pid`. -/
abbrev Prog (pid : Key) :=
  { f : Ix → Db → Except Nat Db // ∀ ix db post, f ix db = .ok post → OwnRule pid db post }

/-- Arbitrary foreign programs constrained only by `OwnRule`. -/
abbrev World := (q : Key) → Prog q

/-- Execute one declared handler `h`. Self-CPI fails closed with error `0`. -/
def run (Wd : World) (h : H) (ix : Ix) (db : Db) : Except Nat Db :=
  match firstFail ix db h.checks with
  | some e => .error e
  | none =>
    let db1 := applyE ix db h.effs db
    match h.cpi with
    | none => .ok db1
    | some (g, t, accs, n, ds) =>
      if evalC ix db g then
        if ix.key t = ix.prog then .error 0
        else (Wd (ix.key t)).1 (cpiIx ix db t accs n ds) db1
      else .ok db1

/-- Single world transition: either `prg` for `p`, or any foreign program `q ≠ p` in `Wd`. -/
inductive Step (Wd : World) (p : Key) (prg : Ix → Db → Except Nat Db) : Db → Db → Prop
  | own {db post} (ix : Ix) : ix.prog = p → prg ix db = .ok post → Step Wd p prg db post
  | other {db post} (q : Key) (ix : Ix) :
      q ≠ p → (Wd q).1 ix db = .ok post → Step Wd p prg db post

/-- Multi-step world trace: reflexive-transitive closure of `Step`. -/
inductive Reach (Wd : World) (p : Key) (prg : Ix → Db → Except Nat Db) : Db → Db → Prop
  | refl (db) : Reach Wd p prg db db
  | step {db mid post} : Reach Wd p prg db mid → Step Wd p prg mid post → Reach Wd p prg db post

/-! ### Core Readback, Frame, and Trace Lemmas -/

theorem upd_same (db : Db) (k : Key) (f : Acct → Acct) :
    upd db k f k = f (db k) := by
  simp [upd]

theorem upd_ne (db : Db) (k k' : Key) (f : Acct → Acct) (h : k' ≠ k) :
    upd db k f k' = db k' := by
  simp [upd, h]

theorem firstFail_none_iff (ix : Ix) (db : Db) (cs : List (C × Nat)) :
    firstFail ix db cs = none ↔ ∀ ce ∈ cs, evalC ix db ce.1 = true := by
  induction cs with
  | nil => simp [firstFail]
  | cons ce rest ih =>
    cases ce with
    | mk c e =>
      simp only [firstFail, List.mem_cons, forall_eq_or_imp]
      cases hc : evalC ix db c
      · simp
      · simp [ih]

private theorem set!_size (d : ByteArray) (i : Nat) (b : UInt8) :
    (d.set! i b).size = d.size := by
  cases d with
  | mk data =>
    change (data.setIfInBounds i b).size = data.size
    exact Array.size_setIfInBounds

theorem wr_size (d : ByteArray) (o w v : Nat) : (wr d o w v).size = d.size := by
  induction w generalizing d o v with
  | zero => rfl
  | succ w ih =>
    simp only [wr, ih, set!_size]

private theorem bt_set!_same (d : ByteArray) (i : Nat) (b : UInt8) (hi : i < d.size) :
    bt (d.set! i b) i = b.toNat := by
  cases d with
  | mk data =>
    have h1 : i < data.size := hi
    change ((data.setIfInBounds i b).getD i 0).toNat = b.toNat
    simp [Array.getD, h1]

private theorem bt_set!_ne (d : ByteArray) (i j : Nat) (b : UInt8) (hne : j ≠ i) :
    bt (d.set! i b) j = bt d j := by
  cases d with
  | mk data =>
    change ((data.setIfInBounds i b).getD j 0).toNat = (data.getD j 0).toNat
    simp only [Array.getD, Array.size_setIfInBounds]
    by_cases hj : j < data.size
    · simp [hj, hne.symm]
    · simp [hj]

theorem bt_wr_disjoint (d : ByteArray) (o w v j : Nat) (h : j < o ∨ o + w ≤ j) :
    bt (wr d o w v) j = bt d j := by
  induction w generalizing d o v with
  | zero => rfl
  | succ w ih =>
    have hne : j ≠ o := by omega
    have hrest : j < o + 1 ∨ o + 1 + w ≤ j := by omega
    simp only [wr, ih _ _ _ hrest, bt_set!_ne d o j _ hne]

theorem rd_wr_disjoint (d : ByteArray) (o₁ w₁ v o₂ w₂ : Nat)
    (h : o₂ + w₂ ≤ o₁ ∨ o₁ + w₁ ≤ o₂) :
    rd (wr d o₁ w₁ v) o₂ w₂ = rd d o₂ w₂ := by
  induction w₂ generalizing o₂ with
  | zero => rfl
  | succ w₂ ih =>
    have hb : o₂ < o₁ ∨ o₁ + w₁ ≤ o₂ := by omega
    have hr : o₂ + 1 + w₂ ≤ o₁ ∨ o₁ + w₁ ≤ o₂ + 1 := by omega
    simp only [rd, bt_wr_disjoint d o₁ w₁ v o₂ hb, ih (o₂ + 1) hr]

theorem rd_wr_same (d : ByteArray) (o w v : Nat) (h : o + w ≤ d.size) :
    rd (wr d o w v) o w = v % 256 ^ w := by
  induction w generalizing d o v with
  | zero => simp [rd, Nat.mod_one]
  | succ w ih =>
    have ho : o < d.size := by omega
    have hr : o + 1 + w ≤ (d.set! o (.ofNat v)).size := by
      rw [set!_size]
      omega
    have hdisj : o < o + 1 ∨ o + 1 + w ≤ o := Or.inl (Nat.lt_succ_self o)
    simp only [wr, rd, bt_wr_disjoint _ (o + 1) w (v / 256) o hdisj, bt_set!_same d o _ ho,
      ih _ (o + 1) (v / 256) hr]
    have hbyte : (UInt8.ofNat v).toNat = v % 256 := by simp
    rw [hbyte, Nat.pow_succ', Nat.mod_mul]

theorem rd_lt (d : ByteArray) (o w : Nat) : rd d o w < 256 ^ w := by
  induction w generalizing o with
  | zero => simp [rd]
  | succ w ih =>
    have hb : bt d o < 256 := (d.data.getD o 0).toNat_lt
    have hr : rd d (o + 1) w < 256 ^ w := ih (o + 1)
    simp only [rd, Nat.pow_succ']
    omega

theorem sub64_wrap_test : sub64 0 (W64 + 1) = W64 - 1 := by
  decide

theorem Reach.trans {Wd : World} {p : Key} {prg : Ix → Db → Except Nat Db} {a b c : Db}
    (hab : Reach Wd p prg a b) (hbc : Reach Wd p prg b c) : Reach Wd p prg a c := by
  induction hbc with
  | refl => exact hab
  | step _ hs ih => exact ih.step hs

theorem Reach.ind {Wd : World} {p : Key} {prg : Ix → Db → Except Nat Db}
    {P : Db → Prop} {db0 db : Db}
    (h0 : P db0)
    (hOwn : ∀ ix mid post, P mid → ix.prog = p → prg ix mid = .ok post → P post)
    (hOther : ∀ q ix mid post, P mid → q ≠ p → (Wd q).1 ix mid = .ok post → P post)
    (hr : Reach Wd p prg db0 db) : P db := by
  induction hr with
  | refl => exact h0
  | step _ hs ih =>
    cases hs with
    | own ix hp hok => exact hOwn ix _ _ ih hp hok
    | other q ix hne hok => exact hOther q ix _ _ ih hne hok

/-- Non-vacuity witness semantically pairing a promise's premises, extra non-triviality,
    and its postcondition (`∃ x, Pre x ∧ Extra x ∧ Post x`). -/
def Witnessed.{u} {α : Type u} (Pre Post Extra : α → Prop) : Prop :=
  ∃ x, Pre x ∧ Extra x ∧ Post x

theorem Witnessed.of_promise.{u} {α : Type u} {Pre Post Extra : α → Prop}
    (hProm : ∀ x, Pre x → Post x) (x : α) (hPre : Pre x) (hExtra : Extra x) :
    Witnessed Pre Post Extra :=
  ⟨x, hPre, hExtra, hProm x hPre⟩

theorem Reach.preserves_inv {W : World} {p : Key} {step : Ix → Db → Except Nat Db}
    {Inv : Db → Prop}
    (hOwn : ∀ ix db post, ix.prog = p → step ix db = .ok post → Inv db → Inv post)
    (hOther : ∀ q ix db post, q ≠ p → (W q).1 ix db = .ok post → Inv db → Inv post)
    {db post : Db} (hR : Reach W p step db post) (hInv : Inv db) : Inv post :=
  hR.ind hInv
    (fun ix mid post hInvMid hp hok => hOwn ix mid post hp hok hInvMid)
    (fun q ix mid post hInvMid hne hok => hOther q ix mid post hne hok hInvMid)

end LeanSVM.Svm
