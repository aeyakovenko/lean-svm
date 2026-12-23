import LeanSVM.Verify.Query
import LeanSVM.Verify.Memory

/-!
# Calculate apart (`lean-svm#191`)

A `Scalar` calculation as one sBPF function of two pointers: it reads its argument as words at `i`, runs the
calculation as it stands, and writes the result as words at `o`. A loop keeps only the two pointers.

**What an author writes.** One `InMemory` line per record; the function

```
@[noinline] def fillFn (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [Apart.body, step, InMemory.load, InMemory.store, InMemory.size, <the calculation's names>]
    (Apart.body step i o)
theorem fillFn_eq : fillFn = Apart.body step := by funext i o; unfold fillFn; exact DslEvent.verifiedBody_eq ..
```

and then `Apart.body_eq` says what a call does, for all inputs.

**What certifies** is the calculation fully unrolled in that one function, which loads its own inputs: it needs no
helper functions and no `@[noinline]` marks. `ApartTest` is a small example with a loop.

**Where the two buffers are** is the caller's part: `stackAlloc`ed once, before a loop, and after the handler's last
call to another program. Before a call they would move the stack pointer that the callee sees, and hand it their bytes.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify.Query

/-- A value of `α` as words in memory: its fields in order. -/
class InMemory (α : Type) where
  /-- The length in bytes, as the compiled code adds it to pointers. -/
  size : UInt64
  /-- The same length as a number, for the laws: they hold where the value does not reach past the last address. -/
  bytes : Nat
  size_eq : size.toNat = bytes % 2 ^ 64
  load : Ptr → SolanaM α
  store : Ptr → α → SolanaM Unit
  /-- What `load` gives, and what `store` leaves behind. Neither fails. -/
  read : SvmState → Ptr → α
  write : SvmState → Ptr → α → SvmState
  load_eq : ∀ p s, load p s = .ok (read s p) s
  store_eq : ∀ p a s, store p a s = .ok () (write s p a)
  read_write : ∀ s p a, p.toNat + bytes < 2 ^ 64 → read (write s p a) p = a
  /-- `read` looks at the bytes of the value only. -/
  read_local : ∀ s t p, p.toNat + bytes < 2 ^ 64 →
    (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + bytes → s.mem x = t.mem x) → read s p = read t p
  /-- `write` changes memory, and only the bytes of the value. -/
  frame : ∀ s p a, write s p a = { s with mem := (write s p a).mem }
  outside : ∀ s p a x, p.toNat + bytes < 2 ^ 64 → x.toNat < p.toNat ∨ p.toNat + bytes ≤ x.toNat →
    (write s p a).mem x = s.mem x

namespace InMemory

private theorem at_offset {p n : UInt64} {k : Nat} (hn : n.toNat = k % 2 ^ 64) (h : p.toNat + k < 2 ^ 64) :
    (p + n).toNat = p.toNat + k := by
  rw [UInt64.toNat_add, hn, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

@[inline] instance word : InMemory UInt64 where
  size := 8
  bytes := 8
  size_eq := rfl
  load p := loadU64 p
  store p a := storeU64 p 0 a
  read s p := s.readU64 (p + 0)
  write s p a := s.writeU64 (p + 0) a
  load_eq _ _ := rfl
  store_eq _ _ _ := rfl
  read_write s p a _ := SvmState.readU64_writeU64_same s (p + 0) a
  read_local s t p hp same := by
    have e : p + 0 = p := by simp
    rw [e]
    refine readU64_eq_of_memEqRange (by omega) (fun x hx => same x ?_ ?_)
    · exact hx.1
    · exact hx.2
  frame _ _ _ := rfl
  outside s p a x hp out := by
    have e : p + 0 = p := by simp
    rw [e]
    refine SvmState.mem_writeU64_outside s p x a ?_ ?_
    · have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
      rw [UInt64.le_iff_toNat_le]; omega
    · have h8 : (p + 8).toNat = p.toNat + 8 := at_offset (k := 8) rfl hp
      rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h8]; exact out

/-- A type that is another one in a different dress: a record as the tuple of its fields, a `Bool` as a word. -/
@[inline, reducible] def iso {α β : Type} [InMemory β] (to : α → β) (of : β → α) (h : ∀ a, of (to a) = a) :
    InMemory α where
  size := size β
  bytes := bytes β
  size_eq := size_eq
  load p := load p >>= fun b => Pure.pure (of b)
  store p a := store p (to a)
  read s p := of (read s p)
  write s p a := write s p (to a)
  load_eq p s := by simp only [Bind.bind, SolanaM.bind, load_eq]; rfl
  store_eq p a s := store_eq p (to a) s
  read_write s p a hp := by rw [read_write s p (to a) hp, h]
  read_local s t p hp same := by rw [read_local s t p hp same]
  frame s p a := frame s p (to a)
  outside s p a x := outside s p (to a) x

/-- A `Bool` as a word. Out of line: written as a branch inside a loop, strict certification refuses the program. -/
@[noinline] def boolWord (b : Bool) : UInt64 := if b then 1 else 0

@[inline] instance bool : InMemory Bool := iso boolWord (· == 1) (by decide)

@[inline] instance prod {α β : Type} [InMemory α] [InMemory β] : InMemory (α × β) where
  size := size α + size β
  bytes := bytes α + bytes β
  size_eq := by rw [UInt64.toNat_add, size_eq (α := α), size_eq (α := β), ← Nat.add_mod]
  load p := load p >>= fun a => load (p + size α) >>= fun b => Pure.pure (a, b)
  store p x := store p x.1 >>= fun _ => store (p + size α) x.2
  read s p := (read s p, read s (p + size α))
  write s p x := write (write s p x.1) (p + size α) x.2
  load_eq p s := by simp only [Bind.bind, SolanaM.bind, load_eq]; rfl
  store_eq p x s := by simp only [Bind.bind, SolanaM.bind, store_eq]
  read_write s p x hp := by
    have hq : (p + size α).toNat = p.toNat + bytes α := at_offset size_eq (by omega)
    refine Prod.ext ?_ (read_write _ _ _ (by omega))
    have keep : read (α := α) (write (write s p x.1) (p + size α) x.2) p = read (write s p x.1) p :=
      read_local _ _ p (by omega) fun y _ hy => outside _ _ _ _ (by omega) (.inl (by omega))
    exact keep.trans (read_write s p x.1 (by omega))
  read_local s t p hp same := by
    have hq : (p + size α).toNat = p.toNat + bytes α := at_offset size_eq (by omega)
    exact Prod.ext (read_local s t p (by omega) fun y h1 h2 => same y h1 (by omega))
      (read_local s t _ (by omega) fun y h1 h2 => same y (by omega) (by omega))
  frame s p x := by
    rw [frame (write s p x.1), frame s p x.1]
  outside s p x y hp out := by
    have hq : (p + size α).toNat = p.toNat + bytes α := at_offset size_eq (by omega)
    rw [outside _ _ _ _ (by omega) (by omega), outside s p x.1 y (by omega) (by omega)]

end InMemory

namespace Apart
variable {α β : Type} [InMemory α] [InMemory β]

/-- The text of the function that is compiled on its own. -/
@[inline] def body (f : α → Scalar β) (i o : Ptr) : SolanaM Unit := do
  let a ← InMemory.load i
  let b ← (f a).run
  InMemory.store o b

/-- It reads `a` at `i`. If `f a` fails, it fails with that error and nothing has changed; else it writes `f a` at `o`
and changes nothing else. A loop that keeps `a` in memory needs only this. -/
theorem body_eq (f : α → Scalar β) (i o : Ptr) (s : SvmState) :
    body f i o s = match (f (InMemory.read s i)).eval with
      | .ok b => .ok () (InMemory.write s o b)
      | .error e => .err e s := by
  simp only [body, Bind.bind, SolanaM.bind, InMemory.load_eq]
  rw [(f (InMemory.read s i)).valid s]
  cases (f (InMemory.read s i)).eval with
  | ok b => simp only [Query.result, InMemory.store_eq]
  | error e => rfl

/-- The caller, with a buffer for the argument and the result: put, call, take. -/
@[inline] def call (fn : Ptr → Ptr → SolanaM Unit) (buf : Ptr) (a : α) : SolanaM β := do
  InMemory.store buf a
  fn buf (buf + InMemory.size α)
  InMemory.load (buf + InMemory.size α)

/-- The call gives what `f a` gives. The state differs from the one before only in the bytes of the buffer. -/
theorem call_spec (f : α → Scalar β) (fn : Ptr → Ptr → SolanaM Unit) (hfn : fn = body f) (buf : Ptr) (a : α)
    (s : SvmState) (room : buf.toNat + InMemory.bytes α + InMemory.bytes β < 2 ^ 64) :
    ∃ s', s' = { s with mem := s'.mem } ∧
      (∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + InMemory.bytes α + InMemory.bytes β ≤ x.toNat →
        s'.mem x = s.mem x) ∧
      call fn buf a s = Query.result s' (f a).eval := by
  have ho : (buf + InMemory.size α).toNat = buf.toNat + InMemory.bytes α := by
    rw [UInt64.toNat_add, InMemory.size_eq (α := α),
      Nat.mod_eq_of_lt (show InMemory.bytes α < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have argument : InMemory.read (InMemory.write s buf a) buf = a := InMemory.read_write s buf a (by omega)
  have step : call (β := β) fn buf a s = (body f buf (buf + InMemory.size α) >>= fun _ =>
      InMemory.load (buf + InMemory.size α)) (InMemory.write s buf a) := by
    simp only [call, hfn, Bind.bind, SolanaM.bind, InMemory.store_eq]
  have first : ∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + InMemory.bytes α + InMemory.bytes β ≤ x.toNat →
      (InMemory.write s buf a).mem x = s.mem x :=
    fun x hx => InMemory.outside s buf a x (by omega) (by omega)
  simp only [step, Bind.bind, SolanaM.bind, body_eq, argument]
  cases (f a).eval with
  | error e => exact ⟨_, InMemory.frame s buf a, first, rfl⟩
  | ok b =>
    refine ⟨InMemory.write (InMemory.write s buf a) (buf + InMemory.size α) b, ?_, fun x hx => ?_, ?_⟩
    · rw [InMemory.frame (InMemory.write s buf a), InMemory.frame s buf a]
    · rw [InMemory.outside _ _ _ _ (by omega) (by omega)]
      exact first x hx
    · simp only [InMemory.load_eq, Query.result]
      rw [InMemory.read_write _ _ _ (by omega)]

end Apart
end LeanSVM.Verify
