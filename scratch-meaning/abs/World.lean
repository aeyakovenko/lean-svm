import LeanSVM.Compiler.MeaningAbs

set_option autoImplicit false

/-! What a program's equations are stated over. Written for the operations of the spike's fixture. -/

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning

/-- The source side: an action type and the operations the fixture uses. -/
structure Ops where
  S : Type → Type
  sbind : {α β : Type} → S α → (α → S β) → S β
  load : UInt64 → S UInt64
  store : UInt64 → UInt64 → S Unit
  bump : UInt64 → S Unit
  sum : UInt64 → UInt64 → UInt64 → S UInt64
  add : UInt64 → UInt64 → UInt64
  land : UInt64 → UInt64 → UInt64
  eq : UInt64 → UInt64 → Bool
  lt : UInt64 → UInt64 → Prop
  decLt : ∀ a b, Decidable (lt a b)

attribute [instance] Ops.decLt

/-- The two sides together, with the only facts the equations use. -/
structure World where
  I : Iface
  o : Ops
  lift : {α : Type} → (α → MonoVal) → o.S α → I.M
  bind_val : ∀ v f, I.bind (I.ret v) f = f v
  bind_ret : ∀ x, I.bind x (fun v => I.ret v) = x
  app_load : ∀ a, I.app `LeanSVM.rawLoadU64 [.scalar a, .erased] = lift .scalar (o.load a)
  app_store : ∀ a v, I.app `LeanSVM.rawStoreU64 [.scalar a, .scalar v, .erased]
    = lift (fun _ => .erased) (o.store a v)
  app_add : ∀ a b, I.app `UInt64.add [.scalar a, .scalar b] = I.ret (.scalar (o.add a b))
  app_land : ∀ a b, I.app `UInt64.land [.scalar a, .scalar b] = I.ret (.scalar (o.land a b))
  app_eq : ∀ a b, I.app `UInt64.decEq [.scalar a, .scalar b] = I.ret (.scalar (boolW (o.eq a b)))
  app_lt : ∀ a b, I.app `UInt64.decLt [.scalar a, .scalar b] = I.ret (.scalar (boolW (@decide (o.lt a b) (o.decLt a b))))
  app_bump : ∀ p, I.app `Spike.bump [.scalar p, .erased] = lift (fun _ => .erased) (o.bump p)
  app_sum : ∀ p n a, I.app `Spike.sum [.scalar p, .scalar n, .scalar a, .erased]
    = lift .scalar (o.sum p n a)
  bind_load : ∀ {β : Type} (enc : β → MonoVal) (a : UInt64) (f : UInt64 → o.S β) K,
    (∀ v, K (.ctor 0 [.scalar v, .erased]) = lift enc (f v)) →
      I.bind (lift .scalar (o.load a)) K = lift enc (o.sbind (o.load a) f)
  bind_store : ∀ {β : Type} (enc : β → MonoVal) (a v : UInt64) (f : Unit → o.S β) K,
    (∀ u, K (.ctor 0 [.erased, .erased]) = lift enc (f u)) →
      I.bind (lift (fun _ => .erased) (o.store a v)) K = lift enc (o.sbind (o.store a v) f)
  bind_sum : ∀ {β : Type} (enc : β → MonoVal) (p n a : UInt64) (f : UInt64 → o.S β) K,
    (∀ v, K (.ctor 0 [.scalar v, .erased]) = lift enc (f v)) →
      I.bind (lift .scalar (o.sum p n a)) K = lift enc (o.sbind (o.sum p n a) f)
  bind_bump : ∀ {β : Type} (enc : β → MonoVal) (p : UInt64) (f : Unit → o.S β) K,
    (∀ u, K (.ctor 0 [.erased, .erased]) = lift enc (f u)) →
      (∀ c, K (.ctor 1 [.scalar c, .erased]) = I.ret (.ctor 1 [.scalar c, .erased])) →
        I.bind (lift (fun _ => .erased) (o.bump p)) K = lift enc (o.sbind (o.bump p) f)
