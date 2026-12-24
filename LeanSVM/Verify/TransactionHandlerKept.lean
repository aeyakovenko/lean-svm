import LeanSVM.Verify.TransactionHandler

/-!
# A record that a `Handler` keeps over a whole history (`lean-svm#196`)

`Handler.entryKeepsGiven` leaves to the author one question for each account that the handler writes: if this account is
the record, does what is written keep it? With `Kept.record` and `Transactions.between` the answers make a promise about
any history. The handler makes no call.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

variable {pid key : Pubkey} {size : Nat} {P : Nat → ByteArray → Prop}
  {allowed : List TxAccMeta → List Pubkey → ByteArray → Prop} {k n : Nat} {len : UInt64} {α β : Type}

private theorem size_afterWrites (a : ChainAcct) (fields : Contract.Words) :
    (afterWrites a fields).size = a.data.size :=
  ((Contract.words Pubkey.zero fields).metadata (fun _ => a) Pubkey.zero).2.2.2

/-- A handler that makes no call keeps the record at `key` while `known` holds before the instruction, if each of its
writes does. A step may use `Known known x slot`: the accounts were read from a chain that has it. -/
theorem Handler.entryKeepsGiven {known : Chain → Prop} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bound : ∀ now, (h now).toUpdateN.Bounded)
    (quiet : ∀ now v new p, (h now).after v now new p = Pure.pure ()) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β)
      (i : Fin k), Known known x slot → allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
      (∀ p ∈ (h slot).specs, p.2.Sat x p.1) → (h slot).read.eval x = .ok v →
      ((h slot).compute v slot).eval = .ok new → x.key ((h slot).targets i) = key →
      (x.acct ((h slot).targets i)).data.size = size → P slot.toNat (x.acct ((h slot).targets i)).data →
      P slot.toNat (afterWrites (x.acct ((h slot).targets i)) ((h slot).fields i v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeepsGiven known pid key size P (Handler.entry h getClockSlot dupErr) allowed := by
  intro c ms sg ix st post kn ⟨a, get, own, sized, lam, holds⟩ ok bounds same stack now none run
  obtain ⟨count, v, new, -, saw, sat, read, compute, -, wrote⟩ :=
    Handler.ran_no_call h (safe _) (bound _) (quiet _) bounds same stack now none run fits
  generalize trailingInputs c ms sg ix pid (prefixIndex n count) n = x at saw sat read compute wrote
  by_cases hit : ∃ i, x.key ((h c.slot).targets i) = key
  · obtain ⟨i, target⟩ := hit
    have old : x.acct ((h c.slot).targets i) = a := by
      rw [saw.acct, target]
      simp [Chain.acctOrEmpty, get]
    have after := wrote.written _ (List.mem_ofFn.mpr ⟨i, rfl⟩) a (target ▸ get)
    rw [target] at after
    refine ⟨_, after, own, (size_afterWrites _ _).trans sized, lam, ?_⟩
    rw [wrote.slot]
    exact old ▸ step ms sg x c.slot v new i ⟨c, kn, rfl, saw.acct⟩ (saw.data ▸ ok) saw.keys sat read compute target
      (old.symm ▸ sized) (old.symm ▸ holds)
  · refine ⟨a, wrote.kept key a get fun member => ?_, own, sized, lam, wrote.slot ▸ holds⟩
    obtain ⟨p, listed, is⟩ := List.mem_map.mp member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
    exact hit ⟨i, is⟩

/-- `entryKeepsGiven` with nothing known. -/
theorem Handler.entryKeeps (h : UInt64 → Handler k (Fin n) len α β)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bound : ∀ now, (h now).toUpdateN.Bounded)
    (quiet : ∀ now v new p, (h now).after v now new p = Pure.pure ()) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β)
      (i : Fin k), allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
      (∀ p ∈ (h slot).specs, p.2.Sat x p.1) → (h slot).read.eval x = .ok v →
      ((h slot).compute v slot).eval = .ok new → x.key ((h slot).targets i) = key →
      (x.acct ((h slot).targets i)).data.size = size → P slot.toNat (x.acct ((h slot).targets i)).data →
      P slot.toNat (afterWrites (x.acct ((h slot).targets i)) ((h slot).fields i v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeeps pid key size P (Handler.entry h getClockSlot dupErr) allowed :=
  (Handler.entryKeepsGiven h safe bound quiet dupErr (known := fun _ => True)
    (fun ms sg x slot v new i _ => step ms sg x slot v new i) fits).entryKeeps

/-! ### Accounts of other programs -/

/-- Every successful run of `entry` leaves the accounts of other programs their owner and data. Their lamports can
    only grow. -/
def KeepsForeign (entry : Ptr → SolanaM Unit) (pid : Pubkey) : Prop :=
  ∀ c ms sg ix c' calls, AgaveTxBounds c ms sg ix → RanCalling entry c ms sg ix pid c' calls →
    ∀ key a, c.accts key = some a → a.owner ≠ pid →
      ∃ lamports, a.lamports.toNat ≤ lamports.toNat ∧ c'.accts key = some { a with lamports }

theorem KeepsForeign.rows {rows : CheckedDispatch.OpcodeRows} {bad : UInt64}
    (each : ∀ row ∈ rows, KeepsForeign row.2 pid) (unique : (rows.map Prod.fst).Nodup := by decide) :
    KeepsForeign (CheckedDispatch.dispatchRows rows bad) pid := by
  intro c ms sg ix c' calls bounds ran key a get other
  obtain ⟨_, handler, member, done⟩ := ran.row bounds unique
  exact each _ member c ms sg ix c' calls bounds done key a get other

/-- A handler that makes no call. -/
theorem KeepsForeign.handler (h : UInt64 → Handler k (Fin n) len α β) (safe : ∀ now, (h now).toUpdateN.Safe)
    (bound : ∀ now, (h now).toUpdateN.Bounded) (quiet : ∀ now v new p, (h now).after v now new p = Pure.pure ())
    (dupErr : UInt64) (fits : n < 2 ^ 64 := by decide) :
    KeepsForeign (Handler.entry h getClockSlot dupErr) pid := by
  intro c ms sg ix c' calls bounds ran key a get other
  obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, run, rfl, -⟩ := ran
  obtain ⟨_, _, _, -, -, -, -, -, -, wrote⟩ :=
    Handler.ran_no_call h (safe _) (bound _) (quiet _) bounds same stack now none run fits
  exact ⟨_, Nat.le_refl _, wrote.foreign get other⟩

/-- `KeptKeeping.other_record` for a program that leaves the accounts of other programs as they are: nothing is left
    to show about our own instructions. -/
theorem KeptKeeping.foreign_record {d : Deployment} {other : Pubkey} {keeps : Chain → Chain → Prop}
    {Given : Chain → Prop} (base : KeptKeeping d other keeps allowed Given) (third : other ≠ d.progId)
    (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (follows : ∀ c c', keeps c c' → KeepsRecord other key size P c c')
    (foreign : KeepsForeign d.entrypoint d.progId) :
    KeptKeeping d other keeps allowed (fun c => Given c ∧ Record other key size P c) := by
  refine base.other_record third later follows fun c ms sg ix calls c' _ _ record step => ?_
  obtain ⟨bounds, ran⟩ := step.ranCalling
  obtain ⟨a, get, own, sized, lam, holds⟩ := record
  obtain ⟨more, grew, now⟩ := foreign c ms sg ix c' calls bounds ran key a get (own ▸ third)
  refine ⟨_, now, own, sized, fun empty => lam (UInt64.toNat_inj.mp ?_), step.slot_eq ▸ holds⟩
  change more = 0 at empty
  rw [empty] at grew
  exact Nat.le_zero.mp grew

end LeanSVM.Verify
