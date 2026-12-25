import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.TransactionHandlerCreateWorks

/-!
# Creating an account, in the words of promises (`lean-svm#140`, `#192`)

`Attempt.created` turns what `Handler.ran_create` says into `New` and `Paid`. `Attempt.create_ok` is the converse: a
call whose handler accepts it, and for which `CanCreate` holds, succeeds.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite

namespace Attempt

variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat}

/-- The account `record` is new, `payer` paid what it lacked, and it holds what `contents` says. It is still there when
the transaction ends, so `after` shows the same. -/
theorem created (d : Attempt entry op n) (ok : d.ok) {payer record : Fin n} {size : UInt64} {contents : Contract.Words}
    (made : Created d.c d.committed d.pid (d.key payer) (d.key record) size contents) {P R : Type}
    (readPayer : ByteArray → P) (readRecord : ByteArray → R) :
    New d.c.rent d.pid size (d.account record readRecord) ∧
      Paid (d.account payer readPayer) (missing d.c.rent (d.account record readRecord) size) ∧
      (d.account record readRecord).Survives ∧
      (d.account record readRecord).new.data =
        DslLifecycle.applyWordsBytes (DslCreateRecord.zeroData size) contents := by
  have there : d.committed.acctOrEmpty (d.key record) = { d.c.acctOrEmpty (d.key record) with
      owner := d.pid, lamports := (d.committed.acctOrEmpty (d.key record)).lamports
      data := DslLifecycle.applyWordsBytes (DslCreateRecord.zeroData size) contents } := by
    have found := made.there
    generalize (d.committed.acctOrEmpty (d.key record)).lamports = l at found
    simp only [Chain.acctOrEmpty, found]
  have length : (DslLifecycle.applyWordsBytes (DslCreateRecord.zeroData size) contents).size = size.toNat :=
    (DslLifecycle.applyWordsBytes_size ..).trans Array.size_replicate
  have rent := made.rent
  have paid := made.paid
  have same := d.after_acct ok (.inl made.stays)
  refine ⟨⟨made.unused, ?_, ?_, ?_⟩, ⟨?_, made.payerKept⟩, ?_, ?_⟩
  · exact congrArg ChainAcct.owner there
  · exact (congrArg (fun a : ChainAcct => a.data.size) there).trans length
  · change (d.committed.acctOrEmpty (d.key record)).lamports.toNat =
      (d.c.acctOrEmpty (d.key record)).lamports.toNat +
        (rentExemptMinBalance d.c.rent size.toNat - (d.c.acctOrEmpty (d.key record)).lamports.toNat)
    omega
  · change (d.committed.acctOrEmpty (d.key payer)).lamports.toNat +
        (rentExemptMinBalance d.c.rent size.toNat - (d.c.acctOrEmpty (d.key record)).lamports.toNat) =
      (d.c.acctOrEmpty (d.key payer)).lamports.toNat
    omega
  · change (d.after.acctOrEmpty (d.key record)).lamports ≠ 0
    rw [same]
    exact made.stays
  · change (d.after.acctOrEmpty (d.key record)).data = _
    rw [same]
    exact congrArg ChainAcct.data there

/-- The call succeeds when the handler accepts it and the account can be created. `runs` says that the program runs this
entry point on this call (`d.row_start` with a dispatch table). -/
theorem create_ok (d : Attempt entry op n) {k : Nat} {len : UInt64} {α β : Type}
    (h : UInt64 → Handler k (Fin n) len α β) {create : CreateCall (Fin n) α β} {dupErr : UInt64}
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (runs : entry ACC_MEM_LO d.start = Handler.createEntry create h dupErr ACC_MEM_LO d.start)
    (unique : ((d.metas.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ d.ix.size) {v : α} {new : β}
    (sat : ∀ p ∈ (h d.c.slot).specs,
      p.2.Sat (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n) p.1)
    (apart : ∀ p ∈ (h d.c.slot).distinct,
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n).key p.1 ≠
        (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n).key p.2)
    (read : (h d.c.slot).read.eval (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n) = .ok v)
    (computed : ((h d.c.slot).compute v d.c.slot).eval = .ok new)
    (can : create.CanCreate (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n) d.sg d.c.rent)
    (seedsApart : ∀ i a slot b, create.address.toPdaSeeds.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (nothing : (h d.c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) : d.ok := by
  obtain ⟨post, run, accepted⟩ := Handler.createEntry_runs h (create := create) (dupErr := dupErr) safe bound
    (returns := d.returns) d.policy d.unlinked d.fits d.enough unique long sat apart read computed can seedsApart
    nothing
  exact ⟨post, runs.trans run, accepted⟩

end Attempt
end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."
