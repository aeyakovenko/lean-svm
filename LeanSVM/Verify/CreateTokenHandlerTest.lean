import LeanSVM.Svm.DeclExt
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TransactionHandlerCreateToken
import LeanSVM.Verify.TransactionHandlerCreateWorks
import LeanSVM.Verify.TypedRecord

/-!
# A pool and its vault (`lean-svm#185`)

`initPool` creates the vault, a token account at an address of the program, and writes its address, the mint and the
bump into the pool. `succeeds` says when the instruction goes through and `made` what it then did. `refused` shows one
call that it turns down: a vault that already has data.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CreateTokenHandlerTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.CallRecord ConstructiveChainAuto
open LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.DslStageRunKit

accounts Init := pool, vault, admin, system, token, mint

svm_struct Pool marker "POOL" where
  | bump : u8 @ 4
  | reserved0 : u8 @ 5
  | reserved1 : u16 @ 6
  | vault : pubkey @ 8
  | mint : pubkey @ 40

svm_record_theorems Pool

/-- The vault is at the address of "vult" and the pool. The admin pays for it, and it is its own authority. -/
@[inline] def vaultAccount : CreateTokenCall (Fin Init.count) where
  address := { tag := 0x746c7576, seed1 := .account Init.pool, account := Init.vault }
  payer := Init.admin
  system := Init.system
  tokenProgram := Init.token
  mint := Init.mint
  authority := Init.vault

/-- A pool that is not in use yet: this program's, of the right size, without a marker. -/
@[inline] def blankPool : AccountSpec (Fin Init.count) :=
  { writable := true, owner := .program, minSize := 72, exactSize := some 72, magic := some (0, 0) }

/-- What a pool holds once it is in use. -/
@[inline] def filled (bump : UInt8) (vault mint : Pubkey) : Writes :=
  Pool.init { bump := bump, reserved0 := 0, reserved1 := 0, vault := vault, mint := mint }

/-- The admin signs, and vault, pool and mint are three accounts. -/
@[inline] def initPool (signer : PdaSigner (Fin Init.count)) (_now : UInt64) :
    VerifiedHandlerN 1 (Fin Init.count) 1 (Pubkey × Pubkey) Unit where
  targets := fun _ => Init.pool
  specs := [(Init.pool, blankPool), (Init.admin, { signer := true })]
  distinct := [(Init.pool, Init.vault), (Init.pool, Init.mint), (Init.vault, Init.mint)]
  errAlias := Err.invalidAccountData
  read := do
    let vault ← readKey Init.vault
    let mint ← readKey Init.mint
    return (vault, mint)
  compute := fun _ _ => Pure.pure ()
  fields := fun _ keys _ _ => filled signer.bump keys.1 keys.2
  event := fun _ slot _ => ⟨9, slot, 0, 0, 0⟩

def initPoolEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createAccountEntry (.token vaultAccount) initPool (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``initPoolEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "initPoolEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] initPoolEntry: insns={res.insnCount}"
  | .error err => throwError "initPoolEntry does not certify: {err}"

/-- The program that is certified is the entry that the theorems speak about. -/
theorem entry_eq : initPoolEntry =
    fun input => Handler.createAccountEntry (.token vaultAccount) initPool (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem safe (signer : PdaSigner (Fin Init.count)) (now : UInt64) :
    (initPool signer now).toUpdateN.Safe := by
  refine (initPool signer now).safe (tSpecs := fun _ => blankPool)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ keys _ _ _ _ _ _ _ _ => ?_)
  exact Pool.set_fits _ _ (by decide)

private theorem bounded (signer : PdaSigner (Fin Init.count)) (now : UInt64) :
    (initPool signer now).toUpdateN.Bounded := by
  refine (initPool signer now).bounded (fun p hp => ?_) (fun x _ _ _ => ?_)
  · simp only [initPool, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨show (0 : Nat) + 8 ≤ 72 by decide, trivial⟩
    · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩

/-- What the instruction asks of the chain: the accounts in the order of `Init`, a blank pool, the admin's signature,
and what the creation of a token account needs (`CreateTokenCall.CanCreate`: the vault is at its address and unused,
the mint is a classic mint, the admin can pay). -/
structure Allowed (x : Inputs (Fin Init.count)) (sg : List Pubkey) (rent : RentSysvar) : Prop where
  poolOurs : (x.acct Init.pool).owner = x.pid ∧ (x.acct Init.pool).lamports ≠ 0
  poolWritable : x.writable Init.pool = true
  poolBlank : (x.acct Init.pool).data.size = 72 ∧ byteArrayReadU64 (x.acct Init.pool).data 0 = 0
  adminSigns : x.signer Init.admin = true
  different : x.key Init.pool ≠ x.key Init.vault ∧ x.key Init.pool ≠ x.key Init.mint ∧
    x.key Init.vault ≠ x.key Init.mint
  vault : vaultAccount.CanCreate x sg rent

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- An allowed instruction succeeds. `entryIs`: the program that is deployed is `initPoolEntry`. -/
theorem succeeds (d : Deployment) {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : Handler.ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked) (foreign : d.progId ≠ splTokenProgId)
    (entryIs : d.entrypoint = initPoolEntry)
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : Init.count ≤ ms.length) (unique : ((ms.take Init.count).map TxAccMeta.key).Nodup) (long : 1 ≤ ix.size)
    (allowed : Allowed (trailingInputs c ms sg ix d.progId (prefixIndex Init.count count) Init.count) sg c.rent) :
    ∃ calls c', EntryStep d c (.ours ms sg ix calls) c' ∧
      RanCalling (Handler.createAccountEntry (.token vaultAccount) initPool) c ms sg ix d.progId c' calls := by
  refine Handler.works_create_token vaultAccount initPool d (cpi := cpi) (linked := linked) (returns := returns) policy
    unlinked foreign (by rw [entryIs, entry_eq]) signed bounds count unique long rfl (safe _ _) (bounded _ _)
    (v := (_, _)) (new := ()) (fun p member => ?_) (fun p member => ?_) rfl rfl allowed.vault
    (by seeds_apart)
  · simp only [initPool, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨fun _ => allowed.poolWritable, nofun, allowed.poolOurs.1, fun _ => by
          change (72 : UInt64) ≤ _
          rw [allowed.poolBlank.1]
          decide,
        fun off expected same => by
          cases same
          exact allowed.poolBlank.2,
        nofun, fun _ => allowed.poolOurs.2, fun n same => by
          cases same
          rw [allowed.poolBlank.1]
          rfl⟩
    · exact ⟨nofun, fun _ => allowed.adminSigns, trivial, fun h => absurd h (by decide), nofun, nofun, nofun, nofun⟩
  · simp only [initPool, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact allowed.different.1
    · exact allowed.different.2.1
    · exact allowed.different.2.2

/-- What a successful instruction did: the vault is a new token account of the mint, with itself as authority. The pool
holds its address, the mint and the bump of its address, and nothing else changed but the lamports of the admin. -/
theorem made (d : Deployment) {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (Handler.createAccountEntry (.token vaultAccount) initPool) c ms sg ix d.progId c' calls) :
    ∃ count : Init.count ≤ ms.length,
      let x := trailingInputs c ms sg ix d.progId (prefixIndex Init.count count) Init.count
      CreatedToken c c' (x.key Init.admin) (x.key Init.vault) (x.key Init.mint) (x.key Init.vault) ∧
      WroteBut c c' d.progId
        [(x.key Init.pool, (filled (vaultAccount.address.gate.bump x) (x.key Init.vault) (x.key Init.mint)).words)]
        [x.key Init.admin, x.key Init.vault] := by
  obtain ⟨count, v, new, -, -, -, -, -, -, -, -, -, read, -, -, created, -, wrote⟩ :=
    Handler.ran_create_token initPool (create := vaultAccount) (safe · c.slot) (bounded · c.slot) bounds success
      (fun _ _ => ⟨show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 1 by decide⟩)
  cases read
  exact ⟨count, created, wrote⟩

/-- A vault that already has data: the instruction fails, whatever else holds. -/
theorem refused (d : Deployment) {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (count : Init.count ≤ ms.length)
    (used : (c.acctOrEmpty ((trailingInputs c ms sg ix d.progId (prefixIndex Init.count count) Init.count).key
      Init.vault)).data.size ≠ 0) :
    ¬ RanCalling (Handler.createAccountEntry (.token vaultAccount) initPool) c ms sg ix d.progId c' calls :=
  fun success => by
    obtain ⟨_, created, -⟩ := made d bounds success
    exact used created.unused.2

end LeanSVM.Verify.CreateTokenHandlerTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreateTokenHandlerTest."
