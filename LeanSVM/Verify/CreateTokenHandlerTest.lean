import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Program
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TransactionHandlerCreateToken
import LeanSVM.Verify.TransactionHandlerCreateWorks
import LeanSVM.Verify.TypedRecord

/-!
# A pool and its vault (`lean-svm#185`)

`initPool` creates the vault, a token account at an address of the program, and writes its address, the mint and the
bump into the pool. `succeeds` says when the instruction goes through and `made` what it then did. `refused` shows one
call that it turns down: a vault that already has data.

`possible`: the premises of `succeeds` can hold together. There is a chain that meets all of them. The one fact that is
assumed there is that `vault` is the address of its seeds: it is a SHA-256 search, which the kernel cannot compute.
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
    Handler 1 (Fin Init.count) 1 (Pubkey × Pubkey) Unit where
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

/-! ### A chain on which all of it holds -/

def poolKey : Pubkey := ⟨1, 0, 0, 0⟩
/-- On the curve, as the address of a wallet. -/
def adminKey : Pubkey := ⟨5, 0, 0, 0⟩
def mintKey : Pubkey := ⟨3, 0, 0, 0⟩
def programKey : Pubkey := ⟨4, 0, 0, 0⟩

/-- The six accounts, the vault at `vault`. -/
def metas (vault : Pubkey) : List TxAccMeta :=
  [⟨poolKey, true⟩, ⟨vault, true⟩, ⟨adminKey, true⟩, ⟨systemProgId, false⟩, ⟨splTokenProgId, false⟩,
    ⟨mintKey, false⟩]

def poolAccount : ChainAcct :=
  { key := poolKey, owner := programKey, lamports := 1000000, data := ⟨(List.replicate 72 0).toArray⟩ }

def adminAccount : ChainAcct :=
  { key := adminKey, owner := systemProgId, lamports := 1000000000, data := ByteArray.empty }

def mintAccount : ChainAcct :=
  { key := mintKey, owner := splTokenProgId, lamports := 1000000,
    data := ⟨((List.replicate 82 0).set 45 1).toArray⟩ }

/-- A blank pool, an admin with SOL and an initialised mint. Nothing is anywhere else, so nothing is at the vault. -/
def chain : Chain where
  rent := { lamportsPerByteYear := 3480, exemptionThresholdBits := 0x4000000000000000 }
  accts k := if k = poolKey then some poolAccount else if k = adminKey then some adminAccount
    else if k = mintKey then some mintAccount else none
  keysConsistent k a found := by
    split at found
    · next same =>
      cases found
      exact same.symm
    split at found
    · next same =>
      cases found
      exact same.symm
    split at found
    · next same =>
      cases found
      exact same.symm
    cases found

def one : ByteArray := ⟨#[0]⟩

/-- On `chain` every premise of `succeeds` about the accounts holds, for a `vault` that is the address of its seeds and
none of the other five accounts. -/
theorem possible (vault : Pubkey)
    (atSeeds : vaultAccount.address.matchesPda (trailingInputs chain (metas vault) [adminKey] one programKey
      (prefixIndex Init.count (Nat.le_refl _)) Init.count) = true)
    (apart : vault ≠ poolKey ∧ vault ≠ adminKey ∧ vault ≠ mintKey ∧ vault ≠ systemProgId ∧
      vault ≠ splTokenProgId) :
    AgaveTxBounds chain (metas vault) [adminKey] one ∧ (((metas vault).take Init.count).map TxAccMeta.key).Nodup ∧
      Allowed (trailingInputs chain (metas vault) [adminKey] one programKey
        (prefixIndex Init.count (Nat.le_refl _)) Init.count) [adminKey] chain.rent := by
  obtain ⟨notPool, notAdmin, notMint, notSystem, notToken⟩ := apart
  have absent : chain.acctOrEmpty vault = emptyChainAcct vault := by
    simp only [Chain.acctOrEmpty, chain, notPool, notAdmin, notMint, ↓reduceIte]
    rfl
  have pool : chain.acctOrEmpty poolKey = poolAccount := rfl
  have admin : chain.acctOrEmpty adminKey = adminAccount := rfl
  have mint : chain.acctOrEmpty mintKey = mintAccount := rfl
  refine ⟨⟨show 6 ≤ 255 by decide, fun m member => ?_, ?_⟩, ?_, ?_⟩
  · simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · change (chain.acctOrEmpty vault).data.size + _ < _
      rw [absent]
      change 0 + ABI.accStrideRoundAdd.toNat < 2 ^ 64
      decide +kernel
    all_goals decide +kernel
  · simp +decide [txAccSpecs, txAccSpecsAux, findKeyIdx, metaIsWritable, metas, pool, admin, mint, absent,
      totalAccsBytes, accOffsetNat, SerializedAccSpec.stride, show poolKey ≠ vault from Ne.symm notPool,
      show vault ≠ systemProgId from notSystem, show vault ≠ splTokenProgId from notToken,
      show vault ≠ mintKey from notMint, show vault ≠ adminKey from notAdmin]
    simp only [show chain.acctOrEmpty systemProgId = emptyChainAcct systemProgId from rfl,
      show chain.acctOrEmpty splTokenProgId = emptyChainAcct splTokenProgId from rfl, emptyChainAcct, poolAccount,
      adminAccount, mintAccount]
    decide +kernel
  · change [poolKey, vault, adminKey, systemProgId, splTokenProgId, mintKey].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨Ne.symm notPool, by decide, by decide, by decide, by decide⟩, ⟨notAdmin, notSystem, notToken, notMint⟩,
      ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
  · have writable : metaIsWritable (metas vault) vault = true := by
      simp [metaIsWritable, metas]
    have adminWritable : metaIsWritable (metas vault) adminKey = true := by
      simp [metaIsWritable, metas]
    refine
      { poolOurs := ⟨rfl, show (1000000 : UInt64) ≠ 0 by decide⟩
        poolWritable := rfl
        poolBlank := ⟨rfl, by
          change byteArrayReadU64 poolAccount.data 0 = 0
          decide +kernel⟩
        adminSigns := rfl
        different := ⟨Ne.symm notPool, show poolKey ≠ mintKey by decide, notMint⟩
        vault :=
          { atItsAddress := atSeeds
            seedsInside := ⟨trivial, trivial, trivial, trivial⟩
            system := rfl
            signs := List.mem_singleton.mpr rfl
            different := Ne.symm notAdmin
            writable := ⟨adminWritable, writable⟩
            unused := ?_
            pays := fun _ => ⟨rfl, rfl, rfl, ?_⟩
            rent := ⟨by decide, by decide, .inr rfl⟩
            tokenProgram := rfl
            mintOwned := rfl
            mintSize := rfl
            mintReady := rfl
            plain := show mintKey ≠ nativeMintPubkey by decide } }
    · change (chain.acctOrEmpty vault).owner = systemProgId ∧ (chain.acctOrEmpty vault).data.size = 0 ∧
        (chain.acctOrEmpty vault).executable = false
      rw [absent]
      exact ⟨rfl, rfl, rfl⟩
    · change rentExemptMinBalance chain.rent 165 ≤ (chain.acctOrEmpty vault).lamports.toNat + 1000000000
      rw [absent]
      change rentExemptMinBalance chain.rent 165 ≤ 0 + 1000000000
      decide +kernel

end LeanSVM.Verify.CreateTokenHandlerTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreateTokenHandlerTest."
