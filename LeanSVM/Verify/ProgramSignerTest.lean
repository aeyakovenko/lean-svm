import LeanSVM.Verify.CreateTokenHandlerTest
import LeanSVM.Verify.ProgramSigner

/-!
# No tokens leave the vault of a pool (`lean-svm#227`)

The program of `CreateTokenHandlerTest` creates a vault for a pool, a token account at an address of the program that is
its own authority, and writes the address into the pool. It has no instruction that takes tokens out. So
`NothingLeaves`: whatever happens later, in any transactions of any programs, the vault never holds fewer tokens.

Before, such a promise had to assume `dep.isOffCurve vault ∧ dep.isProgPda vault ∧ ¬ dep.pdaSigns vault` of the address
that it reads from the pool. Now that is a theorem (`vault_only_program`), from `AgreesWithSeeds` for the seeds of
the pool.

* `NothingLeavesAnyone`: the same with `Deployment.ofSeeds`, where everybody signs but for the addresses of these seeds.
* `possible_with_tokens`: a history on which all premises of `NothingLeaves` hold.
* `needed`: without `AgreesWithSeeds` it is false. With a `Deployment.anyone` that leaves the vault out of `isProgPda`,
  another program signs for the vault and takes the tokens.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.ProgramSignerTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslStageRunKit
open LeanSVM.Verify.CreateTokenHandlerTest

/-! ### The promise -/

/-- The seeds of the vault of `pool`, without the bump: "vult" and the pool. -/
def vaultSeeds (pool : Pubkey) : List UInt8 := u32ToLeBytes 0x746c7576 ++ pubkeyToBytes pool

/-- `pool` is a pool of the program in use, and its record names `vault`. -/
def HasVault (pid : Pubkey) (c : Chain) (pool vault : Pubkey) : Prop :=
  (c.acctOrEmpty pool).owner = pid ∧ byteArrayReadU32 (c.acctOrEmpty pool).data 0 = Pool.marker ∧
    (Pool.readBytes (c.acctOrEmpty pool).data).vault = vault

/-- The tokens that the account at `k` holds. -/
def tokens (c : Chain) (k : Pubkey) : Nat := (c.acctOrEmpty k).splAmount.toNat

/-- From any chain `c` that the program can be in to any later one, the vault of a pool loses no tokens. The last
premise is there because anyone can burn the tokens of the incinerator. -/
def NothingLeaves : Prop :=
  ∀ (dep : Deployment) (c c' : Chain) (between : List TxEntry) (pool vault : Pubkey),
    Reached initPoolEntry dep c → dep.progId ≠ splTokenProgId → dep.AgreesWithSeeds (vaultSeeds pool) →
    HasVault dep.progId c pool vault → HistoryPath (EntryStep dep) c between c' → vault ≠ incineratorId →
    tokens c vault ≤ tokens c' vault

/-- The same with `AgreesWithSeeds` built in: every wallet and every other program signs, but not for the at most 256
addresses of these seeds. -/
def NothingLeavesAnyone : Prop :=
  ∀ (pid : Pubkey) (c c' : Chain) (between : List TxEntry) (pool vault : Pubkey),
    let dep := Deployment.ofSeeds pid initPoolEntry [vaultSeeds pool]
    Reached initPoolEntry dep c → pid ≠ splTokenProgId → HasVault pid c pool vault →
    HistoryPath (EntryStep dep) c between c' → vault ≠ incineratorId → tokens c vault ≤ tokens c' vault

/-! ### What one instruction of the program does -/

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

variable {dep : Deployment} {c c' : Chain} {pool vault : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
  {ix : ByteArray} {calls : List CpiCall}

private theorem get_of_some {k : Pubkey} {a : ChainAcct} (got : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [got]

private theorem some_of_owner {k : Pubkey} (ours : (c.acctOrEmpty k).owner ≠ systemProgId) :
    c.accts k = some (c.acctOrEmpty k) := by
  unfold Chain.acctOrEmpty at ours ⊢
  split at ours
  · next got => exact got
  · exact absurd rfl ours

/-- The instruction made one vault: at the address of its pool, its own authority, and named in the pool. -/
private theorem did (is : dep.entrypoint = initPoolEntry) (step : EntryStep dep c (.ours ms sg ix calls) c') :
    ∃ pool vault admin mint fields, admin ∈ sg ∧ AtCanonical (vaultSeeds pool) dep.progId vault ∧ pool ≠ vault ∧
      pool ≠ admin ∧ CreatedToken c c' admin vault mint vault ∧
      WroteBut c c' dep.progId [(pool, fields)] [admin, vault] ∧
      (Pool.readBytes (afterWrites (c.acctOrEmpty pool) fields)).vault = vault := by
  obtain ⟨bounds, ran⟩ := step.ranCalling
  rw [is, entry_eq] at ran
  obtain ⟨count, v, new, -, -, differ, at_, signs, -, -, -, sat, read, -, -, created, -, wrote⟩ :=
    Handler.ran_create_token initPool (create := vaultAccount) (safe · c.slot) (bounded · c.slot) bounds ran
      (fun _ _ => ⟨show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 1 by decide⟩)
  cases read
  refine ⟨_, _, _, _, _, signs, ?_, differ Init.pool Init.vault (by decide), differ Init.pool Init.admin (by decide),
    created, wrote, ?_⟩
  · have found := (PdaCheck.matchesPda_iff _ _).mp at_
    refine ⟨_, Eq.trans ?_ found⟩
    unfold PdaSeeds.canonical
    exact congrArg (tryFindPda · _) (by
      unfold PdaSeeds.flatBytes
      exact ((List.append_nil _).trans (List.append_nil _)).symm)
  · have blank := (sat (Init.pool, blankPool) (List.Mem.head _)).minSize_le
    rw [TypedRecord.afterWrites_eq]
    exact congrArg Pool.vault (Pool.readBytes_init _ _ blank)

/-! ### A vault that only its own address controls -/

private theorem read64_of_bytes {a : ByteArray} {o : Nat} {v : UInt64} (inside : o + 8 ≤ a.size)
    (bytes : ∀ k, k < 8 → byteArrayRead a (o + k) = (v >>> UInt64.ofNat (8 * k)).toUInt8) :
    byteArrayReadU64 a o = v := by
  rw [← TypedRecord.read64_in a o v inside]
  refine byteArrayReadU64_eq_of_bytes fun k small => ?_
  rw [TypedRecord.read8_in _ _ _ _ (by omega), bytes k small, Nat.add_sub_cancel_left]

private theorem new_owner (mint authority : Pubkey) :
    byteArrayReadPubkey (tokenAccountData mint authority) 32 = authority := by
  have inside : ∀ o, o ≤ 56 → o + 8 ≤ (tokenAccountData mint authority).size := fun o small =>
    Nat.le_trans (Nat.add_le_add_right small 8) (show 64 ≤ 165 by decide)
  unfold byteArrayReadPubkey
  rw [read64_of_bytes (v := authority.w0) (inside _ (by decide)),
    read64_of_bytes (v := authority.w1) (inside _ (by decide)),
    read64_of_bytes (v := authority.w2) (inside _ (by decide)),
    read64_of_bytes (v := authority.w3) (inside _ (by decide))]
  all_goals
    intro k small
    match k, small with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem read32_zero {a : ByteArray} {o : Nat} (b0 : byteArrayRead a o = 0) (b1 : byteArrayRead a (o + 1) = 0)
    (b2 : byteArrayRead a (o + 2) = 0) (b3 : byteArrayRead a (o + 3) = 0) : byteArrayReadU32 a o = 0 := by
  unfold byteArrayReadU32
  rw [b0, b1, b2, b3]
  decide

/-- A token account whose one authority is its own address. -/
private structure Alone (c : Chain) (k : Pubkey) : Prop where
  live : IsLiveSplAccount (c.acctOrEmpty k)
  owner : (c.acctOrEmpty k).splOwner = k
  noDelegate : (c.acctOrEmpty k).splDelegateOpt = 0
  noClose : (c.acctOrEmpty k).splCloseAuthOpt = 0
  plain : (c.acctOrEmpty k).splIsNative = 0
  funded : (c.acctOrEmpty k).lamports ≠ 0

private theorem Alone.there (alone : Alone c vault) : c.accts vault = some (c.acctOrEmpty vault) :=
  some_of_owner (by rw [alone.live.1]; decide)

private theorem Alone.congr (alone : Alone c vault) (same : c'.acctOrEmpty vault = c.acctOrEmpty vault) :
    Alone c' vault ∧ tokens c vault ≤ tokens c' vault := by
  refine ⟨?_, by unfold tokens; rw [same]; exact Nat.le_refl _⟩
  cases alone
  constructor <;> rwa [same]

private theorem created_alone {admin mint : Pubkey} (created : CreatedToken c c' admin vault mint vault) :
    Alone c' vault := by
  have now := get_of_some created.there
  have data : (c'.acctOrEmpty vault).data = tokenAccountData mint vault := by rw [now]
  have owner : (c'.acctOrEmpty vault).owner = splTokenProgId := by rw [now]
  refine ⟨⟨owner, by rw [data]; rfl, .inl ?_⟩, ?_, ?_, ?_, ?_, created.stays⟩
  · unfold ChainAcct.splState
    rw [data]
    rfl
  · unfold ChainAcct.splOwner
    rw [data]
    exact new_owner mint vault
  · unfold ChainAcct.splDelegateOpt
    rw [data]
    exact read32_zero rfl rfl rfl rfl
  · unfold ChainAcct.splCloseAuthOpt
    rw [data]
    exact read32_zero rfl rfl rfl rfl
  · unfold ChainAcct.splIsNative
    rw [data]
    exact read32_zero rfl rfl rfl rfl

private theorem system_on_curve : Ed25519.isOffCurveBytes (pubkeyToBytes systemProgId) = false := by decide +kernel

/-- Here `OnlyProgramSigns` is used: no instruction of any program takes tokens from the vault. -/
private theorem Alone.step {e : TxEntry} (alone : Alone c vault) (is : dep.entrypoint = initPoolEntry)
    (notToken : dep.progId ≠ splTokenProgId) (only : dep.OnlyProgramSigns vault) (notSystem : vault ≠ systemProgId)
    (notBurned : vault ≠ incineratorId) (step : EntryStep dep c e c') :
    Alone c' vault ∧ tokens c vault ≤ tokens c' vault := by
  cases e with
  | ours ms sg ix calls =>
    obtain ⟨pool, new, admin, mint, fields, signs, -, -, -, created, wrote, -⟩ := did is step
    refine alone.congr (wrote.others vault ?_ ?_)
    · intro member
      cases List.mem_singleton.mp member
      exact notToken ((wrote.owned _ (List.mem_singleton.mpr rfl)).symm.trans alone.live.1)
    · intro member
      rcases List.mem_cons.mp member with rfl | member
      · exact only.notSigner step.signed signs
      · cases List.mem_singleton.mp member
        exact absurd (created.unused.1.symm.trans alone.live.1) (by decide)
  | other p =>
    cases step with
    | other _ rules _ =>
      have single : ¬ MultisigShaped (c.acctOrEmpty vault) := fun multi =>
        absurd (alone.live.2.1.symm.trans multi.2) (by decide)
      obtain ⟨b, signers, after, kept⟩ := only.keeps_tokens rules alone.there alone.live alone.owner alone.noDelegate
        alone.noClose single notSystem notBurned
      have now := get_of_some after
      refine ⟨?_, ?_⟩
      · rw [← now] at kept
        exact ⟨kept.still, kept.owner.trans alone.owner, kept.delegateOpt.trans alone.noDelegate,
          kept.closeOpt.trans alone.noClose, kept.native.trans alone.plain, fun zero => alone.funded
            (UInt64.toNat_inj.mp (Nat.le_zero.mp (Nat.le_trans kept.lamports (by rw [zero]; exact Nat.le_refl _))))⟩
      · unfold tokens
        rw [now]
        exact kept.amount.resolve_right fun native => native.1 alone.plain

/-- The same along a history. -/
private theorem Alone.path {es : List TxEntry} (path : HistoryPath (EntryStep dep) c es c')
    (is : dep.entrypoint = initPoolEntry) (notToken : dep.progId ≠ splTokenProgId)
    (only : dep.OnlyProgramSigns vault) (notSystem : vault ≠ systemProgId) (notBurned : vault ≠ incineratorId)
    (alone : Alone c vault) : Alone c' vault ∧ tokens c vault ≤ tokens c' vault := by
  induction path with
  | nil => exact ⟨alone, Nat.le_refl _⟩
  | entry step _ ih =>
    obtain ⟨next, more⟩ := alone.step is notToken only notSystem notBurned step
    obtain ⟨last, rest⟩ := ih next
    exact ⟨last, Nat.le_trans more rest⟩
  | @reap c _ _ _ ih =>
    obtain ⟨next, more⟩ := alone.congr (c' := reapZeroLamportAccounts c)
      (get_of_some (reapZeroLamportAccounts_accts_some.mpr ⟨alone.there, alone.funded⟩))
    obtain ⟨last, rest⟩ := ih next
    exact ⟨last, Nat.le_trans more rest⟩
  | @time c b _ _ _ accts _ ih =>
    obtain ⟨next, more⟩ := alone.congr (c' := b) (by
      unfold Chain.acctOrEmpty
      rw [accts])
    obtain ⟨last, rest⟩ := ih next
    exact ⟨last, Nat.le_trans more rest⟩

/-! ### Every pool names the vault at the address of its seeds -/

private theorem marker_not_zero : Pool.marker ≠ 0 := by decide

/-- What holds of `pool` in every reached chain: its vault is at the address of its seeds, and is still there. -/
private def Sound (pid : Pubkey) (pool : Pubkey) (c : Chain) : Prop :=
  ∀ vault, HasVault pid c pool vault →
    AtCanonical (vaultSeeds pool) pid vault ∧ (vault ≠ incineratorId → Alone c vault)

private theorem notSystem_of_canonical {seeds : List UInt8} {pid : Pubkey} (at_ : AtCanonical seeds pid vault) :
    vault ≠ systemProgId := by
  rintro rfl
  obtain ⟨_, found⟩ := at_
  exact absurd (found.atSeeds.2.symm.trans system_on_curve) (by decide)

private theorem Sound.step {e : TxEntry} (sound : Sound dep.progId pool c) (is : dep.entrypoint = initPoolEntry)
    (notSystem : dep.progId ≠ systemProgId) (notToken : dep.progId ≠ splTokenProgId)
    (agrees : dep.AgreesWithSeeds (vaultSeeds pool)) (step : EntryStep dep c e c') : Sound dep.progId pool c' := by
  intro vault has
  have carry (before : HasVault dep.progId c pool vault) :
      AtCanonical (vaultSeeds pool) dep.progId vault ∧ (vault ≠ incineratorId → Alone c' vault) := by
    obtain ⟨at_, alone⟩ := sound vault before
    exact ⟨at_, fun burned => ((alone burned).step is notToken (at_.onlyProgramSigns agrees)
      (notSystem_of_canonical at_) burned step).1⟩
  cases e with
  | ours ms sg ix calls =>
    obtain ⟨pool₂, new, admin, mint, fields, -, at_, apart, notAdmin, created, wrote, names⟩ := did is step
    by_cases same : pool = pool₂
    · subst same
      have owned := wrote.owned _ (List.mem_singleton.mpr rfl)
      have now := get_of_some (wrote.written _ (List.mem_singleton.mpr rfl) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨notAdmin, apart⟩) _ (some_of_owner (owned ▸ notSystem)))
      have named : new = vault := by
        rw [← has.2.2, now]
        exact names.symm
      subst named
      exact ⟨at_, fun _ => created_alone created⟩
    · refine carry ?_
      have kept : (c'.acctOrEmpty pool).owner = (c.acctOrEmpty pool).owner ∧
          (c'.acctOrEmpty pool).data = (c.acctOrEmpty pool).data := by
        by_cases paid : pool = admin
        · subst paid
          rw [created.payerKept]
          exact ⟨rfl, rfl⟩
        · by_cases made : pool = new
          · subst made
            refine absurd has.1 fun own => notToken (own.symm.trans ?_)
            rw [get_of_some created.there]
          · rw [wrote.others pool (fun member => same (List.mem_singleton.mp member)) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨paid, made⟩)]
            exact ⟨rfl, rfl⟩
      unfold HasVault at has ⊢
      rwa [kept.1, kept.2] at has
  | other p =>
    refine carry ?_
    cases step with
    | other notOurs rules _ =>
      have there := some_of_owner (has.1 ▸ notSystem)
      by_cases mine : (c.acctOrEmpty pool).owner = dep.progId
      · obtain ⟨_, _, now⟩ := rules.ownerRule pool _ (some_of_owner (mine ▸ notSystem))
          (fun same => notOurs (same.symm.trans mine))
        unfold HasVault at has ⊢
        rw [get_of_some now] at has
        exact has
      · have blank := rules.assignZeroInit dep.progId pool _ (fun same => notOurs same.symm) (by
          cases before : c.accts pool with
          | none => exact .inl rfl
          | some a => exact .inr ⟨a, rfl, get_of_some before ▸ mine⟩) there has.1
        have zero (i : Nat) : byteArrayRead (c'.acctOrEmpty pool).data i = 0 := by
          by_cases inside : i < (c'.acctOrEmpty pool).data.size
          · exact blank i inside
          · unfold byteArrayRead
            rw [dite_eq_right inside]
        exact absurd (has.2.1.symm.trans (read32_zero (zero 0) (zero 1) (zero 2) (zero 3))) marker_not_zero

private theorem sound_of_reached (reached : Reached initPoolEntry dep c) (notToken : dep.progId ≠ splTokenProgId)
    (agrees : dep.AgreesWithSeeds (vaultSeeds pool)) : Sound dep.progId pool c := by
  obtain ⟨is, notSystem, c₀, history, fresh, path⟩ := reached
  have start : Sound dep.progId pool c₀ := fun _ has => absurd has.1 (fresh.unowned pool)
  have carry {a b es} (path : HistoryPath (EntryStep dep) a es b) : Sound dep.progId pool a →
      Sound dep.progId pool b := by
    induction path with
    | nil => exact id
    | entry step _ ih => exact fun sound => ih (sound.step is notSystem notToken agrees step)
    | @reap c _ _ _ ih =>
      refine fun sound => ih fun vault has => ?_
      obtain ⟨got, _⟩ := reapZeroLamportAccounts_accts_some.mp (some_of_owner (has.1 ▸ notSystem))
      obtain ⟨at_, alone⟩ := sound vault (by
        unfold HasVault
        rw [get_of_some got]
        exact has)
      exact ⟨at_, fun burned => ((alone burned).congr (get_of_some (reapZeroLamportAccounts_accts_some.mpr
        ⟨(alone burned).there, (alone burned).funded⟩))).1⟩
    | @time c b _ _ _ accts _ ih =>
      have same (k : Pubkey) : b.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [accts]
      refine fun sound => ih fun vault has => ?_
      obtain ⟨at_, alone⟩ := sound vault (by
        unfold HasVault
        rw [← same]
        exact has)
      exact ⟨at_, fun burned => ((alone burned).congr (same vault)).1⟩
  exact carry path start

/-! ### The promise holds -/

/-- **What had to be assumed of the vault before is a theorem**: the address that a pool names is off the curve, an
address of the program, and nobody else signs for it. -/
theorem vault_only_program (reached : Reached initPoolEntry dep c) (notToken : dep.progId ≠ splTokenProgId)
    (agrees : dep.AgreesWithSeeds (vaultSeeds pool)) (has : HasVault dep.progId c pool vault) :
    dep.isOffCurve vault ∧ dep.isProgPda vault ∧ ¬ dep.pdaSigns vault :=
  (sound_of_reached reached notToken agrees vault has).1.onlyProgramSigns agrees

theorem nothing_leaves : NothingLeaves := by
  intro dep c c' between pool vault reached notToken agrees has path burned
  obtain ⟨at_, alone⟩ := sound_of_reached reached notToken agrees vault has
  exact ((alone burned).path path reached.1 notToken (at_.onlyProgramSigns agrees) (notSystem_of_canonical at_)
    burned).2

theorem nothing_leaves_anyone : NothingLeavesAnyone :=
  fun _ _ _ _ _ _ reached notToken has path burned => nothing_leaves _ _ _ _ _ _ reached notToken
    (Deployment.ofSeeds_agrees (List.mem_singleton.mpr rfl)) has path burned

/-! ### A history with a vault that holds tokens -/

/-- The address of the vault of `poolKey`: what the search finds, as four words. -/
@[irreducible] def vaultKey : Pubkey :=
  match tryFindPda (vaultSeeds poolKey) (pubkeyToBytes programKey) with
  | some (address, _) => memReadPubkey (fun a => address.getD a.toNat 0) 0
  | none => ⟨0, 0, 0, 0⟩

private theorem vault_found : (tryFindPda (vaultSeeds poolKey) (pubkeyToBytes programKey)).any
    (fun found => found.1 == pubkeyToBytes vaultKey) = true := by decide +kernel

theorem vault_canonical : AtCanonical (vaultSeeds poolKey) programKey vaultKey := by
  have found := vault_found
  unfold AtCanonical CanonicalBump
  cases search : tryFindPda (vaultSeeds poolKey) (pubkeyToBytes programKey) with
  | none =>
    rw [search] at found
    cases found
  | some r =>
    rw [search] at found
    exact ⟨r.2, congrArg some (Prod.ext (eq_of_beq found) rfl)⟩

private theorem vault_apart : vaultKey ≠ poolKey ∧ vaultKey ≠ adminKey ∧ vaultKey ≠ mintKey ∧
    vaultKey ≠ systemProgId ∧ vaultKey ≠ splTokenProgId := by decide +kernel

private theorem vault_not_burned : vaultKey ≠ incineratorId := by decide +kernel

private theorem vault_checked : vaultAccount.address.matchesPda (trailingInputs chain (metas vaultKey) [adminKey] one
    programKey (prefixIndex Init.count (Nat.le_refl _)) Init.count) = true := by
  generalize is : trailingInputs chain (metas vaultKey) [adminKey] one programKey
    (prefixIndex Init.count (Nat.le_refl _)) Init.count = x
  obtain ⟨bump, found⟩ := vault_canonical
  have search : vaultAccount.address.canonical x = some (pubkeyToBytes vaultKey, bump) := by
    refine Eq.trans ?_ found
    subst is
    unfold PdaSeeds.canonical
    exact congrArg (tryFindPda · _) (by
      unfold PdaSeeds.flatBytes
      exact (List.append_nil _).trans (List.append_nil _))
  have same : vaultAccount.address.bump x = bump := by
    unfold PdaCheck.bump
    rw [search]
    rfl
  rw [PdaCheck.matchesPda_iff, search, same]
  subst is
  rfl

/-- `chain` before its pool exists. -/
def before : Chain where
  rent := chain.rent
  accts k := if k = poolKey then none else chain.accts k
  keysConsistent k a found := by
    split at found
    · cases found
    · exact chain.keysConsistent k a found

private theorem starts_new : StartsNew programKey before := by
  have all (k : Pubkey) (a : ChainAcct) (got : before.accts k = some a) : a = adminAccount ∨ a = mintAccount := by
    change (if k = poolKey then none else if k = poolKey then some poolAccount else if k = adminKey then
      some adminAccount else if k = mintKey then some mintAccount else none) = some a at got
    split at got
    · cases got
    split at got
    · exact .inl (Option.some.inj got).symm
    · split at got
      · exact .inr (Option.some.inj got).symm
      · cases got
  refine ⟨fun k own => ?_, fun k a got => ?_⟩
  · have there := some_of_owner (own ▸ show programKey ≠ systemProgId by decide)
    rcases all k _ there with same | same <;> exact absurd (same ▸ own) (by decide)
  · rcases all k a got with rfl | rfl <;> decide

/-- The System program makes the pool: no data but zeros, and owned by the program. -/
private theorem pool_made (is : dep.progId = programKey) : EntryStep dep before (.other systemProgId) chain := by
  refine .other (by rw [is]; decide) ⟨Nat.le_refl _, fun k a got _ => ?_, fun owner k a other was got own => ?_, ?_⟩ rfl
  · refine ⟨a.lamports, Nat.le_refl _, ?_⟩
    change (if k = poolKey then none else chain.accts k) = some a at got
    split at got
    · cases got
    · exact got
  · by_cases pool : k = poolKey
    · subst pool
      cases got
      change ∀ i, i < 72 → byteArrayRead poolAccount.data i = 0
      decide
    · have same : before.accts k = chain.accts k := by
        change (if k = poolKey then none else chain.accts k) = _
        rw [ite_eq_right pool]
      rw [same, got] at was
      rcases was with none_ | ⟨b, there, differs⟩
      · cases none_
      · cases there
        exact absurd own differs
  · exact fun same => absurd same (by decide)

private theorem new_amount (mint authority : Pubkey) : byteArrayReadU64 (tokenAccountData mint authority) 64 = 0 :=
  read64_of_bytes (show 72 ≤ 165 by decide) fun k small => by
    match k, small with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- `c` with `n` tokens in the account at `k`. -/
private def holding (c : Chain) (k : Pubkey) (n : UInt64) : Chain :=
  { c with
    accts := fun j => if j = k then
      some { c.acctOrEmpty k with data := TypedRecord.store (c.acctOrEmpty k).data 64 n } else c.accts j
    keysConsistent := fun j a got => by
      split at got
      · next same =>
        cases got
        rw [same]
        exact HandlerCpiWriteback.acctOrEmpty_key c k
      · exact c.keysConsistent j a got }

private theorem holding_at (n : UInt64) : (holding c vault n).accts vault =
    some { c.acctOrEmpty vault with data := TypedRecord.store (c.acctOrEmpty vault).data 64 n } := by
  change (if vault = vault then _ else _) = _
  rw [ite_eq_left rfl]

private theorem holding_else (n : UInt64) {k : Pubkey} (other : k ≠ vault) :
    (holding c vault n).accts k = c.accts k := by
  change (if k = vault then _ else _) = _
  rw [ite_eq_right other]

private theorem holding_amount (n : UInt64) (alone : Alone c vault) :
    ((holding c vault n).acctOrEmpty vault).splAmount = n := by
  rw [get_of_some (holding_at n)]
  exact TypedRecord.read64_in _ _ _ (by rw [alone.live.2.1]; decide)

/-- The token program changes the balance of the vault: up for anyone, and down if the vault signs. -/
private theorem holding_step (n : UInt64) (alone : Alone c vault) (notToken : dep.progId ≠ splTokenProgId)
    {signers : List Pubkey} (valid : ExternalSignersValid dep.isOffCurve dep.isProgPda dep.userSigns signers)
    (may : tokens c vault ≤ n.toNat ∨ vault ∈ signers) :
    EntryStep dep c (.other splTokenProgId) (holding c vault n) := by
  refine .other notToken.symm ⟨Nat.le_refl _, fun k a got notSpl => ?_, fun owner k a other was got own => ?_,
    fun _ => ⟨signers, valid, fun k => ?_⟩⟩ rfl
  · have apart : k ≠ vault := by
      rintro rfl
      rw [alone.there] at got
      cases got
      exact notSpl alone.live.1
    exact ⟨a.lamports, Nat.le_refl _, (holding_else n apart).trans got⟩
  · by_cases same : k = vault
    · subst same
      rw [holding_at] at got
      cases got
      exact absurd (own.symm.trans alone.live.1) other
    · rw [holding_else n same] at got
      rw [got] at was
      rcases was with none_ | ⟨b, there, differs⟩
      · cases none_
      · cases there
        exact absurd own differs
  · by_cases same : k = vault
    · subst same
      rw [holding_at]
      have token : IsLiveSplAccount { c.acctOrEmpty k with data := TypedRecord.store (c.acctOrEmpty k).data 64 n } := by
        obtain ⟨owner, size, state⟩ := alone.live
        refine ⟨owner, (TypedRecord.store_size _ _ _).trans size, ?_⟩
        unfold ChainAcct.splState
        rw [TypedRecord.read8_out _ _ _ _ (by decide)]
        exact state
      refine ⟨fun _ => ?_, fun mint => absurd (alone.live.2.1.symm.trans mint.2.1) (by decide), fun _ b got mint => ?_⟩
      · rcases may with more | signs
        · refine .inl ⟨_, rfl, token, TypedRecord.readPubkey_out _ _ _ _ (by decide),
            TypedRecord.readPubkey_out _ _ _ _ (by decide), TypedRecord.read32_out _ _ _ _ (by decide),
            TypedRecord.readPubkey_out _ _ _ _ (by decide), TypedRecord.read32_out _ _ _ _ (by decide),
            TypedRecord.readPubkey_out _ _ _ _ (by decide), TypedRecord.read32_out _ _ _ _ (by decide),
            Nat.le_refl _, .inl (TypedRecord.read8_out _ _ _ _ (by decide)), .inl ?_,
            fun native => absurd alone.plain native⟩
          have amount := holding_amount n alone
          rw [get_of_some (holding_at n)] at amount
          rw [amount]
          exact more
        · exact .inr (.inl (.inl (by rw [alone.owner]; exact signs)))
      · cases got
        exact absurd (token.2.1.symm.trans mint.2.1) (by decide)
    · rw [holding_else n same]
      cases got : c.accts k with
      | some a =>
        rw [get_of_some got]
        exact .same_data rfl (Nat.le_refl _) rfl
      | none =>
        have empty : c.acctOrEmpty k = emptyChainAcct k := by
          unfold Chain.acctOrEmpty
          rw [got]
          rfl
        have owner : (emptyChainAcct k).owner ≠ splTokenProgId := show Pubkey.zero ≠ splTokenProgId by decide
        rw [empty]
        exact ⟨fun token => absurd token.1 owner, fun mint => absurd mint.1 owner, nofun⟩

/-- If the admin can sign, the program can be on a chain where the vault of `poolKey` holds 5 tokens. -/
private theorem with_tokens (is : dep.entrypoint = initPoolEntry) (here : dep.progId = programKey)
    (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns [adminKey]) :
    ∃ c, Reached initPoolEntry dep c ∧ HasVault dep.progId c poolKey vaultKey ∧ Alone c vaultKey ∧
      tokens c vaultKey = 5 := by
  have notToken : dep.progId ≠ splTokenProgId := by rw [here]; decide
  obtain ⟨bounds, unique, allowed⟩ := possible vaultKey vault_checked vault_apart
  obtain ⟨calls, c, step, ran⟩ := succeeds dep (linked := []) (returns := fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested dep.progId) unlinked_nil notToken is signed bounds (Nat.le_refl 6)
    unique (show 1 ≤ 1 from Nat.le_refl 1) (by rw [here]; exact allowed)
  obtain ⟨_, created, wrote⟩ := made dep bounds ran
  have alone : Alone c vaultKey := created_alone created
  have pool : c.accts poolKey = some _ := wrote.written _ (List.mem_singleton.mpr rfl) (by
    intro member
    rcases List.mem_cons.mp member with same | member
    · exact absurd same (show poolKey ≠ adminKey by decide)
    · exact vault_apart.1 (List.mem_singleton.mp member).symm) _ rfl
  have has : HasVault dep.progId (holding c vaultKey 5) poolKey vaultKey := by
    have now := get_of_some ((holding_else 5 (Ne.symm vault_apart.1)).trans pool)
    unfold HasVault
    rw [now]
    refine ⟨here.symm, ?_, ?_⟩
    · change byteArrayReadU32 (afterWrites _ _) 0 = _
      rw [TypedRecord.afterWrites_eq]
      exact Pool.init_marker poolAccount.data _ (show 72 ≤ 72 from Nat.le_refl _)
    · change (Pool.readBytes (afterWrites _ _)).vault = _
      rw [TypedRecord.afterWrites_eq]
      exact congrArg Pool.vault (Pool.readBytes_init poolAccount.data _ (show 72 ≤ 72 from Nat.le_refl _))
  have zero : tokens c vaultKey ≤ (5 : UInt64).toNat := by
    have now : c.acctOrEmpty vaultKey = _ := get_of_some created.there
    unfold tokens
    rw [now]
    exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat (new_amount _ _))) (Nat.zero_le _)
  refine ⟨holding c vaultKey 5, ⟨is, by rw [here]; decide, before, _, here ▸ starts_new,
    .entry (pool_made here) (.entry step (.entry (holding_step 5 alone notToken (signers := []) nofun (.inl zero))
      (.nil _)))⟩, has, ?_, congrArg UInt64.toNat (holding_amount 5 alone)⟩
  have now := get_of_some (holding_at (c := c) (vault := vaultKey) 5)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [now]
  · obtain ⟨owner, size, state⟩ := alone.live
    refine ⟨owner, (TypedRecord.store_size _ _ _).trans size, ?_⟩
    unfold ChainAcct.splState
    rw [TypedRecord.read8_out _ _ _ _ (by decide)]
    exact state
  · exact (TypedRecord.readPubkey_out _ _ _ _ (by decide)).trans alone.owner
  · exact (TypedRecord.read32_out _ _ _ _ (by decide)).trans alone.noDelegate
  · exact (TypedRecord.read32_out _ _ _ _ (by decide)).trans alone.noClose
  · exact (TypedRecord.read32_out _ _ _ _ (by decide)).trans alone.plain
  · exact alone.funded

private theorem admin_signs (is : dep.isOffCurve = fun addr => Ed25519.isOffCurveBytes (pubkeyToBytes addr) = true)
    (all : ∀ k, dep.userSigns k) : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns [adminKey] := by
  intro k member
  cases List.mem_singleton.mp member
  refine .inl ⟨all _, ?_⟩
  rw [is]
  decide +kernel

/-- Who signs on `chain`: everybody, but for the addresses of the vault's seeds. -/
def everyone : Deployment := .ofSeeds programKey initPoolEntry [vaultSeeds poolKey]

/-- **All premises of `NothingLeaves` hold together**, for a vault with 5 tokens. -/
theorem possible_with_tokens : ∃ c, Reached initPoolEntry everyone c ∧ everyone.progId ≠ splTokenProgId ∧
    everyone.AgreesWithSeeds (vaultSeeds poolKey) ∧ HasVault everyone.progId c poolKey vaultKey ∧
    vaultKey ≠ incineratorId ∧ tokens c vaultKey = 5 := by
  obtain ⟨c, reached, has, -, holds⟩ := with_tokens (dep := everyone) rfl rfl (admin_signs rfl fun _ => trivial)
  exact ⟨c, reached, show programKey ≠ splTokenProgId by decide,
    Deployment.ofSeeds_agrees (List.mem_singleton.mpr rfl), has, vault_not_burned, holds⟩

/-! ### Without the assumption -/

/-- A deployment where the vault is taken for an address of some other program. -/
def leftOut : Deployment :=
  .anyone programKey initPoolEntry (fun addr => Ed25519.isOffCurveBytes (pubkeyToBytes addr) = true) (fun _ => False)

/-- It does not agree with the seeds of the vault. So `NothingLeaves` says nothing of it, and a proof that wants to use
it has to show something false. -/
theorem leftOut_disagrees : ¬ leftOut.AgreesWithSeeds (vaultSeeds poolKey) := fun agrees =>
  (AtCanonical.onlyProgramSigns (d := leftOut) vault_canonical agrees).2.1

/-- `NothingLeaves` without `AgreesWithSeeds`. -/
def NothingLeavesUnassumed : Prop :=
  ∀ (dep : Deployment) (c c' : Chain) (between : List TxEntry) (pool vault : Pubkey),
    Reached initPoolEntry dep c → dep.progId ≠ splTokenProgId → HasVault dep.progId c pool vault →
    HistoryPath (EntryStep dep) c between c' → vault ≠ incineratorId → tokens c vault ≤ tokens c' vault

/-- **The assumption is needed**: in `leftOut` another program signs for the vault and takes its 5 tokens. -/
theorem needed : ¬ NothingLeavesUnassumed := by
  intro promise
  have notToken : leftOut.progId ≠ splTokenProgId := show programKey ≠ splTokenProgId by decide
  obtain ⟨c, reached, has, alone, holds⟩ := with_tokens (dep := leftOut) rfl rfl (admin_signs rfl fun _ => trivial)
  have taken : EntryStep leftOut c (.other splTokenProgId) (holding c vaultKey 0) :=
    holding_step 0 alone notToken (signers := [vaultKey]) (fun _ _ bad => bad.elim And.right fun no => no.2 trivial)
      (.inr (List.mem_singleton.mpr rfl))
  have less := promise leftOut c _ _ poolKey vaultKey reached notToken has (.entry taken (.nil _)) vault_not_burned
  have none_ : tokens (holding c vaultKey 0) vaultKey = 0 := congrArg UInt64.toNat (holding_amount 0 alone)
  rw [holds, none_] at less
  exact absurd less (by decide)

/-- The assumption that looks natural, "neither a wallet nor another program signs for it", is false of every address
for `Deployment.anyone`, because there every key is a wallet. A promise with it says nothing there. -/
theorem not_user_is_empty (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit) (off prog : Pubkey → Prop) (k : Pubkey) :
    ¬ (¬ (Deployment.anyone progId entrypoint off prog).userSigns k ∧
      ¬ (Deployment.anyone progId entrypoint off prog).pdaSigns k) := fun both => both.1 trivial

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ProgramSignerTest."

end LeanSVM.Verify.ProgramSignerTest
