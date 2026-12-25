/-
  SPIKE, not for main (lean-svm#173): what `SyscallWitness.cpiHost` needs for `sol_invoke_signed_c`.
  Statements only; every proof is `sorry`.
-/
import LeanSVM.Compiler.RuntimeHostSafety

set_option autoImplicit false

namespace LeanSVM.Compiler.CpiHostSpike

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.RuntimeHostSafety LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs

/-- What the compiled program may hold differently from the source: the frames below `floor` and the count. -/
def Private (floor : Nat) (a : UInt64) : Prop :=
  (0x200000000 ≤ a.toNat ∧ a.toNat < floor) ∨ (stackCell.toNat ≤ a.toNat ∧ a.toNat < stackCell.toNat + 8)

/-- `n` bytes from `p` are not private. -/
def Clear (floor : Nat) (p : UInt64) (n : Nat) : Prop := ∀ k < n, ¬ Private floor (p + UInt64.ofNat k)

/-- The most a window or a record of the call can reach from a data pointer. -/
def dataReach : Nat := MAX_ACCOUNT_DATA_LEN.toNat + MAX_PERMITTED_DATA_INCREASE.toNat

/-- One account info: the 56 bytes of the descriptor and what its four pointers lead to. -/
structure InfoClear (floor : Nat) (i : CpiAccountInfo) : Prop where
  record : Clear floor i.infoPtr 56
  key : Clear floor i.keyPtr 32
  owner : Clear floor i.ownerPtr 32
  lamports : Clear floor i.lamportsPtr 16
  dataLen : i.dataLen.toNat ≤ dataReach
  data : Clear floor i.dataPtr dataReach

def SeedSlicesClear (floor : Nat) (m : Memory) (arr : UInt64) : Nat → Prop
  | 0 => True
  | k + 1 => Clear floor arr 16 ∧ Clear floor (memReadU64 m arr) (memReadU64 m (arr + 8)).toNat ∧
      SeedSlicesClear floor m (arr + 16) k

/-- The signer groups: each a pointer and a count of seed slices. -/
def SeedsClear (floor : Nat) (m : Memory) (signers : UInt64) : Nat → Prop
  | 0 => True
  | k + 1 => Clear floor signers 16 ∧
      SeedSlicesClear floor m (memReadU64 m signers) (memReadU64 m (signers + 8)).toNat ∧
      SeedsClear floor m (signers + 16) k

/-- Everything the call reads through a pointer. `a` are the five arguments. -/
structure CallClear (floor : Nat) (m : Memory) (inv : CpiInvocation) (a : Args) : Prop where
  header : Clear floor a.1 40
  infoArray : Clear floor a.2.1 (56 * a.2.2.1.toNat)
  program : Clear floor inv.progKeyPtr 32
  data : Clear floor inv.dataPtr inv.dataLen.toNat
  metas : Clear floor inv.metasPtr (16 * inv.metasLen.toNat)
  metaKeys : ∀ x ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, Clear floor x.pubkeyPtr 32
  infos : ∀ i ∈ inv.infos, InfoClear floor i
  slots : ∀ s ∈ inv.callerSlots, InfoClear floor s.info
  seeds : SeedsClear floor m a.2.2.2.1 a.2.2.2.2.toNat
  /-- The runtime's own walk of the input reads nothing private. It follows lengths stored in the input. -/
  walk : ∀ m' : Memory, (∀ x, ¬ Private floor x → m' x = m x) →
    decodeCpiCallerSlots m' inv.callerSlotOrigDataLens = decodeCpiCallerSlots m inv.callerSlotOrigDataLens

/-- `cpiHost` from `CallClear` on the source's memory alone. -/
theorem hostMemoryContract_of_clear {floor : Nat} {priv D : Ptr → Prop} {env : SvmMeta} {a : Args} {m₁ m₂ : Memory}
    (hFloor : floor ≤ 0x300000000)
    (hPriv : ∀ x, priv x → Private floor x) (hDirty : ∀ x, D x → priv x) (hAgree : MemAgreeOutside D m₁ m₂)
    (hHost : HostRespectsPrivate priv env.cpiHandler env.cpiReturnDataHandler)
    (hBase : env.cpiBaselineMem = none)
    (hClear : CallClear floor m₁ (invocation m₁ env a) a) :
    HostMemoryContract priv env a m₁ m₂ := by
  sorry

/-- A pinned info needs no tracking beyond its length: the runtime's own check gives the pointers. -/
theorem infoClear_of_pinned {floor : Nat} {i : CpiAccountInfo} (hFloor : floor ≤ 0x300000000)
    (hPinned : cpiAccountInfoPinned i = true) (hRecord : Clear floor i.infoPtr 56)
    (hLen : i.dataLen.toNat ≤ dataReach) : InfoClear floor i := by
  sorry

/-- The rule's state for one buffer: at offset `off` lies a pointer with `room` clear bytes after it. -/
def WordsClear (floor : Nat) (m : Memory) (base : UInt64) (words : List (Nat × Nat)) : Prop :=
  ∀ w ∈ words, Clear floor (base + UInt64.ofNat w.1) 8 ∧
    Clear floor (memReadU64 m (base + UInt64.ofNat w.1)) w.2

/-- Writes outside the listed words keep the table. A helper needs only its write footprint. -/
theorem wordsClear_frame {floor : Nat} {m m' : Memory} {base : UInt64} {words : List (Nat × Nat)}
    (hKeep : ∀ w ∈ words, ∀ k < 8, m' (base + UInt64.ofNat w.1 + UInt64.ofNat k)
      = m (base + UInt64.ofNat w.1 + UInt64.ofNat k))
    (h : WordsClear floor m base words) : WordsClear floor m' base words := by
  sorry

end LeanSVM.Compiler.CpiHostSpike
