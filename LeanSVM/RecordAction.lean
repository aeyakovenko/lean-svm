import LeanSVM.Input

namespace LeanSVM

/-- Apply writes in order. At overlapping offsets the last write wins. -/
def wordStores (p : Ptr) : List (UInt64 × UInt64) → SolanaM Unit → SolanaM Unit
  | [], done => done
  | (off, val) :: rest, done => storeU64 p off val >>= fun _ => wordStores p rest done

/-- A pure list of effects and its straight-line implementation. The proof is erased.
    Inlining eliminates the list and its traversal from the compiled program. -/
structure Writes where
  words : List (UInt64 × UInt64)
  emit : Ptr → SolanaM Unit → SolanaM Unit
  valid : ∀ p done, emit p done = wordStores p words done

@[inline] def Writes.nil : Writes := ⟨[], fun _ done => done, fun _ _ => rfl⟩

@[inline] def Writes.put (off val : UInt64) (next : Writes) : Writes :=
  ⟨(off, val) :: next.words, fun p done => storeU64 p off val >>= fun _ => next.emit p done,
    fun p done => by rw [wordStores, next.valid]⟩

open AccountView (ownerPtr dataPtr keyPtr) in
/-- Read an authority after checking the record length. The error codes and
    continuation are arbitrary, including a second set of guards. -/
@[inline] def signedRecord (a signer : AccountView) (pid size off : Ptr) (magic : UInt32)
    (e₀ e₁ e₂ e₃ e₄ e₅ : UInt64) (next : SolanaM Unit) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable a) e₀
  SolanaM.require (← AccountView.isSigner signer) e₁
  SolanaM.require (← pubkeyEq (ownerPtr a) pid) e₂
  SolanaM.require ((← AccountView.dataLen a) == size) e₃
  SolanaM.require ((← loadU32 (dataPtr a) 0) == magic) e₄
  SolanaM.require (← pubkeyEq (dataPtr a + off) (keyPtr signer)) e₅
  next

/-- A fixed-size record update authorized by its stored key. -/
structure RecordAction where
  size : UInt64
  magic : UInt32
  authority : UInt64
  aliasErr : UInt64
  magicErr : UInt64
  authErr : UInt64
  fields : UInt64 → Writes
  event : UInt64

namespace RecordAction

@[inline] def runEntry (a : RecordAction) (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit := do
  let (record, signer, _, pid) ← Input.parseStrict2 input a.aliasErr
  signedRecord record signer pid a.size a.authority a.magic Err.invalidAccountData
    Err.missingRequiredSignature Err.illegalOwner Err.invalidAccountData a.magicErr a.authErr do
      let slot ← clock
      (a.fields slot).emit (AccountView.dataPtr record) (log64 a.event slot 0 0 0)

end RecordAction
end LeanSVM
