import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.QueryDecode

/-!
# A query with one compiled copy

A long query that a program runs in several places is compiled once, as a function of its own. `Query.shared` calls that
function in a handler. What the handler checks and reads is still `spec`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Query
open LeanSVM LeanSVM.Verify
variable {ι : Type} {l : Nat}

/-- Only account `i` and the accounts after the declared ones, without the instruction data. -/
def onlyInputs (x : Inputs ι) (i : ι) : Inputs Unit :=
  ⟨fun _ => x.key i, fun _ => x.acct i, fun _ => x.writable i, fun _ => x.signer i, ByteArray.empty, x.pid, x.rest⟩

theorem decodes_only {x : Inputs ι} {p : Cursor ι} {s : SvmState} (h : Decodes l x p s) (i : ι) :
    Decodes 0 (onlyInputs x i) ⟨fun _ => p.slot i, ⟨0, 0⟩, p.pid, p.rest⟩ s where
  key k fit := by
    cases k with
    | program => exact h.key .program trivial
    | account _ => exact h.key (.account i) trivial
    | owner _ => exact h.key (.owner i) trivial
    | field _ o => exact h.key (.field i o) fit
  writable _ := h.writable i
  signer _ := h.signer i
  size _ := h.size i
  byte _ := h.byte i
  tag _ := h.tag i
  word _ := h.word i
  arg o fit := by omega
  ixLen := rfl
  argByteAt o fit := by
    change o.toNat + 1 ≤ 0 at fit
    omega
  argAt o fit := by
    change o.toNat + 8 ≤ 0 at fit
    omega
  lamports _ := h.lamports i
  restCount := h.restCount
  restWalk := h.restWalk

/-- `spec` about account `i`. The program calls `run`, the one compiled copy of `spec` (a `@[noinline]` definition). It
gets the account, the program id, and where the accounts after the declared ones start and how many there are. -/
@[inline, dsl_unroll] def shared {α : Type} (i : ι) (spec : Query Unit 0 α)
    (run : (account pid first count : UInt64) → SolanaM α)
    (same : ∀ a pid first count, run a pid first count = spec.run ⟨fun _ => a, ⟨0, 0⟩, pid, ⟨first, count⟩⟩) :
    Query ι l α :=
  ⟨fun p => run (p.slot i) p.pid p.rest.start p.rest.count, fun x => spec.eval (onlyInputs x i),
    fun x => spec.bounded (onlyInputs x i),
    fun h bound => (congrFun (same ..) _).trans (spec.valid (decodes_only h i) bound)⟩

end LeanSVM.Verify.Query
