/-
  LeanSVM.Compiler.MeaningPda (`lean-svm#173`): the program-address syscalls, as the read-back uses them in
  `Meaning.node_answer`.
-/
import LeanSVM.Compiler.MeaningNodes

set_option autoImplicit false

namespace LeanSVM.Compiler.Meaning

open LeanSVM LeanSVM.Compiler.LowerSemantics

theorem createAddress_refusal (a b c d : UInt64) (mc : MonoMach) :
    refusal "sol_create_program_address" [.scalar a, .scalar b, .scalar c, .scalar d] mc
      = match sysCreateProgramAddress a b c d (SvmState.ofMemMeta mc.mem mc.host) with
      | .err e s => some (e, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none := rfl

theorem createAddress_call (a b c d : UInt64) (mc : MonoMach) :
    LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_create_program_address" (a, b, c, d, 0)
        mc.mem mc.host
      = match sysCreateProgramAddress a b c d (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok w s => some (w, s.mem, s.toMeta)
      | .err _ _ => none := rfl

theorem findAddress_refusal (a b c d e : UInt64) (mc : MonoMach) :
    refusal "sol_try_find_program_address" [.scalar a, .scalar b, .scalar c, .scalar d, .scalar e] mc
      = match sysTryFindProgramAddress a b c d e (SvmState.ofMemMeta mc.mem mc.host) with
      | .err f s => some (f, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none := rfl

theorem findAddress_call (a b c d e : UInt64) (mc : MonoMach) :
    LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_try_find_program_address" (a, b, c, d, e)
        mc.mem mc.host
      = match sysTryFindProgramAddress a b c d e (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok w s => some (w, s.mem, s.toMeta)
      | .err _ _ => none := rfl

end LeanSVM.Compiler.Meaning
