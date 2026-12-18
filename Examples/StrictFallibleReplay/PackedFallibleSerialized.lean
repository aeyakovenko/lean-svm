import Examples.StrictFallibleReplay.PackedFallibleFixture

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

theorem packedFallible_strict_serialized :
    SBPF.emitElf packedFallibleStrict.insns packedFallibleStrict.optProg.rodata =
      .ok (packedFallibleStrict.elfBytes, packedFallibleAssembly) := by
  decide +kernel

end Examples.StrictFallibleReplay
