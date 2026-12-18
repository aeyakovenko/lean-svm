import Examples.StrictFallibleReplay.PackedFallibleFixture

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

theorem packedFallible_strict_readback :
    verifyCertifiedElfBytes packedFallibleStrict.elfBytes packedFallibleAssembly.bytes
      packedFallibleStrict.optProg.rodata = .ok () := by
  decide +kernel

end Examples.StrictFallibleReplay
