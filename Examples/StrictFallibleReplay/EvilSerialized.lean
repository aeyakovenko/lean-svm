import Examples.StrictFallibleReplay.EvilFixture

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

theorem evil_strict_serialized :
    SBPF.emitElf evilStrict.insns evilStrict.optProg.rodata =
      .ok (evilStrict.elfBytes, evilAssembly) := by
  decide +kernel

end Examples.StrictFallibleReplay
