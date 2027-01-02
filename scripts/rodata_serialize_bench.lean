/-
  Standalone native benchmark for constant-table serialization. Build and run from the repo root:
    lake build +LeanSVM.Compiler.RodataSerialize
    lake env lean -c /tmp/rodata_bench.c scripts/rodata_serialize_bench.lean
    lake env leanc -O3 -o /tmp/rodata_bench /tmp/rodata_bench.c \
      .lake/build/ir/LeanSVM/Compiler/RodataSerialize.c \
      .lake/build/ir/LeanSVM/Compiler/IR.c .lake/build/ir/LeanSVM/SBPF/ISA.c
    /tmp/rodata_bench
-/
import LeanSVM.Compiler.RodataSerialize

open LeanSVM.Compiler LeanSVM.SBPF

-- A separate copy of the old definition, so the compiler's csimp does not replace this baseline.
@[noinline] private def baseline (sz : MemSize) (xs : List Nat) : ByteArray :=
  xs.foldl (fun acc x =>
    (List.range (rodataStride sz)).foldl (fun a k => a.push (UInt8.ofNat ((x >>> (8 * k)) % 256))) acc)
    ByteArray.empty

@[noinline] private def compiled (sz : MemSize) (xs : List Nat) : ByteArray := rodataSerialize sz xs

private def input (sz : MemSize) (n : Nat) : List Nat :=
  (List.range n).map fun i => (i * 0x9e3779b97f4a7c15 + 0x0102030405060708) % (2 ^ (8 * rodataStride sz))

private def timeIt (label : String) (sz : MemSize) (n : Nat) (f : MemSize → List Nat → ByteArray)
    (xs : List Nat) (expected : ByteArray) : IO Unit := do
  let start ← IO.monoNanosNow
  let output := f sz xs
  let stop ← IO.monoNanosNow
  unless output == expected do throw (IO.userError "different output")
  IO.println s!"{rodataStride sz},{n},{label},{(stop-start).toFloat / 1000000.0},{output.size}"

def main : IO Unit := do
  let widths : List MemSize := [.b1, .b2, .b4, .b8]
  for sz in widths do
    for xs in [[], [0], [1, 255, 256], [65535, 65536, 2^32-1, 2^64-1, 2^80+123]] do
      unless compiled sz xs == baseline sz xs do
        throw (IO.userError s!"edge case mismatch for width {rodataStride sz}")
  IO.println "width_bytes,element_count,method,ms,output_bytes"
  for n in [1000, 10000, 100000] do
    for sz in widths do
      let xs := input sz n
      let expected := baseline sz xs
      unless compiled sz xs == expected do throw (IO.userError "warm-up mismatch")
      for i in [:5] do
        if i % 2 == 0 then
          timeIt "baseline" sz n baseline xs expected
          timeIt "compiled" sz n compiled xs expected
        else
          timeIt "compiled" sz n compiled xs expected
          timeIt "baseline" sz n baseline xs expected
