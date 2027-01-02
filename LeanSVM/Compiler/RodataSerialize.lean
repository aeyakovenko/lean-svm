/-
  Little-endian serialization of compile-time table constants.
-/
import LeanSVM.Compiler.IR

namespace LeanSVM.Compiler

/-- Little-endian image of table elements (each `< 2 ^ (8 * stride)`), by explicit shifts. -/
def rodataSerialize (sz : SBPF.MemSize) (xs : List Nat) : ByteArray :=
  xs.foldl (fun acc x =>
    (List.range (rodataStride sz)).foldl (fun a k => a.push (UInt8.ofNat ((x >>> (8 * k)) % 256))) acc)
    ByteArray.empty

/-- Native producer: select the width once, reuse the assembler's fixed-width little-endian
    writers, and reserve the exact output capacity. -/
def rodataSerializeFast (sz : SBPF.MemSize) (xs : List Nat) : ByteArray :=
  let buf := ByteArray.emptyWithCapacity (xs.length * rodataStride sz)
  match sz with
  | .b1 => xs.foldl (fun acc x => acc.push x.toUInt8) buf
  | .b2 => xs.foldl (fun acc x => SBPF.pushU16LE acc x.toUInt16) buf
  | .b4 => xs.foldl (fun acc x => SBPF.pushU32LE acc x.toUInt32) buf
  | .b8 => xs.foldl (fun acc x => SBPF.pushU64LE acc x.toUInt64) buf

open SBPF

private def byteAt (x k : Nat) : UInt8 := UInt8.ofNat ((x >>> (8 * k)) % 256)

private theorem byte16_0 (x : Nat) : ((x.toUInt16 &&& 0xFF).toUInt8) = byteAt x 0 := by
  apply UInt8.toNat.inj
  simp [byteAt, Nat.shiftRight_eq_div_pow]
  rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem byte16_1 (x : Nat) : (((x.toUInt16 >>> 8) &&& 0xFF).toUInt8) = byteAt x 1 := by
  apply UInt8.toNat.inj
  simp [byteAt, Nat.shiftRight_eq_div_pow]
  rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem push16Eq (buf : ByteArray) (x : Nat) :
    pushU16LE buf x.toUInt16 = (List.range 2).foldl (fun a k => a.push (byteAt x k)) buf := by
  change (buf.push ((x.toUInt16 &&& 0xFF).toUInt8)).push
    (((x.toUInt16 >>> 8) &&& 0xFF).toUInt8) = (buf.push (byteAt x 0)).push (byteAt x 1)
  rw [byte16_0, byte16_1]

private theorem pushCongr {a b : ByteArray} {u v : UInt8} (h₁ : a = b) (h₂ : u = v) :
    a.push u = b.push v := by rw [h₁, h₂]

private theorem push32Eq (buf : ByteArray) (x : Nat) :
    pushU32LE buf x.toUInt32 = (List.range 4).foldl (fun a k => a.push (byteAt x k)) buf := by
  change pushU32LE buf x.toUInt32 =
    (((buf.push (byteAt x 0)).push (byteAt x 1)).push (byteAt x 2)).push (byteAt x 3)
  unfold pushU32LE
  repeat' apply pushCongr
  all_goals
    first
    | rfl
    | apply UInt8.toNat.inj
      simp [byteAt, Nat.shiftRight_eq_div_pow]
      rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega

private theorem push64Eq (buf : ByteArray) (x : Nat) :
    pushU64LE buf x.toUInt64 = (List.range 8).foldl (fun a k => a.push (byteAt x k)) buf := by
  change pushU64LE buf x.toUInt64 =
    (((((((buf.push (byteAt x 0)).push (byteAt x 1)).push (byteAt x 2)).push (byteAt x 3)).push
      (byteAt x 4)).push (byteAt x 5)).push (byteAt x 6)).push (byteAt x 7)
  unfold pushU64LE pushU32LE
  repeat' apply pushCongr
  all_goals
    first
    | rfl
    | apply UInt8.toNat.inj
      simp [byteAt, Nat.shiftRight_eq_div_pow]
      rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega

private theorem push8Eq (buf : ByteArray) (x : Nat) :
    buf.push x.toUInt8 = (List.range 1).foldl (fun a k => a.push (byteAt x k)) buf := by
  change buf.push x.toUInt8 = buf.push (byteAt x 0)
  congr 1
  apply UInt8.toNat.inj
  simp [byteAt]

/-- The compiler uses the fixed-width writer; the kernel keeps the original definition. The
    two functions agree for every element width and list, including arbitrary Nat inputs. -/
@[csimp] theorem rodataSerialize_eq_fast : @rodataSerialize = @rodataSerializeFast := by
  funext sz xs
  cases sz
  · change xs.foldl (fun a x => (List.range 1).foldl (fun b k => b.push (byteAt x k)) a) ByteArray.empty =
      xs.foldl (fun a x => a.push x.toUInt8) ByteArray.empty
    congr 1
    funext a x
    exact (push8Eq a x).symm
  · change xs.foldl (fun a x => (List.range 2).foldl (fun b k => b.push (byteAt x k)) a) ByteArray.empty =
      xs.foldl (fun a x => pushU16LE a x.toUInt16) ByteArray.empty
    congr 1
    funext a x
    exact (push16Eq a x).symm
  · change xs.foldl (fun a x => (List.range 4).foldl (fun b k => b.push (byteAt x k)) a) ByteArray.empty =
      xs.foldl (fun a x => pushU32LE a x.toUInt32) ByteArray.empty
    congr 1
    funext a x
    exact (push32Eq a x).symm
  · change xs.foldl (fun a x => (List.range 8).foldl (fun b k => b.push (byteAt x k)) a) ByteArray.empty =
      xs.foldl (fun a x => pushU64LE a x.toUInt64) ByteArray.empty
    congr 1
    funext a x
    exact (push64Eq a x).symm

end LeanSVM.Compiler
