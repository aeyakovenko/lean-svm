import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.Hygiene

/-!
SHA-256 for certified compiler artifacts.

This module wraps the existing pure FIPS 180-4 implementation in a `ByteArray`
interface. The wrapper preserves byte order and adds no padding of its own.
The digest size follows from the implementation's existing length theorem.

The empty and ASCII `abc` vectors below are checked by kernel reduction.
Lowercase hexadecimal rendering keeps leading zeroes in every byte, making
the result suitable for certificate digest fields and artifact comparisons.
This module can be imported independently of the compiler lowering passes.
-/

namespace LeanSVM.Compiler.CertificateSHA256

/-- Hash artifact bytes using the existing pure SHA-256 implementation. -/
def sha256 (b : ByteArray) : ByteArray :=
  ByteArray.mk (LeanSVM.Verify.sha256 b.data.toList).toArray

/-- SHA-256 always returns exactly 32 bytes, independently of the input size. -/
theorem sha256_size (b : ByteArray) : (sha256 b).size = 32 := by
  change (LeanSVM.Verify.sha256 b.data.toList).toArray.size = 32
  rw [List.size_toArray]
  exact LeanSVM.Verify.sha256_length b.data.toList

/-- FIPS 180-4 SHA-256 digest of the empty message, in big-endian byte order. -/
theorem sha256_empty_vector :
    sha256 ByteArray.empty = ByteArray.mk
      #[0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
        0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
        0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
        0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55] := by
  rfl

/-- FIPS 180-4 SHA-256 digest of the three ASCII bytes `abc`. -/
theorem sha256_abc_vector :
    sha256 ("abc".toUTF8) = ByteArray.mk
      #[0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
        0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
        0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] := by
  rfl

/-- Render a byte as exactly two lowercase hexadecimal digits. -/
def hexOfByte (b : UInt8) : String :=
  let digit (n : Nat) : Char :=
    Char.ofNat (if n < 10 then '0'.toNat + n else 'a'.toNat + (n - 10))
  String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- Render bytes in order, with no prefix or separators. -/
def toHex (b : ByteArray) : String :=
  String.join (b.data.toList.map hexOfByte)

/-- Leading zeroes are retained in the textual digest representation. -/
theorem hexOfByte_zero : hexOfByte 0 = "00" := by
  rfl

/-- Hexadecimal letters use lowercase through the largest byte value. -/
theorem hexOfByte_max : hexOfByte 255 = "ff" := by
  rfl

/-- Rendering an empty byte sequence produces an empty string. -/
theorem toHex_empty : toHex ByteArray.empty = "" := by
  rfl

/-- The empty-message digest rendered in the standard hexadecimal notation. -/
theorem sha256_empty_hex :
    toHex (sha256 ByteArray.empty) =
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  rw [sha256_empty_vector]
  rfl

end LeanSVM.Compiler.CertificateSHA256

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateSHA256.")
