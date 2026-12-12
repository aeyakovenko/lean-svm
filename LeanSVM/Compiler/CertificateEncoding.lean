import LeanSVM.Compiler.CertificateSHA256
import LeanSVM.Verify.Hygiene

/-!
Canonical certificate manifests. The wire format is `LSVMCERT`, a four-byte
little-endian version, then ten length-prefixed fields in declaration order.
Lengths are four-byte unsigned little-endian integers. The entry name is strict
UTF-8. Digest bytes are opaque, including empty values. The parser requires EOF.
The version is preserved for callers to select their certificate semantics.
-/

namespace LeanSVM.Compiler.CertificateEncoding

structure CertificateManifest where
  version       : UInt32
  entryName     : String
  sourceSHA256  : ByteArray
  rawIRSHA256   : ByteArray
  optIRSHA256   : ByteArray
  textSHA256    : ByteArray
  rodataSHA256  : ByteArray
  elfSHA256     : ByteArray
  lowerCertHash : ByteArray
  optCertHash   : ByteArray
  allocCertHash : ByteArray
  deriving DecidableEq

private def fields (c : CertificateManifest) : List ByteArray :=
  [c.entryName.toUTF8, c.sourceSHA256, c.rawIRSHA256, c.optIRSHA256,
    c.textSHA256, c.rodataSHA256, c.elfSHA256, c.lowerCertHash,
    c.optCertHash, c.allocCertHash]

/-- Exactly the bounds needed to represent every field length without wrapping. -/
def CertificateManifest.WellFormed (c : CertificateManifest) : Prop :=
  ∀ b ∈ fields c, b.size < 256 ^ 4

private def putNat : Nat → Nat → List UInt8
  | 0, _ => []
  | w + 1, n => UInt8.ofNat n :: putNat w (n / 256)

private def getNat : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | w + 1, b :: bs => do
    let (n, rest) ← getNat w bs
    pure (b.toNat + 256 * n, rest)

private theorem getNat_putNat (w n : Nat) (rest : List UInt8) (h : n < 256 ^ w) :
    getNat w (putNat w n ++ rest) = some (n, rest) := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [putNat, getNat, this]
  | succ w ih =>
    have hn : n / 256 < 256 ^ w := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa [Nat.pow_succ] using h
    simp [putNat, getNat, ih (n / 256) hn, UInt8.toNat_ofNat']
    have := Nat.mod_add_div n 256
    omega

private def putField (b : ByteArray) : List UInt8 :=
  putNat 4 b.size ++ b.data.toList

private def getField (bs : List UInt8) : Option (ByteArray × List UInt8) := do
  let (n, rest) ← getNat 4 bs
  if n ≤ rest.length then
    pure (⟨(rest.take n).toArray⟩, rest.drop n)
  else none

private theorem getField_putField (b : ByteArray) (rest : List UInt8)
    (h : b.size < 256 ^ 4) :
    getField (putField b ++ rest) = some (b, rest) := by
  simp only [putField, List.append_assoc, getField, getNat_putNat 4 b.size _ h]
  have hb : b.size = b.data.toList.length := by exact (Array.length_toList (xs := b.data)).symm
  simp only [bind, Option.bind, hb, List.length_append]
  rw [ite_eq_left (Nat.le_add_right _ _), List.take_left, List.drop_left]
  simp only [Array.toArray_toList]
  rfl

private def putFields (bs : List ByteArray) : List UInt8 :=
  bs.flatMap putField

private def getFields : Nat → List UInt8 → Option (List ByteArray × List UInt8)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (b, rest) ← getField bs
    let (tail, rest) ← getFields n rest
    pure (b :: tail, rest)

private theorem getFields_putFields (bs : List ByteArray) (rest : List UInt8)
    (h : ∀ b ∈ bs, b.size < 256 ^ 4) :
    getFields bs.length (putFields bs ++ rest) = some (bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht : ∀ b ∈ bs, b.size < 256 ^ 4 := by
      intro b hm
      exact h b (by simp [hm])
    change getFields (bs.length + 1) ((putField b ++ putFields bs) ++ rest) = _
    rw [List.append_assoc]
    simp only [getFields, getField_putField b _ hb, bind, Option.bind]
    rw [ih ht]
    rfl

private def magic : List UInt8 := [76, 83, 86, 77, 67, 69, 82, 84]

/-- Encode a manifest. Roundtrip and injectivity require `WellFormed` lengths. -/
def encodeManifest (c : CertificateManifest) : ByteArray :=
  ⟨(magic ++ putNat 4 c.version.toNat ++ putFields (fields c)).toArray⟩

/-- Reject malformed headers, truncated fields, invalid UTF-8, and trailing bytes. -/
def decodeManifest (bytes : ByteArray) : Option CertificateManifest := do
  let bs := bytes.data.toList
  if bs.take 8 ≠ magic then none else do
    let (v, rest) ← getNat 4 (bs.drop 8)
    let (fs, rest) ← getFields 10 rest
    if rest ≠ [] then none else
      match fs with
      | [name, source, raw, opt, text, rodata, elf, lower, optimized, alloc] => do
        let entry ← String.fromUTF8? name
        pure ⟨UInt32.ofNat v, entry, source, raw, opt, text, rodata, elf, lower, optimized, alloc⟩
      | _ => none

/-- Every representable manifest roundtrips, including arbitrary valid UTF-8 names. -/
theorem decode_encode (c : CertificateManifest) (h : c.WellFormed) :
    decodeManifest (encodeManifest c) = some c := by
  have hv : c.version.toNat < 256 ^ 4 := c.version.toNat_lt_size
  have hf := getFields_putFields (fields c) [] h
  simp only [List.append_nil] at hf
  have hm : magic.length = 8 := rfl
  simp only [encodeManifest, decodeManifest, List.toList_toArray, List.append_assoc]
  simp only [← hm, List.take_left, List.drop_left]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, getNat_putNat 4 c.version.toNat _ hv]
  simp only [bind, Option.bind]
  change getFields 10 (putFields (fields c)) = some (fields c, []) at hf
  rw [hf]
  simp [fields, String.fromUTF8?, String.fromUTF8, String.toUTF8, c.entryName.isValidUTF8]

/-- Equality of encodings determines all fields of well-formed manifests. -/
theorem encodeManifest_injective (a b : CertificateManifest)
    (ha : a.WellFormed) (hb : b.WellFormed)
    (h : encodeManifest a = encodeManifest b) : a = b := by
  have he := congrArg decodeManifest h
  rw [decode_encode a ha, decode_encode b hb] at he
  exact Option.some.inj he

/-- A concrete manifest with a multisegment Unicode entry and an empty rodata field. -/
def exampleManifest : CertificateManifest where
  version := 1
  entryName := "例.証明.entrypoint"
  sourceSHA256 := CertificateSHA256.sha256 ByteArray.empty
  rawIRSHA256 := CertificateSHA256.sha256 ByteArray.empty
  optIRSHA256 := CertificateSHA256.sha256 ByteArray.empty
  textSHA256 := CertificateSHA256.sha256 ByteArray.empty
  rodataSHA256 := ByteArray.empty
  elfSHA256 := CertificateSHA256.sha256 ByteArray.empty
  lowerCertHash := CertificateSHA256.sha256 ByteArray.empty
  optCertHash := CertificateSHA256.sha256 ByteArray.empty
  allocCertHash := CertificateSHA256.sha256 ByteArray.empty

/-- The concrete example satisfies every wire-length bound. -/
theorem exampleManifest_wellFormed : exampleManifest.WellFormed := by
  intro b hb
  simp only [fields, exampleManifest, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h
  all_goals subst b
  all_goals first
    | exact Nat.lt_of_eq_of_lt (CertificateSHA256.sha256_size _) (by decide)
    | decide

/-- Kernel-reduced roundtrip through the real encoder and decoder. -/
theorem example_roundtrip :
    decodeManifest (encodeManifest exampleManifest) = some exampleManifest := by
  simp only [exampleManifest, CertificateSHA256.sha256_empty_vector]
  decide +kernel

/-- Removing the final payload byte is rejected. -/
theorem example_truncated :
    let bs := encodeManifest exampleManifest
    decodeManifest (bs.extract 0 (bs.size - 1)) = none := by
  simp only [exampleManifest, CertificateSHA256.sha256_empty_vector]
  decide +kernel

/-- Changing the first magic byte is rejected. -/
theorem example_corrupted_magic :
    decodeManifest ((encodeManifest exampleManifest).set! 0 0) = none := by
  simp only [exampleManifest, CertificateSHA256.sha256_empty_vector]
  decide +kernel

/-- Even one byte after the last field is rejected. -/
theorem example_trailing_byte :
    decodeManifest ((encodeManifest exampleManifest).push 0) = none := by
  simp only [exampleManifest, CertificateSHA256.sha256_empty_vector]
  decide +kernel

end LeanSVM.Compiler.CertificateEncoding

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateEncoding.")
