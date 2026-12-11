/-
  Examples.Issue47Regression
  Build-time regression and adversarial suite for lean-svm#47 (static read-only lookup tables in
  `.rodata`: `rodataGetU8` / `rodataGetU16` / `rodataGetU32` / `rodataGetU64`).

  Positive witnesses compile under `compileEntrypointCertified` and agree EXACTLY, on a grid of
  indices that includes `n - 1`, `n`, `n + 1` and `UInt64` extremes, between
    (1) the pure Lean model (`SolanaM.runEntry`),
    (2) `evalIRProg` of the certified optimized program (immutable `IRState.rodataBytes`), and
    (3) the sBPF machine model (`execProg` over the certified instruction stream) started on a
        memory that mirrors the pool at VA `8`, as the ELF `PF_R` segment does.
  The 128-entry `UInt64` witness also checks that `VRange` deletes the bounds check for a masked
  index (`idx &&& 127`), that the lookup is exactly `lsh64, lddw, add64, ldxdw`, and that it is
  several times smaller than the equivalent branch tree.

  Adversarial witnesses must be rejected before any IR is emitted (non-literal tables), or must
  leave `.rodataLoad` results untouched by mutable stores to the same address / through the same
  vreg, including after the certified optimizer ran.
-/
import LeanSVM
import LeanSVM.Compiler.Certify
import LeanSVM.Compiler.RodataProofs

open LeanSVM

namespace Examples.Issue47Regression

/-! ### Tables -/

def tblU8 : ByteArray := ⟨#[7, 0, 255, 13, 99]⟩
def tblU16 : Array UInt16 := #[0x1234, 0xFFFF, 0, 0xBEEF, 1]
def tblU32 : Array UInt32 := #[0xDEADBEEF, 1, 0xFFFFFFFF, 0x80000000]
def tblU64 : Array UInt64 := #[0x1111111111111111, 0xFFFFFFFFFFFFFFFF, 0x0123456789ABCDEF]
def tblEmpty : Array UInt64 := #[]
def tblOne : Array UInt64 := #[42]
def tblAlias : Array UInt64 := tblU64

/-- 128-entry `UInt64` table (the `zetaPack4` shape of the issue). -/
def zeta128 : Array UInt64 := #[
  0x2fd02b1218e62a36, 0x8dbb5b2a6e20af8e, 0x921f54d17423c60d, 0x41e6cb0657eda214,
  0x62f56770832f8dd1, 0x9d956d44647555ef, 0xcb8a8a870a78fe60, 0xa89bc4466b24f3ed,
  0xf515f5fb060e9290, 0x00290f121a3a8bee, 0xf15179064388d4eb, 0xcad08becf72fcc47,
  0xb94eba887b470af1, 0x0256b88b8bf3baeb, 0xd0d27379eadaf943, 0x50c9b05be613b789,
  0x6d7db5ab914c2672, 0x3cdca6343ae45b70, 0x8392680f85f4ff0f, 0x713565335becce23,
  0x3df6e978f52fff01, 0x8f9a22020883ff27, 0xb77bc3295fc96c7f, 0x5a7bde3db006a47f,
  0x5787a91399d9898d, 0x9339f45d8ecb5aa8, 0x322bf678c30bc4be, 0xc9e24bc43d1625a7,
  0xbaa980b5d7332090, 0xef7f224cea3a6a23, 0x2020bdab09080a3a, 0x19130f23557c4f42,
  0x940ee15a5ce2fe0a, 0x822053ba62323684, 0xd01fd6988a45d9e2, 0x18db752340b9c361,
  0xdf37cc15a6184ff5, 0x3a19e7fee190892f, 0xb2ff502ced50c848, 0x55b950bbd87aeb24,
  0x78956fc737f32628, 0x1c32822dbe828386, 0x6aaa3f2bc5e83911, 0x5a616b969acaae63,
  0xdf5266fcacc34573, 0xe10ff4f8494c283b, 0xcf59aaebc5df20d4, 0xcf220eac3d2dfcab,
  0xec08b7338e25ea34, 0x5b60a21c42f78aa5, 0x90bcfc40885e010f, 0x7be3e32e0a44a2d0,
  0x900f9b9e4fecc650, 0x653e09d4c79814d5, 0xf1d371b3429f55b1, 0x84f75641baef1c8e,
  0x388f540accb38b89, 0x1d2ae34f9b396a65, 0xd7681ff5a09dc1d0, 0x613efb3735039b58,
  0x40cdb2c67c43186c, 0x9a804aedf65c25b1, 0xecfec3d1fc40f9cc, 0x26321ed48edbe8d4,
  0x03e3817e71a28971, 0x2b987e77fb2b2c7e, 0xa08d5a9c8c07b575, 0xc2efb447cde8b5b7,
  0x13194c2d1530cd15, 0x82e0497c44082fef, 0x9f5d0ea9d00a3de2, 0x79fc91fe8bff5091,
  0xcd476521c8472abc, 0x5d968f416f84541e, 0xc2598806eb218005, 0x9b982939087e9798,
  0xe631894643d7eba3, 0x9bcf764aa4f04e06, 0xf18f62ca8457e970, 0xe8d4a421ac927d39,
  0xea1790c278c88ab0, 0xa3693405b54baaab, 0xf3a743a5cc68eb2d, 0xd45c0a6b50a36289,
  0x93b114f405b1164b, 0x361bffb03e368785, 0x6e7fca6558911eb4, 0xfbcbfbcdfe697c1d,
  0xdde79a18f5493428, 0x2f1bac51b1191146, 0x784459c02d3abb62, 0x32dc75d7ebc45a3f,
  0x1931e76920bc8011, 0xbafcc5bb22fc2412, 0x91d2b2a4c8fc88c4, 0x8703c2e95813fd80,
  0x1bab77ef6471bf41, 0x71a4c8f3445146a9, 0xa71274da001d9d9c, 0x6a007e9b1f540558,
  0x5e8713051131b1b5, 0x43a5be2c054e02e8, 0x23f3c5bc0aad315d, 0xbd389eca2e61c2f1,
  0xd5e8086482fc0596, 0x337e76967db1143e, 0xc5db05b3c8782bff, 0x7ea451ebcfcae1a3,
  0x741e8ae1873d05d9, 0x913cff58904873ec, 0xb1edd11d028e87cf, 0x2cd4d03212e7887a,
  0x268b9296d5f536ea, 0x8b1f2a36ebfed16c, 0xa2b1c2e3569d9f18, 0x0bf39892ddf99713,
  0x9f3e8e4be0a677ba, 0xb6558dee3c084656, 0x60f464ac0fad1b39, 0x05afd15a1f86a07f,
  0x4d7f9a3216adc051, 0xe11681d90dcbde15, 0x4ec32af78c40454e, 0x9cd6bd083d36d5bb,
  0xbbe87ae5e57fc84d, 0x26b55b6288ee603e, 0x946b0b0a8cc8192b, 0xffffffffffffffff]

/-- The same 128 constants as a pure branch tree (what the issue had to write before). -/
def zeta128Tree (i : UInt64) : UInt64 :=
  if i < 64 then
   if i < 32 then
    if i < 16 then
     if i < 8 then
      if i < 4 then
       if i < 2 then
        if i < 1 then
         0x2fd02b1218e62a36
        else
         0x8dbb5b2a6e20af8e
       else
        if i < 3 then
         0x921f54d17423c60d
        else
         0x41e6cb0657eda214
      else
       if i < 6 then
        if i < 5 then
         0x62f56770832f8dd1
        else
         0x9d956d44647555ef
       else
        if i < 7 then
         0xcb8a8a870a78fe60
        else
         0xa89bc4466b24f3ed
     else
      if i < 12 then
       if i < 10 then
        if i < 9 then
         0xf515f5fb060e9290
        else
         0x00290f121a3a8bee
       else
        if i < 11 then
         0xf15179064388d4eb
        else
         0xcad08becf72fcc47
      else
       if i < 14 then
        if i < 13 then
         0xb94eba887b470af1
        else
         0x0256b88b8bf3baeb
       else
        if i < 15 then
         0xd0d27379eadaf943
        else
         0x50c9b05be613b789
    else
     if i < 24 then
      if i < 20 then
       if i < 18 then
        if i < 17 then
         0x6d7db5ab914c2672
        else
         0x3cdca6343ae45b70
       else
        if i < 19 then
         0x8392680f85f4ff0f
        else
         0x713565335becce23
      else
       if i < 22 then
        if i < 21 then
         0x3df6e978f52fff01
        else
         0x8f9a22020883ff27
       else
        if i < 23 then
         0xb77bc3295fc96c7f
        else
         0x5a7bde3db006a47f
     else
      if i < 28 then
       if i < 26 then
        if i < 25 then
         0x5787a91399d9898d
        else
         0x9339f45d8ecb5aa8
       else
        if i < 27 then
         0x322bf678c30bc4be
        else
         0xc9e24bc43d1625a7
      else
       if i < 30 then
        if i < 29 then
         0xbaa980b5d7332090
        else
         0xef7f224cea3a6a23
       else
        if i < 31 then
         0x2020bdab09080a3a
        else
         0x19130f23557c4f42
   else
    if i < 48 then
     if i < 40 then
      if i < 36 then
       if i < 34 then
        if i < 33 then
         0x940ee15a5ce2fe0a
        else
         0x822053ba62323684
       else
        if i < 35 then
         0xd01fd6988a45d9e2
        else
         0x18db752340b9c361
      else
       if i < 38 then
        if i < 37 then
         0xdf37cc15a6184ff5
        else
         0x3a19e7fee190892f
       else
        if i < 39 then
         0xb2ff502ced50c848
        else
         0x55b950bbd87aeb24
     else
      if i < 44 then
       if i < 42 then
        if i < 41 then
         0x78956fc737f32628
        else
         0x1c32822dbe828386
       else
        if i < 43 then
         0x6aaa3f2bc5e83911
        else
         0x5a616b969acaae63
      else
       if i < 46 then
        if i < 45 then
         0xdf5266fcacc34573
        else
         0xe10ff4f8494c283b
       else
        if i < 47 then
         0xcf59aaebc5df20d4
        else
         0xcf220eac3d2dfcab
    else
     if i < 56 then
      if i < 52 then
       if i < 50 then
        if i < 49 then
         0xec08b7338e25ea34
        else
         0x5b60a21c42f78aa5
       else
        if i < 51 then
         0x90bcfc40885e010f
        else
         0x7be3e32e0a44a2d0
      else
       if i < 54 then
        if i < 53 then
         0x900f9b9e4fecc650
        else
         0x653e09d4c79814d5
       else
        if i < 55 then
         0xf1d371b3429f55b1
        else
         0x84f75641baef1c8e
     else
      if i < 60 then
       if i < 58 then
        if i < 57 then
         0x388f540accb38b89
        else
         0x1d2ae34f9b396a65
       else
        if i < 59 then
         0xd7681ff5a09dc1d0
        else
         0x613efb3735039b58
      else
       if i < 62 then
        if i < 61 then
         0x40cdb2c67c43186c
        else
         0x9a804aedf65c25b1
       else
        if i < 63 then
         0xecfec3d1fc40f9cc
        else
         0x26321ed48edbe8d4
  else
   if i < 96 then
    if i < 80 then
     if i < 72 then
      if i < 68 then
       if i < 66 then
        if i < 65 then
         0x03e3817e71a28971
        else
         0x2b987e77fb2b2c7e
       else
        if i < 67 then
         0xa08d5a9c8c07b575
        else
         0xc2efb447cde8b5b7
      else
       if i < 70 then
        if i < 69 then
         0x13194c2d1530cd15
        else
         0x82e0497c44082fef
       else
        if i < 71 then
         0x9f5d0ea9d00a3de2
        else
         0x79fc91fe8bff5091
     else
      if i < 76 then
       if i < 74 then
        if i < 73 then
         0xcd476521c8472abc
        else
         0x5d968f416f84541e
       else
        if i < 75 then
         0xc2598806eb218005
        else
         0x9b982939087e9798
      else
       if i < 78 then
        if i < 77 then
         0xe631894643d7eba3
        else
         0x9bcf764aa4f04e06
       else
        if i < 79 then
         0xf18f62ca8457e970
        else
         0xe8d4a421ac927d39
    else
     if i < 88 then
      if i < 84 then
       if i < 82 then
        if i < 81 then
         0xea1790c278c88ab0
        else
         0xa3693405b54baaab
       else
        if i < 83 then
         0xf3a743a5cc68eb2d
        else
         0xd45c0a6b50a36289
      else
       if i < 86 then
        if i < 85 then
         0x93b114f405b1164b
        else
         0x361bffb03e368785
       else
        if i < 87 then
         0x6e7fca6558911eb4
        else
         0xfbcbfbcdfe697c1d
     else
      if i < 92 then
       if i < 90 then
        if i < 89 then
         0xdde79a18f5493428
        else
         0x2f1bac51b1191146
       else
        if i < 91 then
         0x784459c02d3abb62
        else
         0x32dc75d7ebc45a3f
      else
       if i < 94 then
        if i < 93 then
         0x1931e76920bc8011
        else
         0xbafcc5bb22fc2412
       else
        if i < 95 then
         0x91d2b2a4c8fc88c4
        else
         0x8703c2e95813fd80
   else
    if i < 112 then
     if i < 104 then
      if i < 100 then
       if i < 98 then
        if i < 97 then
         0x1bab77ef6471bf41
        else
         0x71a4c8f3445146a9
       else
        if i < 99 then
         0xa71274da001d9d9c
        else
         0x6a007e9b1f540558
      else
       if i < 102 then
        if i < 101 then
         0x5e8713051131b1b5
        else
         0x43a5be2c054e02e8
       else
        if i < 103 then
         0x23f3c5bc0aad315d
        else
         0xbd389eca2e61c2f1
     else
      if i < 108 then
       if i < 106 then
        if i < 105 then
         0xd5e8086482fc0596
        else
         0x337e76967db1143e
       else
        if i < 107 then
         0xc5db05b3c8782bff
        else
         0x7ea451ebcfcae1a3
      else
       if i < 110 then
        if i < 109 then
         0x741e8ae1873d05d9
        else
         0x913cff58904873ec
       else
        if i < 111 then
         0xb1edd11d028e87cf
        else
         0x2cd4d03212e7887a
    else
     if i < 120 then
      if i < 116 then
       if i < 114 then
        if i < 113 then
         0x268b9296d5f536ea
        else
         0x8b1f2a36ebfed16c
       else
        if i < 115 then
         0xa2b1c2e3569d9f18
        else
         0x0bf39892ddf99713
      else
       if i < 118 then
        if i < 117 then
         0x9f3e8e4be0a677ba
        else
         0xb6558dee3c084656
       else
        if i < 119 then
         0x60f464ac0fad1b39
        else
         0x05afd15a1f86a07f
     else
      if i < 124 then
       if i < 122 then
        if i < 121 then
         0x4d7f9a3216adc051
        else
         0xe11681d90dcbde15
       else
        if i < 123 then
         0x4ec32af78c40454e
        else
         0x9cd6bd083d36d5bb
      else
       if i < 126 then
        if i < 125 then
         0xbbe87ae5e57fc84d
        else
         0x26b55b6288ee603e
       else
        if i < 127 then
         0x946b0b0a8cc8192b
        else
         0xffffffffffffffff

/-! ### Pure reasoning with the `@[simp]` lemmas (no compiler involved) -/

example : rodataGetU8 tblU8 2 = 255 := by
  rw [rodataGetU8_of_lt tblU8 2 (by decide)]
  rfl
example : rodataGetU8 tblU8 5 = 0 := rodataGetU8_of_ge tblU8 5 (by decide)
example : rodataGetU16 tblU16 3 = 0xBEEF := rfl
example : rodataGetU32 tblU32 0 = 0xDEADBEEF := rfl
example : rodataGetU64 tblU64 1 = 0xFFFFFFFFFFFFFFFF := rfl
example (i : UInt64) : rodataGetU64 tblEmpty i = 0 := rodataGetU64_empty i
example (i : UInt64) (h : 3 ≤ i.toNat) : rodataGetU64 tblU64 i = 0 :=
  rodataGetU64_of_ge tblU64 i h
example : rodataGetU64 tblU64 3 = 0 := rfl
example : rodataGetU64 tblU64 0xFFFFFFFFFFFFFFFF = 0 := rfl
example (i : UInt64) : rodataGetU64 zeta128 (i &&& 127) = zeta128[(i &&& 127).toNat]'(by
    have hle : (i &&& 127).toNat ≤ (127 : UInt64).toNat := by
      rw [UInt64.toNat_and]
      exact Nat.and_le_right
    have h127 : (127 : UInt64).toNat = 127 := rfl
    have hsz : zeta128.size = 128 := rfl
    omega) :=
  rodataGetU64_mask zeta128 i 127
    (Nat.lt_of_lt_of_eq (by decide : (127 : UInt64).toNat < 128) (rfl : 128 = zeta128.size))

/-! ### Kernel-checked exactness of the lowered lookup

The pool images below are exactly the bytes `Lower` interns (checked against the certified
programs in the build-time checks). `RodataDecodes` is closed and decided by the kernel, and
`rodataGetU64_lowering_exact` then gives, for EVERY index, that the lowered
`brCmpImm .uge idx n` / `.rodataLoad` diamond computes the pure primitive. -/

section Exactness
open LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
  LeanSVM.Compiler.RodataProofs

def tblU64Image : ByteArray := rodataSerialize .b8 (tblU64.toList.map UInt64.toNat)
def zeta128Image : ByteArray := rodataSerialize .b8 (zeta128.toList.map UInt64.toNat)
def tblU8Image : ByteArray := rodataSerialize .b1 (tblU8.data.toList.map UInt8.toNat)

theorem tblU64_decodes : RodataDecodes tblU64Image .b8 0 tblU64.toList := by
  decide +kernel

theorem zeta128_decodes : RodataDecodes zeta128Image .b8 0 zeta128.toList := by
  decide +kernel

theorem tblU8_decodes :
    RodataDecodes tblU8Image .b1 0 (tblU8.data.toList.map UInt8.toUInt64) := by
  decide +kernel

theorem zeta128_size_le : zeta128.size ≤ rodataMaxElems := by
  rw [show zeta128.size = 128 from rfl]
  unfold rodataMaxElems
  omega

theorem tblU64_lookup_exact (idx : UInt64) :
    (if CmpOp.evalU64 .uge idx (signExt32 (Int32.ofNat tblU64.size)) then 0
      else rodataLoadVal tblU64Image .b8 0 tblU64.size idx) = rodataGetU64 tblU64 idx :=
  rodataGetU64_lowering_exact tblU64Image 0 tblU64 (by decide) tblU64_decodes idx

theorem zeta128_lookup_exact (idx : UInt64) :
    (if CmpOp.evalU64 .uge idx (signExt32 (Int32.ofNat zeta128.size)) then 0
      else rodataLoadVal zeta128Image .b8 0 zeta128.size idx) = rodataGetU64 zeta128 idx :=
  rodataGetU64_lowering_exact zeta128Image 0 zeta128 zeta128_size_le zeta128_decodes idx

/-- Without the guard, a masked index is still exact: this is the code left after `VRange`
    deletes the bounds check for `idx &&& 127`. -/
theorem zeta128_masked_unguarded_exact (idx : UInt64) :
    rodataLoadVal zeta128Image .b8 0 zeta128.size (idx &&& 127) =
      rodataGetU64 zeta128 (idx &&& 127) :=
  rodataLoadVal_eq_getU64 zeta128Image 0 zeta128 zeta128_decodes (idx &&& 127)

theorem tblU8_lookup_exact (idx : UInt64) :
    rodataLoadVal tblU8Image .b1 0 tblU8.size idx = (rodataGetU8 tblU8 idx).toUInt64 :=
  rodataLoadVal_eq_getU8 tblU8Image 0 tblU8 tblU8_decodes idx

end Exactness

/-! ### Positive entrypoints

The looked-up value is returned as the error code `value ^^^ retKey` (never `0`, which the entry
convention reserves for success). -/

def retKey : UInt64 := 0x5A5A5A5A5A5A5A5A

def getU8Entry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail ((rodataGetU8 tblU8 i).toUInt64 ^^^ retKey)

def getU16Entry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail ((rodataGetU16 tblU16 i).toUInt64 ^^^ retKey)

def getU32Entry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail ((rodataGetU32 tblU32 i).toUInt64 ^^^ retKey)

def getU64Entry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 tblU64 i ^^^ retKey)

def getAliasEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 tblAlias i ^^^ retKey)

def getEmptyEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 tblEmpty i ^^^ retKey)

def getOneEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 tblOne i ^^^ retKey)

/-- Masked index: `VRange` proves `idx < 128` and the bounds check disappears. -/
def zetaMaskedEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 zeta128 (i &&& 127) ^^^ retKey)

/-- Unmasked index: the bounds check must stay. -/
def zetaRawEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 zeta128 i ^^^ retKey)

/-- A mask wider than the table (`[0, 255]` vs 128 entries): the bounds check must stay. -/
def zetaWideMaskEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 zeta128 (i &&& 255) ^^^ retKey)

/-- The branch-tree baseline of the issue. -/
def zetaTreeEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (zeta128Tree (i &&& 127) ^^^ retKey)

/-- Two tables of different widths plus two lookups of the same table in one program. -/
def mixedEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  let j ← loadU64 input 8
  let a := (rodataGetU8 tblU8 i).toUInt64
  let b := (rodataGetU16 tblU16 j).toUInt64
  let c := (rodataGetU32 tblU32 (i + j)).toUInt64
  let d := rodataGetU64 tblU64 j
  let e := rodataGetU64 tblU64 i
  SolanaM.fail ((a + (b <<< 8) + (c <<< 24) + (d ^^^ e)) ^^^ retKey)

/-- Alignment: a 3-byte `sysLog` string is interned first, so the `UInt64` table needs padding. -/
def oddLogU64Entry (input : Ptr) : SolanaM Unit := do
  log "abc"
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 tblU64 i ^^^ retKey)

/-- Alignment for 2- and 4-byte elements after a 1-byte string. -/
def oddLogU16U32Entry (input : Ptr) : SolanaM Unit := do
  log "x"
  let i ← loadU64 input 0
  let a := (rodataGetU16 tblU16 i).toUInt64
  log "yz!"
  let b := (rodataGetU32 tblU32 i).toUInt64
  SolanaM.fail ((a + (b <<< 16)) ^^^ retKey)

/-- Mutable stores (input buffer and stack) between two lookups of the same element. -/
def storeBetweenEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  let a := rodataGetU64 tblU64 (i &&& 1)
  storeU64 input 8 (a + 5)
  let buf ← stackAlloc 16
  storeU64 buf 0 0xDEAD
  let b := rodataGetU64 tblU64 (i &&& 1)
  let c ← loadU64 input 8
  let d ← loadU64 buf 0
  SolanaM.fail (((a ^^^ (b + 3)) + c + d) ^^^ retKey)

/-! ### Adversarial entrypoints: every one must be rejected (fail closed) -/

def dynTbl (x : UInt64) : Array UInt64 := #[x, 1, 2]
def pushTbl : Array UInt64 := (#[1, 2] : Array UInt64).push 3
def arithTbl : Array UInt64 := #[1, 1 + 1]
def replTbl : Array UInt64 := Array.replicate 4 7
def mapTbl : Array UInt64 := tblU64.map (· + 1)
opaque opaqueTbl : Array UInt64
def wideElemTbl : Array UInt16 := #[1, 70000]

def rejDynEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 (dynTbl i) 1 ^^^ retKey)

def rejPushEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 pushTbl i ^^^ retKey)

def rejArithEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 arithTbl i ^^^ retKey)

def rejReplEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 replTbl i ^^^ retKey)

def rejMapEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 mapTbl i ^^^ retKey)

def rejOpaqueEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 opaqueTbl i ^^^ retKey)

def rejInlineEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 #[1, 2, 3] i ^^^ retKey)

def rejSelectEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail (rodataGetU64 (if i == 0 then tblU64 else tblOne) i ^^^ retKey)

def rejWideElemEntry (input : Ptr) : SolanaM Unit := do
  let i ← loadU64 input 0
  SolanaM.fail ((rodataGetU16 wideElemTbl i).toUInt64 ^^^ retKey)

/-! ### Build-time checks -/

section Checks
open Lean Elab Command LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
  LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
  LeanSVM.Compiler.OptimizeProofs LeanSVM.SBPF

private def inputBase : UInt64 := 0x400000000

private def inputMem (inBuf : ByteArray) : UInt64 → UInt8 := fun a =>
  if inputBase ≤ a && a.toNat < inputBase.toNat + inBuf.size then
    inBuf.get! (a.toNat - inputBase.toNat)
  else 0

/-- Flat memory that additionally mirrors the `.rodata` pool at VA `8` (the ELF `PF_R` image). -/
private def machMem (ro inBuf : ByteArray) : UInt64 → UInt8 := fun a =>
  if 8 ≤ a.toNat && a.toNat < 8 + ro.size then ro.get! (a.toNat - 8) else inputMem inBuf a

private def u64le (x : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (x >>> (8 * i).toUInt64).toUInt8

private def mkInput (a b : UInt64) : ByteArray := ByteArray.mk (u64le a ++ u64le b).toArray

private def leanRc (fn : Ptr → SolanaM Unit) (inBuf : ByteArray) : UInt64 :=
  (SolanaM.runEntry (fn inputBase) { SvmState.empty with mem := inputMem inBuf }).1

private def irRcOf (prog : Program) (inBuf : ByteArray) : Option UInt64 :=
  let s0 : SvmState := { SvmState.empty with mem := inputMem inBuf }
  match evalIRProg prog solanaSyscallSem 100000 inputBase (inputMem inBuf) 0x200001000 8 s0.toMeta with
  | .halted rv _ _ => some rv
  | .stuck => none

/-- sBPF machine model (`execProg`: PC-indexed execution of the certified instruction stream, for
    programs without calls / syscalls) started on `mem` with `.rodata` based at VA `8`. -/
private def machRc (res : CertifiedCompileResult) (mem : UInt64 → UInt8) : Option UInt64 :=
  let regs : Reg → UInt64 := fun r =>
    if r == Reg.r1 then inputBase else if r == Reg.r10 then 0x200001000 else 0
  let st := execProg res.insns 100000 0 { regs, mem, rodataBase := 8 }
  some (st.regs Reg.r0)

private def idxGrid : List UInt64 :=
  [0, 1, 2, 3, 4, 5, 6, 63, 64, 126, 127, 128, 129, 255, 256, 0x7FFFFFFF, 0x80000000,
   0xFFFFFFFF, 0x100000000, 0x100000001, 0x2000000000000000, 0x8000000000000000,
   0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF]

private def grid : List ByteArray :=
  idxGrid.map (fun i => mkInput i (i ^^^ 3)) ++ [mkInput 2 1, mkInput 1 4, mkInput 4 0, mkInput 0 2]

private def mentions (msg frag : String) : Bool := frag.isEmpty || (msg.splitOn frag).length > 1

private def countStmts (prog : Program) (p : Stmt → Bool) : Nat :=
  (prog.entry :: prog.helpers.toList).foldl (fun acc f =>
    f.blocks.foldl (fun acc2 blk => acc2 + (blk.stmts.filter p).size) acc) 0

private def isRodataLoad : Stmt → Bool
  | .rodataLoad .. => true
  | _ => false

/-- Number of `idx ≥ n` bounds branches left in the program. -/
private def countBoundsBranches (prog : Program) (n : Nat) : Nat :=
  (prog.entry :: prog.helpers.toList).foldl (fun acc f =>
    f.blocks.foldl (fun acc2 blk =>
      match blk.term with
      | .brCmpImm .uge _ imm _ _ _ _ => if imm == Int32.ofNat n then acc2 + 1 else acc2
      | .brCmpImm .ult _ imm _ _ _ _ => if imm == Int32.ofNat n then acc2 + 1 else acc2
      | _ => acc2) acc) 0

/-- Does the instruction stream contain `lsh64 r, 3` / `lddw .rodata` / `add64` / `ldxdw` in a
    row (the exact in-bounds lookup of the issue)? -/
private def hasU64LookupSeq : List Insn → Bool
  | .alu64Imm .lsh a 3 :: .lddwRodata b _ :: .alu64Reg .add c d :: .ldx .b8 e g 0 :: _ =>
    a == c && b == d && e == c && g == c
  | _ :: rest => hasU64LookupSeq rest
  | [] => false

private def hasBoundsJump (insns : List Insn) (n : Nat) : Bool :=
  insns.any fun i =>
    match i with
    | .jccImm .ge _ imm _ => imm == Int32.ofNat n
    | .jccImm .lt _ imm _ => imm == Int32.ofNat n
    | _ => false

private def certify (env : Environment) (nm : Name) : CommandElabM CertifiedCompileResult := do
  match compileEntrypointCertified env nm with
  | .ok res => pure res
  | .error e => throwError s!"lean-svm#47 REGRESSION: `{nm}` must certify, got: {e}"

/-- Certify `nm` and require exact agreement of the pure model, `evalIRProg` (raw AND optimized
    program) and, when `mach` is set, the sBPF machine model on a pool-mirroring memory. -/
private def expectExact (env : Environment) (nm : Name) (fn : Ptr → SolanaM Unit)
    (mach : Bool := true) : CommandElabM CertifiedCompileResult := do
  let res ← certify env nm
  unless res.lowerValid && res.optValid && res.refinementValid do
    throwError s!"lean-svm#47 REGRESSION: `{nm}` is missing a certificate"
  unless checkRodataCert res.optProg res.rawProg.rodataTables do
    throwError s!"lean-svm#47 REGRESSION: `{nm}` has an unbound `.rodataLoad`"
  for inBuf in grid do
    let want := leanRc fn inBuf
    for (what, prog) in [("raw", res.rawProg), ("optimized", res.optProg)] do
      match irRcOf prog inBuf with
      | some got =>
        unless got == want do
          throwError s!"lean-svm#47 REGRESSION: `{nm}` {what} IR returned {got}, SolanaM.runEntry {want}"
      | none => throwError s!"lean-svm#47 REGRESSION: `{nm}` {what} IR got stuck (want {want})"
    if mach then
      match machRc res (machMem res.optProg.rodata inBuf) with
      | some got =>
        unless got == want do
          throwError s!"lean-svm#47 REGRESSION: `{nm}` sBPF model returned {got}, SolanaM.runEntry {want}"
      | none => throwError s!"lean-svm#47 REGRESSION: `{nm}` sBPF model did not halt (want {want})"
  pure res

/-- The entrypoint must be rejected (optionally with an error mentioning `frag`), and never
    reach the certified pipeline. -/
private def expectReject (env : Environment) (nm : Name) (frag : String := "") :
    CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .ok _ => throwError s!"lean-svm#47 REGRESSION: `{nm}` passed --certify but must be rejected"
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#47 REGRESSION: `{nm}` rejected for an unexpected reason (want `{frag}`): {e}"
  match compileEntrypoint env nm with
  | .ok _ => throwError s!"lean-svm#47 REGRESSION: `{nm}` compiled uncertified but must be rejected"
  | .error _ => pure ()

/-- Hand-written IR: mutable stores aimed at the table (same address, same vreg, same
    `(base, off, width)` key as a forwardable load) followed by `.rodataLoad`s. -/
private def aliasPool : ByteArray := ByteArray.mk (u64le 0x1111111111111111 ++ u64le 0x2222222222222222).toArray

private def aliasFunc : Func :=
  { name := "i47_alias"
    labelPrefix := "i47alias"
    params := #[0]
    blocks :=
      #[{ id := 0
          params := #[]
          stmts :=
            #[.constRodata 1 0,
              .constImm 2 0xDEADBEEF,
              .store .b8 1 0 2,
              .load .b8 3 1 0,
              .constImm 4 0,
              .rodataLoad .b8 5 4 0 2,
              .constImm 6 1,
              .store .b8 6 0 2,
              .rodataLoad .b8 7 6 0 2,
              .store .b8 4 0 2,
              .rodataLoad .b8 8 4 0 2,
              .binOp .xor64 9 3 5,
              .binOp .add64 10 9 7,
              .binOp .add64 11 10 8]
          term := .ret 11 }] }

private def aliasProg : Program :=
  { entry := aliasFunc, helpers := #[], rodata := aliasPool
    rodataTables := #[{ roOff := 0, byteLen := 16, align := 8 }] }

/-- Hand-written IR with more simultaneously live values than registers: the register allocator
    must spill, so `.rodataLoad` runs with spilled destinations, spilled and rematerialized-immediate
    indices, and its `r5` scratch path. -/
private def spillPool : ByteArray :=
  ByteArray.mk ((List.range 16).flatMap fun i => u64le (0x0101010101010101 * (i.toUInt64 + 1))).toArray

private def spillFunc : Func :=
  { name := "i47_spill"
    labelPrefix := "i47spill"
    params := #[0]
    blocks :=
      #[{ id := 0
          params := #[]
          stmts :=
            #[.binImm .and64 1 0 15,
              .rodataLoad .b8 30 1 0 16,
              .constImm 31 3,
              .rodataLoad .b8 32 31 0 16,
              .binImm .add64 10 0 1, .binImm .add64 11 0 2, .binImm .add64 12 0 3,
              .binImm .add64 13 0 4, .binImm .add64 14 0 5, .binImm .add64 15 0 6,
              .binImm .add64 16 0 7, .binImm .add64 17 0 8, .binImm .add64 18 0 9,
              .binImm .add64 19 0 10, .binImm .add64 20 0 11, .binImm .add64 21 0 12,
              .binImm .and64 33 10 7,
              .rodataLoad .b1 34 33 0 128,
              .rodataLoad .b2 35 33 0 64,
              .rodataLoad .b4 36 33 0 32,
              .binOp .add64 40 10 11, .binOp .add64 41 40 12, .binOp .add64 42 41 13,
              .binOp .add64 43 42 14, .binOp .add64 44 43 15, .binOp .add64 45 44 16,
              .binOp .add64 46 45 17, .binOp .add64 47 46 18, .binOp .add64 48 47 19,
              .binOp .add64 49 48 20, .binOp .add64 50 49 21, .binOp .add64 51 50 34,
              .binOp .add64 52 51 35, .binOp .add64 53 52 36, .binOp .add64 54 53 1,
              .binOp .add64 55 54 33, .binOp .add64 56 55 30, .binOp .add64 57 56 32]
          term := .ret 57 }] }

private def spillProg : Program :=
  { entry := spillFunc, helpers := #[], rodata := spillPool
    rodataTables := #[{ roOff := 0, byteLen := 128, align := 8 }, { roOff := 0, byteLen := 128, align := 1 },
      { roOff := 0, byteLen := 128, align := 2 }, { roOff := 0, byteLen := 128, align := 4 }] }

private def aliasWant : UInt64 :=
  (0xDEADBEEF ^^^ 0x1111111111111111) + 0x2222222222222222 + 0x1111111111111111

run_cmd do
  let env ← getEnv
  -- 1. All four widths, aliases, a 1-entry table: exact on the whole grid (incl. `n-1`, `n`, max).
  for (nm, fn) in [(``getU8Entry, getU8Entry), (``getU16Entry, getU16Entry),
      (``getU32Entry, getU32Entry), (``getU64Entry, getU64Entry), (``getAliasEntry, getAliasEntry),
      (``getOneEntry, getOneEntry), (``mixedEntry, mixedEntry),
      (``zetaWideMaskEntry, zetaWideMaskEntry)] do
    let res ← expectExact env nm fn
    unless countStmts res.optProg isRodataLoad ≥ 1 do
      throwError s!"lean-svm#47 REGRESSION: `{nm}` lost its `.rodataLoad`"
  let resU64 ← certify env ``getU64Entry
  unless resU64.optProg.rodata.data == tblU64Image.data do
    throwError "lean-svm#47 REGRESSION: interned `tblU64` image differs from `tblU64Image`"
  let resU8 ← certify env ``getU8Entry
  unless resU8.optProg.rodata.data == tblU8Image.data do
    throwError "lean-svm#47 REGRESSION: interned `tblU8` image differs from `tblU8Image`"
  -- Boundary semantics, straight from the pure model: `idx = n - 1` hits, `idx = n` is `0`.
  unless leanRc getU64Entry (mkInput 2 0) == 0x0123456789ABCDEF ^^^ retKey do
    throwError "lean-svm#47 REGRESSION: `idx = n - 1` must return the last element"
  unless leanRc getU64Entry (mkInput 3 0) == retKey do
    throwError "lean-svm#47 REGRESSION: `idx = n` must return 0"
  unless leanRc getU64Entry (mkInput 0xFFFFFFFFFFFFFFFF 0) == retKey do
    throwError "lean-svm#47 REGRESSION: `idx = UInt64.max` must return 0"
  unless leanRc getU64Entry (mkInput 1 0) == 0xFFFFFFFFFFFFFFFF ^^^ retKey do
    throwError "lean-svm#47 REGRESSION: `idx = 1` must return the all-ones element"
  -- 2. Empty table: constant `0`, nothing interned, no `.rodataLoad`.
  let resE ← expectExact env ``getEmptyEntry getEmptyEntry
  unless resE.rodataBytes == 0 && countStmts resE.rawProg isRodataLoad == 0 &&
      resE.rawProg.rodataTables.isEmpty do
    throwError "lean-svm#47 REGRESSION: an empty table must lower to the constant 0"
  -- 3. 128-entry table, masked index: bounds check folded by `VRange`, 4-insn lookup.
  let resM ← expectExact env ``zetaMaskedEntry zetaMaskedEntry
  unless countBoundsBranches resM.rawProg 128 == 1 do
    throwError "lean-svm#47 REGRESSION: lowering must emit the explicit `idx ≥ 128` branch"
  unless countBoundsBranches resM.optProg 128 == 0 && !hasBoundsJump resM.insns.toList 128 do
    throwError "lean-svm#47 REGRESSION: `VRange` did not fold the bounds check for `idx &&& 127`"
  unless hasU64LookupSeq resM.insns.toList do
    throwError "lean-svm#47 REGRESSION: masked lookup is not `lsh64, lddw, add64, ldxdw`"
  unless resM.optProg.rodata.data == zeta128Image.data do
    throwError "lean-svm#47 REGRESSION: interned 128-entry image differs from `zeta128Image`"
  unless resM.rodataBytes == 1024 &&
      resM.rawProg.rodataTables == #[{ roOff := 0, byteLen := 1024, align := 8 }] do
    throwError "lean-svm#47 REGRESSION: wrong 128-entry table certificate"
  -- Unmasked / too-wide mask: the check must survive optimization.
  let resR ← expectExact env ``zetaRawEntry zetaRawEntry
  unless countBoundsBranches resR.optProg 128 == 1 && hasBoundsJump resR.insns.toList 128 do
    throwError "lean-svm#47 REGRESSION: unmasked lookup lost its bounds check"
  let resW ← certify env ``zetaWideMaskEntry
  unless countBoundsBranches resW.optProg 128 == 1 && hasBoundsJump resW.insns.toList 128 do
    throwError "lean-svm#47 REGRESSION: `idx &&& 255` must keep the 128-entry bounds check"
  -- Size against the branch tree of the issue.
  let resT ← expectExact env ``zetaTreeEntry zetaTreeEntry (mach := false)
  unless resM.insnCount * 10 ≤ resT.insnCount && resM.textBytes * 10 ≤ resT.textBytes do
    throwError s!"lean-svm#47 REGRESSION: LUT {resM.insnCount} insns vs tree {resT.insnCount}"
  logInfo (m!"[lean-svm#47] 128-entry UInt64 LUT, whole program: branch tree = {resT.insnCount} insns" ++
    m!" / {resT.textBytes} B .text, .rodata LUT = {resM.insnCount} insns / {resM.textBytes} B .text" ++
    m!" + {resM.rodataBytes} B .rodata (unmasked index: {resR.insnCount} insns)")
  -- 4. Alignment padding after odd-length `sysLog` strings.
  let resO ← expectExact env ``oddLogU64Entry oddLogU64Entry (mach := false)
  match resO.rawProg.rodataTables.toList with
  | [t] =>
    unless t.roOff == 8 && t.align == 8 && t.byteLen == 24 && resO.rodataBytes == 32 do
      throwError s!"lean-svm#47 REGRESSION: bad padded table {repr t} in a {resO.rodataBytes}-byte pool"
    unless (resO.optProg.rodata.extract 3 8).data.all (· == 0) do
      throwError "lean-svm#47 REGRESSION: alignment padding must be zero"
  | ts => throwError s!"lean-svm#47 REGRESSION: expected one table, got {repr ts}"
  let resO2 ← expectExact env ``oddLogU16U32Entry oddLogU16U32Entry (mach := false)
  unless resO2.rawProg.rodataTables.all (fun t => t.roOff.toNat % t.align == 0) &&
      resO2.rawProg.rodataTables.size == 2 do
    throwError s!"lean-svm#47 REGRESSION: misaligned tables {repr resO2.rawProg.rodataTables}"
  -- 5. Mutable stores between lookups do not disturb them.
  let resS ← expectExact env ``storeBetweenEntry storeBetweenEntry
  unless countStmts resS.optProg isRodataLoad ≥ 1 do
    throwError "lean-svm#47 REGRESSION: `.rodataLoad` vanished next to mutable stores"
  -- 6. Non-literal tables are rejected before any IR exists.
  for nm in [``rejDynEntry, ``rejPushEntry, ``rejReplEntry, ``rejMapEntry, ``rejInlineEntry,
      ``rejSelectEntry] do
    expectReject env nm
  expectReject env ``rejArithEntry "numeric literal"
  expectReject env ``rejOpaqueEntry "not a plain definition"
  expectReject env ``rejWideElemEntry "in-range"
  for (sz, nm, ok) in [(MemSize.b8, ``tblU64, true), (MemSize.b8, ``tblAlias, true),
      (MemSize.b8, ``zeta128, true), (MemSize.b1, ``tblU8, true), (MemSize.b2, ``tblU16, true),
      (MemSize.b4, ``tblU32, true), (MemSize.b8, ``tblEmpty, true), (MemSize.b4, ``tblU64, false),
      (MemSize.b8, ``tblU8, false), (MemSize.b8, ``pushTbl, false), (MemSize.b8, ``arithTbl, false),
      (MemSize.b8, ``replTbl, false), (MemSize.b8, ``mapTbl, false), (MemSize.b8, ``dynTbl, false),
      (MemSize.b8, ``opaqueTbl, false), (MemSize.b2, ``wideElemTbl, false)] do
    unless (rodataResolveTable env sz 8 nm).toOption.isSome == ok do
      throwError s!"lean-svm#47 REGRESSION: literal extraction of `{nm}` should be ok={ok}"
  match rodataResolveTable env .b8 8 ``zeta128 with
  | .ok xs =>
    unless xs.length == 128 && (rodataSerialize .b8 xs).size == 1024 &&
        xs.toArray.map UInt64.ofNat == zeta128 do
      throwError "lean-svm#47 REGRESSION: 128-entry literal was not extracted exactly"
  | .error e => throwError s!"lean-svm#47 REGRESSION: {e}"
  -- 7. Pool interning: zero padding, alignment-aware dedup, size rejection.
  let (p1, _) := ({} : RodataPool).internBytes "x".toUTF8
  let (p2, sOff) := p1.internBytes "ab".toUTF8
  match p2.internTable "ab".toUTF8 2, p2.internTable "ab".toUTF8 1 with
  | .ok (p3, tOff), .ok (_, bOff) =>
    unless sOff == 1 && bOff == 1 && tOff == 4 && p3.bytes.size == 6 && p3.bytes.get! 3 == 0 do
      throwError s!"lean-svm#47 REGRESSION: dedup must respect alignment (got {tOff}, {bOff})"
    match p3.internTable "ab".toUTF8 2 with
    | .ok (p4, tOff2) =>
      unless tOff2 == 4 && p4.bytes.size == 6 do
        throwError "lean-svm#47 REGRESSION: an aligned equal table must be reused"
    | .error e => throwError s!"lean-svm#47 REGRESSION: {e}"
  | _, _ => throwError "lean-svm#47 REGRESSION: internTable failed on a tiny pool"
  if (p2.internTable "ab".toUTF8 0).toOption.isSome then
    throwError "lean-svm#47 REGRESSION: alignment 0 must be rejected"
  -- 8. Certificate checker: unbound, misaligned, out-of-pool and oversized tables are rejected.
  unless checkRodataCert aliasProg aliasProg.rodataTables do
    throwError "lean-svm#47 REGRESSION: the hand-written certificate must be accepted"
  for bad in [#[], #[{ roOff := 0, byteLen := 8, align := 8 }],
      #[{ roOff := 0, byteLen := 16, align := 4 }],
      #[({ roOff := 0, byteLen := 16, align := 8 } : RodataTable), { roOff := 4, byteLen := 8, align := 8 }],
      #[({ roOff := 0, byteLen := 16, align := 8 } : RodataTable), { roOff := 8, byteLen := 16, align := 8 }],
      #[({ roOff := 0, byteLen := 16, align := 8 } : RodataTable), { roOff := 0, byteLen := 0, align := 8 }],
      #[({ roOff := 0, byteLen := 16, align := 8 } : RodataTable), { roOff := 0, byteLen := 9, align := 3 }]] do
    if checkRodataCert aliasProg bad then
      throwError s!"lean-svm#47 REGRESSION: certificate {repr bad} must be rejected"
  let hugeN : Program := { aliasProg with entry := { aliasFunc with blocks :=
    #[{ id := 0, stmts := #[.constImm 4 0, .rodataLoad .b1 5 4 0 2147483648], term := .ret 5 }] } }
  if checkRodataCert hugeN #[{ roOff := 0, byteLen := 2147483648, align := 1 }] then
    throwError "lean-svm#47 REGRESSION: `n > 2^31 - 1` must be rejected"
  -- 9. Store-to-same-address / same-vreg alias attempts never reach `.rodataLoad`,
  --    before and after the certified optimizer (store-to-load forwarding, CSE, DCE).
  let (aliasOpt, aliasCert) := optimizeProgramWithCert aliasProg
  unless validateOptProgram aliasProg aliasOpt aliasCert do
    throwError "lean-svm#47 REGRESSION: optimizer certificate rejected on the alias witness"
  unless countStmts aliasOpt isRodataLoad == 3 do
    throwError "lean-svm#47 REGRESSION: optimizer rewrote a `.rodataLoad`"
  for (what, prog) in [("raw", aliasProg), ("optimized", aliasOpt)] do
    match irRcOf prog (mkInput 0 0) with
    | some got =>
      unless got == aliasWant do
        throwError s!"lean-svm#47 REGRESSION: alias witness ({what}) returned {got}, want {aliasWant}"
    | none => throwError s!"lean-svm#47 REGRESSION: alias witness ({what}) got stuck"
  -- 10. Spilled destinations / indices: the `r5`-scratch codegen path is validated by the
  --     translation validator and agrees with `evalIRProg` on a pool-mirroring machine memory.
  unless checkRodataCert spillProg spillProg.rodataTables do
    throwError "lean-svm#47 REGRESSION: spill witness certificate rejected"
  let spillCert := buildFuncCert spillFunc
  let spillAlloc := spillCert.alloc
  match validateProgramCFG spillProg, validateFuncAlloc spillFunc spillAlloc with
  | .ok (), .ok () => pure ()
  | _, _ => throwError "lean-svm#47 REGRESSION: spill witness failed CFG / allocation validation"
  unless validateProgramRefinementAuto spillProg do
    throwError "lean-svm#47 REGRESSION: spill witness failed whole-program refinement validation"
  let roDsts : List VReg := [30, 32, 34, 35, 36]
  unless spillAlloc.spillCount > 0 && roDsts.all (isNonRegLoc spillAlloc) &&
      spillAlloc.usesScratch do
    throwError (s!"lean-svm#47 REGRESSION: spill witness no longer spills a `.rodataLoad` destination" ++
      s!" (spills={spillAlloc.spillCount}, locs={roDsts.map (fun d => repr (getLoc spillAlloc d))})")
  let spillInsns := generateFuncCodeWithAlloc spillFunc spillAlloc
  match validateSbpfProgram spillFunc.name spillInsns spillPool.size with
  | .ok () => pure ()
  | .error e => throwError s!"lean-svm#47 REGRESSION: spill witness sBPF validation: {e}"
  for x in [0, 1, 5, 15, 16, 0xFFFF, 0x123456789ABCDEF0, 0xFFFFFFFFFFFFFFFF] do
    let regs : Reg → UInt64 := fun r => if r == Reg.r1 then x else if r == Reg.r10 then 0x200001000 else 0
    let machSt := execProg spillInsns 100000 0 { regs, mem := machMem spillPool (mkInput 0 0), rodataBase := 8 }
    let irRes := evalIRProg spillProg solanaSyscallSem 100000 x (inputMem (mkInput 0 0)) 0x200001000 8
      (SvmState.empty).toMeta
    match irRes with
    | .halted rv _ _ =>
      unless machSt.regs Reg.r0 == rv do
        throwError s!"lean-svm#47 REGRESSION: spill witness x={x}: sBPF model {machSt.regs Reg.r0}, IR {rv}"
    | .stuck => throwError s!"lean-svm#47 REGRESSION: spill witness x={x}: IR got stuck"
  -- The image is immutable state, not memory: a different pool changes the result, memory does not.
  match irRcOf { aliasProg with rodata := ByteArray.mk (Array.replicate 16 0) } (mkInput 0 0) with
  | some got =>
    unless got == 0xDEADBEEF do
      throwError s!"lean-svm#47 REGRESSION: `.rodataLoad` must read `Program.rodata` (got {got})"
  | none => throwError "lean-svm#47 REGRESSION: alias witness (zero pool) got stuck"

-- Statement hygiene and axiom audit of everything lean-svm#47 added.
run_cmd liftTermElabM do
  for pfx in ["Examples.Issue47Regression.", "LeanSVM.rodataGet", "LeanSVM.Compiler.RodataProofs.",
      "LeanSVM.Compiler.checkRodataCert_sound",
      "LeanSVM.Compiler.ProgramRefinement.emitStmt_rodataLoad",
      "LeanSVM.Compiler.ProgramRefinement.rodataLoad_mem_eq_of_mirror",
      "LeanSVM.Compiler.ProgramRefinement.loadBytes_congr_bytes",
      "LeanSVM.Compiler.ProgramRefinement.evalIRStmt_refines_emitStmt_spill_rodataLoad",
      "LeanSVM.Compiler.Proofs.compileEntrypointCertified_certifies_rodata"] do
    LeanSVM.Verify.Hygiene.auditNamespace pfx

end Checks

end Examples.Issue47Regression
