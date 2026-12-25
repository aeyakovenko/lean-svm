import LeanSVM.Runtime
set_option autoImplicit false
namespace Scale
open LeanSVM
def s1 : Ptr → SolanaM Unit := fun input => do
  let d ← rawLoadU64 (input + 88)
  if d < 8 then
    SolanaM.fail 2
  else
    rawStoreU64 (input + 96) 1
    pure ()
def b1 : Ptr → SolanaM Unit := fun input => do
  if (← rawLoadU64 (input + 96)) != 0 then
    SolanaM.fail 1
  else
  pure ()
def s2 : Ptr → SolanaM Unit := fun input => do
  let d ← rawLoadU64 (input + 88)
  if d < 16 then
    SolanaM.fail 2
  else
    rawStoreU64 (input + 96) 1
    rawStoreU64 (input + 104) 2
    pure ()
def b2 : Ptr → SolanaM Unit := fun input => do
  if (← rawLoadU64 (input + 96)) != 0 then
    SolanaM.fail 1
  else
  if (← rawLoadU64 (input + 104)) != 1 then
    SolanaM.fail 2
  else
  pure ()
def s4 : Ptr → SolanaM Unit := fun input => do
  let d ← rawLoadU64 (input + 88)
  if d < 32 then
    SolanaM.fail 2
  else
    rawStoreU64 (input + 96) 1
    rawStoreU64 (input + 104) 2
    rawStoreU64 (input + 112) 3
    rawStoreU64 (input + 120) 4
    pure ()
def b4 : Ptr → SolanaM Unit := fun input => do
  if (← rawLoadU64 (input + 96)) != 0 then
    SolanaM.fail 1
  else
  if (← rawLoadU64 (input + 104)) != 1 then
    SolanaM.fail 2
  else
  if (← rawLoadU64 (input + 112)) != 2 then
    SolanaM.fail 3
  else
  if (← rawLoadU64 (input + 120)) != 3 then
    SolanaM.fail 4
  else
  pure ()
def s8 : Ptr → SolanaM Unit := fun input => do
  let d ← rawLoadU64 (input + 88)
  if d < 64 then
    SolanaM.fail 2
  else
    rawStoreU64 (input + 96) 1
    rawStoreU64 (input + 104) 2
    rawStoreU64 (input + 112) 3
    rawStoreU64 (input + 120) 4
    rawStoreU64 (input + 128) 5
    rawStoreU64 (input + 136) 6
    rawStoreU64 (input + 144) 7
    rawStoreU64 (input + 152) 8
    pure ()
def b8 : Ptr → SolanaM Unit := fun input => do
  if (← rawLoadU64 (input + 96)) != 0 then
    SolanaM.fail 1
  else
  if (← rawLoadU64 (input + 104)) != 1 then
    SolanaM.fail 2
  else
  if (← rawLoadU64 (input + 112)) != 2 then
    SolanaM.fail 3
  else
  if (← rawLoadU64 (input + 120)) != 3 then
    SolanaM.fail 4
  else
  if (← rawLoadU64 (input + 128)) != 4 then
    SolanaM.fail 5
  else
  if (← rawLoadU64 (input + 136)) != 5 then
    SolanaM.fail 6
  else
  if (← rawLoadU64 (input + 144)) != 6 then
    SolanaM.fail 7
  else
  if (← rawLoadU64 (input + 152)) != 7 then
    SolanaM.fail 8
  else
  pure ()
def s16 : Ptr → SolanaM Unit := fun input => do
  let d ← rawLoadU64 (input + 88)
  if d < 128 then
    SolanaM.fail 2
  else
    rawStoreU64 (input + 96) 1
    rawStoreU64 (input + 104) 2
    rawStoreU64 (input + 112) 3
    rawStoreU64 (input + 120) 4
    rawStoreU64 (input + 128) 5
    rawStoreU64 (input + 136) 6
    rawStoreU64 (input + 144) 7
    rawStoreU64 (input + 152) 8
    rawStoreU64 (input + 160) 9
    rawStoreU64 (input + 168) 10
    rawStoreU64 (input + 176) 11
    rawStoreU64 (input + 184) 12
    rawStoreU64 (input + 192) 13
    rawStoreU64 (input + 200) 14
    rawStoreU64 (input + 208) 15
    rawStoreU64 (input + 216) 16
    pure ()
def b16 : Ptr → SolanaM Unit := fun input => do
  if (← rawLoadU64 (input + 96)) != 0 then
    SolanaM.fail 1
  else
  if (← rawLoadU64 (input + 104)) != 1 then
    SolanaM.fail 2
  else
  if (← rawLoadU64 (input + 112)) != 2 then
    SolanaM.fail 3
  else
  if (← rawLoadU64 (input + 120)) != 3 then
    SolanaM.fail 4
  else
  if (← rawLoadU64 (input + 128)) != 4 then
    SolanaM.fail 5
  else
  if (← rawLoadU64 (input + 136)) != 5 then
    SolanaM.fail 6
  else
  if (← rawLoadU64 (input + 144)) != 6 then
    SolanaM.fail 7
  else
  if (← rawLoadU64 (input + 152)) != 7 then
    SolanaM.fail 8
  else
  if (← rawLoadU64 (input + 160)) != 8 then
    SolanaM.fail 9
  else
  if (← rawLoadU64 (input + 168)) != 9 then
    SolanaM.fail 10
  else
  if (← rawLoadU64 (input + 176)) != 10 then
    SolanaM.fail 11
  else
  if (← rawLoadU64 (input + 184)) != 11 then
    SolanaM.fail 12
  else
  if (← rawLoadU64 (input + 192)) != 12 then
    SolanaM.fail 13
  else
  if (← rawLoadU64 (input + 200)) != 13 then
    SolanaM.fail 14
  else
  if (← rawLoadU64 (input + 208)) != 14 then
    SolanaM.fail 15
  else
  if (← rawLoadU64 (input + 216)) != 15 then
    SolanaM.fail 16
  else
  pure ()
def s32 : Ptr → SolanaM Unit := fun input => do
  let d ← rawLoadU64 (input + 88)
  if d < 256 then
    SolanaM.fail 2
  else
    rawStoreU64 (input + 96) 1
    rawStoreU64 (input + 104) 2
    rawStoreU64 (input + 112) 3
    rawStoreU64 (input + 120) 4
    rawStoreU64 (input + 128) 5
    rawStoreU64 (input + 136) 6
    rawStoreU64 (input + 144) 7
    rawStoreU64 (input + 152) 8
    rawStoreU64 (input + 160) 9
    rawStoreU64 (input + 168) 10
    rawStoreU64 (input + 176) 11
    rawStoreU64 (input + 184) 12
    rawStoreU64 (input + 192) 13
    rawStoreU64 (input + 200) 14
    rawStoreU64 (input + 208) 15
    rawStoreU64 (input + 216) 16
    rawStoreU64 (input + 224) 17
    rawStoreU64 (input + 232) 18
    rawStoreU64 (input + 240) 19
    rawStoreU64 (input + 248) 20
    rawStoreU64 (input + 256) 21
    rawStoreU64 (input + 264) 22
    rawStoreU64 (input + 272) 23
    rawStoreU64 (input + 280) 24
    rawStoreU64 (input + 288) 25
    rawStoreU64 (input + 296) 26
    rawStoreU64 (input + 304) 27
    rawStoreU64 (input + 312) 28
    rawStoreU64 (input + 320) 29
    rawStoreU64 (input + 328) 30
    rawStoreU64 (input + 336) 31
    rawStoreU64 (input + 344) 32
    pure ()
def b32 : Ptr → SolanaM Unit := fun input => do
  if (← rawLoadU64 (input + 96)) != 0 then
    SolanaM.fail 1
  else
  if (← rawLoadU64 (input + 104)) != 1 then
    SolanaM.fail 2
  else
  if (← rawLoadU64 (input + 112)) != 2 then
    SolanaM.fail 3
  else
  if (← rawLoadU64 (input + 120)) != 3 then
    SolanaM.fail 4
  else
  if (← rawLoadU64 (input + 128)) != 4 then
    SolanaM.fail 5
  else
  if (← rawLoadU64 (input + 136)) != 5 then
    SolanaM.fail 6
  else
  if (← rawLoadU64 (input + 144)) != 6 then
    SolanaM.fail 7
  else
  if (← rawLoadU64 (input + 152)) != 7 then
    SolanaM.fail 8
  else
  if (← rawLoadU64 (input + 160)) != 8 then
    SolanaM.fail 9
  else
  if (← rawLoadU64 (input + 168)) != 9 then
    SolanaM.fail 10
  else
  if (← rawLoadU64 (input + 176)) != 10 then
    SolanaM.fail 11
  else
  if (← rawLoadU64 (input + 184)) != 11 then
    SolanaM.fail 12
  else
  if (← rawLoadU64 (input + 192)) != 12 then
    SolanaM.fail 13
  else
  if (← rawLoadU64 (input + 200)) != 13 then
    SolanaM.fail 14
  else
  if (← rawLoadU64 (input + 208)) != 14 then
    SolanaM.fail 15
  else
  if (← rawLoadU64 (input + 216)) != 15 then
    SolanaM.fail 16
  else
  if (← rawLoadU64 (input + 224)) != 16 then
    SolanaM.fail 17
  else
  if (← rawLoadU64 (input + 232)) != 17 then
    SolanaM.fail 18
  else
  if (← rawLoadU64 (input + 240)) != 18 then
    SolanaM.fail 19
  else
  if (← rawLoadU64 (input + 248)) != 19 then
    SolanaM.fail 20
  else
  if (← rawLoadU64 (input + 256)) != 20 then
    SolanaM.fail 21
  else
  if (← rawLoadU64 (input + 264)) != 21 then
    SolanaM.fail 22
  else
  if (← rawLoadU64 (input + 272)) != 22 then
    SolanaM.fail 23
  else
  if (← rawLoadU64 (input + 280)) != 23 then
    SolanaM.fail 24
  else
  if (← rawLoadU64 (input + 288)) != 24 then
    SolanaM.fail 25
  else
  if (← rawLoadU64 (input + 296)) != 25 then
    SolanaM.fail 26
  else
  if (← rawLoadU64 (input + 304)) != 26 then
    SolanaM.fail 27
  else
  if (← rawLoadU64 (input + 312)) != 27 then
    SolanaM.fail 28
  else
  if (← rawLoadU64 (input + 320)) != 28 then
    SolanaM.fail 29
  else
  if (← rawLoadU64 (input + 328)) != 29 then
    SolanaM.fail 30
  else
  if (← rawLoadU64 (input + 336)) != 30 then
    SolanaM.fail 31
  else
  if (← rawLoadU64 (input + 344)) != 31 then
    SolanaM.fail 32
  else
  pure ()
def b64 : Ptr → SolanaM Unit := fun input => do
  if (← rawLoadU64 (input + 96)) != 0 then
    SolanaM.fail 1
  else
  if (← rawLoadU64 (input + 104)) != 1 then
    SolanaM.fail 2
  else
  if (← rawLoadU64 (input + 112)) != 2 then
    SolanaM.fail 3
  else
  if (← rawLoadU64 (input + 120)) != 3 then
    SolanaM.fail 4
  else
  if (← rawLoadU64 (input + 128)) != 4 then
    SolanaM.fail 5
  else
  if (← rawLoadU64 (input + 136)) != 5 then
    SolanaM.fail 6
  else
  if (← rawLoadU64 (input + 144)) != 6 then
    SolanaM.fail 7
  else
  if (← rawLoadU64 (input + 152)) != 7 then
    SolanaM.fail 8
  else
  if (← rawLoadU64 (input + 160)) != 8 then
    SolanaM.fail 9
  else
  if (← rawLoadU64 (input + 168)) != 9 then
    SolanaM.fail 10
  else
  if (← rawLoadU64 (input + 176)) != 10 then
    SolanaM.fail 11
  else
  if (← rawLoadU64 (input + 184)) != 11 then
    SolanaM.fail 12
  else
  if (← rawLoadU64 (input + 192)) != 12 then
    SolanaM.fail 13
  else
  if (← rawLoadU64 (input + 200)) != 13 then
    SolanaM.fail 14
  else
  if (← rawLoadU64 (input + 208)) != 14 then
    SolanaM.fail 15
  else
  if (← rawLoadU64 (input + 216)) != 15 then
    SolanaM.fail 16
  else
  if (← rawLoadU64 (input + 224)) != 16 then
    SolanaM.fail 17
  else
  if (← rawLoadU64 (input + 232)) != 17 then
    SolanaM.fail 18
  else
  if (← rawLoadU64 (input + 240)) != 18 then
    SolanaM.fail 19
  else
  if (← rawLoadU64 (input + 248)) != 19 then
    SolanaM.fail 20
  else
  if (← rawLoadU64 (input + 256)) != 20 then
    SolanaM.fail 21
  else
  if (← rawLoadU64 (input + 264)) != 21 then
    SolanaM.fail 22
  else
  if (← rawLoadU64 (input + 272)) != 22 then
    SolanaM.fail 23
  else
  if (← rawLoadU64 (input + 280)) != 23 then
    SolanaM.fail 24
  else
  if (← rawLoadU64 (input + 288)) != 24 then
    SolanaM.fail 25
  else
  if (← rawLoadU64 (input + 296)) != 25 then
    SolanaM.fail 26
  else
  if (← rawLoadU64 (input + 304)) != 26 then
    SolanaM.fail 27
  else
  if (← rawLoadU64 (input + 312)) != 27 then
    SolanaM.fail 28
  else
  if (← rawLoadU64 (input + 320)) != 28 then
    SolanaM.fail 29
  else
  if (← rawLoadU64 (input + 328)) != 29 then
    SolanaM.fail 30
  else
  if (← rawLoadU64 (input + 336)) != 30 then
    SolanaM.fail 31
  else
  if (← rawLoadU64 (input + 344)) != 31 then
    SolanaM.fail 32
  else
  if (← rawLoadU64 (input + 352)) != 32 then
    SolanaM.fail 33
  else
  if (← rawLoadU64 (input + 360)) != 33 then
    SolanaM.fail 34
  else
  if (← rawLoadU64 (input + 368)) != 34 then
    SolanaM.fail 35
  else
  if (← rawLoadU64 (input + 376)) != 35 then
    SolanaM.fail 36
  else
  if (← rawLoadU64 (input + 384)) != 36 then
    SolanaM.fail 37
  else
  if (← rawLoadU64 (input + 392)) != 37 then
    SolanaM.fail 38
  else
  if (← rawLoadU64 (input + 400)) != 38 then
    SolanaM.fail 39
  else
  if (← rawLoadU64 (input + 408)) != 39 then
    SolanaM.fail 40
  else
  if (← rawLoadU64 (input + 416)) != 40 then
    SolanaM.fail 41
  else
  if (← rawLoadU64 (input + 424)) != 41 then
    SolanaM.fail 42
  else
  if (← rawLoadU64 (input + 432)) != 42 then
    SolanaM.fail 43
  else
  if (← rawLoadU64 (input + 440)) != 43 then
    SolanaM.fail 44
  else
  if (← rawLoadU64 (input + 448)) != 44 then
    SolanaM.fail 45
  else
  if (← rawLoadU64 (input + 456)) != 45 then
    SolanaM.fail 46
  else
  if (← rawLoadU64 (input + 464)) != 46 then
    SolanaM.fail 47
  else
  if (← rawLoadU64 (input + 472)) != 47 then
    SolanaM.fail 48
  else
  if (← rawLoadU64 (input + 480)) != 48 then
    SolanaM.fail 49
  else
  if (← rawLoadU64 (input + 488)) != 49 then
    SolanaM.fail 50
  else
  if (← rawLoadU64 (input + 496)) != 50 then
    SolanaM.fail 51
  else
  if (← rawLoadU64 (input + 504)) != 51 then
    SolanaM.fail 52
  else
  if (← rawLoadU64 (input + 512)) != 52 then
    SolanaM.fail 53
  else
  if (← rawLoadU64 (input + 520)) != 53 then
    SolanaM.fail 54
  else
  if (← rawLoadU64 (input + 528)) != 54 then
    SolanaM.fail 55
  else
  if (← rawLoadU64 (input + 536)) != 55 then
    SolanaM.fail 56
  else
  if (← rawLoadU64 (input + 544)) != 56 then
    SolanaM.fail 57
  else
  if (← rawLoadU64 (input + 552)) != 57 then
    SolanaM.fail 58
  else
  if (← rawLoadU64 (input + 560)) != 58 then
    SolanaM.fail 59
  else
  if (← rawLoadU64 (input + 568)) != 59 then
    SolanaM.fail 60
  else
  if (← rawLoadU64 (input + 576)) != 60 then
    SolanaM.fail 61
  else
  if (← rawLoadU64 (input + 584)) != 61 then
    SolanaM.fail 62
  else
  if (← rawLoadU64 (input + 592)) != 62 then
    SolanaM.fail 63
  else
  if (← rawLoadU64 (input + 600)) != 63 then
    SolanaM.fail 64
  else
  pure ()
end Scale
