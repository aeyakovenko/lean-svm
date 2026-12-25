import LeanSVM.Compiler.Meaning
set_option autoImplicit false
open LeanSVM.Compiler.LowerSource

def d0 : MonoDecl :=
{ name := `Spike.entry,
  params := [0],
  body := LeanSVM.Compiler.LowerSource.MonoCode.letBind
            1
            (LeanSVM.Compiler.LowerSource.MonoRhs.atom (LeanSVM.Compiler.LowerSource.MonoAtom.erased))
            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
              2
              (LeanSVM.Compiler.LowerSource.MonoRhs.app
                `LeanSVM.rawLoadU64
                [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 1])
              (LeanSVM.Compiler.LowerSource.MonoCode.cases
                2
                [(0,
                  [3, 4],
                  LeanSVM.Compiler.LowerSource.MonoCode.jp
                    5
                    [6, 7, 8, 9]
                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                      10
                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 136)))
                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                        11
                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                          `UInt64.add
                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 10])
                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                          12
                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                            `LeanSVM.rawStoreU64
                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 11,
                             LeanSVM.Compiler.LowerSource.MonoAtom.var 8,
                             LeanSVM.Compiler.LowerSource.MonoAtom.var 9])
                          (LeanSVM.Compiler.LowerSource.MonoCode.cases
                            12
                            [(0,
                              [13, 14],
                              LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                15
                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                  `Spike.bump
                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 7,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 14])
                                (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                  15
                                  [(0,
                                    [16, 17],
                                    LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      18
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                          (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        19
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                          `UInt64.add
                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 18])
                                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                          20
                                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                            `Spike.bump
                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 19,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 17])
                                          (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                            20
                                            [(0,
                                              [21, 22],
                                              LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                23
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                  (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                    (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
                                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                  24
                                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                    `UInt64.add
                                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
                                                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                    25
                                                    (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                      (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                        (LeanSVM.Compiler.LowerSource.MonoLit.uint64 7)))
                                                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                      26
                                                      (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                        `UInt64.land
                                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
                                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                        27
                                                        (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                          (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                            (LeanSVM.Compiler.LowerSource.MonoLit.uint64 0)))
                                                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                          28
                                                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                            `Spike.sum
                                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
                                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 26,
                                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 27,
                                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
                                                          (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                            28
                                                            [(0,
                                                              [29, 30],
                                                              LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                                31
                                                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                                  `LeanSVM.rawStoreU64
                                                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 6,
                                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 29,
                                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 30])
                                                                (LeanSVM.Compiler.LowerSource.MonoCode.ret 31)),
                                                             (1,
                                                              [29, 30],
                                                              LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                            none))))))),
                                             (1, [21, 22], LeanSVM.Compiler.LowerSource.MonoCode.ret 20)]
                                            none)))),
                                   (1, [16, 17], LeanSVM.Compiler.LowerSource.MonoCode.ret 15)]
                                  none)),
                             (1, [13, 14], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                            none))))
                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                      10
                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 3)))
                      (LeanSVM.Compiler.LowerSource.MonoCode.jp
                        11
                        [12, 13, 14, 15]
                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                          16
                          (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                            (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                              (LeanSVM.Compiler.LowerSource.MonoLit.uint64 120)))
                          (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                            17
                            (LeanSVM.Compiler.LowerSource.MonoRhs.app
                              `UInt64.add
                              [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                               LeanSVM.Compiler.LowerSource.MonoAtom.var 16])
                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                              18
                              (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                `LeanSVM.rawStoreU64
                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 14,
                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 15])
                              (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                18
                                [(0,
                                  [19, 20],
                                  LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                    21
                                    (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                      (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                        (LeanSVM.Compiler.LowerSource.MonoLit.uint64 12)))
                                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      22
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                        `UInt64.decEq
                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 21])
                                      (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                        22
                                        [(0,
                                          [],
                                          LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                            5
                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 20]),
                                         (1,
                                          [],
                                          LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                            23
                                            (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                              (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                (LeanSVM.Compiler.LowerSource.MonoLit.uint64 128)))
                                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                              24
                                              (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                `UInt64.add
                                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
                                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                25
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                  `LeanSVM.rawLoadU64
                                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 20])
                                                (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                  25
                                                  [(0,
                                                    [26, 27],
                                                    LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                      5
                                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 26,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 27]),
                                                   (1, [26, 27], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                  none))))]
                                        none))),
                                 (1, [19, 20], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                none))))
                        (LeanSVM.Compiler.LowerSource.MonoCode.jp
                          16
                          [17, 18, 19, 20]
                          (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                            21
                            (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                              (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                (LeanSVM.Compiler.LowerSource.MonoLit.uint64 104)))
                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                              22
                              (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                `UInt64.add
                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 21])
                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                23
                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                  `LeanSVM.rawStoreU64
                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 22,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 19,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 20])
                                (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                  23
                                  [(0,
                                    [24, 25],
                                    LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      26
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                          (LeanSVM.Compiler.LowerSource.MonoLit.uint64 11)))
                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        27
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                          `UInt64.decEq
                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 26])
                                        (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                          27
                                          [(0,
                                            [],
                                            LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                              11
                                              [LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 25]),
                                           (1,
                                            [],
                                            LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                              28
                                              (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                  (LeanSVM.Compiler.LowerSource.MonoLit.uint64 112)))
                                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                29
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                  `UInt64.add
                                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 28])
                                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                  30
                                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                    `LeanSVM.rawLoadU64
                                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 29,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
                                                  (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                    30
                                                    [(0,
                                                      [31, 32],
                                                      LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                        11
                                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 31,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 32]),
                                                     (1, [31, 32], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                    none))))]
                                          none))),
                                   (1, [24, 25], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                  none))))
                          (LeanSVM.Compiler.LowerSource.MonoCode.jp
                            21
                            [22, 23, 24, 25]
                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                              26
                              (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                  (LeanSVM.Compiler.LowerSource.MonoLit.uint64 88)))
                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                27
                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                  `UInt64.add
                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 26])
                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                  28
                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                    `LeanSVM.rawStoreU64
                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 27,
                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
                                  (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                    28
                                    [(0,
                                      [29, 30],
                                      LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        31
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                          (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                            (LeanSVM.Compiler.LowerSource.MonoLit.uint64 10)))
                                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                          32
                                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                            `UInt64.decEq
                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 31])
                                          (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                            32
                                            [(0,
                                              [],
                                              LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                16
                                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 22,
                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 23,
                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 30]),
                                             (1,
                                              [],
                                              LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                33
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                  (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                    (LeanSVM.Compiler.LowerSource.MonoLit.uint64 96)))
                                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                  34
                                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                    `UInt64.add
                                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 33])
                                                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                    35
                                                    (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                      `LeanSVM.rawLoadU64
                                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 34,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 30])
                                                    (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                      35
                                                      [(0,
                                                        [36, 37],
                                                        LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                          16
                                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 22,
                                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 23,
                                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 36,
                                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 37]),
                                                       (1, [36, 37], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                      none))))]
                                            none))),
                                     (1, [29, 30], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                    none))))
                            (LeanSVM.Compiler.LowerSource.MonoCode.jp
                              26
                              [27, 28, 29, 30]
                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                31
                                (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                  (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                    (LeanSVM.Compiler.LowerSource.MonoLit.uint64 72)))
                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                  32
                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                    `UInt64.add
                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 31])
                                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                    33
                                    (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                      `LeanSVM.rawStoreU64
                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 32,
                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 29,
                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 30])
                                    (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                      33
                                      [(0,
                                        [34, 35],
                                        LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                          36
                                          (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                            (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                              (LeanSVM.Compiler.LowerSource.MonoLit.uint64 9)))
                                          (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                            37
                                            (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                              `UInt64.decEq
                                              [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 36])
                                            (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                              37
                                              [(0,
                                                [],
                                                LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                  21
                                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 27,
                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 28,
                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 35]),
                                               (1,
                                                [],
                                                LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                  38
                                                  (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                    (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                      (LeanSVM.Compiler.LowerSource.MonoLit.uint64 80)))
                                                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                    39
                                                    (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                      `UInt64.add
                                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 38])
                                                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                      40
                                                      (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                        `LeanSVM.rawLoadU64
                                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 39,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 35])
                                                      (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                        40
                                                        [(0,
                                                          [41, 42],
                                                          LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                            21
                                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 27,
                                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 28,
                                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
                                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 42]),
                                                         (1, [41, 42], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                        none))))]
                                              none))),
                                       (1, [34, 35], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                      none))))
                              (LeanSVM.Compiler.LowerSource.MonoCode.jp
                                31
                                [32, 33, 34, 35]
                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                  36
                                  (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                    (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                      (LeanSVM.Compiler.LowerSource.MonoLit.uint64 56)))
                                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                    37
                                    (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                      `UInt64.add
                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 36])
                                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      38
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                        `LeanSVM.rawStoreU64
                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 37,
                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 34,
                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 35])
                                      (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                        38
                                        [(0,
                                          [39, 40],
                                          LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                            41
                                            (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                              (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                (LeanSVM.Compiler.LowerSource.MonoLit.uint64 8)))
                                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                              42
                                              (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                `UInt64.decEq
                                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 41])
                                              (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                42
                                                [(0,
                                                  [],
                                                  LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                    26
                                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 32,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 33,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 40]),
                                                 (1,
                                                  [],
                                                  LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                    43
                                                    (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                      (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                        (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
                                                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                      44
                                                      (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                        `UInt64.add
                                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 43])
                                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                        45
                                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                          `LeanSVM.rawLoadU64
                                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 44,
                                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 40])
                                                        (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                          45
                                                          [(0,
                                                            [46, 47],
                                                            LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                              26
                                                              [LeanSVM.Compiler.LowerSource.MonoAtom.var 32,
                                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 33,
                                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 46,
                                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 47]),
                                                           (1, [46, 47], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                          none))))]
                                                none))),
                                         (1, [39, 40], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                        none))))
                                (LeanSVM.Compiler.LowerSource.MonoCode.jp
                                  36
                                  [37, 38, 39]
                                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                    40
                                    (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                      (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                        (LeanSVM.Compiler.LowerSource.MonoLit.uint64 40)))
                                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      41
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                        `UInt64.add
                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 40])
                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        42
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                          `LeanSVM.rawStoreU64
                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 38,
                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 39])
                                        (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                          42
                                          [(0,
                                            [43, 44],
                                            LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                              45
                                              (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                  (LeanSVM.Compiler.LowerSource.MonoLit.uint64 7)))
                                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                46
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                  `UInt64.decEq
                                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 45])
                                                (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                  46
                                                  [(0,
                                                    [],
                                                    LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                      31
                                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 37,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 44]),
                                                   (1,
                                                    [],
                                                    LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                      47
                                                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                          (LeanSVM.Compiler.LowerSource.MonoLit.uint64 48)))
                                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                        48
                                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                          `UInt64.add
                                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 47])
                                                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                          49
                                                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                            `LeanSVM.rawLoadU64
                                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 48,
                                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 44])
                                                          (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                            49
                                                            [(0,
                                                              [50, 51],
                                                              LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                                31
                                                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
                                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 37,
                                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 50,
                                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 51]),
                                                             (1,
                                                              [50, 51],
                                                              LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                            none))))]
                                                  none))),
                                           (1, [43, 44], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                          none))))
                                  (LeanSVM.Compiler.LowerSource.MonoCode.jp
                                    40
                                    [41, 42]
                                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      43
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                          (LeanSVM.Compiler.LowerSource.MonoLit.uint64 24)))
                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        44
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                          `UInt64.add
                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 43])
                                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                          45
                                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                            `LeanSVM.rawStoreU64
                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 44,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 42])
                                          (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                            45
                                            [(0,
                                              [46, 47],
                                              LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                48
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                  (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                    (LeanSVM.Compiler.LowerSource.MonoLit.uint64 6)))
                                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                  49
                                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                    `UInt64.decEq
                                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 48])
                                                  (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                    49
                                                    [(0,
                                                      [],
                                                      LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                        36
                                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 44,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 47]),
                                                     (1,
                                                      [],
                                                      LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                        50
                                                        (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                          (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                            (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
                                                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                          51
                                                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                            `UInt64.add
                                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 50])
                                                          (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                            52
                                                            (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                              `LeanSVM.rawLoadU64
                                                              [LeanSVM.Compiler.LowerSource.MonoAtom.var 51,
                                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 47])
                                                            (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                              52
                                                              [(0,
                                                                [53, 54],
                                                                LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                                  36
                                                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 44,
                                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 53,
                                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 54]),
                                                               (1,
                                                                [53, 54],
                                                                LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                              none))))]
                                                    none))),
                                             (1, [46, 47], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                            none))))
                                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      43
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                          (LeanSVM.Compiler.LowerSource.MonoLit.uint64 5)))
                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        44
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                          `UInt64.decEq
                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 43])
                                        (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                          44
                                          [(0,
                                            [],
                                            LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                              40
                                              [LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 4]),
                                           (1,
                                            [],
                                            LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                              45
                                              (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                  (LeanSVM.Compiler.LowerSource.MonoLit.uint64 16)))
                                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                46
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                  `UInt64.add
                                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 45])
                                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                  47
                                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                    `LeanSVM.rawLoadU64
                                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 46,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
                                                  (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                    47
                                                    [(0,
                                                      [48, 49],
                                                      LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                        40
                                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 48,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 49]),
                                                     (1, [48, 49], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                    none))))]
                                          none)))))))))))),
                 (1, [3, 4], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                none)) }

def d1 : MonoDecl :=
{ name := `Spike.bump,
  params := [0, 1],
  body := LeanSVM.Compiler.LowerSource.MonoCode.letBind
            2
            (LeanSVM.Compiler.LowerSource.MonoRhs.app
              `LeanSVM.rawLoadU64
              [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 1])
            (LeanSVM.Compiler.LowerSource.MonoCode.cases
              2
              [(0,
                [3, 4],
                LeanSVM.Compiler.LowerSource.MonoCode.letBind
                  5
                  (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                    (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 1)))
                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                    6
                    (LeanSVM.Compiler.LowerSource.MonoRhs.app
                      `UInt64.add
                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 5])
                    (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                      7
                      (LeanSVM.Compiler.LowerSource.MonoRhs.app
                        `LeanSVM.rawStoreU64
                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                         LeanSVM.Compiler.LowerSource.MonoAtom.var 6,
                         LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
                      (LeanSVM.Compiler.LowerSource.MonoCode.ret 7)))),
               (1, [3, 4], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
              none) }

def d2 : MonoDecl :=
{ name := `Spike.sum,
  params := [0, 1, 2, 3],
  body := LeanSVM.Compiler.LowerSource.MonoCode.letBind
            4
            (LeanSVM.Compiler.LowerSource.MonoRhs.atom
              (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 0)))
            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
              5
              (LeanSVM.Compiler.LowerSource.MonoRhs.app
                `UInt64.decEq
                [LeanSVM.Compiler.LowerSource.MonoAtom.var 1, LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
              (LeanSVM.Compiler.LowerSource.MonoCode.cases
                5
                [(0,
                  [],
                  LeanSVM.Compiler.LowerSource.MonoCode.letBind
                    6
                    (LeanSVM.Compiler.LowerSource.MonoRhs.app
                      `LeanSVM.rawLoadU64
                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 3])
                    (LeanSVM.Compiler.LowerSource.MonoCode.cases
                      6
                      [(0,
                        [7, 8],
                        LeanSVM.Compiler.LowerSource.MonoCode.letBind
                          9
                          (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                            (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 8)))
                          (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                            10
                            (LeanSVM.Compiler.LowerSource.MonoRhs.app
                              `UInt64.add
                              [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                               LeanSVM.Compiler.LowerSource.MonoAtom.var 9])
                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                              11
                              (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                  (LeanSVM.Compiler.LowerSource.MonoLit.uint64 1)))
                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                12
                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                  `UInt64.sub
                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 1,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 11])
                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                  13
                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                    `UInt64.add
                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 2,
                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 7])
                                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                    14
                                    (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                      `Spike.sum
                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 8])
                                    (LeanSVM.Compiler.LowerSource.MonoCode.ret 14))))))),
                       (1, [7, 8], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                      none)),
                 (1,
                  [],
                  LeanSVM.Compiler.LowerSource.MonoCode.letBind
                    6
                    (LeanSVM.Compiler.LowerSource.MonoRhs.ctor
                      0
                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 2, LeanSVM.Compiler.LowerSource.MonoAtom.var 3])
                    (LeanSVM.Compiler.LowerSource.MonoCode.ret 6))]
                none)) }

def prog : MonoProgram := ⟨`Spike.entry, [d0, d1, d2]⟩
