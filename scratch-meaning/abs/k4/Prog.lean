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
                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 72)))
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
                              (LeanSVM.Compiler.LowerSource.MonoLit.uint64 56)))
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
                                        (LeanSVM.Compiler.LowerSource.MonoLit.uint64 8)))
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
                                                (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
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
                          [17, 18, 19]
                          (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                            20
                            (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                              (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                (LeanSVM.Compiler.LowerSource.MonoLit.uint64 40)))
                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                              21
                              (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                `UInt64.add
                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 20])
                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                22
                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                  `LeanSVM.rawStoreU64
                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 21,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 19])
                                (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                  22
                                  [(0,
                                    [23, 24],
                                    LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      25
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                          (LeanSVM.Compiler.LowerSource.MonoLit.uint64 7)))
                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        26
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                          `UInt64.decEq
                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
                                        (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                          26
                                          [(0,
                                            [],
                                            LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                              11
                                              [LeanSVM.Compiler.LowerSource.MonoAtom.var 21,
                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                               LeanSVM.Compiler.LowerSource.MonoAtom.var 24]),
                                           (1,
                                            [],
                                            LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                              27
                                              (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                  (LeanSVM.Compiler.LowerSource.MonoLit.uint64 48)))
                                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                28
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                  `UInt64.add
                                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 27])
                                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                  29
                                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                    `LeanSVM.rawLoadU64
                                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 28,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 24])
                                                  (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                    29
                                                    [(0,
                                                      [30, 31],
                                                      LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                        11
                                                        [LeanSVM.Compiler.LowerSource.MonoAtom.var 21,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 30,
                                                         LeanSVM.Compiler.LowerSource.MonoAtom.var 31]),
                                                     (1, [30, 31], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                    none))))]
                                          none))),
                                   (1, [23, 24], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                  none))))
                          (LeanSVM.Compiler.LowerSource.MonoCode.jp
                            20
                            [21, 22]
                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                              23
                              (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                  (LeanSVM.Compiler.LowerSource.MonoLit.uint64 24)))
                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                24
                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                  `UInt64.add
                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                  25
                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                    `LeanSVM.rawStoreU64
                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 21,
                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
                                  (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                    25
                                    [(0,
                                      [26, 27],
                                      LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        28
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                          (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                            (LeanSVM.Compiler.LowerSource.MonoLit.uint64 6)))
                                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                          29
                                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                            `UInt64.decEq
                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 28])
                                          (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                            29
                                            [(0,
                                              [],
                                              LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                16
                                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 27]),
                                             (1,
                                              [],
                                              LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                30
                                                (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                                  (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                                    (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
                                                (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                  31
                                                  (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                    `UInt64.add
                                                    [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                                     LeanSVM.Compiler.LowerSource.MonoAtom.var 30])
                                                  (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                                    32
                                                    (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                                      `LeanSVM.rawLoadU64
                                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 31,
                                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 27])
                                                    (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                                      32
                                                      [(0,
                                                        [33, 34],
                                                        LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                          16
                                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
                                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 33,
                                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 34]),
                                                       (1, [33, 34], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                                      none))))]
                                            none))),
                                     (1, [26, 27], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                    none))))
                            (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                              23
                              (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                  (LeanSVM.Compiler.LowerSource.MonoLit.uint64 5)))
                              (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                24
                                (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                  `UInt64.decEq
                                  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
                                   LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
                                (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                  24
                                  [(0,
                                    [],
                                    LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                      20
                                      [LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
                                       LeanSVM.Compiler.LowerSource.MonoAtom.var 4]),
                                   (1,
                                    [],
                                    LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                      25
                                      (LeanSVM.Compiler.LowerSource.MonoRhs.atom
                                        (LeanSVM.Compiler.LowerSource.MonoAtom.lit
                                          (LeanSVM.Compiler.LowerSource.MonoLit.uint64 16)))
                                      (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                        26
                                        (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                          `UInt64.add
                                          [LeanSVM.Compiler.LowerSource.MonoAtom.var 0,
                                           LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
                                        (LeanSVM.Compiler.LowerSource.MonoCode.letBind
                                          27
                                          (LeanSVM.Compiler.LowerSource.MonoRhs.app
                                            `LeanSVM.rawLoadU64
                                            [LeanSVM.Compiler.LowerSource.MonoAtom.var 26,
                                             LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
                                          (LeanSVM.Compiler.LowerSource.MonoCode.cases
                                            27
                                            [(0,
                                              [28, 29],
                                              LeanSVM.Compiler.LowerSource.MonoCode.jmp
                                                20
                                                [LeanSVM.Compiler.LowerSource.MonoAtom.var 28,
                                                 LeanSVM.Compiler.LowerSource.MonoAtom.var 29]),
                                             (1, [28, 29], LeanSVM.Compiler.LowerSource.MonoCode.unreach)]
                                            none))))]
                                  none)))))))),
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
