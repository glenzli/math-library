# ZMod four canonical truncation triangle

- Exact source: [books/homological-algebra/10_triangles_truncations_and_cohomology.md:109–113](../../../books/homological-algebra/10_triangles_truncations_and_cohomology.md#L109-L113), SHA256 `0671bc06fea6b3066203c6a16d835da6fb984410badb8b74bdb6ca97251130ae`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:282–286](../../../books/homological-algebra/SOLUTIONS.md#L282-L286), SHA256 `0f085e2cf12d7531bc4f12244f5c5b227aa64f6c17cfe7a07e70e5aa5dc2cb21`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and context 64–79 byte-identical in current source.
- Context SHA256 `5f03ddca58c141926a619622df8019988703c1dd8fd3dbcd8f1748c01014d2d6`.

## Mathematical scope

精确原题109–113、题解282–286和定义/截断三角上下文64–79于固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。X 是 Mathlib 真正 HomologicalComplex.double：整数模 ZMod4 在上次数 -1,0，differential 核证其关键微分严格是 twice=2·id，X_outside 与 d_in/d_out 核证其他对象和微分。negCyclesKernel、zeroOpcyclesCokernel 通过实际核/余核泛性质及坐标同构 kernel.mapIso、cokernel.mapIso 识别真实 cycles/opcycles，twice_ker_even 与 twice_range_even 真实所有模四类计算，kernelTwice 和 cokernelTwice 复用已发布一般模数/gcd 的实际线性同构为 ZMod2。HXneg/HXzero/HXother 由真实循环、余循环 API 证明原复形全部次数同调。lower 和 upper 就是 Mathlib 的实际 good truncations X.truncLE(-1)、X.truncGE(0)，lowerTerm/upperTerm 精确识别边界对象为乘二的真实核、余核，lowerOutside/upperOutside 核证其他全部整数次数为零，lowerD/upperD 核证所有微分都是零，lowerSingle/upperSingle 建立到真正集中于-1/0的单项复形的链同构。lowerH/upperH 由真实截断态射在保留次数诱导的同调同构给出 ZMod2，lowerHother/upperHother 核证其余次数为零。comparison 是真实逐次余核到下截断的标准比较态射，comparison_quasiIso/ comparisonIso 证它为实际拟同构/导出范畴同构。truncationTriangle 用标准短正合列三角及真实截断态射构造，并由明确三角同构证明其确属特异三角，而非假设存在的三角。derivedLowerH/derivedUpperH 及 other 通过实际 DerivedCategory.homologyFunctor 证明左右项只保留相应次数。完整原题与配对答案；不额外宣称此三角末箭头的具体值或普遍 t-结构新证明。已发布依赖 HEAD/live SHA256一致：{'CyclicModules': 'd34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898'}。

## Verification

All 45 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
