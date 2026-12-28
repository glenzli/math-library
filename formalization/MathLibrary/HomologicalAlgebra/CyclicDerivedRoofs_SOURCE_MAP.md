# Actual derived cyclic roofs and their exact homotopy relation

- Exact source: [books/homological-algebra/09_homotopy_and_derived_categories.md:112–116](../../../books/homological-algebra/09_homotopy_and_derived_categories.md#L112-L116), SHA256 `5189bd93e756b66750c681195a9c1061f2eed4dc59aa2cebdefbd954b5b346e6`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:251–255](../../../books/homological-algebra/SOLUTIONS.md#L251-L255), SHA256 `86a1ecdf71e731f84022cfcd56d27bba7bffa04351fb98ca6b6f571f1ccbe1d7`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 9 context 99–106 byte-identical in current source.
- Context SHA256: `7ad4559299cb82527dddcf09c6dbd19c6d7934142b03ce7082ae178432450c30`.

## Mathematical scope

精确原题112–116、题解251–255和第九章两项分解屋顶上下文99–106在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。P 复用已发布真实模m两项自由 ProjectiveResolution，P_d/P_d₂₁ 核验乘m微分和上一项零。ev/rep 真整数自由项到模n的取1加法同构及其逆，rep_apply 精确核验 [a]_n 是1的值，eval_precomp 核验经过乘m微分后取1值严格乘m。roofCocycle 是真 HomComplex Cocycle，roofChain 经实际 Cocycle.equivHomShift 得到到 B[1] 的真实链映射，roofCocycle_component/other 核验唯一可能非零源次数-1的分量就是 rep n a（真实坐标），余项零。roofClass_cocycle 核验标准 extMk 与真正同调类一致；roofClass_surjective 由实际 projective resolution.extMk_surjective 核验每个类都由此样本代表。roofClass_eq_iff 经标准 sub_extMk 和 extMk_eq_zero_iff、取1和乘m公式严格推出实际代表相等当且仅当 a-a′ 为 m·b。roofChain_homotopy_iff 通过实际 HomotopyCategory.quotient、CohomologyClass.homAddEquiv 和 eq_of_homotopy/homotopyOfEq 把上述关系严格等价于真实链同伦存在，不只是同调相同；homotopy_zero_except 证明任何真同伦只有源度0到目标度-1分量可能非零。augmentation_isIso 核证真增广在导出范畴确为同构；roof_formula 明确真实导出屋顶为增广逆、实际 roofChain 的导出像及目标单项移位比较；roof_surjective/roof_eq_iff 核证实际每个导出箭头都可这样表示且等价关系恰为乘m余核。derivedHomGcd 用 Mathlib 实际 Ext.homAddEquiv 和已发布循环 Ext gcd 加法同构直接识别真实导出箭头群。完整原题及配对题解；不重复已发布的 Ext 计算本身，证明增量为真实导出屋顶、真实链同伦及全部代表。依赖固定HEAD/live SHA256一致：{'FlatModules': 'a837af486c9ac5dfe572754df61c5762ae30d77b76b7017d1774933bf52d9e0b', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898', 'CyclicModules': 'd34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a'}。

## Verification

All 28 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
