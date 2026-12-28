# S₃ double coset and Mackey identity

- Exact source: [books/homological-algebra/17_cohomology_transfer_and_double_cosets.md:84–88](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md#L84-L88), SHA256 `834a67a234b24eef0aa816505237b7a0909cc6b84343c7508561965e7a8d4fda`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:545–549](../../../books/homological-algebra/SOLUTIONS.md#L545-L549), SHA256 `e6158b226422027cf9570f8a88b9c17af45deadffbbb8b355920f921c8b7299c`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; complete marked blocks and context 33–54 byte-identical in current source.
- Context SHA256 `48c6834372cd452d8f3e281f463214fd637881f2cd79da56868f1e0e90ffb28a`.

## Mathematical scope

精确原题84–88、题解545–549、上下文33–54在固定HEAD、独立数学审核冻结 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前逐字一致。真实 G=Perm(Fin 3)，指定 u=(12), t=(13)（0起下标），H=zpowers u；u_order、mem_H 与 H_cases 证明真实二阶子群仅 1,u。q_eq 将真实左陪集等式化为群中代表相差 H，coset_cases 与三项不等证明整个 G/H 正好 H,tH,utH；固定 H 陪集、hu_moves_t、orbit_H、orbit_t 刻画实际两个轨道及 stabilizer_one=⊤、stabilizer_t=⊥，dcEquiv 证明真实双陪集商与 Bool 双射，chooseRep_valid 核证 1,t 代表。B 为真实平凡 ℤ/2 系数限制；R 是实际标准投射分解。identity_orbit_cochain 直接用真实 transfer 陪集公式、单点稳定子商、t=1，证明恒等，identity_orbit_complex 与 identity_orbit 提升至真实 Hom 复形及实际 Hⁿ。other_orbit_zero 由真实平凡稳定子正次上同调 IsZero 证明第二轨道贡献为零。transfer_restrict_positive 应用已核证真实 group_double_coset_formula，按真实两代表求和，证所有正次 res∘cor=id。H2Coordinate 直接复用循环群标准 Mathlib 分解的 modularCoordinate，给真实 H²(H,ℤ/2) ≅ ℤ/2（H_card=2），generator_nonzero/generator_cases 证唯一非零类；generator_transfer_restrict 与 generator_transfer_nonzero 证其真实转移非零，every_nonzero_transfer 证任意非零二阶类（从而包括原题所引前章已知非零扩张类）的转移非零，不额外重新构造或形式化识别该前章扩张。依赖 GroupCohomologyDoubleCoset、GroupCohomologyTransfer、CyclicGroupTrivialCoefficients 的 HEAD/live 文件SHA256一致：{'GroupCohomologyDoubleCoset': '16cb04bc57f8a11aecc739b1b6f62ba0274c961b8fdf00b235512a430a8f0d08', 'GroupCohomologyTransfer': 'f714782007ce69a689627574171cd39f8abec17da1dddbada0fcb30e74b2231b', 'CyclicGroupTrivialCoefficients': 'eb95d20c29056cde30ebac925ed837ba077666cb46ad63e3aa5d2105942043fa'}。

## Verification

All 53 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
