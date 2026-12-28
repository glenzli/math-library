# Recovering finite truncated-polynomial blocks from kernel dimensions

- Exact source: [books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md:62–66](../../../books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md#L62-L66), SHA256 `18830bd9ff290da550b203e918774a33b3d50b2e850af742b55bc3f8346f0cf9`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:631–635](../../../books/homological-algebra/SOLUTIONS.md#L631-L635), SHA256 `89e1c25fd555291aca813dbd74f198be8867d844548694b80f9956f4b7e6a5e7`.
- Fixed Git revision: `5efac36e65caeb8257c11a27aa8ce5015908a60d`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md:5–21: `611ba78e717e640a0d8668b11a2757eaaf929351ecaeee3c372647d53ace6069`.
- Verified project dependencies (source bytes unchanged at fixed and current revisions):
  - `formalization/MathLibrary/HomologicalAlgebra/TruncatedPowerRepresentatives.lean`: `9fcdcf14f197ba51794d8f041df76fbae48e0d9af714fdf77cc0ed64d22a8cb4`
  - `formalization/MathLibrary/HomologicalAlgebra/TruncatedFiniteSumExtTor.lean`: `8b8bc992c2d64940312b20e6caa315524e1cd1b135d15e76c368f441b0dbf5cb`
  - `formalization/MathLibrary/HomologicalAlgebra/TruncatedSyzygyPeriod.lean`: `b46b30cfe8fb5628b5bf436a4dfbe06c6db098d6f644b6753d510a5fb607774a`
  - `formalization/MathLibrary/HomologicalAlgebra/TruncatedStableHom.lean`: `aa945917ec6a52a5a7c81e31c1cddda411ef43b3f07ce20a95b9a23b30cad036`
  - `formalization/MathLibrary/HomologicalAlgebra/TruncatedPolynomialPeriodic.lean`: `717a1ff8ef3e1904839a4d4b460205db4275bf944b660f287dc1692973452569`
  - `formalization/MathLibrary/HomologicalAlgebra/PolynomialCyclicTor.lean`: `35f10634a50e3f129dcc7e2c6ebf44b64f84b4b5bdb47a21b74a38a27744ac7f`

## Mathematical scope

原题62–66、配对答案631–635、完整相关定义及证明上下文5–21在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。R 和 M_a 分别复用已验证的真实截断多项式代数 Trunc k 5、Block k 5 a（实际理想商），V 是该环上任意有限模，带自然 k-标量塔。exercise_complete_finite_R 从 R 对 k 的实际有限性（X⁵ 单首多项式对应 AdjoinRoot）及 Mathlib Module.Finite.trans 得到有限 k 维，不增加源假设。polyModule/polyTower/basePolyTower 将真实 R-模沿实际多项式商映射限制标量，x5_annihilates 证明真实 X⁵ 杀掉整个模；primary_decomposition 直接复用 Mathlib Module.torsion_by_prime_power_decomposition，对实际 P=k[X]、不可约 X 的主分解给出 V 与有限个真实 P/(X^l) 商的 P-线性同构，不假设待证分解。length_le_five 用实际同构及 X⁵ 零作用、不可约幂整除证每个长度≤5。powerAct 是真实 x^j 的 R-线性映射，dker 为其实际核的 k 维数；kernelPiEquiv 将真实核沿主分解同构为各实际核的积，cyclic_kernel_finrank 复用已发布 polynomialCyclicKernelEquiv 与 Mathlib 单首多项式商维数定理，kernel_dim_eq_sum_min 证明核维数恰∑min(j,l_i)。min_sum_step/ge_split 将前后差严谨解释为长度至少计数和精确长度计数；recovered_counts 得长度1,2,3,4各一，5为零；finite_fiber_exists_unique/choose_positive_indices 从实际有限索引的基数1得到每个正长度块的真实唯一索引（不是只数维数）。pblock_zero 证零长度实际商为零。selectedBlock/block_poly_smul/recoveredMap 将 P 商比较为真正 R 块，对任意 R 标量取多项式原像核验 R 线性；recoveredMap_bijective 直接构造逆，零块无贡献，exercise_block_equiv 给出实际 R 线性同构到四因子的有限积，等价于有限直和 M₁⊕M₂⊕M₃⊕M₄。desired_finrank 用真实四块各维数和得10，exercise_complete 由 x⁵ 零作用的实际全核证 V 维数10。proper_block_not_projective 对所有 0<a<5 以真实 Projective 提升性质若有 R→M_a 截面，利用真实生成元被 x^a 杀掉和真实商原像，得 X^(5-a)|p 且 X^a|(p−1)，遂 X|1 矛盾；desired_not_projective 用真实单坐标包含与投影的分裂否定整个有限直和投射，exercise_complete 运输到 V。完整覆盖具体题答，未将一般任意 m 的全部分类/不可分解命题重复计为已证明。

## Verification

39 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
