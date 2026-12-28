# Radical-square-zero bivariate local algebra: minimal resolution and true Betti numbers

- Exact source: [books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:86–90](../../../books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md#L86-L90), SHA256 `11ef11815282414356c5f3b7f98fa1e9ab89e7469c5164e57a86f1a67ee8f36c`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:1489–1493](../../../books/homological-algebra/SOLUTIONS.md#L1489-L1493), SHA256 `7eab8f7efc5c28107d0323f11664e0be73294390f10c9c121843967e43ed77a1`.
- Fixed Git revision: `4a8b7de543776fad7351ccc9dbe7d6c353fabd06`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:5–13: `9d07e481cddac86b4183758d739bb987fd04d24711058465a6cb3ce95b68a166`, books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:47–58: `4feda1228cbe023436b9e70028c885368b62fc1c9394b51c3a38b25e1ec66065`.
- Verified project dependencies (source bytes unchanged at fixed and current revisions):
  - `formalization/MathLibrary/HomologicalAlgebra/TruncatedPolynomialPeriodic.lean`: `717a1ff8ef3e1904839a4d4b460205db4275bf944b660f287dc1692973452569`
  - `formalization/MathLibrary/HomologicalAlgebra/PolynomialCyclicTor.lean`: `35f10634a50e3f129dcc7e2c6ebf44b64f84b4b5bdb47a21b74a38a27744ac7f`

## Mathematical scope

原题86–90、配对答案1489–1493、相关定义与公式上下文5–13及47–58在固定Git base、独立数学审核R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前Git及工作树逐字一致。不涉及其他改动的引言、历史引用或一般Tate分解证明。对任意域k，R 是真正的二元多项式环模掉坐标理想平方，不是把平方零结构当作假设。relIdeal_span/xx_zero 给出真商中二次单项式消失；evalSq/fromSq/coords 建立真正的k代数双逆到 TrivSqZeroExt k (Fin 2→k)，明确坐标像与剩余映射；radicalIdeal_span 从实际坐标线性表达证剩余核就是两变量生成理想，radicalIdeal_sq、radicalIdeal_maximal、radical_unique_maximal 证明其平方为零且唯一极大。Word n 是实际二元词的有限类型，Free n 是R-模真自由元组，word_card/resolution_rank 证秩2ⁿ。d n 对每个基词尾取 x₁、x₂ 加权的两项；d_vec 精确计算其两条剩余坐标，d_kernel_iff、d_image_iff 证明相邻核/像都是对应元组的剩余零部分，free_exact/dd_zero 与 augmentation_exact/reduction_surj 证实际增广分解。ker_d_eq_radical、ker_augmentation_eq_radical 与 relationModuleEquiv 真正给出每次关系模的R-线性同构 k^(2^(n+1))；resolution 是实际 Mathlib ProjectiveResolution 及增广拟同构，hom_kills_radical/linearYoneda_d_zero 证明其在实际剩余域Hom复形上微分为零而非假设最小性。extEquiv 直接调用 Mathlib ProjectiveResolution.isoExt 和实际零微分同调同构，actual_betti 证明所有 n 的真实右导出Ext维数恰为2ⁿ，与最小自由秩吻合。wrong_complete_intersection_fit/incompatible_complete_intersection_coefficients 用实际次数一二结果得 e=2,c=3，公式次数三为6、真实Ext维数8，差2，并排除同时成立的三个系数条件。因此如果满足教材推论的正则列呈示与其公式，则矛盾，恰为原题所问。完整覆盖实际关系模与数值题答；未主张一般完全交Tate定理/任意局部环判别的Lean证明，也未单独计算Tor。

## Verification

90 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
