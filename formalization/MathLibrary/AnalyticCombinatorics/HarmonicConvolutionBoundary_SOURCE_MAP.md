# 练习14.5：真实调和边界卷积反例

固定原修订 37c3c1b29ead8fc126872ee508b73188422f7a03；原94–98、配答910–919，锚 h-fd1363066b751d33。唯一独立练习完整 proved。

| 真义务 | Lean |
| --- | --- |
| 实际调和序列及正性、零端点 | harmonicBoundaryWeight, harmonicBoundaryWeight_zero, harmonicBoundaryWeight_pos |
| 真实有限卷积及精确调和和比值 | harmonicBoundaryConvolution, harmonicBoundaryConvolution_ratio |
| 调和发散、卷积比发散、无有限统一上界或极限 | harmonicBoundary_harmonic_atTop, harmonicBoundaryConvolution_ratio_atTop, harmonicBoundary_no_uniform_bound, harmonicBoundary_no_finite_limit |
| p-级数边界不可和 | harmonicBoundaryWeight_not_summable |

复用固定 Mathlib 的调和和、Euler–Mascheroni 极限、对数极限及 p-级数判据；实际卷积和有理分式变换为本地完整证明。严格来源/配答和标准公理检验。
