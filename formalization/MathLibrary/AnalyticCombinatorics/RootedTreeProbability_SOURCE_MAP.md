# 根树系数的概率分布、尾和及无限均值（练习 10.5）

固定来源 37c3c1b29ead8fc126872ee508b73188422f7a03；
题面 `books/analytic-combinatorics/10_rooted_tree_singular_expansion.md` 87–91，
配对题解 `books/analytic-combinatorics/SOLUTIONS.md` 744–748；
上下文 53–59（真实定理 10.4）。稳定锚 h-a6552bd18319ff8d。

| 原题和题解义务 | Lean 证据 |
| --- | --- |
| 实际 p_n=ρ^n[z^n]T(z) | treeProbability_actual |
| p_n 非负、真实概率归一 ∑_{n≥1}p_n=1 | treeProbability_nonneg, treeProbability_summable, treeProbability_sum, treeProbability_sum_actual |
| n+j 与 k≥n 的真实双射，非形式尾和 | treeTailIndexEquiv, treeTail_actual |
| ∑_{k≥n} k^(-3/2)∼2n^(-1/2)，余项的和 O(n^(-3/2)) | treePowerTail_integral_bounds, treePowerTail_error, treePowerTail_remainder_bound：实际有限单调和积分比较，积分公式并取实际极限 |
| 实际尾概率主项、定量误差 | treeProbability_error, treeTail_residual, treeTail_constant, treeTail_error, treePower_littleO, treeTail_asymptotic |
| 加权 np_n 渐近，不可和及真实正指标均值 +∞ | treeProbability_weighted_error, treeProbability_weighted_asymptotic, treeProbability_mean_diverges, treeProbability_mean_infinite, treeProbability_mean_positive_infinite |

原题要求的三结论全部证明。没有假定渐近尾积分，非可和实数 tsum 的默认值没有被用于无穷均值，特意证明正指标的 ENNReal 总和等于顶元。固定 Lean 4.29.1 / Mathlib 5e932f97；原题、题解、上下文及锚的精确哈希与标准公理重放见 JSONL。
