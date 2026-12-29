# 《数值分析》第 3 章 Lagrange 构造与基本性质

[局部逐对象索引](SOURCE_INDEX.jsonl)记录教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的正文和配对题解区间、SHA-256、实际声明和传递公理。[稳定锚文稿](../../../../source-anchors/book-numerical-analysis/03-lagrange-construction.md)给出逐对象对应。

- 定义 3.1 的次数限制、实数求值约束及零多项式使用 Mathlib 的 `Polynomial.degreeLT`、`Polynomial.mem_degreeLT` 和 `Lagrange.eq_interpolate_iff`。命题 3.2 的存在与唯一性使用同一刻画，独立 Lean 检查把它实例化为 `Fin (n + 1)` 上的 `∃!`，并另验了 `n = 0` 的常数边界。这里的 `Lagrange.interpolate` 是 Mathlib 的实际构造。
- 两个新增的求值等式把 `Lagrange.basis` 和 `Lagrange.interpolate` 表成教材使用的标量乘积和有限和。例 3.3 与练习 3.1 直接展开各自的三个基函数，计算多项式并核对每个指定值。
- 练习 3.2 的常数复现使用 `Lagrange.sum_basis`，线性复现通过 `Lagrange.eq_interpolate` 恢复一次多项式。单节点结论证明线性加权和恒为节点值，并精确刻画它何时等于求值点。
