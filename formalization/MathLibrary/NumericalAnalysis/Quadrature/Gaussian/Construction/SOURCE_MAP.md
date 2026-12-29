# 《数值分析》第 8 章高斯求积规则的构造与最优性

[局部逐对象索引](SOURCE_INDEX.jsonl)记录教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的正文、原文哈希和实际声明。[稳定锚文稿](../../../../../source-anchors/book-numerical-analysis/08-gaussian-rule.md)连接节点与权重构造、定理 8.5 和首个不精确单项式。

- `gaussianNodes` 按严格递增顺序列出实际首一正交多项式的所有内点根。`gaussianRule` 的系数由实际带权积分作用在 Mathlib 的 Lagrange 基多项式上得到。`gaussianRule_integrates_interpolant` 和 `gaussianRule_exact_low` 核实这一实现恰是积分采样插值多项式。
- `Rule.exact_of_orthogonal_nodal` 对被积多项式作真正的首一多项式除法，分别控制商和余项的次数。`gaussianRule_precision` 用低次精确性、节点处消失和正交性证明到底阶 $2n-1$ 的精确性，再用平方节点多项式见证下一阶失效。`Rule.gaussian_unique` 构造节点匹配的排列，并用同一个排列核对每个权重。`gaussianWeight_eq_integral_square`、`gaussianWeights_positive` 和 `gaussianWeights_sum` 证明平方基函数的实际积分、严格正权及权重总质量。
- `gaussian_top_monomial_error` 以首项抵消核对第 140 行的 $t^{2n}$ 余项。定理 8.9 对任意光滑函数的 Hermite 余项仍有各自的证明义务。
