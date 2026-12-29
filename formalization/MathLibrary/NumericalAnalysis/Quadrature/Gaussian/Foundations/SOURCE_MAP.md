# 《数值分析》第 8 章带权求积基础与端点规则

[局部逐对象索引](SOURCE_INDEX.jsonl)记录教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的原文区间、题解锚点、哈希与 Lean 声明。[稳定锚文稿](../../../../../source-anchors/book-numerical-analysis/08-gaussian-foundations.md)保留对象间的数学关系。

- `weightedIntegral` 使用实际区间积分，内点严格正的连续权允许端点为零。`weightedPairing` 是实多项式上的双线性形式，具有对称性以及非零多项式平方的严格正性。
- 判断代数精度使用真实求积节点、实权重及实际多项式求值。`Rule.square_obstruction` 给出精确次数 $2n$ 的失效多项式，`Rule.nodal_orthogonal` 核实达到 $2n-1$ 时的节点必要条件。
- 练习 8.3 使用真实端点多项式与其余节点的平方因子证明 $2n-3$ 上限。常权两点梯形、三点 Simpson 使用此前已验收的精确性证明，并核实节点互异且在区间内。每个端点公式的两个端点在所给节点表中显式出现。
