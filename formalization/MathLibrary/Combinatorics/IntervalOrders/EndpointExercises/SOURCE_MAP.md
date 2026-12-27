# 相接区间的端点重编号与维数下界

本模块对应《序集与格》第三十五章练习 3、5 和配对题解。索引保留发布修订 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整份文件和区段 SHA-256。固定快照的原生 Math Workspace 锚点数为零，题目与题解通过 Markdown Book 标识配对。[教材第三十五章](../../../../../books/ordered-sets-and-lattices/35_interval_orders_and_shift_graph_dimension_bound.md) · [配对题解](../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md#第三十五章)

| 教材区段 | Lean 对应 |
| --- | --- |
| 练习 3，第 77–81 行。题解第 1628–1632 行。 | `original_intervals` 和 `original_touch` 核对原区间及其唯一交点。`legal_reverse` 构造合法的反向线性扩张，`original_cannot_reverse` 对所有原代表点证明 $p_x\le1\le p_y$。`endpoint_numbering` 将重合的左端点放在右端点前，得到新闭区间 $[1,3]$ 与 $[2,4]$。`renumbered_witness` 验证 $p_y=9/4$、$p_x=11/4$ 的归属和严格次序。 |
| 练习 5，第 89–93 行。题解第 1640–1644 行。 | `endpoint17_dimension_lower_bound` 对实际 $P_{17}$ 证明维数至少为三。`endpointThreshold` 定义 $N(d)=2^{2^d}+1$。`threshold_at_least_four` 核对 $d\ge1$ 时的端点数条件，`threshold_dimension_lower_bound` 证明 $\dim P_{N(d)}>d$。两条维数结论均为下界。 |

独立检查重算了两种区间表示的四项有序比较，核对了代表点，并计算了 $d=1,\ldots,5$ 对应的端点数。指数估计与有限端点区间的实现族存在性使用已验收的下界模块。[端点区间的维数下界](../UnboundedDimension/EndpointIntervals.lean)
