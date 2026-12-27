# 四点区间表示与标准例的诱导障碍

本模块对应《序集与格》第三十五章练习 1、2 及其配对题解。索引保留发布修订 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整份文件与区段 SHA-256。固定快照的原生 Math Workspace 锚点数为零，题目与题解通过 Markdown Book 标识配对。[教材第三十五章](../../../../../books/ordered-sets-and-lattices/35_interval_orders_and_shift_graph_dimension_bound.md) · [配对题解](../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md#第三十五章)

| 教材区段 | Lean 对应 |
| --- | --- |
| 练习 1，第 65–69 行。题解第 1611–1620 行。 | `predecessor_sets_exact` 核对三个真实严格前驱集及其顺序。`exact_indices` 和 `first_membership` 给出 $s,t$ 的确切取值和含义。`intervals_exact` 验证题解的四个实闭区间及其有理端点。`interval_comparisons` 对全部点对给出原来的三个严格比较，`other_pairs_overlap` 验证其余三对相交。 |
| 练习 2，第 71–75 行。题解第 1622–1626 行。 | `inducedTwoPlusTwo` 在标准例中选出不同指标的两个下点和两个上点，形成恰好两条独立二点链。`not_interval_order` 用有限区间序刻画排除区间表示。`no_induced_standard_example` 将区间表示限制到任一诱导子序。`unbounded_dimension_without_standard_examples` 使用教材的端点区间构造，对任意 $d$ 给出一个没有大小至多 $d$ 的实现族、又没有任何 $S_n$（$n\ge2$）作为诱导子序的有限区间序。 |

独立有限检查核对了四点例的全部 16 项有序比较，并在 $2\le n\le6$ 的标准例上穷尽了 35 对不同指标。维数无界的结论复用端点区间和三元移位下界。[有限区间序刻画](../Characterization/FiniteIntervals.lean) · [标准例](../../OrderDimension/StandardExamples/StandardExample.lean) · [端点区间的维数下界](../UnboundedDimension/EndpointIntervals.lean)
