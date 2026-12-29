# 《数值分析》第 3 章任意阶 Lagrange 余项与误差界

[局部逐对象索引](SOURCE_INDEX.jsonl)记录修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的定理 3.5 和命题 3.7。[稳定锚文稿](../../../../source-anchors/book-numerical-analysis/03-lagrange-remainder.md)包含两项的精确假设与结论。

- `ClosedIntervalDerivatives` 使用闭区间上的连续函数作为各阶导数的端点延拓，并在开区间用 `HasDerivAt` 给出真实导数关系。定理 `lagrange_remainder` 在 `Fin (n + 1)` 的任意互异实节点上工作。它按教材加入求值点，再将所有零点排序，逐阶对相邻零点应用 Rolle 定理。得到的点严格位于节点与求值点合在一起的最小、最大元素之间。
- 重数无关的节点乘积直接使用 Mathlib 的 `Lagrange.nodal`，最高阶导数复用一次因子乘积的通式。节点分支直接使用插值条件，其余点使用真实高阶导数值。`n = 0`、未按顺序输入节点以及仍在光滑性区间内的外推均有独立实例。
- `lagrange_error_bound_on_hull` 只要求固定目标与节点的闭区间上有导数界。`lagrange_error_bound` 给出整个教材区间的版本，`lagrange_derivative_maximum` 核实绝对导数的最大值可以取到。
