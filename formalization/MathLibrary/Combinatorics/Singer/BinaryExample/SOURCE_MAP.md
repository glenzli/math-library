# 二元三次扩张的 Singer 差集

本模块对应《循环差集与对称区组设计》第 2 章例 2.1 的第 61–65 行。逐对象索引保留 60824fdc9169614e9c27d38686b90b4f7387a47f 的文件与行段 SHA-256，并沿用既有对象标识 `singer-model-order-seven`。该教材快照的 Math Workspace 原生对象锚点数为 0。[教材原文](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md)

| 教材对象 | Lean 见证 |
| --- | --- |
| `X³ + X + 1` 在二元域上不可约，商域有八元 | `cubic_polynomial_irreducible` 穷尽底域的两个取值并应用 Mathlib 的三次不可约判据。`BinaryCubic` 为 `AdjoinRoot cubicPolynomial`，其幂基给出 `binary_cubic_degree` 和 `binary_cubic_card`。 |
| `θ` 是 `X` 的剩余类，且生成七元单位群 | `theta_ne_zero`、`theta_ne_one` 来自商关系。`thetaUnit_order` 用阶整除 7 得到阶恰为 7，`thetaUnit_generates` 由此给出生成性。 |
| `θ³ = θ + 1`，`θ⁴ = θ² + θ`，且三个指定幂的迹为零 | `theta_cube`、`theta_fourth` 和三个 `*_trace_zero` 声明。计算在实际商域中展开有限域迹幂和，并用 `θ⁷ = 1` 约化指数。 |
| 三个幂穷尽迹核的非零部分 | `binary_trace_zero_iff` 用迹核维数得到四元上界，并以单位阶证明三个幂互异，计入零元后得到完全分类。 |
| 实际 Singer 标签为 `{1, 2, 4}`，等于 `{0, 1, 3}` 加一 | `binary_trace_labels` 实例化已有一般构造并将模数化为 7。`mem_binary_trace_labels_natCast` 把标签成员关系还原为 `Algebra.trace` 方程。`binary_trace_labels_eq` 用三个迹零幂和构造的三元计数得到集合等式，`binary_trace_labels_translate` 核对平移。 |

迹幂和、标签语义和计数沿用 [Singer 构造](../Construction/SingerDifferenceSet.lean)，迹核维数沿用 [迹核模块](../TraceKernel.lean)。
