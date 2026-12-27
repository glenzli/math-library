# 产品格、不交并与序和的宽高

本模块核验《序集与格》习题 `ch36-ex03`、`ch36-ex04` 及各自题解。索引固定教材修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`，分别记录四个原样行段的哈希和 Markdown Book 配对标识。四段与已发布版本、工作树及独审结果树逐字一致，原生 Math Workspace 锚点数为零。 [题面](../../../../../books/ordered-sets-and-lattices/36_dilworth_mirsky_and_chain_decomposition.md) · [题解](../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md)

| 题解中的实际构造 | Lean 核验 |
| --- | --- |
| 格子的宽度与最少链数都是 $\min(m,n)$ | `gridChainPartition` 按较短方向的坐标划分完整的行或列。`gridAntidiagonal` 在以较短边为边长的正方形子格上取相反方向的两个坐标，得到大小恰为 $\min(m,n)$ 的实际反链。 |
| 格子的高度与最少反链数都是 $m+n-1$ | `gridRank_strictMono` 证明坐标和沿严格链增加。`gridPathPoint` 先增加第一坐标再增加第二坐标，得到命中每个坐标和的实际链。`gridLongestChain_corners` 核验其两端点。`gridRankPartition` 按坐标和构造不空反链层。 |
| 不交并的宽度相加，高度取最大值 | `disjoint_antichain` 取两个实际反链的不交并，`disjoint_chain_one_side` 核验每条链只在一个部分内。`disjointChainPartition` 将两份链块列表拼接。`disjointAntichainPartition` 将各份列表的标号嵌入从零开始的共同区间，使较短列表在余下位置贡献空集。 |
| 序和的宽度取最大值，高度相加 | `ordinal_antichain_one_side` 核验每个反链只在一个部分内，`ordinal_chain` 从两部分的实际链构造它们的接合。`ordinalChainPartition` 以较长列表的长度配对两部分，`ordinalAntichainPartition` 拼接两份反链块列表。 |

`grid_optimal_counts`、`disjoint_optimal_counts` 和 `ordinal_optimal_counts` 以 Dilworth 和 Mirsky 的最小性陈述核对两类最优划分。 [Lean 模块](WidthsAndHeights.lean) · [Dilworth 定理](../Dilworth/SOURCE_MAP.md) · [Mirsky 定理](../Mirsky/SOURCE_MAP.md)
