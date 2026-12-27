# LYM 不等式与强 Sperner 性质

本模块核验《序集与格》第 37 章定理 37.2 的第 54–74 行，固定在 Git 修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`。教材与发布版本及独审结果树逐字一致。该段的原生 Math Workspace 锚点数为零，来源索引使用文件与精确行段的 SHA-256。 [教材原文](../../../../../books/ordered-sets-and-lattices/37_normalized_matching_and_q_strong_sperner.md)

| 教材结论 | Lean 核验 |
| --- | --- |
| 每条随机链至多命中族中的 $k$ 个元素 | `RankFiber` 和 `rankEdges` 分别取原偏序的真实秩纤维与相邻等级的严格比较关系。`IsKFamily` 排除长度 $k+1$ 的严格链。`hitRanks_card_le` 从过多的命中秩中按顺序选出 $k+1$ 个，对应到同一条正权链上的 $k+1$ 个元素。 |
| 各等级比例之和至多为 $k$ | `lym_eq_expected_hits` 交换对等级和对实际路径的有限求和。路径权重的均匀边缘把每个等级中的命中概率变成教材比例。`lym_inequality` 使用相邻归一匹配构造整条链分布，再用正权路径的命中上界约束期望。 |
| 元素数至多为 $k$ 个最大等级的大小之和 | `sum_rankSize_mul_rankFraction` 逐等级恢复元素总数。`descendingRanks` 以各等级大小排序原等级的置换，`largestRanks` 取其前 $k$ 项。`sum_mul_le_largestRanks` 用第 $k$ 大等级的大小作阈值，将所选等级以外的比例质量与所选等级缺少的质量比较。 |
| 最大值由完整等级的并达到 | `fullRanks` 在原偏序中取完整秩纤维的并，`fullRanks_card` 计算其元素数。`fullRanks_isKFamily` 使用秩函数在严格链上的单射性。`strong_sperner` 将该实际构造与上界合并。 |

排序允许相同大小的等级，也适用于不单峰的等级大小序列和 $k$ 等于全部等级数的边界。 [Lean 模块](StrongSperner.lean) · [链分布](../Chains/SOURCE_MAP.md)
