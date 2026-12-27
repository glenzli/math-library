# 不交并的偏序维数

本模块对应《序集与格》第三十四章练习 4 第 69–73 行及题解第 1595–1599 行。索引保留已发布快照 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整份文件和区段 SHA-256。源文件原生 Math Workspace 锚点数为零，题目与题解通过原有 Markdown Book 标识配对。[教材第三十四章](../../../../../books/ordered-sets-and-lattices/34_order_dimension_critical_pairs_and_alternating_cycles.md) · [配对题解](../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md#第三十四章)

| 题解步骤 | Lean 对应 |
| --- | --- |
| 任一全局实现族可限制到各块 | `restrict_realizer` 在实际依赖和偏序 `Sigma Q` 上把每份扩张限制到第 $i$ 块，所得交关系恰是块内偏序。 |
| 跨块不可比点给出下界二 | `different_blocks_incomparable` 验证两种比较都不存在。`two_le_realizer_card` 在实际实现族中找到翻转这两个方向的不同下标。 |
| 各块实现族可以补齐到共同长度 | `repeatIndex` 保留所有原下标，并在多出的下标重复首份扩张。`pad_realizer` 验证交关系保持不变。 |
| 第一份按块正序，第二份按块逆序 | `combined_same` 保持每个扩张的块内次序。`combined_cross_blocks` 核对前两份扩张中跨块比较的两个相反方向。`combined_realizer` 逐点对验证交关系恰为不交并偏序。 |
| 维数为各块维数与二的最大值 | `dimension_spec` 给出最小的正实现族大小。`dimension_exact` 对至少两个非空有限块证明等式。 |

独立有限枚举核对了两个不同大小的链、反链与链及单点的不交并、以及标准例 $S_3$ 与单点的不交并，其维数分别为二、二、三。实现族的关系与有限偏序存在性复用既有模块。[实现族](../CriticalPairs/Realizers.lean) · [有限偏序的实现族存在性](../Existence/FiniteRealizers.lean)
