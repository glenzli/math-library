# 布尔格括号链的起点计数

本模块核验《序集与格》第 59 章推论 59.1 的第 27–33 行。教材固定在 Git 修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`，原文与已发布版本和独审结果树逐字一致。章节没有 Math Workspace 原生对象锚点，索引采用文件及行段的 SHA-256。 [教材原文](../../../../../books/ordered-sets-and-lattices/59_boolean_bracket_matching_and_explicit_symmetric_chains.md)

| 教材结论 | Lean 核验 |
| --- | --- |
| 中层及以下的秩 $r$，链在起点秩不超过 $r$ 时恰与该层相交一次 | `ActualRecord` 只包含真实扫描能取得的记录。`rankLayerEquivRecords` 把秩层字串送到它的实际记录，逆映射用记录及游标 $r-p$ 恢复字串，其中 $p$ 为配对数和起点秩。 |
| 起点秩不超过 $r$ 的记录数为 $\binom n r$ | `rankLayerEquivSubsets` 取每个字串的一位集合，将秩 $r$ 对应到基数 $r$ 的子集。标准的 `Fintype.card_finset_len` 给出计数。 |
| 恰在秩 $r$ 开始的链数为 $\binom n r-\binom n{r-1}$ | `splitStarts` 将起点秩不超过 $r$ 的记录分成低于 $r$ 和等于 $r$ 两类。`no_start_below_zero` 给出零秩下方的空类型。`lowerLayerSize` 在 $r=0$ 取零，正秩取上一层的二项式系数。`starts_zero_card` 核得秩零恰有一条起始链。 |
| 每条起点秩为 $p$ 的链长 $n-2p+1$，总链数 $\binom n{\lfloor n/2\rfloor}$ | `cursorEquivFiber` 将合法游标与实际记录的所有字串一一对应。`chain_length` 用配对位置数和未配位置数算出链长。`total_chain_count` 在中层使用同一个秩层双射。 |

记录、恢复函数和候选字串的秩均来自 [实际栈配对](../Matching.lean)。
