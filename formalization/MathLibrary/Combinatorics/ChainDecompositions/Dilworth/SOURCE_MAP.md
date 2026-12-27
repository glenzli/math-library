# 有限偏序的 Dilworth 定理

本模块核验《序集与格》第 36 章定理 36.2 的第 45–51 行。该段在固定教材修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`、当前发布版本、工作树和独审结果树中逐字一致。来源索引保存固定修订的文件与行段 SHA-256，该段的原生 Math Workspace 锚点数为零。 [教材原文](../../../../../books/ordered-sets-and-lattices/36_dilworth_mirsky_and_chain_decomposition.md)

| 教材结论 | Lean 核验 |
| --- | --- |
| 宽度是最大反链的大小，并且是每个链划分的下界 | `width` 在有限偏序子集的幂集中取实际反链的最大大小，`exists_width_antichain` 证明最大值可达。`ChainPartition` 用满射标号描述非空链块，`block_isChain` 与 `existsUnique_block` 分别核验实际链性和唯一归属。反链的标号在 `antichainLabels_injective` 中形成单射。 |
| 存在恰有宽度那么多条链的划分 | `exists_chain_partition` 按有限子集强归纳。若有最大反链的上部与下部都为真子集，就把递归链划分按共同的反链点粘接。另一情形沿底部极小点到其上方极大点取一条链。这两个点至少命中每个最大反链之一，删去它们后宽度下降，最后把端点链加回。空偏序的宽度及链数均为零。 |
| 最大反链在每条最优链上恰取一点 | `antichain_intersects_once` 将反链的链标号单射升级为等基数双射。`dilworth` 给出链数的最小值以及实际达到等号的反链与划分。 |

教材通过二部图匹配和顶点覆盖证明定理。这里的 Lean 证据使用有限偏序的直接归纳。 [Lean 模块](WidthPartitions.lean)
