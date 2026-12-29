# 满二叉前缀树的权重扰动

原文以 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 为准。编译使用 Lean 4.29.1 与 Mathlib 修订 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

| 教材对象 | Lean 声明 | 核对内容 |
| --- | --- | --- |
| 命题 9.2 | `FullTree.cost_change_bound`、`FullTree.optimal_cost_regret` | 对单棵满树证明带中点的成本界，再证明由概率表失配导致的最优成本增量界。 |
| 练习 9.4 及题解 | `FullTree.three_symbol_regret_example` | 构造两棵树，分别证明它们在给定概率表下最优，核对真成本和稳定界。 |

每棵满树的左、右分支产生不同的比特。不同符号各占一个叶，归纳证明两条码字之间不存在前缀关系。由树的叶数和路径深度证明 $1\le\ell\le K-1$。固定一棵树时，因两个权重向量总量相等，平移码长不会改变成本差。从而得到教材的单棵树界和两棵最优满树的增量界。

三叶情形的满树只有两种分支布置。无论布置如何，若浅叶权重为 $w_a$，单位总权重下的成本均为 $2-w_a$。实际以两棵树实现最大浅叶权重，用 $p$ 核对成本为 $1.55$ 和 $1.60$，增量 $0.05$ 小于界 $0.12$。

- [原文](../../../../../books/information-theory/09_huffman_trees_and_weighted_prefix_optimality.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第九章)
- [Lean 模块](Stability.lean)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/02-full-prefix-tree-stability.md)
