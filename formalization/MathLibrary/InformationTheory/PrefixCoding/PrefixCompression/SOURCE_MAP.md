# 有限二元前缀码的满树化

对应教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 中《信息论》第九章 §9.1 的满树化和最优解存在性。每个结果都使用有限非空符号表。编译使用 Lean 4.29.1 与 Mathlib 修订 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

`FullTree.compress_prefix_code` 按码字首位分组后递归。若两个分组都有符号，就连接两棵子树；若只有一个非空分组，就去掉这层分支。构造保留所有符号，且逐个码长都不增加。权重为正且某个码字确实缩短时，总代价严格下降。

满树的内部结点数加一等于叶数。单叶树给出零长度码字。其余满树的路径长度落在 $[1,K-1]$，其中 $K$ 是叶数。`FullTree.exists_optimal_full_tree` 在有限的可实现码长向量集合中取最小值。`FullTree.exists_optimal_prefix_tree` 再用逐码字的压缩界证明，该最小值也是全体前缀码的最小值。

- [原文](../../../../../books/information-theory/09_huffman_trees_and_weighted_prefix_optimality.md)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [Lean 模块](Compression.lean)
- [稳定锚页](../../../../source-anchors/book-information-theory/05-prefix-code-to-full-tree.md)
