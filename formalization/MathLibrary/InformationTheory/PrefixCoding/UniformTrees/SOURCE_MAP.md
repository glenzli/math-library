# 等概率最优前缀树的深度分布

本批对应教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 中的练习 9.2 和原配对题解。构建固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

先找到满树最深的一对兄弟叶。若最浅叶比这对叶浅至少两层，则它在该兄弟子树之外。形式构造收缩兄弟位置，并把移出的标签放到最浅叶分裂后产生的一个新叶上。原符号多重集保持，总路径长度严格下降。因为每个符号等概率，这也严格降低平均长度。

因此最浅深度 $d$ 与最大深度最多相差一。满树的 Kraft 等式通过左右子树的归纳证明。若两个深度分别有 $s,t$ 个叶，则有 $s+t=K$、$2s+t=2^{d+1}$。结合 $s>0$，由 `Nat.log2` 的上下界定理得到 $d=\lfloor\log_2 K\rfloor$，并求得题解的计数。结论明确覆盖 $K$ 是二的幂时只有一层叶的情形。

- [教材原文](../../../../../books/information-theory/09_huffman_trees_and_weighted_prefix_optimality.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第九章)
- [Lean 模块](DepthCounts.lean)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/07-uniform-prefix-tree-depths.md)
