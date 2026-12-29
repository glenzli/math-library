# 五符号前缀码的平均和最大码长

本批对应 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 中的练习 9.5 和配对题解。编译使用 Lean 4.29.1 和 Mathlib 修订 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

在正文的权重 $(8,5,4,2,1)$ 上，复用四符号批次的贪心合并关系，逐步核对合并权重 $3,7,12,20$。实际 Huffman 树的码字为 $0,10,110,1110,1111$。构造另一份含五个三比特码字的前缀码，以相同的归一化权重比较。

| 编码 | 平均码长 | 最大码长 |
| --- | ---: | ---: |
| Huffman | $21/10$ | $4$ |
| 定长三位 | $3$ | $3$ |

若五个码字均至多两位，每项 Kraft 权重至少为 $1/4$，总和至少为 $5/4$，违反 Kraft 界。定长三位码因此达到了最佳最大码长。

- [原文](../../../../../books/information-theory/09_huffman_trees_and_weighted_prefix_optimality.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第九章)
- [Lean 模块](MaximumLength.lean)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/04-huffman-average-and-max-length.md)
