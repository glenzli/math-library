# 四符号 Huffman 合并与最优码长

原文以 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 为准。两道练习和题解的原始配对、闭行区间及内容 SHA-256 均见逐对象来源索引。编译使用 Lean 4.29.1 与 Mathlib 修订 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

| 教材对象 | Lean 声明 | 可复核结果 |
| --- | --- | --- |
| 练习 9.1 | `HuffmanExamples.decreasing_weight_example` | 三次合并的权重为 $3,6,10$，码字为 $0,10,110,111$，最优平均码长为 $19/10$。 |
| 练习 9.3 | `HuffmanExamples.tied_weight_examples` | 两次不同的并列处理分别产生码长 $(2,2,2,2)$ 和 $(1,2,3,3)$，最优平均码长均为 $2$。 |

每一步合并都有实际的子树和剩余森林。形式规则要求选出的两棵树各自的权重不大于任意剩余树的权重。按教材次序取四棵单叶树，逐步检验后得到最后的二元树与合并权重序列。

最优性还用任意四符号二元前缀码的 Kraft 界独立核对。若所有长度至少为二，直接得到加权下界。若出现长度一，则最多还有一个长度二，其他长度至少为三。把这些最低长度代回两组实际权重，分别得到未归一化下界 $19$ 和 $12$。选定的树都达到对应下界。这里核对的是两道四符号练习及其完整题解。

- [原文](../../../../../books/information-theory/09_huffman_trees_and_weighted_prefix_optimality.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第九章)
- [Lean 模块](Traces.lean)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/03-four-symbol-huffman-traces.md)
