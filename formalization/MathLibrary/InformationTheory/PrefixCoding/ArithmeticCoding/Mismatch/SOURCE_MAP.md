# 算术编码的模型失配

这一批对应《信息论》第十章 §10.3 与练习 10.4。原文固定在 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[块期望](Expectation.lean)从模型块分布构造实际条件区间，取其中最短二进制格的位长，再按源分布加权。正源质量的块也须有正模型质量。严格上界来自正源质量的项，交叉熵使用书库已有的熵和相对熵。对有记忆的模型，每一步使用该块已经读到的前缀，整块负对数由条件负对数相加。

[独立积与练习 10.4](Independent.lean)验证每个坐标的边缘分布，得到独立块的交叉熵随块长线性增长。正块长时，每符号余量在 $[0,2/n)$ 内。偏置模型的公平源极限为 $2-\tfrac12\log_2 3$，相对正确模型的增量即 $D(p\|q)$，约 $0.2075$ 比特。

- [教材原文](../../../../../../books/information-theory/10_arithmetic_intervals_and_model_mismatch.md)
- [配对题解](../../../../../../books/information-theory/SOLUTIONS.md#第十章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../../source-anchors/book-information-theory/11-arithmetic-model-mismatch.md)
