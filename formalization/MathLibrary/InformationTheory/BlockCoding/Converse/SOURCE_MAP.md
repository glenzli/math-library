# 有损块编码的有限块下界

本批对应《信息论》第十二章 §12.1 的确定性模板码与定理 12.1。教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[块码模型](Model.lean)以有限索引表示存储预算，并通过实际的编码器与解码器求联合律。块平均失真的定义和逐坐标期望相等。

[向量熵](VectorEntropy.lean)证明输入各坐标的边缘，以及复原可相关时的条件熵上界。证明对条件行应用向量熵的次可加性，再用数据处理将每个坐标的条件从整段复原缩到单个复原符号。

[有限块下界](Bounds.lean)沿用上一章的率失真定义与凸性，在每个实际坐标联合律上得到单字母信息下界，再对实际平均失真使用 Jensen 不等式。预算形式由率失真的非增性得到。

- [教材原文](../../../../../books/information-theory/12_lossy_block_coding_theorem.md)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/18-lossy-block-converse.md)
