# 短块模板的实际码率和失真

本批对应《信息论》第十二章例 12.3 和练习 12.1、12.4、12.5。教材与题解固定为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[整数索引下界](IndexBudget.lean)将定理 12.1 用于长度十的公平输入，对理论率的精确表达式作整数幂比较。上取整得到至少 24 个索引，整数索引位数至少为五。另核对题解中的小数舍入。

[短码算例](Templates.lean)以实际的编码和解码函数实现全零模板、二位最近模板两种模型。全零模型的均值与最大值分别计算，并核验最大值所在事件的确切概率。二位码逐项核对最近模板条件、期望失真、码率及相对率失真值的差距。

- [教材原文](../../../../../books/information-theory/12_lossy_block_coding_theorem.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十二章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/19-lossy-block-template-examples.md)
