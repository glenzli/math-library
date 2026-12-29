# 三元均匀信源的平方失真

本批对应《信息论》第十一章练习 11.3 及其配对题解。教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[最优性证明](Optimality.lean)使用 `Fin 3` 的均匀源与分别表示复原值零、二的布尔标签。实际平方损失表先确定两个预算阈值。最小预算迫使输入两端使用正确的确定行，中间行的互信息依其复原一质量写成二元熵差。反射保持该值，与反射信道混合得到公平中间行。有限率失真凸性给出它的最优性及实际最小值 $2/3$。

- [教材原文](../../../../../books/information-theory/11_finite_source_rate_distortion.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十一章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/16-ternary-square-rate-distortion.md)
