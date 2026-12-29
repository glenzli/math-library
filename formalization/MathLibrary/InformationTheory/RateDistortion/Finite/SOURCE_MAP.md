# 有限测试信道的率失真优化

本批对应《信息论》第十一章 §11.1 的定义与命题 11.1。教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[测试信道模型](Model.lean)沿用有限概率质量函数、联合律和按比特计的互信息。在所有满足失真预算的条件行上取下确界。选择扩展非负实数使空可行集的值为正无穷。有指定输入边缘的联合律可以由其条件行重建；零质量输入行使用任意固定复原值。

[优化与阈值](Optimization.lean)由逐行最小失真构造可行信道。概率行组成标准单纯形的积，失真不等式切出紧集，连续的互信息目标取到最小值。联合律与其边缘乘积在混合中均保持仿射，有限 log-sum 给出凸性。若最优值为零，复原独立于输入，失真是各常值复原代价的加权平均，因此最低常值代价就是零率阈值。

- [教材原文](../../../../../books/information-theory/11_finite_source_rate_distortion.md)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/14-finite-rate-distortion.md)
