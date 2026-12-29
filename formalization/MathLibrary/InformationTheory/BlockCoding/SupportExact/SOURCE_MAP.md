# 支持字数与零失真

本批对应《信息论》第十二章第 42 行，教材修订为 `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[有限支持与精确零失真](HammingSupport.lean)把输入和复原字母嵌入同一标签集合。独立源块的正概率支持由各坐标的源支持刻画。逐字正确恢复使编码器在该支持上为单射，给出模板数的下界。若复原字母表含有每个受支持源字母，则可直接给支持字编号并达到下界。

[零预算的极限率](ZeroLimit.lean)证明每个零失真测试信道在正概率行上逐字母恢复源标签，因而其互信息恰为源熵。一般操作定理给出实际码率趋于源熵、期望失真趋于零的码序列及渐近逆界。

- [教材原文](../../../../../books/information-theory/12_lossy_block_coding_theorem.md)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/24-supported-hamming-recovery.md)
