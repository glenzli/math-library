# 一般有限信源的率失真操作刻画

本批对应《信息论》第十二章第 38 行。教材来源为 Git `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[右连续性](RightContinuity.lean)在固定互信息上界后，对紧的测试信道集合最小化平均失真，得到闭的失真预算集。通过这些集合与预算单调性，证明真实率失真函数在可行端点也右连续。扩展非负实数表述同时包含不可行预算处的无穷值。

[操作刻画](CodingLimit.lean)复用前批完整块码逆界和可达定理，对每个充分大的块长给出实际编码器与译码器。对渐近期望失真不超过预算的序列证明渐近率下界，不要求平均失真序列本身有极限。另构造实际码率收敛到互信息最优值的序列。

- [教材原文](../../../../../books/information-theory/12_lossy_block_coding_theorem.md)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/23-finite-operational-rate-distortion.md)
