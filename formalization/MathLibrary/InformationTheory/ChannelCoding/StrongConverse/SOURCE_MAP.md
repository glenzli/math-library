# 有限信道的强逆定理

本批对应《信息论》第十四章第 44–54 行、习题 14.5 及配对解答，使用 Git 固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[独立行的矩](ReferenceMoments.lean)把固定码字的实际输出分布识别为各行概率积，逐项核验条件均值、方差和 Chebyshev 尾界。

[有限码表和固定间隔](StrongBound.lean)将尾界与共同输出参照的预算合并，证明正确译码概率的有限上界及两种误码率的极限。

[收缩间隔](ShrinkingMargin.lean)核验变动间隔与临界平方根尺度，包括正方差时上界的局限和零方差时的极限。

- [教材原文](../../../../../books/information-theory/14_capacity_radius_and_strong_converse.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十四章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/31-noisy-channel-strong-converse.md)
