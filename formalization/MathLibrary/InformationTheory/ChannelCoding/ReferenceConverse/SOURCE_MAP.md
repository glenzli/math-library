# 共同参考分布与有限码长译码

本批对应《信息论》第十四章第 28–40 行、习题 14.2 及配对解答，使用 Git 固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[参考译码界](ReferenceBound.lean)逐点验证参考似然比、支撑和阈值乘法界。确定译码器的每个区域只分到同一个输出积概率律中的一部分质量。

[半擦除信道](ErasureSuccess.lean)通过真实输出积律建立可见标记的二项计数，验证严格阈值和成功率的有理数上界。

- [教材原文](../../../../../books/information-theory/14_capacity_radius_and_strong_converse.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十四章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/30-noisy-reference-decoding-bound.md)
