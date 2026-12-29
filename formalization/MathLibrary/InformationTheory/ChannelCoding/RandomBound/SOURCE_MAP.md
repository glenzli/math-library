# 有限随机码表界

来源为《信息论》第十三章 Git `37c3c1b29ead8fc126872ee508b73188422f7a03`，本批对应第 21–33 行及练习 13.1、13.2 的完整配答。

[阈值译码与独立性](LikelihoodBound.lean)构造真实译码器，核对独立随机表不同坐标的联合律与概率并集界。[随机表](RandomTable.lean)证明真码字漏认项和每个错误候选的阈值上界，得到有限随机表的平均误码上界，并选出误码不超过该界的确定表。

[四次二元擦除信道](ErasureExample.lean)将真实输出的可见标记推送到已知二项律，核对指定阈值的精确概率。[二元无噪声码](NoiselessExample.lean)给出实际双射码以及随机编码界在满速率处的两个阈值分支。

- [教材原文](../../../../../books/information-theory/13_noisy_channel_coding_and_random_codebooks.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十三章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/26-noisy-random-codebook-bound.md)
