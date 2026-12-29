# 低于容量的编码与删码

本批对应《信息论》第十三章第 35 行，以及练习 13.4 与完整配对答案。教材来源为 Git `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[低于容量可达](BelowCapacity.lean)在真实的联合积律下使用实际信息密度的有限样本集中性，再使用验收过的阈值随机编码界。具体消息数为指数的下取整，编码速率在每块一位的误差内逼近目标。对最大条件误码应用删码，并核对删码的速率损失。

[删码及百条消息的锐界](Expurgation.lean)用实际单射选出保留消息，构造改译码器，证明所有保留消息的条件误码不增加。严格阈值给 61 条下界，原条件误码列表总和给出的信息不足以保证更多。

- [教材原文](../../../../../books/information-theory/13_noisy_channel_coding_and_random_codebooks.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十三章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/27-noisy-achievability-expurgation.md)
