# 无记忆信道的实际块码与信息密度

本批对应《信息论》第十三章第 7–17 行及练习 13.5 和其完整配对题解，来源为 Git `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[有限块码](CodeModel.lean)构造真实条件输出积律和均匀消息的联合律，以整条消息译错为事件，核验平均误码和最大误码。

[扩展信息密度](InformationDensity.lean)精确处理行质量为零时的负无穷，并证明按真实联合律的期望、输出积边缘及块积似然恒等式。另证明独立候选在固定输出上的似然均值及单候选的阈值上界。

[偏二元擦除信道](ErasureDensity.lean)给出实际密度推送分布，并核验练习列出的全部概率和期望。

- [教材原文](../../../../../books/information-theory/13_noisy_channel_coding_and_random_codebooks.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十三章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/25-finite-noisy-channel-and-density.md)
