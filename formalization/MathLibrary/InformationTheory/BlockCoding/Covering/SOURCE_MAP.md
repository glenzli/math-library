# 随机模板的覆盖概率

本批对应《信息论》第十二章定理 12.2 证明中的有限似然比较，以及练习 12.3 与其配对题解。原文固定于 Git `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[条件积律和似然比较](Likelihood.lean)从测试信道的真实输出边缘定义信息密度，证明其期望等于互信息。逐字比较条件与输出边缘的积质量，并在满足信息密度上界的集合上求和。

[随机模板事件](Events.lean)由独立积律推出未命中概率，验证上取整模板数的指数界，以及对输入律平均后单列坏段的失败界。条件好集合质量如何从独立样本集中性得到，以及如何选定确定性块码，属于定理 12.2 的后续证明步骤。

- [教材原文](../../../../../books/information-theory/12_lossy_block_coding_theorem.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十二章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/20-lossy-random-template-cover.md)
