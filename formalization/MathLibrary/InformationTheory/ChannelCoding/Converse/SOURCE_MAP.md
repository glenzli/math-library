# Fano 逆定理与有限信道的操作容量

本批对应《信息论》第十三章第 39–54 行，以及练习 13.3 和完整配对题解。教材固定于 Git `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[有限 Fano](FiniteFano.lean)在真实联合律上加入错误指示量，逐个核验正确及错误分支的条件支持，得到精确有限式。[块信道逆界](ChannelConverse.lean)用条件积熵和输出熵次可加性处理相关输入，建立块互信息和容量的关系，并核对习题中的有理误码下界。

[操作容量](CapacityCharacterization.lean)证明任意可靠率不超过单次容量，并对正容量与零容量构造达到相应结论的可达码。这里的码率和误码都取自实际确定性码的有限块模型。

- [教材原文](../../../../../books/information-theory/13_noisy_channel_coding_and_random_codebooks.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十三章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/28-finite-fano-and-capacity.md)
