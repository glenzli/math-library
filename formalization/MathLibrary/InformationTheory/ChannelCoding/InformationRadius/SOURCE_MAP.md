# 容量最优输出与信息半径

本批对应《信息论》第十四章第 7–24 行，教材固定于 Git `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[有限行相对熵分解](Divergence.lean)使用已验证的有限 KL 与信道输出公式，将行相对熵的加权平均拆为互信息和实际输出的边缘相对熵。

[最优输出和信息半径](Optimum.lean)构造实际输入概率混合，核验新输出字母的熵增益、容量最优处的支持与方向导数、正输入概率行的取等条件，以及保留无穷值的最小最大表达式。

- [教材原文](../../../../../books/information-theory/14_capacity_radius_and_strong_converse.md)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/29-channel-information-radius.md)
