# 二进制格前缀编码

本批对应《信息论》第十章 §10.2 的格子包含与解码结论，以及练习 10.1、10.5。教材固定为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，编译使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[编码模块](Encoder.lean)验证公平条件表生成的区间就是同名的二进制格。若一个格包含另一个格，外格位长不超过内格位长。取内格位串的相应前缀，两个同层格的交集含有内格的中点；由于不同同层格互不相交，这个前缀必须等于外格位串。反向用区间切分的嵌套性。

对同一已知块长，不同块的区间互不相交，因而可用格组成前缀码。解码用格子的中点，并复用区间模型的逐级解码定理。对正质量的词选用最短格，由已验收的位长定理得到最短长度界。

[算例模块](Examples.lean)核对公平源的 $010$ 及所有同名格，以及重复概率为 $3/4$ 的有记忆模型中 $0011$ 的四个区间、块概率 $9/128$ 和最短码 $0101$。

- [教材原文](../../../../../../books/information-theory/10_arithmetic_intervals_and_model_mismatch.md)
- [配对题解](../../../../../../books/information-theory/SOLUTIONS.md#第十章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../../source-anchors/book-information-theory/10-arithmetic-grid-code.md)
