# 加一预测下的算术编码

本批对应《信息论》第十章式 (10.4)、条件质量的阶乘公式及练习 10.6、10.7。教材固定为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[条件模型](Model.lean)以每个符号在前缀中的出现次数为输入，证明归一化与正性。追加一个符号时，质量的分子多出该符号的新计数因子，分母多出前缀长度加字母表大小。由此得到精确阶乘公式。给定块长，从最短格的中点用同一张条件表逐级解码。

[两道配对题解](Examples.lean)验证三元 $aab$ 的模型质量与计数组概率上界，以及全零块的区间与精确最短码长。三元计数向量的数目沿用 Mathlib 的 `Sym.card_sym_eq_choose`。任意字母表及块长的统一冗余界仍待形式化。

- [教材原文](../../../../../../books/information-theory/10_arithmetic_intervals_and_model_mismatch.md)
- [配对题解](../../../../../../books/information-theory/SOLUTIONS.md#第十章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../../source-anchors/book-information-theory/12-add-one-arithmetic-coding.md)
