# 加一算术码的统一码长界

本批对应《信息论》第十章定理 10.2 的逐词界、平均码长界及单符号情形。教材固定为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[计数与似然](Types.lean)复用 Mathlib 的 `Sym.card_sym_eq_choose` 识别计数向量的精确数目。除去一个符号的计数后，其余计数也能确定整个向量，因此有多项式上界。用加一模型的阶乘质量与 Mathlib 的多项式展开，证明任意独立分布对一词的质量至多是该词加一质量的计数向量数倍。

[实际位长界](Bounds.lean)对最短格码长使用逐词概率比较。条件积归一化为块分布，交叉熵与独立积熵给出期望下界。按真实源求和保留严格的期望上界。字母表只有一个符号时，区间保持为单位区间并可使用空码字。

- [教材原文](../../../../../../books/information-theory/10_arithmetic_intervals_and_model_mismatch.md#104-概率表不知道时用已经读到的符号更新)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../../source-anchors/book-information-theory/13-universal-arithmetic-length.md)
