# 算术编码的条件切分

核对《信息论》第十章 §10.1 与式 (10.1)，教材固定为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`。验证使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[区间模型](Intervals.lean)按有限字母表的固定顺序计算严格在某符号之前的累计概率，以及包含该符号的累计概率。两者给出子区间的左右端点。验证每个点恰落入一条非空分支、子区间宽度等于父区间宽度乘以该符号概率，以及任意两个不同的等长词得到不相交的区间。逐层解码使用同一条件表和已知剩余块长。

[块概率模型](BlockLaw.lean)从任意有限归一化块分布定义前缀边缘。求和的分支划分给出条件比率。零质量前缀可用均匀回退，宽度仍保持为零。归纳验证对每个不超过指定块长的前缀，条件概率乘积、区间宽度和前缀边缘相等。对完整块，边缘恰等于原来赋给该块的权重。

- [教材原文](../../../../../../books/information-theory/10_arithmetic_intervals_and_model_mismatch.md)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../../source-anchors/book-information-theory/09-arithmetic-interval-partitions.md)
