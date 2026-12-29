# 二元率失真的码率和导数

本批对应《信息论》第十一章练习 11.2、11.4 及其配对题解。教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[隔位保存](AlternatingCopy.lean)明确给出每对输入位的编码和解码。利用丢弃位的公平边缘与已有 Bernoulli 计数期望，证明任意正数个位对的期望失真为 $1/4$，直接码率为 $1/2$。用二元率失真公式与已有的熵舍入证明得到 $R(1/4)$ 的精确式与三位小数。

[导数和拐点](Derivatives.lean)先从真实率函数限制到低失真开放区，用 Mathlib 的二元熵导数求一、二阶导数。左侧邻域使用低失真公式，右侧邻域使用常值分支；两侧分别求导，验证负的左斜率和零右斜率，并沿用一般率失真凸性证明。

- [教材原文](../../../../../books/information-theory/11_finite_source_rate_distortion.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十一章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/17-binary-rate-distortion-applications.md)
