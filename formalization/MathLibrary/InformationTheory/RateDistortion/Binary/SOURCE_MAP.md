# 二元 Hamming 率失真

本批对应《信息论》第十一章定理 11.2、例 11.3 以及练习 11.1、11.5。教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

[错误位与联合律](ErrorModel.lean)用可逆的异或变换把输入和复原改标为复原与错误。错误位为一的质量正是期望 Hamming 失真。反向联合律先构造复原和错误的乘积，再恢复输入。

[二元最优值](Optimality.lean)沿用有限测试信道的优化定义。互信息非负性与 Mathlib 的 `Real.binEntropy_strictMonoOn` 给出低失真下界；实际反向 PMF 达到下界，且可以在零源质量时补全条件行。最优常复原给出高失真和公平端点的零值。

[算例与配对题解](Examples.lean)给出四格联合律及两条指定的条件概率，验证正向独立翻转的严格差距，并用整数幂比较核对 $0.253$ 位的舍入。

- [教材原文](../../../../../books/information-theory/11_finite_source_rate_distortion.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十一章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/15-binary-hamming-rate-distortion.md)
