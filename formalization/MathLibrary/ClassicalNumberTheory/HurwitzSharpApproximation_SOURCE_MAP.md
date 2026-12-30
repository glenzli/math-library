# Hurwitz 逼近与黄金比例锋利性

本批对应 [第十四章定理14.2及其完整原证明](../../../books/classical-number-theory/14_best_irrational_approximations_and_hurwitz_constant.md)，[Lean模块](HurwitzSharpApproximation.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/hurwitz-sharp-approximation.jsonl) 和 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-o-hurwitz-sharp-approximation.md)。

相邻真实分母比满足下一部分商加前比倒数。两项归一化误差若均不小于阈值，原加权恒等式和精确代数比较给分母比不超过黄金比例；因实际整数分母之比有理，等号不能发生，下一比递推立即推出三个归一化误差不可能都不小于阈值。任意大互素正分母的严格 Hurwitz 逼近由实际分母趋于无穷和最近三个指标构造。黄金比例的完全商自身固定，实际部分商恒为一，分母为 Fibonacci 数。实际前一分母比自第一步落入压缩区间，倒数差给 4/9 压缩并收敛至 1/φ；实际渐近分数归一化误差因此趋于 1/√5。全体分母夹逼和第二类最佳逼近给全域误差下极限的下侧，实际渐近分数提供任意大分母的邻域达到。故对任意更小的正数 c，在实际无理数 φ 上所有充分大的正整数分母均不满足 c/q² 的逼近界，证明统一常数不能降低。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与本地主线 62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a 及当前工作区原文件字节相同。Lean 4.29.1、Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。复用前七个未变隔离 olean，严格单目标编译；十五个公开声明（十三定理，两个定义）公理复验均只允许标准公理。新增一个完整主定理，不拆计证明子步骤；无直接标准库复用或部分项。不改公共入口、不作全量编译。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.HurwitzSharpApproximation
python3 verify_sources.py --index source-anchors/book-classical-number-theory/hurwitz-sharp-approximation.jsonl
```
