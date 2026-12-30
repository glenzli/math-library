# 部分商有界与统一误差下界

本批对应 [第十四章练习14.4和14.5](../../../books/classical-number-theory/14_best_irrational_approximations_and_hurwitz_constant.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十四章)，[Lean 模块](PartialQuotientBounds.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/partial-quotient-bounds.jsonl) 与 [稳定来源锚](../../source-anchors/book-classical-number-theory/appendix-m-partial-quotient-bounds.md)。

实际渐近分数的归一化误差先由完全商公式化成倒数。大部分商给严格上界，无穷多个满足阈值的指标与分母趋于无穷合用，给出任意大正分母的互素近似。无界时先构造任意有限前缀的上界，再推出任意阈值的共尾性；全部归一化误差非负且对任意正阈值、任意分母界有更小误差，是下极限为零的等价量词表达。反之有界部分商给完全商严格上界、前一分母比不超过一，得到实际渐近分数严格下界。证明每个正整数分母均夹在相邻分母之间，应用第二类最佳逼近转为全域严格分数误差下界；最后证明统一正归一化误差下界与有界部分商的充要判据。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与当前本地主线 62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a、工作区教材原文件字节一致。Lean 4.29.1，Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。复用前两批未变的五个隔离 olean，本模块警告作错的严格单目标编译，九公开声明公理复验仅标准公理。两道完整配题，零直接标准库复用或部分项，未改公共入口及全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PartialQuotientBounds
python3 verify_sources.py --index source-anchors/book-classical-number-theory/partial-quotient-bounds.jsonl
```
