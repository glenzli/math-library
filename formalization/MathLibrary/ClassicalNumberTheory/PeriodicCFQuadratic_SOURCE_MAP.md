# 最终周期的实际简单连分数蕴含二次整系数方程

对应[第十九章配题19.5](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十九章)、[Lean模块](PeriodicCFQuadratic.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/periodic-cf-quadratic.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-au-periodic-cf-quadratic.md)。

给定实际部分商最终周期，从其首项之后选同一周期，已验全部真实数字决定值定理令两实际全商相等。通过真实倒数递推逐次合成分式矩阵交叉等式，保持整数系数 A,B,C>0、E≥0；代回实际周期得到非零二次首系数C。每一步反向消去一个有限前缀：乘原分部平方，将下一全商方程改写为原全商二次式。下一常数项不能为零，否则非零无理数满足一次有理式；故新首系数仍非零。此处以严格前缀代换直接给出原数的整系数方程，不另调用原配答的域相等结论。无理性独立排除每一非零一次整系数方程。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，三公开声明独立公理复验仅标准公理，一个完整配题。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PeriodicCFQuadratic
python3 verify_sources.py --index source-anchors/book-classical-number-theory/periodic-cf-quadratic.jsonl
```
