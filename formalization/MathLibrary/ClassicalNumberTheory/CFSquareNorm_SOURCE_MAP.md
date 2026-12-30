# 实际平方根的渐近分数平方范数恒等式

对应[第二十章引理20.1](../../../books/classical-number-theory/20_pell_equations_and_positive_quadratic_units.md)、[Lean模块](CFSquareNorm.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/cf-square-norm.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-av-cf-square-norm.md)。

真实渐近分数的整数分子分母及前一对（初始为1,0）从已验的真实连续分数积分性得到。真实尾式的分母非零由无理性保证（若零则尾式等于零）；真实全商表达式给交叉等式，减去平方根的平方关系，余下无理根的一次整系数关系必为零系数，逐项得到原两个系数恒等式。再结合真实相邻渐近分数行列式，得到精确整数等式 p²−Dq²=(−1)^(n+1)Q_(n+1)，无额外假设。编号对象完整。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，两公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.CFSquareNorm
python3 verify_sources.py --index source-anchors/book-classical-number-theory/cf-square-norm.jsonl
```
