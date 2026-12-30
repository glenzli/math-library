# D=3普通平方范数方程的完整配题

对应[第二十章配题20.4](../../../books/classical-number-theory/20_pell_equations_and_positive_quadratic_units.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十章)、[Lean模块](PellThree.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/pell-three.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ax-pell-three.md)。

整数平方模3只可能0或1，故负一无任何整数解。根三实际最小周期二通过已验m²+2取m=1得到；与真实部分商流相符。正一基本单位(2,1)直接满足方程及Mathlib Pell.IsFundamental 的严格最小性；所有正整数解的双向刻画由现成 Pell.IsFundamental.eq_pow_of_nonneg 及正坐标次幂性质给出，不重复一般理论。实际Mathlib乘法及根三平方关系给每个正坐标单位的实值正次幂表达式，前两组(2,1),(7,4)和整数范数一均验证。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，七公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PellThree
python3 verify_sources.py --index source-anchors/book-classical-number-theory/pell-three.jsonl
```
