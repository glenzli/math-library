# m²+1 普通平方范数方程的最小解与全解

对应[第二十章配题20.2](../../../books/classical-number-theory/20_pell_equations_and_positive_quadratic_units.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十章)、[Lean模块](PellMSquareOne.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/pell-m-square-one.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-az-pell-m-square-one.md)。

对任意整数 m≥1，真实平方根 m²+1 的周期一来自已验真实连分数结论。正一基本单位(2m²+1,2m)直接验证方程与Mathlib最小性：任何 x>1 的正一解，取 y=|分母|，真实整数平方比较给 x≥my+1 及 y≥2m，故 x≥2m²+1。负一最小(m,1)由直接平方比较成立。所有正一正解由 Mathlib 基本单位全生成定理得到；负一正解除以 m+√D 后得非负坐标的正一单位，再乘回，精确双向分类。实际单位在实数上的乘法与次幂给原配答两族表达式，并验证负一单位的平方为正一单位。无额外参数前提，不重复实现 Mathlib 的正一全生成理论。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，八公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PellMSquareOne
python3 verify_sources.py --index source-anchors/book-classical-number-theory/pell-m-square-one.jsonl
```
