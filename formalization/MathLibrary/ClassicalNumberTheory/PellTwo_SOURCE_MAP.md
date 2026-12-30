# D=2普通平方范数方程最小解与前三组

对应[第二十章配题20.1](../../../books/classical-number-theory/20_pell_equations_and_positive_quadratic_units.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十章)、[Lean模块](PellTwo.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/pell-two.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ay-pell-two.md)。

真实根二周期一来自已验m²+1取m=1。正一基本单位(3,2)直接验证Mathlib的最小性，并精准调用Pell.IsFundamental.eq_pow_of_nonneg等现成定理，给全正解的双向分类。负一任一正解(u,v)乘逆单位√2−1得到(2v−u,u−v)，其范数一、第一个坐标正、第二个非负；仍可直接使用已验正一结构，再乘回得到全负一正解。两族实际代数实值是(3+2√2)^(n+1)和(1+√2)(3+2√2)^n，并证明(1+√2)²=3+2√2。直接精确核验共同递推(3u+4v,2u+3v)、正分母逐项严格递增，故首三组正一(3,2),(17,12),(99,70)，负一(1,1),(7,5),(41,29)，各为最初三组而不只是可用解。负一(1,1)显然是两个正整数坐标的最小值。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，十公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PellTwo
python3 verify_sources.py --index source-anchors/book-classical-number-theory/pell-two.jsonl
```
