# Wilson等式与高斯整数最大公因子实例
对应[第二十一章配题21.4](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十一章)、[Lean模块](GaussianWilsonGCDExample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-wilson-gcd-example.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-gaussian-wilson-gcd-example.md)。

精确复用Wilson等式，经半阶乘平方同余求出模13较小根5并验证两根恰5和8。实际复商13/(5+i)=(5−i)/2，原配答的半整数平局合法取整q=2，真实余数3−2i、范数13恰为除数范数一半；不将该平局选择强说为Mathlib固定取整。第二复商为1+i且恰整除，实际Mathlib gcd相伴于3−2i，范数13，真实共轭乘积为13。固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，三公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.GaussianWilsonGCDExample
python3 verify_sources.py --index source-anchors/book-classical-number-theory/gaussian-wilson-gcd-example.jsonl
```
