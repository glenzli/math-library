# 高斯整数真实除法、最大公因子与Bézout实例
对应[第二十一章配题21.1](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十一章)、[Lean模块](GaussianDivisionExample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-division-example.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-gaussian-division-example.md)。

真实复商为(29+7i)/10，实际最近格点高斯商3+i，余数−i，范数1小于除数范数10。精确验证原Bézout恒等式1=i(8+5i)+(1−3i)(3+i)，任意公共因子整除1，于是1为最大公因子，真实Mathlib gcd与1相伴。固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，三公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.GaussianDivisionExample
python3 verify_sources.py --index source-anchors/book-classical-number-theory/gaussian-division-example.jsonl
```
