# 高斯整数真实最大公因子与四个相伴元
对应[第二十一章配题21.2](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十一章)、[Lean模块](GaussianGCDAssociateExample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-gcd-associate-example.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-gaussian-gcd-associate-example.md)。

实际差式9+3i−(6+2i)=3+i是Bézout等式，6+2i=2(3+i)。3+i整除两原数，任意公共因子整除差，实际Mathlib gcd与3+i相伴。依据真实四单位分类，精确证明全部相伴元为3+i、−3−i、−1+3i、1−3i，四者互异且范数全为十。固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，两公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.GaussianGCDAssociateExample
python3 verify_sources.py --index source-anchors/book-classical-number-theory/gaussian-gcd-associate-example.jsonl
```
