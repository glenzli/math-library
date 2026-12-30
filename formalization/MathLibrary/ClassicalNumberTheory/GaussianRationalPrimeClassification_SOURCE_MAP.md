# 一般有理素数在高斯整数环内三分定理
对应[第二十一章定理21.4](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[Lean模块](GaussianRationalPrimeClassification.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-rational-prime-classification.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-gaussian-rational-prime-classification.md)。

精确证明原编号定理的全部三条：任意自然素数p，p=2的分歧等式及1+i不可约复用此前已验收素性实例；p模4余3时精确复用Mathlib高斯惰性定理；p模4余1时复用Mathlib平方和定理，构造实际高斯整数z与共轭，两者乘积为p、两范数皆p、范数素性推出高斯素性且用四单位分类排除相伴。源锚覆盖44–58行；后续未编号全部高斯素元素分类推论不计。固定教材83557766cc91383beb8d514e1de88083b5494b33与当前原文一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，两公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.GaussianRationalPrimeClassification
python3 verify_sources.py --index source-anchors/book-classical-number-theory/gaussian-rational-prime-classification.jsonl
```
