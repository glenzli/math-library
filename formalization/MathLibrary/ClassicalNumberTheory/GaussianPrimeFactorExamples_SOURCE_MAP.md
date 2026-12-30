# 高斯整数五个素数分解实例
对应[第二十一章配题21.3](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十一章)、[Lean模块](GaussianPrimeFactorExamples.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-prime-factor-examples.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-gaussian-prime-factor-examples.md)。

实际GaussianInt分解2=−i(1+i)²，因子1+i为素且与共轭相伴；3复用Mathlib三模四惯性定理仍素，且所有整除3的素元素都与3相伴。13、17、29精确分解成原配答的共轭素因子；因其范数为对应有理素数，故不可约即素；依四单位分类严格排除三个共轭对相伴，恰后三种对应两个不相伴的素因子。固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，两公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.GaussianPrimeFactorExamples
python3 verify_sources.py --index source-anchors/book-classical-number-theory/gaussian-prime-factor-examples.jsonl
```
