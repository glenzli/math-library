# 高斯整数奇偶整除及真实范数素因子指数
对应[第二十一章配题21.5](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十一章)、[Lean模块](GaussianParityNormMultiplicity.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-parity-norm-multiplicity.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-gaussian-parity-norm-multiplicity.md)。

精确实现实际GaussianInt中1+i整除坐标同奇偶的双向判据及平方整除坐标皆偶的双向判据。对任意非零z，复用已验证的1+i素性、Mathlib有限重数分解，以真实multiplicity得到z=(1+i)^e w；w不被该素因子整除，故范数为奇数。范数乘法性证明N(z)=2^eN(w)，并严格核验实际padicValNat 2 N(z)=e。固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，三公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.GaussianParityNormMultiplicity
python3 verify_sources.py --index source-anchors/book-classical-number-theory/gaussian-parity-norm-multiplicity.jsonl
```
