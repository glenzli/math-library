# 高斯整数真实欧氏除法的精确半范数界

对应[第二十一章命题21.2](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[Lean模块](GaussianHalfDivision.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-half-division.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-be-gaussian-half-division.md)。

真实Mathlib高斯商两坐标等于复商各坐标的round。分别使用已有abs_sub_round绝对误差上界1/2，平方后相加得到固定原书常数1/2（而非Mathlib现成的弱界严格小于1）。真实余数由mod定义计算，复数乘法范数等式及非零除数给整数形式2N(r)≤N(b)，严格下降N(r)<N(b)，精确的存在表达式取真实商与余数。非负整数范数良基性证明有限下降。无重复基础除法定义。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，四公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.GaussianHalfDivision
python3 verify_sources.py --index source-anchors/book-classical-number-theory/gaussian-half-division.jsonl
```
