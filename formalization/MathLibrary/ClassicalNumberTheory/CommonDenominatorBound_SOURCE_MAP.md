# 公共分母的一般指数界

对应[第十八章18.1原引理及证明](../../../books/classical-number-theory/18_logarithm_linear_forms_and_common_denominator_bounds.md)、[Lean模块](CommonDenominatorBound.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/common-denominator-bound.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ae-common-denominator-bound.md)。

实际公共分母的整除刻画来自已验核的 CommonDenominator 模块。对每个不超过 n 的正整数 m 和每个素数 p，检查 m 的 p 阶素幂。若素幂超过较长半 ceil(n/2)，其前一层不超过该半，且两半相加产生该处进位，使用 Mathlib 的准确计数公式 Nat.factorization_choose 得到剩余一层由二项式系数提供。由实际因子化整除刻画得到原文 D_n | D_ceil(n/2) * choose(n,floor(n/2))。使用 Mathlib 的偶数、奇数二项式界得到 4^floor(n/2)，再强归纳证明一般 D_n ≤ 4^n。未将局部标准依赖重复实现。本批一个完整原引理，无部分项。

固定教材83557766cc91383beb8d514e1de88083b5494b33与当前原文一致，本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译和四公开声明独立公理复验仅标准公理。未修改公共入口，未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.CommonDenominatorBound
python3 verify_sources.py --index source-anchors/book-classical-number-theory/common-denominator-bound.jsonl
```
