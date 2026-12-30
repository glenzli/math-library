# 实际正积分的精确指数极限

对应[第十八章配题18.4](../../../books/classical-number-theory/18_logarithm_linear_forms_and_common_denominator_bounds.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十八章)、[Lean模块](LogIntegralRootLimit.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/log-integral-root-limit.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ag-log-integral-root-limit.md)。

使用已验证的实际 I_n 积分。真实核函数在几何平均数内点达到 M=(sqrt(b)−sqrt(a))²，利用实际代数差恒等式并逐点积分比较得到上界 log(b/a)M^n。对任意 0<t<M，连续性给出一个真实正长度内点邻域，给出积分下界 Ct^n，C 为该区间对数积分且严格正。常数 n 次方根趋1，严格推出实际 I_n 的 n 次方根趋 M。该结论仅针对原积分，不声称 D_n I_n 的精确指数极限。对所有实数 0<a<b 成立，包含题设整数。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，五公开声明独立公理复验仅标准公理，一个完整配题，无部分项。未修改公共入口，未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.LogIntegralRootLimit
python3 verify_sources.py --index source-anchors/book-classical-number-theory/log-integral-root-limit.jsonl
```
