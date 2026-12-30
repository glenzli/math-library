# 对数线性形式系数及误差根极限（完整）

对应[第十八章配题18.5](../../../books/classical-number-theory/18_logarithm_linear_forms_and_common_denominator_bounds.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十八章)、[系数与根极限模块](LogCoefficientRootLimit.lean)、[实际整数有理逼近模块](LogRationalApproximation.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/log-coefficient-root-limit.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ah-log-coefficient-root-limit.md)。

实际 C_n 二项式和、Cauchy–Schwarz 两边夹逼、根极限、实际正商 I_n/C_n 的精确根极限、同比缩放不变已严格证明。此前一般线性形式引理现在也已完整验核，实际 A_n=D_n C_n 为正整数，B_n=−D_nR_n 为整数，真实恒等式 L−B_n/A_n=I_n/C_n 由原式推出；实际整数序列存在性和误差根极限不再附加前置恒等式假设。此前 partial 证据保留且升级为同一完整配题，不新增第二索引对象。

固定教材83557766cc91383beb8d514e1de88083b5494b33与原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单目标严格编译，九公开声明独立公理复验仅标准公理。未修改公共入口，未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.LogRationalApproximation
python3 verify_sources.py --index source-anchors/book-classical-number-theory/log-coefficient-root-limit.jsonl
```
