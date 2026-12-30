# 实际对数整数线性形式

对应[第十八章18.2原引理及证明](../../../books/classical-number-theory/18_logarithm_linear_forms_and_common_denominator_bounds.md)、[Lean模块](LogLinearForm.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/log-linear-form.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ai-log-linear-form.md)。

对整数正端点a<b及所有自然数n，真实I_n按两个二项式有限双和展开为整数系数Laurent单项式积分。中心项逐项求值及二项式对称性给出已定义的真实C_n，无虚设系数。非中心正指数端点差的分母是u≤n；负指数情形逐项利用整数系数中的a^u b^u因子消去端点负幂的分母。实际公共分母D_n由已证整除刻画提供其余u因子。有限求和后得到D_n(I_n−C_n L)为整数，明确构造有理余项R_n=整数/D_n；C_n是严格正的真实整数和。全部原引理结论完整，不提前计入18.5升级。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，三个公开声明独立公理复验仅标准公理。一个完整原引理，未修改公共入口，未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.LogLinearForm
python3 verify_sources.py --index source-anchors/book-classical-number-theory/log-linear-form.jsonl
```
