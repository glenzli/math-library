# 正积分方法与对数无理性

对应[第十八章18.3原定理及证明](../../../books/classical-number-theory/18_logarithm_linear_forms_and_common_denominator_bounds.md)、[Lean模块](LogIrrational.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/log-irrational.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-aj-log-irrational.md)。

对实际端点 a,b 及 I_n、C_n、D_n 和之前已证整数对 A_n,B_n，逐项核对严格正差 A_n L−B_n=D_n I_n，利用 D_n≤4^n、实际 I_n≤LM^n 得指数上界 L(4M)^n。若4M<1，则其趋零；有理反设下把真分母乘回，得到严格介于0与1的实际整数矛盾。相邻端点的平方根恒等式和原充分条件定量上界证明全部相邻正整数比对数无理，特化 log2。未借用其他对数无理性定理，未声称充分条件必要。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，六公开声明独立标准公理复验，一个完整原定理，无部分项；未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.LogIrrational
python3 verify_sources.py --index source-anchors/book-classical-number-theory/log-irrational.jsonl
```
