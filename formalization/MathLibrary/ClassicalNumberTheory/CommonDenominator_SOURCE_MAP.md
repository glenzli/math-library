# 公共分母的精确计算

对应[第十八章配题18.1](../../../books/classical-number-theory/18_logarithm_linear_forms_and_common_denominator_bounds.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十八章)、[Lean模块](CommonDenominator.lean)、[局部索引](../../source-anchors/book-classical-number-theory/common-denominator.jsonl)与[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ad-common-denominator.md)。

实际递归定义公共分母 D_n，证明任意正整数 k≤n 均整除 m 当且仅当 D_n 整除 m。使用实际自然数LCM与组合数给出配题全部结论：D₂=2,D₃=6,D₅=60, C(5,2)=10，因此长半乘积为60、短半为20，前者满足整除、后者不满足；3为实际漏掉的素因子，且不大于较长一半的长度。本批未宣称18.1一般指数界已证。

固定教材83557766cc91383beb8d514e1de88083b5494b33，与原文、配答字节一致；本地主线62d4a8d；Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。单目标严格编译，三公开声明独立公理复验仅标准公理，一项完整配题，无部分项。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.CommonDenominator
python3 verify_sources.py --index source-anchors/book-classical-number-theory/common-denominator.jsonl
```
