# 根六、根七实际连分数及最小周期

对应[第十九章配题19.1](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十九章)、[Lean模块](SqrtCFSixSeven.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-six-seven.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-at-sqrt-cf-six-seven.md)。

真实平方根六实例化已证明的 m²+2 族，m=2，直接得到实际状态 (2,2),(2,1)，第三返回，真实整数部二、数字2,4及最小正周期二。根七直接由非平方与平方夹逼，结合真实递推及真实全商，计算 (2,3,1),(1,2,1),(1,3,1),(2,1,4) 及第五回首；前三正偏移均不返回。用实际全商前推和余数归约得到整个真实连分数的 Mathlib 流 [2;overline(1,1,1,4)]。任一周期小于4会将前三个1中的一个映到末位4，矛盾。两例末项均4，末状态分母一。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，三公开声明独立公理复验仅标准公理，一个完整配题。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFSixSeven
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-six-seven.jsonl
```
