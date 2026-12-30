# 平方根周期的末数字与有限上界

对应[第十九章配题19.4](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十九章)、[Lean模块](SqrtCFPeriodBound.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-period-bound.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-as-sqrt-cf-period-bound.md)。

真实正索引约化状态分母一时，已验实际返回与末项定理给整数部2a0；反向Q≥2及严格P<α给实际全商<α<a0+1≤2a0，排除该数字。真实最小周期内的整数状态若重复，则将两个真实相同全商同步前推至较晚索引的首次返回，使较早索引提前正返回，与最小性矛盾。实际最小周期的索引单射至已验有限整数矩形，由矩形真实基数得原上界 floor√D · floor(2√D)。原配答全部结论，无额外周期假设。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，三公开声明独立公理复验仅标准公理，一个完整配题。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFPeriodBound
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-period-bound.jsonl
```
