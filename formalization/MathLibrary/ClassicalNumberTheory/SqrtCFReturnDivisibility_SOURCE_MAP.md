# 平方根周期分母一的精确判据

对应[第十九章式(19.5)及证明](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[Lean模块](SqrtCFReturnDivisibility.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-return-divisibility.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ap-sqrt-cf-return-divisibility.md)。

在任意实际正索引约化状态，Q_j=1 时由 P_j 的严格区间夹逼得 P_j=a_0，整移全商 x_j=α+a_0 的小数部分与 α 相同，实际下一项返回 x_1。反向实际任意正返回前项由已证原式(19.4)得分母一。用已证实际全商最小周期的周期性，除法约模可把返回索引约至小于周期的余数；非零余数矛盾于最小正返回，故且仅故真实最小周期整除索引。由已证最小周期存在及最小性，原式(19.5)全部双向结论无额外假设。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，三公开声明独立公理复验仅标准公理，一个完整原公式；未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFReturnDivisibility
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-return-divisibility.jsonl
```
