# 平方根周期的真实末项

对应[第十九章式(19.4)及证明](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[Lean模块](SqrtCFLastState.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-last-state.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ao-sqrt-cf-last-state.md)。

对任意实际正返回，真实取整倒数更新和逆函数单射给前一全商 x_l=α+a_l−a_0；整数状态的唯一表示给 P_l=a_l−a_0、Q_l=1 及具体真实共轭。由实际正索引约化范围和严格整数部夹逼得 P_l=a_0、a_l=2a_0。结合此前已完整证明最小正返回存在及最小性，证明原式(19.4)的最小周期末项全部结论。未计后续分母一的整除判据。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，四公开声明独立公理复验仅标准公理，一个完整源公式，无部分项。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFLastState
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-last-state.jsonl
```
