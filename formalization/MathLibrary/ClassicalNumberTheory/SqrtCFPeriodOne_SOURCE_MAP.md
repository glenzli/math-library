# 平方根 m²+1 的真实周期一

对应[第十九章配题19.2](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十九章)、[Lean模块](SqrtCFPeriodOne.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-period-one.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-aq-sqrt-cf-period-one.md)。

任意自然数 m≥1 的实际 D=m²+1 严格夹在相邻平方之间且非平方，整数部 m。用先前已检验的真实全商整数状态递推，精确算得前两个状态均(m,1)，第一个实际全商是 sqrt(D)+m 且数字2m，所以首次正返回恰为1，真实全商后续全部相等。通过实际 Mathlib连分数流的头和每项表示得到原题实际 [m;overline(2m)]，最小正数字周期也为1。没有假定反设周期或引用该族现成结论。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，三公开声明独立公理复验仅标准公理，一个完整配题、无部分项。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFPeriodOne
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-period-one.jsonl
```
