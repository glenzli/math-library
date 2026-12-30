# 平方根真实连分数的最小周期

对应[第十九章定理19.1及证明](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[Lean模块](SqrtCFPeriod.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-period.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-an-sqrt-cf-period.md)。

使用已经核验的实际全商整数状态、真实共轭及有限矩形。有限集合鸽巢原理证明两个实际状态相同；两个真实约化前驱的共轭差为整数且在(-1,1)，故实际整数部相同，逆倒数后实际全商相同。归纳取消共同前段得到第一正索引的正返回。取最小正返回步数，真实全商递推给出周期从第一正索引开始；借Mathlib标准真实连分数收敛与极限唯一性证明相同全数字序列的实际全商相等，因此任何正数字周期均不小于首次返回。最终定理包含真实Mathlib连分数流的头数字及每项表示。未借用一般二次无理数周期定理，不提前计末项特征。

固定教材83557766cc91383beb8d514e1de88083b5494b33与原文一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译、四公开声明独立公理复验仅标准公理，一个完整原定理；未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFPeriod
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-period.jsonl
```
