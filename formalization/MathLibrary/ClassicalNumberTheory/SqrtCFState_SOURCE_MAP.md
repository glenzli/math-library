# 平方根全商的真实整数状态

对应[第十九章式(19.1)及证明](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[Lean模块](SqrtCFState.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-state.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-al-sqrt-cf-state.md)。

沿用已验证真实全商cfCompleteQuotient，构造从(0,1)出发的实际整数状态序列，按原式递推。逐步证明整数除法精确、分母非零、整除不变量、整数乘积等式及下一全商实数有理化；通过精确复用Mathlib的非平方整数根无理性，证明不同整数坐标不可能给出同一个全商，等价地实际重复全商恰是重复整数状态。原式(19.1)及其解释完整，未计后续约化及周期定理。

固定教材83557766cc91383beb8d514e1de88083b5494b33与原文一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，五公开声明独立公理复验仅标准公理，一个完整原公式对象；未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFState
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-state.jsonl
```
