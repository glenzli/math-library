# 平方根全商的真实约化范围

对应[第十九章式(19.3)及其来源](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[Lean模块](SqrtCFReduced.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-reduced.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-am-sqrt-cf-reduced.md)。

直接使用已证整数状态及真实全商，定义实际共轭，由整数递推与精确乘积恒等式得到共轭取整倒数更新关系。证明所有正索引状态确实约化，实全商大于1、共轭严格介于−1与0之间。两者之差给出正分母，逐个移项得原式(19.3)所有真实不等式及有限整数矩形归属。不提前计入最终及最小周期定理。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译、五公开声明独立公理复验仅标准公理，一个完整源公式，未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFReduced
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-reduced.jsonl
```
