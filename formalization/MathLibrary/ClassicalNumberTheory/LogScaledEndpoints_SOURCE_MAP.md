# 对数充分条件的端点缩放

对应[第十八章配题18.3](../../../books/classical-number-theory/18_logarithm_linear_forms_and_common_denominator_bounds.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十八章)、[Lean模块](LogScaledEndpoints.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/log-scaled-endpoints.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ak-log-scaled-endpoints.md)。

真实端点5,7的4M根式和严格平方比较2209<2240，按已验一般充分条件得到log(7/5)无理。对任意正整数端点和共同正整数尺度c，证明实际M变为cM、L保持不变；从实际M>0及自然数无界性得到存在阈值N使所有c≥N均不满足充分条件。特化5,7时原无理对数保持不变。原配答全结论，无条件必要性过度推断。

固定教材83557766cc91383beb8d514e1de88083b5494b33与原文、配答字节一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，五公开声明独立公理复验仅标准公理，一个完整配题、无部分项，未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.LogScaledEndpoints
python3 verify_sources.py --index source-anchors/book-classical-number-theory/log-scaled-endpoints.jsonl
```
