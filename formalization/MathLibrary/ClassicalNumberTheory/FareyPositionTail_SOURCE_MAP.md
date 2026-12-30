# Farey 按位置抽样的尾部及均值

本批对应 [第十六章练习16.5](../../../books/classical-number-theory/16_farey_gap_distribution_and_primitive_lattice_points.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十六章)，[Lean模块](FareyPositionTail.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/farey-position-tail.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-x-farey-position-tail.md)。

在实际概率空间的非负可测可积随机变量上，以 G 除以其正均值作密度，建立实际归一加权概率测度；借助测度限制及标准库层蛋糕恒等式得到原配答的确切尾概率恒等式。给定原尾渐近 t²Pr(G>t)→2，用实际正阈值上的幂函数积分上下夹逼证明 t∫_t^∞Pr(G>u)du→2；再用给定原均值 π²/3，得到实际按位置抽样的归一尾 tPr_pos(G>t)→12/π²。正反一次幂尾的积分发散与实际扩展实数期望无穷由标准积分判据严格推出。只核证原配题给定前提下结论，不将原尾、均值本身或一般极限分布收敛当作已证明。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与原文、配答字节一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，七个公开声明公理复验均为允许标准公理子集；一个完整配题对象，无部分项。未修改公共入口、未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareyPositionTail
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-position-tail.jsonl
```
