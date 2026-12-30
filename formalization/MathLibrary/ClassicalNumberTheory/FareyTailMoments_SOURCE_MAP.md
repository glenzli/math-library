# Farey 尾部的矩有限性判据

本批对应 [第十六章练习16.3](../../../books/classical-number-theory/16_farey_gap_distribution_and_primitive_lattice_points.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十六章)，[Lean模块](FareyTailMoments.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/farey-tail-moments.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-w-farey-tail-moments.md)。

在任意实际概率空间和非负可测真实随机变量 G 上，精确复用 Mathlib MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul（标准非负层蛋糕）及 integrableOn_Ioi_rpow_iff（无穷端幂函数积分敛散判据），不重复构造标准库定理。将给定尾部渐近写作 t²Pr(G>t)→2，导出正阈值之后 t^(p−3) 与三倍函数的上下界；初段由 Pr≤1 及 p>0 可积；后段比较证明扩展实数期望有限当且仅当 p<2，并核证临界积分 log R→∞。没有声称重新证明题设尾部渐近，也没有从弱收敛交换高阶矩。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与原文、配答字节一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，六个公开声明公理复验均为允许标准公理子集；一个完整配题对象，无部分项。未修改公共入口、未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareyTailMoments
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-tail-moments.jsonl
```
