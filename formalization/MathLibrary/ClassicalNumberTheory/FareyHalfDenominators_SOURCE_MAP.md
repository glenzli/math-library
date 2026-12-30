# Farey 分母半区概率及几何面积

本批对应 [第十六章练习16.1](../../../books/classical-number-theory/16_farey_gap_distribution_and_primitive_lattice_points.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十六章)，[Lean模块](FareyHalfDenominators.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/farey-half-denominators.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-v-farey-half-denominators.md)。

借助前章真实相邻间隙与有序分母对的双射，固定左分母 q 的右分母范围恰为 N−q+1,…,N；以标准库的互素周期计数精确得到 φ(q) 条间隙。直接对有限分母对计算左分母不足 N/2 的补集计数、以及两个小分母事件互斥与对称的精确计数，再用已有欧拉函数前缀的二次渐近得到概率 3/4、1/2。另准确描述两个实际几何区域，逐点验证竖切片区域和右上正方形去掉左下角，计算原配答的切片积分面积 3/8、1/4 和总面积 1/2 及比例。这是独立配题证明，不将第16.1一般带测试函数格点比例引理当作已证。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与原文、配答字节一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，八个公开声明公理复验仅允许标准公理子集；一个完整配题对象，无部分项。未修改公共入口、未做全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareyHalfDenominators
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-half-denominators.jsonl
```
