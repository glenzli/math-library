# Farey 分布公式的精确值及接合

本批对应 [第十六章练习16.2](../../../books/classical-number-theory/16_farey_gap_distribution_and_primitive_lattice_points.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十六章)，[Lean模块](FareyCDFJoin.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/farey-cdf-join.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-u-farey-cdf-join.md)。

按照式(16.2)构造实际实函数的阈值、根式交点、左右两段及分段表达。用真实对数恒等式得到 F(2)=1−log2、F(4)=3/2−log2；由根式连续性、分母非零及对数连续性证明 β−α→0、β/α→1、两修正项趋零的右极限，且左右两段在4处同值、单侧极限均为3/2−log2。这里仅核证原配题对给定公式的计算及接合，不把一般极限分布或积分面积公式当作已证明。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，原文及配答字节一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，九个公开声明仅依赖允许标准公理。一个完整配题对象，无部分项。未修改公共入口，未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareyCDFJoin
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-cdf-join.jsonl
```
