# Farey 序列的真实后继

本批对应 [第十五章命题15.2与练习15.2](../../../books/classical-number-theory/15_farey_neighbors_and_stern_brocot_intervals.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十五章)，[Lean 模块](FareySuccessor.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/farey-successor.jsonl) 和 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-p-farey-successor.md)。

整数Euclidean商精确等于题文有理商的向下取整，余数给后继正分母的两边界。单位行列式推出分子/分母互素、严格有序且在单位区间，实际 Farey 相邻条件给新的相邻对，最后由无中间点性质得到唯一实际后继。严格右端小于一是必要假设，并未给端点一之后构造实际序列成员。练习用已有实际Farey成员与相邻条件确认 1/3 和 3/8 相邻，两次应用后继公式得到 k=1、3 以及 2/5、3/7；两次行列式和分母和均已核验。只用内核检查给定有理数的小规模精确算术，不生成后排序全序列。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，当前工作区与本地主线 62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a 的原文与配答字节一致。工具链 Lean 4.29.1，Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。五个既有且与云端导入清单哈希一致的依赖模块（算术函数、调和约数平均、Möbius 反演、互素格点、Farey 序列）在隔离目录串行严格编译，本模块亦同；五个公开声明公理复验仅用标准公理（整数商定义不依赖公理）。新增两个完整对象，命题及配题各一，无部分项或直接标准库复用。未改公共入口、未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareySuccessor
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-successor.jsonl
```
