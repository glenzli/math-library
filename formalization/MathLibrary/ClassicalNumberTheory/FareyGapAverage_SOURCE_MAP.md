# Farey 间隙的有限均值与极值

本批对应 [第十六章练习16.4](../../../books/classical-number-theory/16_farey_gap_distribution_and_primitive_lattice_points.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十六章)，[Lean模块](FareyGapAverage.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/farey-gap-average.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-t-farey-gap-average.md)。

对实际排序序列建立相邻索引与实际有理相邻间隙的对应。利用以前已证的精确长度和与极值界，证明均匀抽样的归一长度平均值恰为 N²/L_N，最小 N/(N−1)，最大 N，均有实际达到者；最大恰在首尾两个实际间隙。显式计算概率和对均值的贡献，并由已有欧拉函数计数误差证明 L_N/N²→3/π²，随后证明均值趋于 π²/3、最大项概率和贡献趋于零。没有凭借弱收敛交换无界期望，也没有将本题扩展为第16.1或16.2的完整分布定理。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与原文、配答字节一致；本地主线 62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，九个公开声明公理复验一致，均为允许标准公理子集。一个完整配题对象，无部分项。未修改公共入口、未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareyGapAverage
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-gap-average.jsonl
```
