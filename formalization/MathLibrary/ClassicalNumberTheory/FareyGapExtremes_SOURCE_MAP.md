# Farey 间隙的极值及五阶有限分母循环

本批对应 [第十五章练习15.4及15.1](../../../books/classical-number-theory/15_farey_neighbors_and_stern_brocot_intervals.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十五章)，[Lean模块](FareyGapExtremes.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/farey-extremes-cycle.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-r-farey-extremes-cycle.md)。

对于实际 Farey 相邻间隙，分母乘积下界由非负乘积 (q−1)(s−1) 展开取得，上界来自互素条件排除 q=s=N。分别找出等号的有序分母对，使用已证明的间隙双射保证真实达到者；最长间隙恰在两端。N=2 时两个极值类别重合，两个实际间隙均为 1/2。对 F5，明确计算十个有序分母对及各行计数，验证有序循环的后继公式与无重复性，并以实际相邻分数及唯一性连接全部十个间隙；循环末到首只是分母循环，不将两端分数视为额外实际间隙。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与本地主线 62d4a8d 及当前原文、配答字节一致。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，13个公开声明公理均为允许标准公理子集（包括空集）；2 个完整配题对象，无重复 Mathlib 声明或部分项。未修改公共入口，未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareyGapExtremes
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-extremes-cycle.jsonl
```
