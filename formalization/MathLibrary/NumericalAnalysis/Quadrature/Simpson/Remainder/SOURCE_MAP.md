# 《数值分析》第 7 章单元 Simpson 余项

[局部逐对象索引](SOURCE_INDEX.jsonl)记录教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的第 42–51 行，包括闭区间 `C4` 的约定及定理 7.3 的两个等价常数。[稳定锚文稿](../../../../../source-anchors/book-numerical-analysis/07-simpson-remainder.md)给出同一内点的两个等式。

`C4OnInterval` 以闭区间上的连续函数承载各阶导数的端点延拓，并在开区间上用 `HasDerivAt` 固定它们的含义。`simpsonPanel_remainder` 使用已核验的单元求积和实际区间积分。证明在中点反射后，对积分余项依次使用柯西中值定理和普通中值定理，再用介值定理把两个对称点处四阶导数的平均值实现为单个内点的四阶导数值。教材第 53 行起的 Peano 核推导和定理 7.5 的复合误差另有各自的证明义务。
