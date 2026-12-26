# 随机游走的 Martin 边界

从不同顶点出发，随机游走访问同一远处顶点的次数往往都很小。相对一个参考起点取比值，就能分辨目标向不同方向远去时产生的极限。对于有偏整数线，这些极限记录两个方向。对于规则树，每条无穷射线都产生一种极小的正调和函数，全部非负调和函数可由射线空间上的有限正测度恢复。

## 正文

1. [把同一目标的到达机会相除](01_green_kernels_and_normalized_limits.md)。从访问次数和首次命中分解推导 Green 核，计算偏置游走在整数线两端的归一极限。
2. [树上的每一条射线怎样决定调和核](02_regular_tree_ends_and_harmonic_representation.md)。由到达概率和公共路径长度计算规则树的 Martin 核，再用圆柱质量证明表示及其唯一性。

[习题解答](SOLUTIONS.md)包括有限区间障碍、改换参考点、树根处质量分配和极小性的检验。

## 先修与范围

需要离散 Markov 链的一步分解、非负级数的换序和有限测度。第二章从圆柱代数扩张测度时使用 Carathéodory 扩张定理，见本书系《测度论与积分》第五十七章。本册为 MSC2020 31C35 的入门，展开整数线和规则树两个模型。更一般的树上边界表示可见 Picardello 与 Woess, *Boundary representations of λ-harmonic and polyharmonic functions on trees*。[MSC2020](https://msc2020.org/MSC_2020.pdf) · [Picardello 与 Woess 的论文](https://doi.org/10.1007/s11118-018-9723-5)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
