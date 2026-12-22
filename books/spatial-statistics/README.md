# 空间统计

本书从具体例子进入空间统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [未知常数均值下的最优线性插值](01_introduction_to_spatial_statistics.md)
2. [两站的差值如何反映空间相关](02_spatial_variogram.md)
3. [面平均值的波动为什么不同于点值](03_spatial_change_of_support.md)
4. [知道几个地区的平均值怎样预测另一个地区](04_areal_gaussian_linear_prediction.md)
5. [添一条观测，预测方差到底会少多少](05_kriging_incremental_update.md)
6. [方向差异与空间协方差](06_spatial_kriging_anisotropy.md)
7. [半变异函数怎样定义一个增量模型](07_conditionally_negative_variograms.md)
8. [只用半变异做克里金，并把趋势留在模型里](08_intrinsic_kriging_and_drift.md)
9. [有很多点对，不等于有很多份独立信息](09_empirical_variogram_pair_dependence.md)
10. [不要让已经拟合的趋势替你低估空间波动](10_spatial_gaussian_reml_prediction.md)
11. [留一和空间留块验证](11_spatial_cross_validation_and_block_deletion.md)
12. [高斯马尔可夫随机场与稀疏精度](12_gaussian_markov_random_fields.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章在点值不必平稳时刻画可用的半变异，第八章在有未知趋势和观测误差时给出只依赖半变异的预测。第九章计算经验半变异的配对相关、有效样本量与格点一致性。第十章比较 Gaussian ML 与 REML，再给出固定形状、未知尺度时的 Student 预测。第十一章将空间留一与留块的误差化成固定协方差下的精度公式；第十二章用图上的稀疏精度读出条件独立、插值和消元。后续可讨论形状参数估计误差与大规模空间近似。
