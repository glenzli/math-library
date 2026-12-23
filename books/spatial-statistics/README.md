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
13. [在同一条线上加密观测，究竟多知道了什么](13_spatial_infill_exponential_variation.md)
14. [两种协方差在同一段连续记录上能否分辨](14_spatial_path_equivalence_and_increasing_domain.md)
15. [一整张网格的协方差，为什么可以拆成两张小表](15_separable_grid_covariance_and_kronecker_spectrum.md)
16. [地图上缺了一块，不能把缺测当成零](16_masked_grid_prediction_and_residual_certificates.md)
17. [用白噪声驱动空间方程，平滑度从哪里出来](17_matern_spectrum_and_white_noise_equation.md)
18. [把空间方程放上网格，为什么精度只连附近的点](18_periodic_spde_grid_and_sparse_precision.md)
19. [地图上的点是扎堆，还是窗口把邻居切掉了](19_pair_correlation_k_and_translation_edges.md)
20. [相同的点对曲线，能不能来自不同的成簇方式](20_neyman_scott_clusters_beyond_pair_statistics.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章在点值不必平稳时刻画可用的半变异，第八章在有未知趋势和观测误差时给出只依赖半变异的预测。第九章计算经验半变异的配对相关、有效样本量与格点一致性。第十章比较 Gaussian ML 与 REML，再给出固定形状、未知尺度时的 Student 预测。第十一章将空间留一与留块的误差化成固定协方差下的精度公式；第十二章用图上的稀疏精度读出条件独立、插值和消元。第十三章用指数协方差的相邻创新与平方增量识别局部尺度，第十四章以整条路径律的等价与奇异解释固定区域的估计限制，并与扩张区域对照。其它协方差族的尺度参数仍可讨论；第十五、十六章转向大规模网格的结构化计算。

第十五章用乘积协方差的特征基直接算似然与预测，第十六章区分缺测边缘化和条件化，证明掩膜求解的预测证书及截取逆预条件的谱界。

第十七章用白噪声方程推导 Matérn 谱、点方差和均方导数；第十八章建立周期差分网络的噪声尺度、有限邻域精度和点协方差极限。

第十九章建立点过程的点对相关与 $K$ 函数，说明平移边缘校正如何补偿可见面积、何时无法校正。第二十章拆分 Poisson 簇的同簇与异簇点对，证明相同二阶曲线可以对应不同的三点成团规律。
