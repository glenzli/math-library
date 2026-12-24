# 高维概率

本书从具体例子进入高维概率，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [高维高斯向量的半径为何集中](01_introduction_to_high_dimensional_probability.md)
2. [高维随机方向为何大多接近垂直](02_random_projection_angles.md)
3. [有限点云投影到几维后还能保住距离](03_high_dimensional_random_projection.md)
4. [从次高斯独立和到平方的 Bernstein 界](04_subgaussian_sums_and_bernstein_bounds.md)
5. [球面网与样本协方差的集中](05_sphere_nets_and_covariance_concentration.md)
6. [换掉一条记录，统计量会改多少](06_product_bounded_differences.md)
7. [高斯输入下，按距离变化的统计量如何集中](07_gaussian_lipschitz_concentration.md)
8. [两组高斯变量，哪组更容易冒出大值](08_gaussian_interpolation_and_comparison.md)
9. [点很多时，决定高斯最大值的究竟是什么](09_gaussian_width_covering_and_packing.md)
10. [高斯读数平方后，哪几个方向控制尾部](10_gaussian_quadratic_forms.md)
11. [一张高斯矩阵把所有方向拉长或缩短多少](11_gaussian_rectangular_singular_values.md)
12. [数据可以有大尖峰，最弱方向仍不能总是空的](12_small_ball_empirical_quadratic_lower_bounds.md)
13. [只控制稍高于二阶的矩，最小二乘还能有多稳](13_weak_moment_design_and_conditional_least_squares.md)

14. [二次型中的交叉项，怎样拆成两组独立读数](14_hanson_wright_for_independent_coordinates.md)
15. [探几次矩阵方向，能知道它装了多少能量吗](15_quadratic_energy_and_random_sign_trace.md)

16. [不用预先挑方向，怎样控制随机矩阵的最大特征值](16_matrix_laplace_and_hoeffding.md)
17. [先叠方差矩阵，还是先挑每次最坏的方向](17_matrix_bernstein_and_covariance.md)
18. [噪声只占少数方向，尾界不必为所有维度买单](18_intrinsic_dimension_matrix_bernstein.md)
19. [函数观测可以有无限维，样本方差仍能衡量](19_hilbert_covariance_and_fourth_moment_truncation.md)
20. [高斯尺拉过一个扁椭球，要看全部方向还是看能量](20_gaussian_ellipsoid_uniform_stretch.md)
21. [高斯样本协方差的有效秩，哪两项都不能省](21_sharp_gaussian_covariance_effective_rank.md)
22. [随机少看一些坐标，哪些距离仍会保持](22_gaussian_johnson_lindenstrauss_and_subspaces.md)
23. [把最小二乘压成小表，解会偏多少](23_gaussian_sketch_least_squares_and_exact_risk.md)
24. [从一组随机正交方向读数，为什么能少掉重复测量的波动](24_haar_projection_beta_and_covariance.md)
25. [正交压缩的尾界与只丢掉少数方向时的误差极限](25_orthogonal_embedding_tail_and_fixed_codimension.md)
26. [高斯随机值域近似与幂迭代误差](26_gaussian_range_finder_and_power_iteration_error.md)
27. [半正定矩阵去除子空间后的迹估计与相对方差](27_deflated_trace_estimation_psd_relative_variance.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章通过有界差与独立替换，把独立样本的尾界扩展到非线性统计量。第七章用高斯平均证明 Lipschitz 集中，并区分全局 Lipschitz 尺度和平均梯度的方差界。第八章对照高斯增量和最大值，第九章把逐级覆盖与分离集连到高斯宽度的上下界。第十章用精确指数矩分离二次型的方差与单轴尾尺度，第十一章由高斯极小极大比较控制矩阵对所有方向的伸缩，并给出样本协方差偏差界。

第十二章只用统一小球概率和总体二阶矩给经验曲率下界；第十三章用弱矩验证小球条件，并把好设计的相对谱界代入条件最小二乘风险。

第十四章从随机拆分与辅助高斯积分，自含证明独立次高斯坐标的 Hanson–Wright 两尺度界；第十五章比较矩阵能量的稳定秩与有效秩，推导随机符号迹估计的精确方差及半正定相对误差界。

第十六章用迹指数和 Golden–Thompson 推出有界谱宽度的矩阵 Hoeffding 界；第十七章用 Lieb 凹性保留方差方向，得到矩阵 Bennett–Bernstein 与有界样本二阶矩浓缩。

第十八章减去常数迹，用双曲余弦得到以方差有效秩作前因子的矩阵 Bernstein 界。第十九章经递增投影把界延伸到 Hilbert 二阶矩，区分有界观测与四阶矩截断带来的波动和偏差。

第二十章给高斯极值比较加上依方向变化的共同噪声，控制任意椭球上两侧的统一伸缩误差。第二十一章用它得到高斯协方差的有效秩速率，证明两段下界及概率一致性的门槛，并处理无限维与用样本均值去中心的情形。

第二十二章从卡方指数矩和球面网推出有限点距离、固定子空间与有限子空间族的统一高斯嵌入。第二十三章用近似等距和残差正交性证明压缩最小二乘的高概率误差，再用高斯独立块算固定设计的精确期望与临界发散。

第二十四、二十五章用正交不变随机子空间得到固定长度的精确 Beta 方差与方向间协方差、保迹守恒；从卡方比推导相对熵尾界和固定子空间嵌入，互补投影近满维改善及固定余维的非正态 Wishart 型联合极限。

第二十六章由奇异值分块证明高斯随机值域的确定性残差界、伪逆二阶矩、过采样期望误差与幂迭代间隔改进。第二十七章将其用于半正定矩阵精算主子空间和独立残余迹探测，给无偏性、相对方差和独立中位数的高概率乘向量复杂度。
