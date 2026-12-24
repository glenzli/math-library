# 极值统计理论

本书从具体例子进入极值统计理论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [指数样本的最大值如何出现 Gumbel 极限](01_introduction_to_extreme_value_theory.md)
2. [尾部的形状决定最大值的刻度](02_gev_and_tail_domain_criteria.md)
3. [超越次数、前几大样本与阈上超额](03_poisson_exceedances_and_pareto_excesses.md)
4. [用排在最前面的样本估计尾巴有多厚](04_pareto_hill_estimators.md)
5. [从一条越界概率换算到重现水准](05_return_levels_threshold_stability.md)
6. [把越界的时刻和高度一起留下](06_marked_poisson_limits_for_extremes.md)
7. [越界会成簇：极值指数能告诉我们什么](07_dependent_exceedance_clusters_and_extremal_index.md)
8. [收敛型与极大稳定律](08_convergence_of_types_and_max_stability.md)
9. [极值类型定理：三类极大稳定律](09_classification_of_max_stable_laws.md)

10. [两个地方同时超标，能不能由各自的尾巴推出来](10_bivariate_extremal_coefficients_and_tail_dependence.md)
11. [共冲击有两张权重表，为什么一个数字看不全](11_common_shock_models_and_max_stable_limits.md)
12. [把共冲击权重表变成一条可检验的凸曲线](12_spectral_measures_and_pickands_dependence.md)
13. [从一对读数压到一个方向，能估到多少极端依赖](13_logistic_extremes_and_pickands_estimation.md)
14. [一次越界可能留下多条读数，怎样只数事件一次](14_finite_range_exceedance_cluster_anchors.md)
15. [知道有几场高浪以后，怎样数出每场的读数](15_marked_extreme_clusters_and_weighted_maxima.md)

16. [正相关的两条正态尾，为什么最后仍会分开](16_gaussian_joint_tail_and_residual_dependence.md)
17. [当相关随样本变高，极端怎样介于独立与同步之间](17_husler_reiss_near_unit_correlations.md)
18. [多用一些最大的读数，什么时候反而把尾指数估偏了](18_hill_second_order_mse_and_threshold.md)
19. [把尾部外推到未见过的地方，误差被放大了多少](19_weissman_extrapolation_and_log_scale.md)

20. [相关慢慢衰减，一段正态读数的最大值还像独立抽样吗](20_gaussian_comparison_and_berman_condition.md)
21. [相关只有对数倒数那么小，远处的极值为什么仍会一起抬高](21_critical_log_dependence_and_mixed_poisson.md)
22. [一次重尾冲击，能在有无穷记忆的序列里留下多久](22_heavy_tail_pareto_ar_tail_process.md)
23. [整段越界怎样从独立冲击长成几何大小的簇](23_pareto_ar_geometric_clusters_and_poisson_counts.md)
24. [最猛烈的一次与整段总量，怎样用同一张极值图来算](24_pareto_positive_stable_sum_and_maximum.md)
25. [很小的跳也会累积，为什么要先扣掉它们的平均](25_compensated_stable_sums_with_maximum.md)
26. [用高斯差分刻画空间极端，为什么极大值还能平移](26_brown_resnick_spectral_tilt_and_variogram.md)
27. [已知一处冲到极端，周围那一片怎样变](27_extreme_anchor_and_conditional_spectral_process.md)
28. [广义 Pareto 的形状和尺度，怎样在信息矩阵里缠在一起](28_generalized_pareto_scores_and_information.md)
29. [有限尾端点能辨认到什么精度](29_finite_pareto_endpoint_hellinger_and_resolution.md)
30. [同时知道许多地方的极端系数，怎样判断它们能否来自同一场极值](30_extremal_coefficient_set_functions_and_mobius_weights.md)
31. [只记录各地点是否共同越界，怎样估计极端的覆盖权重](31_extreme_exceedance_patterns_and_joint_inference.md)
32. [广义极值分布的概率加权矩与 L 矩识别](32_gev_probability_weighted_moments_and_l_moment_identification.md)
33. [样本 L 矩、U 统计量与 GEV 参数推断](33_sample_l_moments_u_statistics_and_gev_inference.md)
34. [一条 Hill 曲线的各个点为什么并不是独立估计](34_exponential_spacings_and_joint_hill_path.md)
35. [从最极端的排序间距开始，何时停止仍能保证覆盖](35_anytime_pareto_tail_index_confidence_sequences.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第二章用尾概率建立三类极值吸引域的可检查判据；第三章从越界计数得到 Poisson 极限、固定秩次和阈上超额。第四章由对数间距识别 Hill 估计的精确律与二阶偏差，第五章用 GPD 的阈值稳定性和计数误差讨论重现水准。第六章把发生时刻和高度送入泊松点过程；第七章通过两个平稳模型区分极值指数和簇长分布。第八、九章用分位数收敛与连续仿射方程证明极值类型定理，不预设极限分布连续。固定依赖范围内的平稳簇收敛见第十四、十五章；更一般的长程依赖仍需另外处理。

第十章以统一边际区分二元并尾与共同越界；第十一章构造有限共冲击机制，并证明独立/共享混合的块极值极限。

第十二章把有限共冲击推广为角谱，并用凸性和边界刻画 Pickands 依赖函数；第十三章推导 logistic 连续谱与已知边际时单方向估计的有限样本分布。

第十四章用簇尾和隔离块证明有限依赖极值的 Poisson 簇数极限；第十五章加入簇大小标记，推到复合 Poisson 越界总数，并计算带权移动最大值的整个簇大小分布。

第十六章计算固定相关正态对的共同越界及残余指数，第十七章用三角数组把逼近一的相关系数与门槛同时缩放，证明 Hüsler–Reiss 极限和同步、独立两端。

第十八章用随机门槛的 Beta 矩证明 Hill 二阶均方展开与门槛规模。第十九章拆解 Weissman 外推的对数误差，确定分位相对一致的距离条件及乘法区间。

第二十章由高斯矩形比较证明 Berman 条件下的平稳序列极值；第二十一章识别对数相关的临界高斯位移，并以随机抽检证明多段越界的混合 Poisson 极限。

第二十二章给正 Pareto 自回归构造无限记忆尾界，从主导冲击的随机年龄得到双侧条件极值形状。第二十三章分开漏报、重复和边界误差，推出几何簇的复合 Poisson 计数、极值指数与视角导致的大小偏置。

第二十四章用同一个 Poisson 高度表构造 Pareto 最大与正稳定总和，计算总量/峰值和第二峰相对高度。第二十五章处理指数过一时的小跳补偿、与最大值的联合特征式及临界对数中心。

第二十六章从带谱标记的 Poisson 极大值构造 Brown–Resnick 有限维律，证明高斯倾斜下的平稳性、可行变差条件及二元 Hüsler–Reiss 关系。第二十七章在原始锚点重标极大过程，得到给定极端高度的精确条件律、大值条件下的对数增量与竞争谱项。

第二十八章用指数刻度计算广义 Pareto 形状与尺度信息、有效得分及正则域的平方根密度可微性。第二十九章分三种端点幂推导 Hellinger 精确首项、两点区分尺度与样本最大值的边界。

第三十、三十一章由谱水平集得到高维极端系数的非负覆盖权重和子集反演可行判据，三点与同门槛辨识限制；证明有限阈值越界模式概率及稀有多项极限、固定阈值系数联合协方差与合法权重投影。

第三十二章以分位积分和Gamma计算GEV概率加权矩与前三L矩，证明形状比率严格单调、值域及唯一参数恢复。第三十三章把无偏秩估计写成小子集最大值U统计量，证明有限均值的一致性、有限二阶矩时的联合投影CLT和形状误差传播，区分重尾边界。

第三十四章由精确Pareto对数排序间距推导Hill路径联合协方差、Gamma总量与均匀间距形状、门槛选择偏差。第三十五章构造指数间距的Gamma混合似然比鞅，建立全门槛同时置信序列及凸区间反演，明确精确模型的有限样本适用边界。
