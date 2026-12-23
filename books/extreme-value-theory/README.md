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
