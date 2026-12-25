# 经验过程

本书从具体例子进入经验过程，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [经验分布的联合波动与布朗桥协方差](01_introduction_to_empirical_processes.md)
2. [一条带子能同时罩住整条分布函数吗](02_uniform_empirical_distribution_bands.md)
3. [为什么整条经验误差曲线也收敛](03_empirical_bridge_functional_limit.md)
4. [把分布函数的波动换算成分位数的波动](04_quantile_linearization.md)
5. [把原样本变成一次新的抽样实验](05_empirical_bootstrap_and_conditional_clt.md)
6. [同样用重抽样，为什么中位数可行而最大值不行](06_bootstrap_quantiles_and_endpoint_failure.md)
7. [一致偏差、随机符号与有界差分](07_symmetrization_and_bounded_differences.md)
8. [VC 维、Sauer 计数与一致估计](08_vc_dimension_and_uniform_deviation.md)
9. [Rademacher 收缩与相对风险](09_rademacher_contraction_and_lipschitz_loss.md)
10. [经验度量的覆盖、熵与链式逼近](10_empirical_metric_entropy_and_chaining.md)
11. [把两种读数都改成名次，还能看见什么](11_rank_copula_and_uniform_accuracy.md)
12. [用秩估计依赖时，哪两部分波动被抵消了](12_empirical_copula_asymptotics.md)
13. [不再把样本抽走，用随机权重复制联合误差](13_centered_multiplier_bootstrap_finite_dimensions.md)
14. [把随机权重换成布朗桥的一整条曲线](14_gaussian_bridge_multiplier_bands.md)

15. [两个平均数并列时，重抽能认出同一处折角吗](15_directional_maximum_and_bootstrap_failure.md)
16. [暂时别在样本里选第一名：活动集与数值差分](16_active_set_and_numerical_delta_bootstrap.md)
17. [比较一堆高斯坐标的最大值，为什么还要避开门槛](17_gaussian_max_comparison_and_anti_concentration.md)
18. [坐标数随样本增长时，怎样同时校准最大的误差](18_growing_dimension_maximum_and_multiplier_calibration.md)
19. [同一条记录被反复配对，哪些误差还算独立](19_indexed_hoeffding_projection_and_degenerate_tails.md)
20. [从成对读数取分位数，何时不是平方根速度](20_u_quantile_inversion_and_degenerate_limits.md)
21. [一维经验分布的搬运距离，尾部怎样拖慢收敛](21_empirical_wasserstein_on_the_line_and_heavy_tails.md)
22. [把样本装进多尺度格子：高维经验搬运的维数代价](22_dyadic_empirical_transport_and_dimension_rates.md)
23. [相邻读数有关，整段均值的误差会多多少](23_m_dependent_empirical_clt_and_block_covariance.md)
24. [让重抽保留短期相依，怎样给多个阈值校准](24_block_multiplier_and_moving_block_bootstrap.md)
25. [短程相依下，整条经验分布如何波动](25_uniform_empirical_process_with_finite_dependence.md)
26. [把相依分布的误差反演成整条分位线](26_dependent_quantile_curve_and_inverted_bands.md)
27. [次序统计量之间的间距与最大空档](27_uniform_order_statistic_spacings_and_maximum_gap.md)
28. [平方间距、Greenwood 统计量与局部密度差异](28_greenwood_statistic_and_local_density_alternatives.md)
29. [把两个经验分布比较成函数均值，核距离究竟能识别什么](29_kernel_mean_discrepancy_and_gaussian_fourier_identification.md)
30. [核均值二次统计量什么时候退化，怎样用交换配对来检验](30_paired_kernel_mean_u_statistic_and_sign_randomization.md)
31. [符号随机化的条件极限、局部功效与有限模拟秩](31_sign_randomization_local_power_and_monte_carlo_ranks.md)
32. [按协方差白化后的精确符号检验](32_sign_invariant_covariance_whitening_and_exact_tests.md)
33. [第三十三章　在圆周上比较均匀性，选哪个零点不该影响检验](33_kuiper_circular_arc_discrepancy_and_bridge_limit.md)
34. [第三十四章　布朗桥的极差分布，为什么可以从热核的迹得到](34_brownian_bridge_range_law_via_heat_trace.md)
35. [第三十五章　两条经验分布曲线相差多少：把平方距离交给秩路径](35_two_sample_cvm_rank_paths_and_exact_ties.md)
36. [第三十六章　当两组分布只差一点点，平方秩距离看到的是哪一段偏离](36_two_sample_cvm_bridge_modes_and_local_alternatives.md)
37. [第三十七章　把经验分布随样本到来的过程一起观察](37_sequential_empirical_distribution_hilbert_limit.md)
38. [第三十八章　扫描分布何时变化，而不只扫描均值变了多少](38_distribution_change_scan_and_permutation_calibration.md)
39. [第三十九章　单点影响消失后，配对统计落到哪一种极限](39_degenerate_u_statistics_hilbert_schmidt_spectrum.md)
40. [第四十章　重抽样本怎样保住退化，而不产生假的一阶波动](40_degenerate_u_wild_bootstrap_and_resampling_failure.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三、四章从经验桥走到分位数波动，第五、六章讨论重抽样何时可用。第七、八章转向成组的统计查询，用独立副样本、随机符号和可实现的样本迹给出一致误差界。

第九章把固定样本的评分复杂度传递给 Lipschitz 损失，第十章用经验距离和多尺度覆盖逐层控制符号增量。局部复杂度和更精细的风险速率可与《数理统计学习》并读。

第十一章从边缘经验分布到二元依赖的秩估计，给出有限样本的全图误差界；第十二章证明光滑情形的边缘校正，并在带折角的共单调混合下导出非高斯极限。

第十三章处理固定指标的共享中心化乘子，第十四章通过经验时刻上的精确高斯桥构造整条阈值的置信带，说明跳跃分布、退化与有限样本的区别。

第十五章用有限坐标最大值定量分析并列折角处的方向极限与普通重抽失败；第十六章给活动集、数值差分与缩短重抽的点态修正，并例示局部漂移下分布逼近的边界。

第十七章用最大值密度和可微近似证明高斯反集中、协方差比较；第十八章从逐项替换得到增长维数的初等最大值近似，再用乘子协方差与固定分位数夹逼验证随机临界值覆盖。

第十九章为一组二元核同时拆出独立的一阶投影，再以随机对半、双重符号与高阶矩控制退化余项。第二十章把该展开反演为配对分位数的 Bahadur 表示，计算 Hodges–Lehmann 方差，并在圆周距离上得到速度为样本数的非高斯极限。

第二十一章证一维累积分布面积与分位耦合，并给根号样本量常数、布朗桥积分极限及 Pareto 三个尾区间。第二十二章用二进分区树的净质量流推导期望收敛阶、均匀体积下界与围绕期望的集中。

第二十三章对有界有限相依记录证明固定函数族的分块中央极限、Bartlett 型重叠块协方差一致性及中心修正。第二十四章用同一份重叠块散布校准高斯块乘子和移动块重抽，量化边界中心差及独立乘子错配。

第二十五章在有限相依样本中用随机概率刻度与余数组紧性得到整条经验分布的高斯极限，并给出保守分布带。第二十六章证明紧概率区间上的一致分位展开并给出有限覆盖的反演带，区分跳跃、平坦密度与方向性方差。

第二十七章从概率变换、排序密度推出单纯形间距及指数比例表示，计算合并间距、最大空档的精确阈值和极值极限。第二十八章计算 Greenwood 平方间距的有限样本矩与一般幂的中央极限，再以分位导数和指数加权 Riemann 和证明固定非均匀密度下的极限。

第二十九章从Hilbert特征均值推导最大均值差与核平方距离，高斯Fourier特征的分布识别及经验均方误差。第三十章研究配对差向量的无偏二次U统计量、退化/非退化及局部替代极限、精确符号随机化与固定替代一致性。

第三十一章区分观测方向的高斯偏移与符号翻转后的条件中心，推导局部功效及有限模拟秩的精确水平。第三十二章用符号不变协方差同时估计权重和做检验，证明白化与正则二次极限，并展示冻结符号依赖方向为何会错报。

第三十三章用圆弧差异给出旋转不变的 Kuiper 经验统计量，证明其极限是布朗桥极差；第三十四章把截断极差写成 Dirichlet 热迹，求出小极差分布、大极差尾和均值。

第三十五章用合并标签秩的动态路径为双样本平方分布距离作精确置换校准；第三十六章求其平方桥和局部漂移极限，并按正弦模态解释信号。

第三十七章在平方可积空间中建立序贯经验过程与双桥的路径极限，给出统一模态截断界。第三十八章比较扫描切分的零标尺和阶跃漂移，并证明全程置换的有限样本水平与固定阶跃一致性。

第三十九章用 Hilbert–Schmidt 展开识别完全退化二阶 U 统计的非正态极限，区分 U 与 V 的对角信息。第四十章用正负一反例证明原始重抽的平移不可修复，并证一般退化核的高斯双乘子近似。
