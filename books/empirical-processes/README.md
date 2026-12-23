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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三、四章从经验桥走到分位数波动，第五、六章讨论重抽样何时可用。第七、八章转向成组的统计查询，用独立副样本、随机符号和可实现的样本迹给出一致误差界。

第九章把固定样本的评分复杂度传递给 Lipschitz 损失，第十章用经验距离和多尺度覆盖逐层控制符号增量。局部复杂度和更精细的风险速率可与《数理统计学习》并读。

第十一章从边缘经验分布到二元依赖的秩估计，给出有限样本的全图误差界；第十二章证明光滑情形的边缘校正，并在带折角的共单调混合下导出非高斯极限。

第十三章处理固定指标的共享中心化乘子，第十四章通过经验时刻上的精确高斯桥构造整条阈值的置信带，说明跳跃分布、退化与有限样本的区别。

第十五章用有限坐标最大值定量分析并列折角处的方向极限与普通重抽失败；第十六章给活动集、数值差分与缩短重抽的点态修正，并例示局部漂移下分布逼近的边界。

第十七章用最大值密度和可微近似证明高斯反集中、协方差比较；第十八章从逐项替换得到增长维数的初等最大值近似，再用乘子协方差与固定分位数夹逼验证随机临界值覆盖。
