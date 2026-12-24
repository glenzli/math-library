# 不确定性量化

本书从具体例子进入不确定性量化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [两个输入的方差，怎样区分单独贡献和交互](01_introduction_to_uncertainty_quantification.md)
2. [多个输入的方差拆分与总效应](02_functional_anova_and_total_effects.md)
3. [用 Legendre 展开的系数核算方差](03_legendre_expansion_and_variance_budget.md)
4. [系数本来为零，为什么样本却算出了方差](04_sampling_orthogonal_coefficients_and_energies.md)
5. [重抽一个坐标，怎样给总效应一个误差范围](05_pick_freeze_effects_and_confidence_bounds.md)
6. [每个小格都抽到样本，方差为什么会变小](06_stratified_variance_and_integer_allocation.md)
7. [点集看起来很均匀，就能把积分算好吗](07_star_discrepancy_and_smooth_quadrature.md)
8. [两个输入说的是同一件事，方差该记在谁名下](08_dependent_inputs_and_shapley_effects.md)
9. [相关的线性读数，怎样算出每一步新增的信息](09_gaussian_shapley_and_conditional_residuals.md)
10. [大部分样本做得粗，为什么仍能得到精细的平均](10_multilevel_monte_carlo_and_coupled_corrections.md)
11. [不用预先截断，随机抽一层能不能保持无偏](11_randomized_levels_and_unbiased_telescoping.md)
12. [罕见事件抽得到，还要问权重会不会爆](12_importance_sampling_gaussian_tails_and_second_moments.md)
13. [罕见事件有两头时，不能只搬一次均值](13_mixed_tail_proposals_and_vanishing_relative_error.md)
14. [控制变量的投影方差与独立训练预算](14_control_variate_projection_and_training_budget.md)
15. [同样本控制回归的偏差、逆卡方门槛与精确风险](15_reused_gaussian_controls_and_exact_intercept_risk.md)
16. [少数样本为什么会左右拟合，抽样时能不能先把这笔账摊平](16_leverage_weighted_sampling_and_empirical_gram_certificates.md)
17. [经验矩阵已经很正交，为什么拟合仍会读错一个高次项](17_weighted_least_squares_risk_and_quadrature_aliasing.md)
18. [只保留几条输入方向，丢掉的预测精度怎么算](18_gaussian_ridge_risk_and_active_subspaces.md)
19. [用两次有噪梯度测量，给降维误差开一张证书](19_paired_noisy_gradients_and_ridge_certificates.md)
20. [分布函数一致置信带与广义逆分位数](20_uniform_distribution_bands_and_quantile_inversion.md)
21. [带原子的上尾均值与两类稳定性界](21_atom_aware_upper_tail_means_and_stability_bounds.md)
22. [次序统计量容忍区间与原子](22_order_statistic_tolerance_intervals_and_atoms.md)
23. [同时容忍窗口与间隔筛选](23_simultaneous_tolerance_windows_and_spacing_selection.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四章区分截断误差与有限样本系数误差，第五章用配对样本估计一阶与总效应。第六章从精确方差推导分层抽样的整数预算分配和小格方差下降率，第七章用星差异与光滑混合变化量控制确定性积分误差，并区分一维边缘均匀与多维联合均匀。

第八章从条件方差增益建立相依输入的 Shapley 分配，第九章把联合高斯线性模型的增量化为一个条件残差公式。

第十章把不同离散层的耦合差和成本分开；第十一章考察随机抽层如何去偏，以及何时仍可有有限二阶矩与平均成本。

第十六章证明杠杆采样的经验 Gram 二阶误差与最优行界；第十七章区分通过样本的拟合风险、回退损失和求积混叠。

第十八章用 Gaussian Hermite 展开给出脊预测误差与弃置梯度能量的精确式，区分活跃子空间与最优低维预测。第十九章用成对有噪梯度去除二阶偏差，给出有限样本风险与子空间证书，并将差分偏差单列。

第二十章将有限概率网和广义逆耦合用于任意分布的统一置信带、分位数区间与局部斜率误差；第二十一章用阈值凸优化解释原子上尾均值，给出分布函数带和一次耦合误差的稳定性。

第二十二章用均匀间隔与广义逆推导固定秩容忍区间的精确及保守内容保证；第二十三章校准数据依赖窗口选择，并计算均匀最小间隔的精确分布。
