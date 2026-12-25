# 不确定性量化

观测支持怎样的输入分布，输入经模型会产生怎样的输出，输出的波动又该怎样解释？本书从两个开关的方差和交互入手，推导传播、敏感性和数值误差，再将观测校准和预测放进同一条计算链。

## 先修与阅读路线

需要期望、方差、条件分布与矩阵乘法。处理连续输入可复习[非负函数的 Lebesgue 积分](https://github.com/glenzli/math-library/blob/main/books/measure-and-integration/04_nonnegative_lebesgue_integrals.md)，相关小扰动传播用到 [Taylor 公式和余项](https://github.com/glenzli/math-library/blob/main/books/mathematical-analysis/07_taylor_formula_and_remainders.md)。标定前可读《贝叶斯统计》的[正态均值更新与预测](https://github.com/glenzli/math-library/blob/main/books/bayesian-statistics/03_normal_mean_precision_and_prediction.md)，数值抽样则与《蒙特卡洛数值方法》的[重要性权重和自归一化读数](https://github.com/glenzli/math-library/blob/main/books/monte-carlo-methods/02_importance_sampling_variance.md)相接。

- **从观测到输入，再到输出。** [第 32 章](32_linear_gaussian_calibration_and_prediction.md)用带噪观测求参数的后验，并预测共用偏置的未来读数。[第 1 章](01_introduction_to_uncertainty_quantification.md)给相关输入的小扰动传播，第 3–7、10–17 章从多项式展开和随机化数值方法计算整体误差。
- **敏感性与输入依赖。** 第 1–2、5 章从条件平均得到独立输入的主效应与交互，第 8–9 章对相关输入用条件增益定义 Shapley 份额，第 18–19 章计算降维后可能损失的预测精度。若只有边缘而不知道联合律，第 30–31 章给总量分布与分位数的锐界。
- **输出风险与有限观测。** 第 20–23 章处理分位数、上尾均值及容忍区间，第 26–27 章用误差证书刻画有限点值支持的积分精度，第 28–29 章在联合分布的移动预算内计算最坏期望与超限概率。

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
24. [第二十四章　让每个坐标都把各段走一遍，为什么不一定总比独立抽样好](24_latin_hypercube_pair_covariance_and_exact_variance.md)
25. [第二十五章　分段越来越细以后，多元积分的剩余误差来自哪一部分](25_latin_hypercube_main_effects_and_asymptotic_variance.md)
26. [第二十六章　只测几个位置时，怎样给函数积分一个可检验的误差](26_kernel_quadrature_rkhs_error_and_gaussian_conditioning.md)
27. [第二十七章　布朗桥给出一把尺子：等距取点到底有多准](27_brownian_bridge_trapezoid_error_and_minimax_meshes.md)
28. [第二十八章　给分布一点移动自由，最坏的平均损失怎样计算](28_transport_budgets_and_worst_case_expectations.md)
29. [第二十九章　最坏的超限概率，由离边界最近的概率质量决定](29_worst_event_probability_by_transport_distances.md)
30. [第三十章　知道每一段等待的分布，仍然不知道总等待的分布](30_fixed_marginals_sharp_sum_bounds_by_nested_matching.md)
31. [第三十一章　总量分位数如何反演，为什么最坏值有时只能逼近](31_marginal_sum_quantile_inversion_and_continuous_nonattainment.md)
32. [第三十二章　重复校准读数，哪一部分不确定性会传到预测](32_linear_gaussian_calibration_and_prediction.md)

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

第二十四章从拉丁超立方两行条件平均推导投影协方差与交互反例。第二十五章证明固定维数下一阶方差恰等主效应剥离后的能量，并给平滑加性函数的三次方差速率。

第二十六章对核积分分别给出确定函数的最坏误差证书和高斯后验方差，并处理噪声与新增观测。第二十七章从布朗桥独立区间残差和平方导数范数推导等距梯形求积的精确误差，证明无噪确定性自适应求点也不能改善最坏界。

第二十八章用紧凸代价损失图证明 Wasserstein 预算下的最坏期望与价格对偶；第二十九章把闭事件最坏概率化成可拆质量的排序问题，并区分开事件上确界与是否达到。

第三十章借嵌套邻列与最大流证明两个固定边缘之和的有限锐界；第三十一章给出可达的分位反演、连续反例及有限网格误差。

第三十二章由线性观测建立参数后验和未来读数的联合预测，再用重复校准解释共享偏置怎样留下可计算的参数方差。
