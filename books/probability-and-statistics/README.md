# 概率论与数理统计

本书从有限概率空间出发，系统介绍随机变量、分布、条件期望、极限定理、参数估计及假设检验，并进一步讨论经验似然、渐近推断和若干专题。有限离散模型所需的前置知识为高中代数；连续分布及统计渐近理论需要微积分、数学分析和线性代数，其中测度论与随机过程相关内容另行列明所需前置知识。

本书当前仍处于扩充与审校阶段。

## 阅读顺序

- 第一至六章介绍有限概率空间、联合分布、估计量和连续密度。在学习 [Lebesgue 积分与 Radon–Nikodym 定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/README.md)后，可于第四章之后阅读[第五十一章](51_conditional_expectation_and_observed_information.md)，将有限分组的条件平均推广至任意子 $\sigma$-代数上的条件期望，为[随机过程](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/stochastic-processes/01_stochastic_processes_foundations.md)和[鞅论](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/martingale-theory/01_introduction_to_martingale_theory.md)提供基础。
- 第七至十章研究样本均值的弱大数定律、依分布收敛、特征函数和一维中心极限定理。随后可阅读[第五十二章](52_vector_limits_and_delta_method.md)，学习由一维投影建立向量弱收敛和中心极限定理，以及连续映射、Slutsky 法则与 Delta 法。第十一至二十章介绍参数估计、置信区间及统计检验，其中第十五章的多项计数是向量中心极限定理的具体应用。
- 第二十一至五十章按专题组织：第二十一、二十二及三十一至三十四章研究大偏差、中偏差与正态近似；第二十三、二十四及三十五至三十八章讨论自助法和经验似然；第二十五、二十六及第四十三、四十四章分别研究 Poisson 近似、占位与集邮问题；第二十七至三十章讨论方差下界和 U 统计量；第三十九至四十二章研究充分完备性、统计检验和测量误差；第四十五至五十章研究概率事件的反复发生、几乎必然极限及可交换序列的延拓。

## 正文

1. [有限概率空间与条件概率](01_finite_probability_and_conditioning.md)
2. [随机变量、期望与方差](02_random_variables_and_moments.md)
3. [离散分布与等待时间](03_standard_discrete_distributions.md)
4. [联合、边缘与条件分布](04_joint_distributions_and_conditioning.md)
5. [抽样、估计量与均方误差](05_sampling_and_estimators.md)
6. [连续分布、密度与分布函数](06_continuous_probability_densities.md)
7. [弱大数定律](07_weak_law_of_large_numbers.md)
8. [分布函数与依分布收敛](08_distribution_functions_and_weak_convergence.md)
9. [特征函数、独立性与矩](09_characteristic_functions_and_moments.md)
10. [二项分布的正态极限](10_de_moivre_laplace_from_characteristic_functions.md)
11. [充分统计量与无偏估计](11_sufficient_statistics_and_unbiased_estimation.md)
12. [似然、费舍尔信息与估计下界](12_likelihood_fisher_information_and_estimation.md)
13. [极大似然估计的渐近性质与置信区间](13_maximum_likelihood_and_asymptotic_confidence.md)
14. [点假设的似然比、得分与 Wald 检验](14_likelihood_ratio_score_and_wald_tests.md)
15. [多项分布的拟合优度检验](15_multinomial_goodness_of_fit.md)
16. [列联表的独立性检验](16_contingency_table_independence.md)
17. [秩和统计量与精确置换检验](17_rank_sum_and_exact_permutation.md)
18. [配对随机化检验、符号翻转与 Monte Carlo p 值](18_paired_randomization_and_monte_carlo_p_values.md)
19. [单样本正态模型的精确置信区间与预测区间](19_exact_normal_confidence_and_prediction.md)
20. [两样本正态模型的精确推断与 Welch 方法](20_two_sample_normal_pivots_and_welch.md)
21. [样本均值的指数倾斜、大偏差与中偏差](21_exponential_tilting_for_sample_means.md)
22. [有限字母表的 Sanov 定理与条件经验分布](22_finite_alphabet_sanov_and_typical_rare_compositions.md)
23. [样本均值的经验自助法（Bootstrap）](23_empirical_bootstrap_for_the_mean.md)
24. [端点估计与 m-out-of-n 自助法](24_endpoint_bootstrap_failure_and_small_resamples.md)
25. [Poisson 二项分布的耦合与 Poisson 近似](25_poisson_binomial_and_coupling_bounds.md)
26. [局部依赖下的 Chen–Stein Poisson 近似](26_local_dependence_poisson_stein_bounds.md)
27. [无偏估计的有限差分方差下界](27_finite_difference_variance_lower_bounds.md)
28. [U 统计量的 Hoeffding 分解与退化极限](28_hoeffding_decomposition_and_degenerate_u_statistics.md)
29. [二阶退化 U 统计量的 Hilbert–Schmidt 谱极限](29_canonical_u_statistics_hilbert_schmidt_limit.md)
30. [二阶退化 U 统计量的高斯乘子校准](30_gaussian_multiplier_calibration_of_canonical_u_statistics.md)
31. [Berry–Esseen 不等式与一致正态逼近](31_berry_esseen_smoothing_and_uniform_normal_error.md)
32. [二项分布的中偏差与相对尾概率误差](32_binomial_moderate_deviations_and_relative_tail_error.md)
33. [格点局部中心极限定理](33_lattice_local_limit_and_exact_count_probabilities.md)
34. [二项分布的 Edgeworth 展开与连续性修正](34_binomial_lattice_edgeworth_and_continuity_correction.md)
35. [均值的经验似然](35_empirical_likelihood_for_the_mean.md)
36. [线性矩模型的经验似然与过识别检验](36_empirical_likelihood_linear_moments_and_overidentification.md)
37. [分位数经验似然与精确秩区间](37_quantile_empirical_likelihood_and_exact_rank_inversion.md)
38. [联合分位数经验似然与多项概率模型](38_joint_quantile_empirical_likelihood_and_multinomial_cells.md)
39. [Basu 定理与完备充分统计量](39_basu_complete_sufficiency_and_ancillary_independence.md)
40. [指数分布的归一化比例与最大值检验](40_exponential_proportions_spacings_and_exact_maximum_test.md)
41. [经典测量误差与回归衰减](41_classical_measurement_error_and_regression_attenuation.md)
42. [重复测量与协方差比率推断](42_replicate_measurements_and_covariance_ratio_inference.md)
43. [占位模型的空类别数与 Poisson 化](43_occupancy_empty_classes_and_poissonization.md)
44. [集邮问题的等待时间与覆盖阈值](44_coupon_collector_waiting_stages_and_coverage_threshold.md)
45. [Borel–Cantelli 引理与二阶矩法](45_borel_cantelli_and_second_moment_recurrence.md)
46. [可积独立同分布变量的强大数定律](46_integrable_iid_strong_law_by_truncation_and_maximal_control.md)
47. [布朗运动的重对数律](47_brownian_iterated_logarithm_two_geometric_grids.md)
48. [有界独立同分布变量的重对数律与中偏差](48_bounded_iid_iterated_logarithm_and_moderate_tilts.md)
49. [有限可交换性与有放回抽样近似](49_finite_exchangeability_and_sampling_with_replacement.md)
50. [二元可交换序列的无限延拓与截断 Hausdorff 矩问题](50_binary_extendibility_and_truncated_hausdorff_moment_tests.md)
51. [条件期望、子 σ-代数与条件分布](51_conditional_expectation_and_observed_information.md)
52. [向量弱收敛、中心极限定理与 Delta 法](52_vector_limits_and_delta_method.md)

- [习题解答](SOLUTIONS.md)
- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)

## 继续阅读

第十五章通过多项频率误差的正交投影导出 Pearson 拟合优度统计量的自由度，并区分渐近与精确尾概率。第十六章在估计边际概率的条件下建立列联表独立性检验，并讨论条件精确检验。第十七、十八章分别由标签可交换性和配对实验设计导出有限样本置换及随机化检验，并研究并列值与 Monte Carlo 抽样下的尾概率计算。

第十九章在单样本正态模型下导出均值和方差的置信区间及新观测的预测区间。第二十章讨论两样本正态模型中的精确枢轴量、Welch 近似与保守置信区间。

第二十一章由指数倾斜方法导出样本均值的大偏差与中偏差结果。第二十二章利用有限字母表的类型概率研究经验分布的罕见事件及相应的条件渐近分布。

第二十三章在有限方差条件下建立样本均值经验自助统计量的条件极限及其标准化结果。第二十四章分析端点估计的普通自助法在零点产生的原子质量，并研究较小重抽样本量下的极限和置信区间构造。

第二十五章通过对独立 Bernoulli 分量与 Poisson 分量分别构造极大耦合，建立稀有事件计数的总变差近似界。第二十六章利用生灭过程导出 Stein 方程的离散差分估计，进一步处理局部依赖及仅有两两独立性时的反例。

第二十七章由两点似然比及多点正交投影建立无偏估计量的有限差分方差下界，并讨论参数依赖的分布支撑。第二十八章给出 U 统计量的 Hoeffding 正交分解、精确方差及有限秩二阶退化极限。

第二十九、三十章以 Hoeffding 分解为基础。第二十九章利用平方可积核的谱展开与统一截断估计建立无限秩退化极限；第三十章证明高斯乘子统计量的条件分布校准，并以二点模型说明普通居中经验自助法可能失效。

第三十一章利用特征函数与紧频带平滑建立 Berry–Esseen 一致误差界，并给出格点分布的误差下界。第三十二章利用二项分布的指数倾斜及离散尾和，研究相对尾概率误差及对称与非对称情形的中偏差适用范围。

第三十三章利用格点 Fourier 反演和最大格距证明有限二阶矩条件下的一致局部中心极限定理，讨论单点概率、短区间和与条件和。第三十四章由 Stirling 展开和梯形求和给出一阶格点 Edgeworth 展开，区分整数阈值的半格修正、非整数阈值的周期修正与偏度项，并估计一致余项。

第三十五、三十六章研究均值经验似然权重的有限样本乘子表示及有界非退化样本下的 Wilks 极限，并推广至向量矩约束与线性矩模型。第三十六章利用相对熵控制全局最优解的局部化，在相应非退化与满秩条件下证明拟合后剩余似然差和真参数相对拟合值的似然差具有联合独立的卡方极限。

第三十七章由两个观测组的概率约束得到分位数经验似然的显式权重，区分空组不可行性与二项参数似然，建立精确秩检验反演、真实分位点处的 Wilks 极限及局部一致二次展开。第三十八章推广至多项概率单元，建立联合秩置信区域、累积概率协方差矩阵的三对角逆矩阵、联合卡方极限与局部一致二次近似。

第三十九章证明 Basu 定理，并利用变换唯一性验证正态位置族和指数分布族中统计量的完备充分性。第四十章建立指数样本的归一化比例与均匀样本间距的对应关系，导出最大比例的分布、期望及精确的尺度不变检验。

第四十一章讨论经典测量误差与 Berkson 型测量误差，导出回归斜率衰减及校准预测，并构造潜在斜率不可识别的反例。第四十二章利用独立重复测量的交叉协方差识别响应系数，研究比率估计量的一致性与渐近方差，以及共享随机误差引起的偏差。

第四十三章建立固定样本量占位模型的空类数矩公式，并利用 Poisson 化得到独立类别计数。第四十四章由几何等待时间分解计算集邮时间的期望与方差，再通过去 Poisson 化建立固定样本量下完全覆盖时间的 Gumbel 极限。

第四十五章证明 Borel–Cantelli 引理及依赖事件列的二阶矩判据。第四十六章利用变量截断、Kolmogorov 最大不等式及 Kronecker 引理证明可积独立同分布随机变量的强大数定律，并讨论有限路径极限的可积性条件。

第四十七章利用不同公比的几何网格、反射原理和独立增量证明布朗运动的重对数律。第四十八章由指数最大不等式与指数倾斜得到中偏差的对数渐近式，证明有界独立同分布变量的重对数律及样本均值的长期几乎必然波动界。

第四十九章建立有限可交换序列的随机计数向量表示、标签碰撞耦合界及有限二元延拓判据。第五十章将二元序列的无限可交换延拓归结为截断 Hausdorff 矩的半正定矩阵判据，并通过反例说明两项正相关或较短前缀可无限延拓均不足以保证原序列可无限延拓。第五十一章利用 Radon–Nikodym 定理建立一般条件期望，研究均方最优预测和条件分布；第五十二章证明 Cramér–Wold 判据、固定维数的 Lindeberg 中心极限定理与向量 Delta 法。
