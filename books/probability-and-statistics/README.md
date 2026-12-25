# 概率论与数理统计

先在有限样本空间逐点计算，再研究随机量和统计推断。开读需要高中代数；连续分布和高维统计需要数学分析与线性代数。

当前版本为扩写中的阶段稿。

## 阅读顺序

- 从第一至六章进入有限概率、联合分布、估计量和连续密度。熟悉 [Lebesgue 积分与 Radon–Nikodym 定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/README.md)后，可在第四章之后接读[第五十一章](51_conditional_expectation_and_observed_information.md)，从分组平均推广到任意子 $\sigma$-代数，并为[随机过程](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/stochastic-processes/01_stochastic_processes_foundations.md)和[鞅](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/martingale-theory/01_introduction_to_martingale_theory.md)准备条件期望。
- 第七至十章讨论均值的稳定与一维正态极限。接着读[第五十二章](52_vector_limits_and_delta_method.md)可由一维投影推得向量极限，并把极限传给统计量。之后读第十一至二十章的估计、置信区间和检验，向量极限在第十五章的多项计数中有具体应用。
- 第二十一至五十章按问题接读。固定幅度和渐近衰减的偏差见第二十一、二十二、三十一至三十四章，重抽与经验似然见第二十三、二十四、三十五至三十八章，路径上的概率极限见第四十五至四十八章。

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
10. [从特征函数到二项分布的正态极限](10_de_moivre_laplace_from_characteristic_functions.md)
11. [充分统计量与无偏估计](11_sufficient_statistics_and_unbiased_estimation.md)
12. [似然、费舍尔信息与估计下界](12_likelihood_fisher_information_and_estimation.md)
13. [从极大似然到大样本置信区间](13_maximum_likelihood_and_asymptotic_confidence.md)
14. [点假设的似然比、得分与 Wald 检验](14_likelihood_ratio_score_and_wald_tests.md)
15. [多类频数偏了多少才不寻常](15_multinomial_goodness_of_fit.md)
16. [列联表中，分清边际比例与相互关联](16_contingency_table_independence.md)
17. [秩和、并列与精确置换检验](17_rank_sum_and_exact_permutation.md)
18. [配对随机化、翻号与抽样尾秩](18_paired_randomization_and_monte_carlo_p_values.md)
19. [只有几次测量，均值的误差条怎样算得准](19_exact_normal_confidence_and_prediction.md)
20. [比较两组均值，要不要合并它们的噪声](20_two_sample_normal_pivots_and_welch.md)
21. [均值偏得很远，正态误差条还够用吗](21_exponential_tilting_for_sample_means.md)
22. [频数表整体偏了，最常见的偏法是哪一种](22_finite_alphabet_sanov_and_typical_rare_compositions.md)
23. [原始样本只有一份，怎样重抽出均值的误差](23_empirical_bootstrap_for_the_mean.md)
24. [用重抽估计最大值，为什么反而要少抽一些](24_endpoint_bootstrap_failure_and_small_resamples.md)
25. [很多种罕见事件加起来，Poisson 近似有多准](25_poisson_binomial_and_coupling_bounds.md)
26. [只共享几个邻居的稀有事件，还能不能用 Poisson 数](26_local_dependence_poisson_stein_bounds.md)
27. [不能对似然求导时，两个模型也能限制估计方差](27_finite_difference_variance_lower_bounds.md)
28. [把所有小组合都平均，为什么首阶误差可能突然消失](28_hoeffding_decomposition_and_degenerate_u_statistics.md)
29. [有限秩以外，退化 U 统计量怎样得到谱极限](29_canonical_u_statistics_hilbert_schmidt_limit.md)
30. [保留配对结构的高斯乘子校准](30_gaussian_multiplier_calibration_of_canonical_u_statistics.md)
31. [样本均值接近正态之后，还要问整条分布差多少](31_berry_esseen_smoothing_and_uniform_normal_error.md)
32. [二项尾概率已经很小，正态还能算对它的倍数吗](32_binomial_moderate_deviations_and_relative_tail_error.md)
33. [一个格点的概率怎样从正态曲线读出](33_lattice_local_limit_and_exact_count_probabilities.md)
34. [二项累计概率中的半格与偏斜](34_binomial_lattice_edgeworth_and_continuity_correction.md)
35. [不指定总体密度，怎样直接比较某个候选均值的似然](35_empirical_likelihood_for_the_mean.md)
36. [一组总体矩共同约束参数时，剩下的似然差为什么能检验模型](36_empirical_likelihood_linear_moments_and_overidentification.md)
37. [分位数经验似然与精确秩区间](37_quantile_empirical_likelihood_and_exact_rank_inversion.md)
38. [联合分位数经验似然与多项概率格子](38_joint_quantile_empirical_likelihood_and_multinomial_cells.md)
39. [第三十九章　已经把参数信息汇总好了，剩下的形状还会跟这份汇总一起变吗](39_basu_complete_sufficiency_and_ancillary_independence.md)
40. [第四十章　一次特别长的读数，占总量多少才算不寻常](40_exponential_proportions_spacings_and_exact_maximum_test.md)
41. [第四十一章　横坐标也有误差时，回归斜率为什么会变平](41_classical_measurement_error_and_regression_attenuation.md)
42. [第四十二章　同一个真实值测两遍，怎样从交叉协方差找回斜率](42_replicate_measurements_and_covariance_ratio_inference.md)
43. [第四十三章　抽了这么多次，还有多少种类根本没见到](43_occupancy_empty_classes_and_poissonization.md)
44. [第四十四章　集齐最后一种标签，为什么要抽到类别数乘上对数](44_coupon_collector_waiting_stages_and_coverage_threshold.md)
45. [第四十五章　单次偏差的概率很小，为什么还可能反复发生](45_borel_cantelli_and_second_moment_recurrence.md)
46. [第四十六章　平均值怎样沿每一条路径稳定：强大数律只需一阶矩](46_integrable_iid_strong_law_by_truncation_and_maximal_control.md)
47. [第四十七章　正态尺度只是单时刻的，反复走到边界需要重对数](47_brownian_iterated_logarithm_two_geometric_grids.md)
48. [第四十八章　有界的独立增量没有正态尾，怎样仍得到同一重对数常数](48_bounded_iid_iterated_logarithm_and_moderate_tilts.md)
49. [第四十九章　顺序不重要，不等于样本是条件独立的](49_finite_exchangeability_and_sampling_with_replacement.md)
50. [第五十章　一小段可交换的零一序列，怎样判断能否无限延长](50_binary_extendibility_and_truncated_hausdorff_moment_tests.md)
51. [第五十一章　只看到部分记录，怎样计算条件平均](51_conditional_expectation_and_observed_information.md)
52. [第五十二章　从一条投影到整组抽样误差](52_vector_limits_and_delta_method.md)

- [习题解答](SOLUTIONS.md)
- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)

## 继续阅读

第十五章用多项频数的投影解释拟合优度检验的自由度，并区分近似与精确尾概率；第十六章扣除估计边际造成的变化，再讨论小型表格的条件精确检验。第十七、十八章分别从标签可交换性与配对实验设计推导有限样本检验，并解释有并列和只抽部分分配时怎样计算尾概率。

第十九章区分单样本的均值、方差和预测区间；第二十章比较正态两组的精确枢轴、Welch 近似和保守差值区间。

第二十一章用指数倾斜分清固定偏差和中偏差；第二十二章用有限字母型概率求整张频数表的罕见事件及其条件典型组成。

第二十三章用有限方差证明经验重抽下均值的条件极限和标准化；第二十四章算出普通重抽估计端点的零原子，再用较小重抽规模恢复极限与区间。

第二十五章用最紧的逐项配对证明独立稀有事件的 Poisson 全分布逼近。第二十六章以进出链证明 Stein 离散方程的差分控制，再处理邻域重叠与仅两两独立的反例。

第二十七章从两点似然比与多点正交投影给无偏方差下界，并处理移动端点。第二十八章给出 U 统计的 Hoeffding 正交分解、精确方差及有限秩二阶退化极限。

第二十九、三十章延续 Hoeffding 分解：用平方可积核的谱展开与统一截断界处理无限秩退化极限，再证明按观测加高斯乘子的条件校准，并用二点模型精确定位普通居中重抽的失败。

第三十一章从紧频带平滑与特征函数证明 Berry–Esseen 一致绝对误差并给格点下界。第三十二章用二项倾斜和离散尾和计算相对误差，区分非对称三次和对称四次偏差窗口。

第三十三章用整数 Fourier 反演和最大格距证明有限二阶矩下的一致局部中央极限，区分单点、短窗和条件和。第三十四章用二项 Stirling 展开与梯形求和得到一阶 Edgeworth 公式，分清整数半格、非整数锯齿与偏度修正，并给出一致余项。

第三十五、三十六章建立均值经验似然的有限样本权重乘子、严证有界非退化抽样的 Wilks 极限，推广到向量矩约束与线性矩模型，利用相对熵定位全局解并证明参数与过识别检验的独立卡方极限。

第三十七章将单分位数经验似然化为二格权重闭式，区分空格可行性与二项参数似然，证明精确秩反演和局部 Wilks。第三十八章推广至多项格子，严证联合秩反演、累积概率协方差的三对角精度及统一局部卡方近似。

第三十九章证明完备充分统计量与辅助统计量独立，并用变换唯一性核对正态位置和指数尺度。第四十章建立指数比例与均匀间距的对应，精确求最大份额分布、均值和无尺度尾检验。

第四十一章区分经典与 Berkson 测量误差，推导衰减、预测校准与观测分布不能识别的反例。第四十二章用重复独立读数的交叉协方差识别斜率，推导一阶波动、两次测量顺序的方差差及共享漂移的偏差。

第四十三章计算固定抽样的空类数与负协方差，并给 Poisson 随机化的独立计数；第四十四章分阶段计算集齐时间，再把随机样本量夹回固定样本量，得到完整覆盖的过渡律。

第四十五章区分边缘概率与反复发生，证明 Borel–Cantelli 和二阶矩判据；第四十六章用截断、最大不等式和分部求和，从一阶矩建立 iid 强大数律与边界。

第四十七章用两套几何网格证明布朗重对数律，区分最大值上界与独立块下界。第四十八章由指数鞅和中偏差倾斜证明有界独立和的重对数律，并解释样本均值的长期包络。

第四十九章用配额和碰撞耦合区分有限可交换与独立混合，给有限二元延拓方程。第五十章证明二元无限延拓的两块矩阵判据，并构造正相关、短前缀可延拓却不能无限延拓的反例。
