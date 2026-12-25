# 贝叶斯统计

本书从具体例子进入贝叶斯统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [贝叶斯统计的对象与第一个例子](01_introduction_to_bayesian_statistics.md)
2. [Poisson 计数的 Gamma 后验预测](02_poisson_gamma_posterior_prediction.md)
3. [正态均值的精度加权与预测](03_normal_mean_precision_and_prediction.md)
4. [方差未知时的正态更新与 Student 预测](04_unknown_normal_variance_and_student_prediction.md)
5. [几组读数，应该共享多少信息](05_hierarchical_normal_partial_pooling.md)
6. [组间方差也未知，收缩该由谁决定](06_unknown_between_group_variance.md)
7. [边际似然、模型赔率与模型平均](07_marginal_likelihood_and_model_odds.md)
8. [正态点假设、先验尺度与 Lindley 现象](08_normal_point_null_and_lindley_phenomenon.md)
9. [层级正态的 Gibbs 抽样与相关性](09_gibbs_sampling_hierarchical_gaussian.md)
10. [边缘后验的 Metropolis 抽样与条件平均](10_collapsed_metropolis_and_conditional_averaging.md)
11. [用拟合过的模型复演数据，尾概率怎样读](11_posterior_predictive_tail_checks.md)
12. [删除一条观测后，还能给它多大的预测密度](12_leave_one_out_predictive_density.md)
13. [样本很多时，先验怎样让位给似然的曲率](13_bernoulli_posterior_gaussian_interior.md)
14. [一次成功也没有时，后验为什么不呈钟形](14_bernoulli_boundary_gamma_posterior.md)
15. [多测几次同一台仪器，究竟在估哪一种方差](15_within_and_between_group_variance.md)
16. [组内组间方差一起未知时，怎样更新并预测下一组](16_joint_variance_posterior_and_prediction.md)
17. [三台仪表各读一次，为什么一起估反而更准](17_james_stein_identity_and_risk_dominance.md)
18. [收缩不该越过中心，经验贝叶斯又怎样选缩放量](18_positive_part_and_empirical_bayes_shrinkage.md)

19. [不先规定类别，怎样给一整个分布加先验](19_dirichlet_process_stick_breaking_and_conjugacy.md)
20. [下一条记录会复制旧值，分组为什么仍不依赖顺序](20_polya_prediction_and_exchangeable_partitions.md)
21. [后验找对了平均值，可信区间为什么还能报错](21_misspecified_normal_and_credible_coverage.md)
22. [一个温度能修多宽的误差条，能不能修方向](22_quadratic_gibbs_temperature_and_sandwich.md)

23. [给老类别打一点折扣，为什么会出现更多新类别](23_discounted_partitions_and_expected_occupancies.md)
24. [同样按幂次长，最后为什么还带着一个随机倍数](24_alpha_diversity_martingale_and_moments.md)
25. [均值和协方差都未知，怎样用同一组参数更新](25_normal_inverse_wishart_conjugacy.md)
26. [预测比均值后验更宽，先验能不能不用正定尺度](26_multivariate_t_prediction_and_improper_priors.md)
27. [混合里有几种成分，和成分该叫几号](27_finite_gaussian_mixtures_identifiability_and_label_symmetry.md)
28. [忘掉组号以后，还能精确算哪些读数在一起](28_finite_mixture_collapsed_allocations_and_partitions.md)
29. [分组可以无限开，计算时扔掉的尾巴有多大](29_dirichlet_process_gaussian_mixtures_and_truncation.md)
30. [只有一个正态来源，为什么后验仍会拆出多组](30_dp_mixture_occupied_cluster_count_inconsistency.md)
31. [边际曲线的斜率，怎样给出单次观测的后验均值](31_tweedie_identity_and_gaussian_bayes_risk.md)
32. [不预设混合组数，也能检验先验似然是否做到最好](32_gaussian_mixing_npmle_and_support_certificates.md)
33. [每个坐标都只收一点，整个后验还能贴近吗](33_growing_dimension_gaussian_posterior_total_variation.md)
34. [后验质量正好九成五，反复实验也一定盖住九成五吗](34_growing_dimension_credible_ball_coverage.md)
35. [给直方图放先验，后验误差怎样分账](35_dirichlet_histogram_density_and_posterior_risk.md)
36. [用同一批读数比较直方图，细格什么时候值得](36_histogram_model_evidence_and_local_separation.md)
37. [稀疏信号中，到底是没有影响还是影响很小](37_gaussian_spike_slab_inclusion_and_decision.md)
38. [每个坐标几乎确定为零，整体支持还不一定确定](38_sparse_gaussian_posterior_support_mass_and_marginal_decisions.md)
39. [先从先验生成一个真参数，再检查后验能不能认出它](39_simulation_based_posterior_rank_calibration.md)
40. [总名次图看起来均匀，为什么还不能证明后验计算正确](40_conditional_rank_calibration_and_identification_limits.md)
41. [Poisson 后验矩的边际概率比率与贝叶斯决策](41_poisson_posterior_moment_ratios_and_bayes_decisions.md)
42. [有界 Poisson 强度的经验贝叶斯比率估计及误差](42_bounded_poisson_empirical_bayes_frequency_ratio_error.md)
43. [点原假设的 Bayes 因子在原假设下怎样波动](43_normal_point_null_bayes_factor_and_local_alternatives.md)
44. [替代先验在零点消失，为什么会改变模型证据的幂次](44_nonlocal_prior_order_and_bayes_factor_asymptotics.md)
45. [有限错设模型的后验集中与 KL 距离](45_finite_misspecified_bayes_model_kl_concentration.md)
46. [等 KL 模型之间的随机后验选择](46_equal_kl_models_and_random_posterior_selection.md)
47. [凸包预测的对数风险与验证堆叠](47_predictive_stacking_convex_hull_and_validation.md)
48. [混合权重的贝叶斯预测、累计比较与内点积分](48_bayesian_simplex_predictive_regret_and_laplace.md)
49. [只有模拟器没有似然表，拒绝抽样到底近似了哪一个后验](49_abc_rejection_and_exact_noisy_summary_models.md)
50. [容忍度越小越接近后验，为什么不能直接缩到零](50_abc_smoothing_bias_acceptance_and_simulation_budget.md)
51. [第五十一章　均值是参数的平方时，后验为什么不按平方根样本量收缩](51_square_mean_singular_posterior_and_quartic_evidence.md)
52. [第五十二章　两个参数只通过乘积出现，证据为何又多一个对数](52_product_mean_logarithmic_evidence_and_factor_scale_allocation.md)
53. [第五十三章　平均分布函数与平均分位数，为什么不是同一次决策](53_predictive_cdf_mixture_and_wasserstein_bayes_act.md)
54. [第五十四章　高斯重心的带子很整齐，为什么可能漏掉未来观测](54_gaussian_barycenters_and_predictive_interval_calibration.md)
55. [第五十五章　无限高斯序列先验：后验为何缩成一团](55_infinite_gaussian_sequence_prior_and_contraction.md)
56. [第五十六章　报告一个线性读数：可信区间为什么也会漏掉真值](56_gaussian_linear_functional_credible_interval_bias.md)
57. [第五十七章　不重复抽样，只给已见记录换权重：贝叶斯自助法](57_bayesian_bootstrap_dirichlet_weights_and_small_prior_mass.md)
58. [第五十八章　贝叶斯自助什么时候能校准均值，什么时候会完全错过稀有事件](58_bayesian_bootstrap_mean_calibration_and_rare_events.md)
59. [给一整条分布安排先验：每次二分只更新一个比例](59_dyadic_polya_tree_conjugacy_and_weak_consistency.md)
60. [平均是均匀的，单次抽到的分布却可能没有密度](60_polya_tree_density_and_singularity_threshold.md)
61. [把联合后验拆成乘积，近似会丢掉什么](61_finite_posterior_variational_mean_field.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五、六章从层级正态模型解释部分汇聚；第七、八章比较不同模型的预测证据，讲清边际似然、模型平均、正态点假设和先验尺度。第九、十章从连续层级的 Gibbs 更新走到积分消元、独立建议及条件平均，并区分目标不变性、收敛与抽样精度。第十三章证明 Bernoulli 内点的后验正态与覆盖极限；第十四章对照零边界的 Gamma 极限、稀有成功和点质量先验。联合未知组内、组间方差见第十五、十六章；复杂层级的混合诊断仍需进一步研究。

想读用优化近似后验的路线，可由第七章的边际似然接到[第六十一章](61_finite_posterior_variational_mean_field.md)。该章从有限概率表推导证据下界、反向 KL 和平均场坐标更新，用两个耦合的二元状态核对近似边际、联合概率及预测。

第十一章用凸序说明后验预测尾概率的校准，第十二章把它与留一预测区分，给出重算分数的调和恒等式、支持条件和方差边界。

第十五章用重复记录的正交对比分离组内外波动并比较重复数与组数；第十六章给联合方差的 Gibbs 与塌缩后验，说明单条观测下的分配辨识及新组预测差异。

第十七章从高斯分部积分推导 James–Stein 的逐参数风险改进；第十八章证明正部改进，并区分不同经验贝叶斯估计与固定子空间收缩。

第十九章从有限分割定义 Dirichlet 过程，用折棍与 Gamma 比例证明存在，再以精细分割推导精确观测后的共轭；第二十章由 Pólya 预测得到无原子基准下的交换分区、占用频数和簇数增长，并区分有原子基准与潜在混合模型。

第二十一章对固定方差的正态工作模型精确配方，比较后验集中、真实抽样误差与区间覆盖。第二十二章以二次 Gibbs 后验刻画标量温度的边界，再做整张三明治协方差校准。

第二十三章用 Pitman–Yor 折扣构造交换分区，算出块数与占用谱的平均增长；第二十四章用归一化块数鞅证明正且非退化的随机极限，并按预测规则计算正整数矩与一个逆矩。

第二十五章推导逆 Wishart 归一、正态联合共轭与数据证据；第二十六章区别均值与未来观测的多元 t、联合预测相关，以及非正规先验的秩门槛和预测矩门槛。

第二十七章区分有限高斯混合的无序可辨识、开放方差似然退化和后验标签对称。第二十八章把固定组数模型折叠为无标签分区，给出计数与预测密度、重新分组公式和固定样本的 Pólya 极限。

第二十九章把 Dirichlet 过程接到有观测噪声的高斯混合，积分得到分区后验，并证明折棍截断的联合、数据平均后验误差。第三十章按小块大小累加赔率，严格证明真实单正态下占用一块的后验趋零，并区别密度识别与分组计数。

第三十一章由高斯卷积推导 Tweedie 后验矩、边际信息与风险，以及估计分数的确切额外代价。第三十二章用混合似然凸包给出有限支撑、全局方向检验和带网格误差的经验贝叶斯拟合证书。

第三十三章用精确 Hellinger 亲和度给增维高斯后验的全变差充要条件，区分联合与固定投影。第三十四章用非中心卡方给可信球的频率覆盖极限，比较收缩与维数的尺度，并给已知范数上界下的有限样本校准。

第三十五章以 Dirichlet 等长直方图给出后验预测、有限样本四项风险和 Hölder 率。第三十六章以共同读数密度计算模型证据、定维选格及两格相对均匀的局部门槛。

第三十七章用点质量–正态混合推导信号后验、类别决策及平方损失/预测的区别。第三十八章证明全零模型的整体支持后验质量极限，区分正确的边际分类与完整支持概率，再给强稀疏信号的整体后验集中充分条件。

第三十九、四十章建立先验预测模拟的后验秩精确均匀、并列随机化、抽样区间覆盖及依赖反例；由近似后验名次的二项混合刻画有限矩条件与条件辨识，给忽略数据的反例、预定分组校准和联合结构边界。

第四十一章证明Poisson混合后验矩的相邻边际比率、均值单调性与平方风险分解，区分估计潜强度与预测同强度新计数。第四十二章以独立分子分母频数、加一和合法区间截平给固定强度上界下的有限样本加权误差及统一额外风险O(log²n/n)。

第四十三章在正态点原假设中推出Bayes因子分数矩、原假设精确尾部及中间信号检测边界。第四十四章由先验零点消失阶推导局部证据幂次、二次矩先验精确因子和相应中间效应边界。

第四十五章证明有限错设候选的KL后验赔率、指数集中和Hoeffding证书，以及模型平均顺序预测的确定后悔界。第四十六章以CLT/重对数律刻画等KL双候选随机端点、多候选高斯赢家、局部差异与预测风险。

第四十七章区分固定模型选择与预测凸包上的风险最小化，证明堆叠权重条件、验证风险界和留出预测扰动控制。第四十八章给混合权重设置先验，推导逐步预测的有限样本累计界、错设集中与内点积分首项，并与边界直接计算对照。

第四十九章区分拒绝模拟的接受分布、带噪摘要的精确后验与摘要的信息损失；第五十章用球平均的平滑性、接受量及有限预算的均方风险推导容忍度选择。

第五十一章从平方均值模型的精确似然换元推导四次后验形状及证据惩罚。第五十二章计算乘积均值的零点对数诱导密度，证明证据的对数修正、可识别乘积的正态后验与因子尺度分摊。

第五十三章区分合乎预测评分的后验混合与平方 Wasserstein 重心，用分位数证明两类决策；第五十四章计算高斯位置尺度的方差差异、预测区间覆盖和额外 CRPS 损失。

第五十五章把无限高斯序列先验的后验风险拆为偏差、中心方差与后验散布；第五十六章用正态线性泛函的精确覆盖公式，分离区间宽度和中心偏差，并给出光滑度阈值与固定真值反例。

第五十七章以小浓度 Dirichlet 后验和总变差耦合导出贝叶斯自助，并与普通自助比较均值散布。第五十八章证明条件均值正态与频率覆盖，给未观察稀有事件在局部尺度上的退化反例。

第五十九章构造二分 Pólya 树，用逐节点条件比例证明精确共轭和任意固定真实分布下的弱后验一致性。第六十章用平方范数与平方根亲和度给出对称树的平方可积密度／奇异性分界，并量化截断误差。
