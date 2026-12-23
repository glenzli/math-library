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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五、六章从层级正态模型解释部分汇聚；第七、八章比较不同模型的预测证据，讲清边际似然、模型平均、正态点假设和先验尺度。第九、十章从连续层级的 Gibbs 更新走到积分消元、独立建议及条件平均，并区分目标不变性、收敛与抽样精度。第十三章证明 Bernoulli 内点的后验正态与覆盖极限；第十四章对照零边界的 Gamma 极限、稀有成功和点质量先验。联合未知组内、组间方差见第十五、十六章；复杂层级的混合诊断仍需进一步研究。

第十一章用凸序说明后验预测尾概率的校准，第十二章把它与留一预测区分，给出重算分数的调和恒等式、支持条件和方差边界。

第十五章用重复记录的正交对比分离组内外波动并比较重复数与组数；第十六章给联合方差的 Gibbs 与塌缩后验，说明单条观测下的分配辨识及新组预测差异。

第十七章从高斯分部积分推导 James–Stein 的逐参数风险改进；第十八章证明正部改进，并区分不同经验贝叶斯估计与固定子空间收缩。

第十九章从有限分割定义 Dirichlet 过程，用折棍与 Gamma 比例证明存在，再以精细分割推导精确观测后的共轭；第二十章由 Pólya 预测得到无原子基准下的交换分区、占用频数和簇数增长，并区分有原子基准与潜在混合模型。

第二十一章对固定方差的正态工作模型精确配方，比较后验集中、真实抽样误差与区间覆盖。第二十二章以二次 Gibbs 后验刻画标量温度的边界，再做整张三明治协方差校准。

第二十三章用 Pitman–Yor 折扣构造交换分区，算出块数与占用谱的平均增长；第二十四章用归一化块数鞅证明正且非退化的随机极限，并按预测规则计算正整数矩与一个逆矩。

第二十五章推导逆 Wishart 归一、正态联合共轭与数据证据；第二十六章区别均值与未来观测的多元 t、联合预测相关，以及非正规先验的秩门槛和预测矩门槛。

第二十七章区分有限高斯混合的无序可辨识、开放方差似然退化和后验标签对称。第二十八章把固定组数模型折叠为无标签分区，给出计数与预测密度、重新分组公式和固定样本的 Pólya 极限。
