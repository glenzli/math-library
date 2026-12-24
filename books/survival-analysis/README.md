# 生存分析

本书从具体例子进入生存分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [右删失下的风险集与乘积极限](01_introduction_to_survival_analysis.md)
2. [风险集如何累加成累计风险](02_nelson_aalen.md)
3. [两种事件竞争时哪一个先发生](03_competing_risk_incidence.md)
4. [改变一个风险率会怎样改变另一种结果的发生率](04_competing_risk_discrete_intervention.md)
5. [两组的故障次数怎样公平比较](05_logrank_test.md)
6. [不指定基准风险怎样估计风险比](06_cox_partial_likelihood.md)
7. [迟到的设备不该进入早期风险集](07_delayed_entry_and_left_truncation.md)
8. [难以被完整看到的故障，怎样补回分量](08_inverse_censoring_weights_and_restricted_means.md)
9. [只跟踪到一半，也能估计各类故障发生了多少](09_competing_risk_product_limit.md)
10. [同一风险集分给不同出口，误差也会彼此牵连](10_competing_risk_joint_covariance.md)
11. [追踪途中变化的读数怎样改写删失权重](11_sequential_right_censoring_weights.md)
12. [预测与保留权重怎样共同修正失访](12_augmented_survival_weights_and_double_robustness.md)
13. [每台设备只检查一次，如何拼出故障时间分布](13_current_status_isotonic_likelihood.md)
14. [只知道故障发生在哪一段，概率质量应该放在哪里](14_grouped_interval_censoring_and_em.md)
15. [风险比的拟合值为什么会一直长上去](15_cox_likelihood_existence_and_separation.md)
16. [同一天坏了几台设备，还能只比较风险集吗](16_cox_ties_and_conditional_subset_likelihood.md)

17. [状态还能转回来，怎样把多轮的观测接成转移表](17_multistate_product_integrals_and_covariance.md)
18. [同在一间检修室，为什么还要按来路分别算](18_nonmarkov_occupancy_and_landmark_transitions.md)
19. [已经因别的原因离队，为什么还留在分母里](19_subdistribution_hazards_and_cif.md)
20. [竞争事件已经看见，为什么后来还要打折计数](20_censoring_weights_for_subdistribution_risk.md)
21. [只看现在还在工作的设备，寿命为何被拉长了](21_stationary_prevalence_length_bias_and_ages.md)
22. [从已运行的设备开始随访，没等到故障怎样补权](22_prevalent_cohort_censoring_and_pooled_weights.md)
23. [重复故障不能去重：累计均值与设备内方差](23_recurrent_mean_counts_and_cluster_variance.md)
24. [同一台设备反复出问题：共享脆弱性与时间条件似然](24_gamma_frailty_posterior_and_conditional_event_times.md)
25. [随访断了，哪些寿命结论还能由数据决定](25_dependent_censoring_sharp_bounds.md)
26. [失访后的故障率要偏多少，结论才会改写](26_post_censor_hazard_odds_sensitivity.md)
27. [前期更容易故障、后期反倒更稳，怎样让检验看见它](27_weighted_logrank_and_local_time_varying_hazards.md)
28. [同时看早、中、晚三个分数，不能只把最显眼的一个当作单次检验](28_joint_weighted_logrank_calibration_and_predictable_weights.md)
29. [用风险集的局部回归估计累计加性效应](29_aalen_additive_hazards_and_cumulative_coefficients.md)
30. [从累计风险读出使用时间，还需要把预测拉回单调吗](30_additive_hazard_survival_rmst_and_monotone_projection.md)
31. [风险集随记录缩小，还能不能给整张风险表作置信域](31_risk_set_likelihood_martingale_and_joint_confidence.md)
32. [把同一份联合置信域变成存活带和分位区间](32_joint_likelihood_survival_bands_and_quantile_inversion.md)
33. [加速失效时间与比例风险何时描述同一个模型](33_accelerated_failure_time_and_weibull_characterization.md)
34. [分组 Weibull 似然的形状剖面与有限最大值](34_grouped_weibull_shape_profile_and_existence.md)
35. [指数随机删失的竞争时钟与精确推断](35_exponential_random_censoring_and_exact_competing_clock.md)
36. [指数等待的定时删失与定数删失](36_exponential_type_one_and_type_two_censoring.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章在迟入和右删失并存时重新定义风险集，区分相对存活与绝对存活；第八章用分类型的逆删失权重估计故障比例和期限平均可用时长，说明正性、方差与截权的关系。

第九章用竞争风险乘积限区分分原因风险与累计发生率，第十章利用跨轮零条件均值和轮内互斥推导联合方差，专门说明删失与单原因误算的影响。第十一章把逆删失权重推广到随访中更新的历史，第十二章给出增广读数、分阶段的双重稳健偏差公式与样本拆分的条件分析。

第十三章将现状检查写成有序伯努利似然，证明相邻比例合并的极大性；第十四章对一般区间删失分配格质量，并用导数条件找出迭代引入的边界问题。

第十五章以风险集差向量的凸几何区分 Cox 部分似然的无信息方向和分离方向；第十六章用离散赔率给并列故障建立精确条件子集似然，并把它与粗分箱和常用并列近似分开。

第十七章把网格上的多状态转移与风险集、矩阵乘积和联合方差接起来；第十八章区分非马尔可夫路径的总体占用率与指定时点、指定状态组的转移，说明有历史依赖的删失何时可以通过逆保留权重修正。

第十九章区分分原因风险、子分布风险与累积发生率，说明 Fine–Gray 比例模型的解释及相容限制。第二十章分解保留竞争事件的两类逆删失权重，证明固定网格乘积的一致性，推导已知删失规律下的影响量。

第二十一章从恒定启用强度推出时点抽样的长度偏置、年龄及剩余寿命，证明逆长度恢复与指数律的独立性刻画。第二十二章比较带年龄的联合和条件似然，推导逆长度与删失权重的组合，并利用平稳年龄分布在固定短随访下恢复完整寿命目标。

第二十三章区分重复事件的累计次数与首事件风险，通过独立删失下的暴露加权推导设备级影响函数与可计算方差。第二十四章用 Gamma 脆弱性的共轭后验拆分边际超离散和历史强度，并证明给定总次数后可以单独估计强度形状。

第二十五章不假设独立删失，给出联合可达的生存曲线锐界、完整分布的质量分配判据和受限均值界。第二十六章把删失后的未知风险同当期可观测风险作赔率比较，推导精确敏感性曲线、乘积极限基准、异质参数的锐界与零风险边界。

第二十七章推导独立右删失下加权 log-rank 的局部时变风险漂移、方差及早晚抵消。第二十八章用秩亏可容的联合相关性校准多个权重，证明事件前合并生存权重的适用条件。

第二十九章用风险集 Gram 矩阵推导 Aalen 累计系数与鞅线性化、协方差及过程极限。第三十章从累计风险得到预测存活率、受限均值对比和共享协方差，区分严格增长与真实平台上的单调修正。

第三十一章证明固定网格独立删失下的条件二项比值超鞅，构造有限样本联合风险表置信域与任意停止保证。第三十二章将混合域改写为似然损失约束，精确求内部风险的存活概率极值并反演离散分位区间，区分观测稀疏与分位台阶。

第三十三、三十四章从寿命时间变换推导分位数与风险关系，刻画连续尺度的 AFT/比例风险共同 Weibull 模型，并建立独立右删失似然；对分组共同形状 Weibull 模型消去尺度，证明形状剖面严格凹性、有限最大值存在判据及 Schur 补曲率。

第三十五章对独立竞争指数时钟证明类型与观察时点精确独立、Gamma和Binomial联合规律、无偏速率方差协方差及信息枢轴。第三十六章区分定时及定数删失的同形似然与不同暴露分布，建立第二型精确枢轴、第一型截断指数条件律和渐近尺度。
