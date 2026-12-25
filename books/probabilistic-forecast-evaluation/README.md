# 概率预测的评分

本书从具体例子进入概率预测的评分，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [预测既要报得准，也要分得开](01_introduction_to_probabilistic_forecast_evaluation.md)
2. [有限类别的适当评分、熵与散度](02_proper_losses_entropy_and_divergence.md)
3. [整条分布怎么打分：CRPS 与随机化 PIT](03_crps_and_randomized_pit.md)
4. [同一批结局上的评分差有多可靠](04_paired_forecast_scores.md)
5. [预测窗口重叠时，平均分的方差从哪里来](05_dependent_forecast_scores.md)
6. [不知道相依有多长，也能估出非负的长程方差](06_bartlett_long_run_variance.md)
7. [重抽一段时间，而不是把每一天都打散](07_circular_block_bootstrap.md)
8. [校准图的弯曲有多少只是取样误差](08_reliability_bins_and_sampling_bias.md)
9. [不颠倒概率顺序，能怎样重新校准](09_isotonic_recalibration_and_pooling.md)
10. [分位数、中央区间及 CRPS 的分位积分](10_pinball_interval_scores_and_quantile_crps.md)
11. [分布池化、组合权重与校准](11_distribution_pooling_and_calibration.md)
12. [一次预报不只选一个结果：怎样拆开多分类分数](12_multiclass_scores_and_information.md)
13. [预报分位值看起来均匀，是否就说明预报正确](13_pit_and_ensemble_rank_calibration.md)
14. [多个地点的联合预报，怎样用一个分数比较](14_energy_score_and_fair_ensembles.md)
15. [边际预报都对，两个地点一起变化还对不对](15_variogram_scores_and_joint_dependence.md)
16. [每天都看预报误差，也能控制误报吗](16_sequential_binary_calibration_tests.md)
17. [不知道预报偏高还是偏低，怎样合并证据](17_mixture_evidence_and_confidence_sequences.md)
18. [预报不只一个类别，怎样在每天核对时仍守住误报率](18_multiclass_dirichlet_prequential_evidence.md)
19. [不抹掉每天的预报，怎样检验某个类别是不是总报低了](19_exponential_tilts_and_honest_evidence_mixtures.md)
20. [用一组频率给联合预报评分](20_gaussian_kernel_scores_and_forecast_discrepancy.md)
21. [整体分布看着没错，分情景就错了怎么办](21_kernel_conditional_calibration_and_simulation.md)
22. [更在乎极端读数，怎样加权才不奖励夸报](22_outcome_weighting_and_threshold_weighted_crps.md)
23. [超阈值发生得准，和发生后报得准，是两件事](23_censored_and_conditional_tail_scores.md)
24. [只公布一条概率，怎样跟上最好的预测者](24_log_and_brier_expert_aggregation.md)
25. [今天的好预测者会变：逐轮更新切换路径](25_switching_experts_and_adaptive_fixed_share.md)
26. [只报一个上尾均值，为什么不能独立公平评分](26_upper_tail_mean_and_convex_level_set_obstruction.md)
27. [把分位点和上尾均值一起报，怎样写出适当分数](27_joint_quantile_and_tail_mean_proper_scores.md)
28. [同一批数据既拟合又验收，PIT 就不再像独立均匀样本](28_fitted_pit_and_projected_empirical_bridge.md)
29. [换一批读数验收，仍要记住它们共用一套拟合参数](29_holdout_pit_and_refitted_reference.md)
30. [不是每次预报都拿到了真实结果，平均评分还能直接比较吗](30_missing_outcomes_inverse_probability_forecast_scores.md)
31. [核对概率需要估计时，怎样同时利用已经知道的预报场景](31_doubly_robust_paired_score_inference.md)
32. [CRPS 的信息投影、可靠性与分辨率分解](32_crps_information_projection_reliability_and_resolution.md)
33. [逐阈值再校准与一致累计分布的投影](33_threshold_calibration_and_coherent_cdf_projection.md)
34. [多变量预报怎样用能量分数比较整个联合分布](34_multivariate_energy_and_variogram_scores.md)
35. [只有有限预报集合时，为什么评分必须区分对角项](35_fair_ensemble_energy_scores_and_gaussian_dispersion_bias.md)
36. [均值—协方差评分与仿射不变性](36_dawid_sebastiani_moment_score_and_affine_invariance.md)
37. [高斯有限集合的均值—协方差评分公平修正](37_gaussian_ensemble_moment_score_exact_fair_correction.md)
38. [第三十八章　每个变量都单独校准了，联合预报仍可能错在哪里](38_rosenblatt_joint_transforms_and_regime_calibration.md)
39. [第三十九章　遇到离散读数，怎样检验联合校准而不把并列当成错误](39_discrete_joint_pit_and_exact_grid_calibration.md)
40. [不必完全知道预测分布，也能用留出分数做出有限样本预测集](40_split_conformal_prediction_sets_and_randomized_ranks.md)
41. [未来输入不再和校准输入一样，能否把排名重新加权](41_weighted_conformal_prediction_under_covariate_shift.md)
42. [第四十二章　不用留出校准集，怎样把候选答案和历史读数公平地比](42_full_conformal_equivariant_scores_and_exact_coverage.md)
43. [第四十三章　岭回归的全共形集合，何时能精确写成一个区间](43_ridge_full_conformal_breakpoints_and_interval_geometry.md)
44. [第四十四章　总体预测覆盖合格，能不能保证每一组也合格](44_group_conditional_conformal_and_rare_strata.md)
45. [第四十五章　要求对每一个特征位置都覆盖，为何可能只剩下没有信息的答案](45_pointwise_conditional_coverage_local_coupling_limit.md)
46. [第四十六章　每次留一个样本，为什么区间两端也要跟着换预测](46_jackknife_plus_pairwise_comparison_and_marginal_coverage.md)
47. [第四十七章　算法足够稳定时，可以为留一残差补上少算的一段](47_stable_jackknife_inflation_and_exchangeable_residuals.md)
48. [第四十八章　分类不只给一个答案，怎样让候选数量随样本变化](48_adaptive_classification_sets_and_oracle_cardinality.md)
49. [第四十九章　不只问是否漏掉，怎样校准一条有上界的平均损失](49_conformal_control_of_bounded_monotone_losses.md)
50. [第五十章　先学出两条条件分位线，再校准它们之间的区间](50_conformalized_quantile_intervals_and_calibration_tolerance.md)
51. [第五十一章　分位线学得准时，共形区间在每个位置能准到什么程度](51_local_coverage_limits_of_conformalized_quantile_intervals.md)
52. [第五十二章　共形秩不必要求完全可交换，究竟需要多少对称性](52_transitive_rank_calibration_and_symmetry_defects.md)
53. [第五十三章　时间序列不能直接交换，隔一段时间取样能找回多少覆盖保证](53_mixing_time_series_conformal_calibration_and_gap_budget.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四章从共同结局的配对做起，给出有限样本区间和渐近区间；第五章处理有限长的时间相依性。第六章在相依上限未知时用 Bartlett 窗估长程方差，第七章用循环分块构造条件分布和区间。

第八章区分分箱的粗化误差和样本平方偏差的上抬，并给固定分箱下的去偏与同时误差界。第九章从保序平方投影证明相邻违规合并的最优性，区分总体校准与训练集拟合。

第十章从分位数损失推回区间评分和 CRPS；第十一章比较累计概率池、分位数池，给出二元线性池保持校准的准确条件。

第十二章分解多分类 Brier 与对数分数，区分再校准和预报粗化；第十三章用随机化 PIT 和集合排序分析预报的条件校准及诊断局限。

第十四章证明联合能量评分的严格适当性并区分公平集合修正，第十五章用变异函数评分检验配对依赖、识别盲点并去除有限成员的平方偏差。

第十六章构造二元条件校准的证据鞅并控制任意时刻的误报；第十七章混合不确定的备择方向，计算均匀伯努利混合并反演成置信序列。

第十八章把任意时刻的校准检验推广到可预测分组的多分类预报，给出 Dirichlet 逐轮证据与事后频率比较；第十九章保留每日原表，只对指定类别作指数倾斜，用预设混合、网格误差及持续偏差的增长解释方向检验。

第二十章用高斯频率平均证明有界联合核评分的严格适当性，区分经验预报和潜在模型分数。第二十一章在情景与结局的联合律中识别条件失准，构造非自配统计量并由条件模拟得到有限样本检验，说明时间依赖为何会破坏这一步。

第二十二章证明按已实现结果乘权会改变诚实的最优报告，改用阈值加权 CRPS 并明确其识别范围。第二十三章以删失对数分数分开事件率与条件尾形状，处理边界概率，并从可复算的 Pareto 比较及通用二元—条件组合说明怎样按目的评价尾部。

第二十四章用单轮可混合不等式与势函数连接对数、二元 Brier 损失的逐序列后悔上界，并证明 Brier 的尖锐学习率。第二十五章以马尔可夫路径作比较对象，给出固定共享及由 Beta 积分得到的免调参切换计数递推。

第二十六、二十七章区分固定阈值后的条件分布和固定尾部质量的平均：先用分位优化及凸水平集论证单一上尾均值的评分障碍，再构造联合分位点—上尾均值适当评分及局部误差分解。

第二十八章用一致阈值展开证明同样本正态拟合后的投影经验桥，准确算出中心与尺度方向被扣掉的波动。第二十九章改用独立留出，分开验证噪声与训练扰动，区别 Student 枢轴的边缘均匀与完整重拟合的有限样本秩检验。

第三十、三十一章区分场景缺测与结局依赖核对，恢复配对概率评分原总体的逆概率期望与精确方差；进一步建立条件均值增广、双重稳健偏差恒等式、独立留出估计的乘积速率、渐近方差与置信区间。

第三十二章构造共同条件CDF版本，由条件平方投影和全方差公式分解CRPS，并精确计算嵌套信息的最优评分增益。第三十三章展示单阈值校准的CDF不相容性，以有限和L²闭凸单调集合的最小平方投影证明合法修复逐结局改善评分，并区分它与完整条件校准。

第三十四章以齐次Fourier距离积分证明多变量能量分数严格适当、平方端点退化与变差分数所评价对象；第三十五章区分经验集合评分和公平生成分布评分，推导有限集合偏差、高斯离散度最优偏离与U投影方差。

第三十六章给一般矩评分的精确期望损失差、均值与协方差唯一识别、仿射不变及奇异真实协方差限制。第三十七章用高斯正交散布、Gamma对数矩和Gram逆给有限集合评分偏差与逐验证值公平修正，明确成员数临界及非高斯反例。

第三十八章用连续三角条件分位变换刻画联合校准，并区分边缘与场景汇总造成的盲区。第三十九章证明离散随机化的可逆性，给精确空模型网格检验和固定网格识别边界。

第四十章由可交换排名构造有限样本预测集并区分边际与情景覆盖；第四十一章用输入密度比修正分布迁移下的排名，并量化估计权重带来的覆盖误差。

第四十二章从真答案补齐后的置换等变分数推导全共形的精确交换秩，区分覆盖、预测集大小与条件覆盖。第四十三章利用固定岭回归的仿射残差枚举分段，给出精确区间的斜率条件、断点判定和不连通反例。

第四十四章证明事先分组的精确共形校准，给并列随机化、稀组阈值限制及汇总下的失准反例；第四十五章用局部耦合证明无分布假设的逐特征覆盖迫使平均预测集长度无穷。

第四十六章通过留二比较表证明 jackknife+ 的有限样本边缘覆盖；第四十七章区分实际查询点的端点差与假想新增点的稳定性，并推导有界岭回归的确定加宽。

第四十八章以累积概率随机分数构造分类预测集，证明真实条件概率下的平均大小最优，并区分条件和边际覆盖。第四十九章用有界单调损失的最坏项校准控制预测风险，说明经验误差、分组和漏报权重的适用边界。

第五十章给共形分位区间的有符号秩校准、双尾预算及单批覆盖的精确容忍概率。第五十一章从端点一致误差推出条件覆盖界，并用正确的位置—尺度化说明何时校准结果在各输入位置一致。

第五十二章以传递置换群、锚点秩等变性及平均总变差缺陷给出共形覆盖的充分条件和有限窗口平稳性反例。第五十三章用绝对正则系数控制分隔训练校准测试的联合律，得到边际覆盖误差与刷新链的具体时间间隔预算。
