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
