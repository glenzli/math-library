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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四章从共同结局的配对做起，给出有限样本区间和渐近区间；第五章处理有限长的时间相依性。第六章在相依上限未知时用 Bartlett 窗估长程方差，第七章用循环分块构造条件分布和区间。

第八章区分分箱的粗化误差和样本平方偏差的上抬，并给固定分箱下的去偏与同时误差界。第九章从保序平方投影证明相邻违规合并的最优性，区分总体校准与训练集拟合。

第十章从分位数损失推回区间评分和 CRPS；第十一章比较累计概率池、分位数池，给出二元线性池保持校准的准确条件。
