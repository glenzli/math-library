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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五、六章从层级正态模型解释部分汇聚；第七、八章比较不同模型的预测证据，讲清边际似然、模型平均、正态点假设和先验尺度。第九、十章从连续层级的 Gibbs 更新走到积分消元、独立建议及条件平均，并区分目标不变性、收敛与抽样精度。后续可处理联合未知组内、组间方差以及复杂层级的混合诊断。

第十一章用凸序说明后验预测尾概率的校准，第十二章把它与留一预测区分，给出重算分数的调和恒等式、支持条件和方差边界。
