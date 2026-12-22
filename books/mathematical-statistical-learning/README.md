# 统计学习理论

先处理一个可完全计算的例子，再建立统计学习理论的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限假设集的经验误差](01_mathematical_statistical_learning_foundations.md)
2. [强凸正则化换一个样本会改变多少](02_stability_of_strongly_convex_regularization.md)
3. [预测打分怎样控制分类错误](03_margin_surrogate_inequality.md)
4. [无限多条规则，在有限样本上能有几种判法](04_growth_functions_and_vc_dimension.md)
5. [两份样本如何控制看过数据才选出的规则](05_vc_symmetrization_and_generalization.md)
6. [随机符号怎样量出一类实值规则的灵活性](06_empirical_rademacher_complexity_and_concentration.md)
7. [损失函数能把随机波动放大多少](07_contraction_margin_bounds_and_kernel_features.md)
8. [比较两条预测规则，有时只需看它们分歧的记录](08_excess_loss_bernstein_fast_rates.md)
9. [只研究靠近最优值的那一圈规则](09_local_rademacher_and_risk_boundary.md)
10. [不必让最弱的方向决定整个局部复杂度](10_covariance_spectrum_and_local_complexity.md)
11. [岭回归压掉了哪些方向，偏差又留在哪里](11_effective_dimension_and_ridge_prediction.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第四章用增长函数和 VC 维记录样本上真正有区别的二值规则，第五章用双样本交换给出一致偏差、经验极小的风险界和可实现情形的单侧界。第六、七章引入实值 Rademacher 复杂度和损失收缩。第八章从超额损失的 Bernstein 条件说明快率，第九章用局部复杂度和过边界论证控制平方损失。第十章用局部椭球与协方差谱替代最小特征值控制，第十一章把它与固定设计的岭预测风险和有效维数连接。数据驱动的模型选择仍需独立的误差保证。
