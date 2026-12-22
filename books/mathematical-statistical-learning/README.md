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

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第四章用增长函数和 VC 维记录样本上真正有区别的二值规则，第五章用双样本交换给出一致偏差、经验极小的风险界和可实现情形的单侧界。后续可进一步考察实值损失的 Rademacher 复杂度及局部复杂度。
