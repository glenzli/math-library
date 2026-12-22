# 不确定性量化

本书从具体例子进入不确定性量化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [两个输入的方差，怎样区分单独贡献和交互](01_introduction_to_uncertainty_quantification.md)
2. [多个输入的方差拆分与总效应](02_functional_anova_and_total_effects.md)
3. [用 Legendre 展开的系数核算方差](03_legendre_expansion_and_variance_budget.md)
4. [系数本来为零，为什么样本却算出了方差](04_sampling_orthogonal_coefficients_and_energies.md)
5. [重抽一个坐标，怎样给总效应一个误差范围](05_pick_freeze_effects_and_confidence_bounds.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四章区分确定的截断误差与有限样本系数误差，并给出方差组贡献的无偏估计和精确方差。第五章直接用共享坐标的配对估计一阶与总效应，说明如何在总方差足够大时报告同时置信区间。后续可比较随机抽样与确定性积分、低差异点的适用范围。
