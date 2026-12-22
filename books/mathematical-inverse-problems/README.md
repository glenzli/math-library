# 反问题与正则化

先处理一个可完全计算的例子，再建立反问题与正则化的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [对角反问题的噪声放大](01_mathematical_inverse_problems_foundations.md)
2. [对角模型中的 Tikhonov 正则化](02_diagonal_tikhonov_regularization.md)
3. [什么信号被截断奇异值丢掉，又怎样选截断点](03_truncated_svd_discrepancy.md)
4. [噪声预算给定时，怎样选一把软的滤波尺](04_finite_discrepancy_quadratic_filter.md)
5. [正则化的偏差与方差](05_inverse_regularization_bias_variance.md)
6. [能把读数拟合好，不一定真有解](06_compact_singular_system_and_picard.md)
7. [对真解知道多少，就能保证多快](07_source_conditions_and_rates.md)
8. [不求逆，逐步改正读数，也要知道何时停](08_landweber_iteration_filters_and_rates.md)
9. [残差够小就停，能否替代事先知道真解的光滑度](09_landweber_discrepancy_stopping.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第六章将对角及有限维公式推广到 Hilbert 空间中的紧算子，区分精确可解、最小残差是否取到和正则化极限。第七章给出源条件下的收敛率及谱间距适用条件。第八章从谱滤波解释 Landweber 步数与正则化的关系；第九章用已知噪声预算和实际残差实现后验选步，分别证明无源条件一致性及有源条件的速率。后续可进入加速迭代、其他选参规则与反演先验。
