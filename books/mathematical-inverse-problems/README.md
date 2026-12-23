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
10. [用实际残差选 Tikhonov 参数](10_tikhonov_discrepancy_in_hilbert_spaces.md)
11. [反复校正残差，怎样利用更光滑的真解](11_iterated_tikhonov_and_qualification.md)
12. [奇异值之间有大缝，最坏误差究竟是多少](12_exact_ambiguity_radius_and_spectral_gaps.md)
13. [把折线的斜率变成一个精确最优的重建规则](13_supporting_line_filters_and_exact_minimax_error.md)
14. [不知道真解的平滑程度，怎样选截断位置](14_adaptive_ordered_spectral_cutoff_and_oracle_bound.md)
15. [噪声没有固定上界，怎样同时为所有截断设门槛](15_gaussian_noise_simultaneous_spectral_cutoff_bounds.md)
16. [有限噪声下的标量线性目标、最坏精度与对偶](16_linear_functional_recovery_and_noise_modulus.md)
17. [高斯噪声下的标量目标、精确线性风险与两点下界](17_gaussian_functionals_and_linear_minimax_risk.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第六章将对角及有限维公式推广到 Hilbert 空间中的紧算子，区分精确可解、最小残差是否取到和正则化极限。第七章给出源条件下的收敛率及谱间距适用条件。第八章从谱滤波解释 Landweber 步数与正则化的关系；第九章用已知噪声预算和实际残差实现后验选步，分别证明无源条件一致性及有源条件的速率。第十章在紧算子框架下证明 Tikhonov 后验参数的存在性、范数一致性及半阶源条件的速率边界；第十一章用固定次数残差校正提高滤波资格阶数，分别处理先验及后验选参的速率。
