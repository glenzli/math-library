# 无限维概率

先处理一个可完全计算的例子，再建立无限维概率的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [坐标高斯分布与 Hilbert 空间随机级数](01_infinite_dimensional_probability_foundations.md)
2. [平方可和随机级数的协方差算子](02_covariance_operator_of_gaussian_series.md)
3. [Hilbert 空间上的高斯测度](03_gaussian_measures_on_hilbert_spaces.md)
4. [高斯测度的平移与 Cameron–Martin 空间](04_cameron_martin_translations.md)
5. [协方差核怎样长成一条连续曲线](05_gaussian_kernel_continuous_paths.md)
6. [用有限条读数更新一整条高斯曲线](06_gaussian_conditioning_finite_observations.md)
7. [坐标都收敛了，随机向量为何还能逃走](07_projection_tightness_and_weak_convergence.md)
8. [高斯律的弱极限为什么还要查总方差](08_gaussian_covariance_trace_and_weak_limits.md)
9. [在 Banach 空间里，高斯曲线的范数也有指数矩](09_banach_gaussian_fernique_integrability.md)
10. [高斯曲线究竟能靠近哪些确定函数](10_covariance_range_and_gaussian_support.md)
11. [布朗路径的随机平方能量分给了哪些振型](11_brownian_covariance_kl_expansion.md)
12. [布朗路径钉住终点，平方波动会减少多少](12_brownian_bridge_spectrum_and_norm.md)
13. [每个有限窗口都能换密度，整个序列也能吗](13_kakutani_criterion_for_product_measures.md)
14. [高斯方差处处改一点，原来的零测集还能保住吗](14_diagonal_gaussian_equivalence_and_covariance_changes.md)
15. [一串高斯读数，按什么阶数忘掉过去](15_infinite_gaussian_chaos_and_mehler_spectrum.md)
16. [平均多久，平方可积才能变成高阶可积](16_sharp_hypercontractivity_and_chaos_moments.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第五章从正定协方差核构造连续高斯曲线，比较 $L^2$ 与一致范数保留的信息。第六章用有限高斯读数更新 Hilbert 高斯向量和连续曲线，并处理奇异读数协方差。第七章用前段投影和统一尾部掌握 Hilbert 概率律的紧性；第八章给出中心高斯弱收敛与协方差迹范数的等价判据。第九章将 Gaussian 范数指数矩推进到可分 Banach 空间；第十章由协方差值域求支撑，区分路径可逼近性与平移后的测度等价。

第十一、十二章由协方差积分核推出不同端点条件，分别构造布朗运动和布朗桥的独立高斯振型，并计算截断能量和桥的平方范数矩。
