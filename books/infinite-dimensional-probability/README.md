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
17. [同样多的高斯质量，哪些集合向外长得最慢](17_gaussian_isoperimetric_profile_and_semigroup.md)
18. [无穷多条高斯读数，同时移动时怎样计费](18_product_gaussian_enlargement_and_hilbert_concentration.md)
19. [读完无穷多个带噪坐标，误差能降到多少](19_infinite_gaussian_observations_and_bayes_risk.md)
20. [有限窗口都能改密度，为何整个高斯后验可能奇异](20_gaussian_posterior_equivalence_and_information.md)
21. [整条布朗路径的平方能量，为什么很难同时变小](21_brownian_l2_small_ball_and_laplace_steepening.md)
22. [限制整条路径的最高振幅，为什么常数变了](22_brownian_uniform_small_ball_and_killed_heat_kernel.md)
23. [高斯小球换一个中心，概率会掉多少](23_gaussian_shifted_small_balls_and_cameron_martin_cost.md)
24. [从后验的小球概率读出众数](24_posterior_small_ball_modes_and_penalized_estimation.md)
25. [高斯相对协方差的有限秩扰动与非交换情形](25_gaussian_relative_covariance_finite_rank_perturbations.md)
26. [紧相对协方差扰动的等价门槛与重整化密度](26_gaussian_compact_relative_covariance_equivalence.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第五章从正定协方差核构造连续高斯曲线，比较 $L^2$ 与一致范数保留的信息。第六章用有限高斯读数更新 Hilbert 高斯向量和连续曲线，并处理奇异读数协方差。第七章用前段投影和统一尾部掌握 Hilbert 概率律的紧性；第八章给出中心高斯弱收敛与协方差迹范数的等价判据。第九章将 Gaussian 范数指数矩推进到可分 Banach 空间；第十章由协方差值域求支撑，区分路径可逼近性与平移后的测度等价。

第十一、十二章由协方差积分核推出不同端点条件，分别构造布朗运动和布朗桥的独立高斯振型，并计算截断能量和桥的平方范数矩。

第十七章从 Mehler 半群证明高斯等周函数不等式，继而比较集合的扩张率与半空间。第十八章用紧集的有限投影把结论推广到可数乘积，并以 Cameron–Martin 距离得到 Hilbert 高斯观测的锐常数浓缩与分位点间隔。

第十九章在可数高斯序列中写出一整个带噪观测的后验，区分信号空间和观测空间，并算出有限截断、盲方向与逆问题的 Bayes 风险。第二十章用逐坐标信息量判定后验和先验是否等价，解释为何均值的随机移动比协方差变化更早造成奇异，再由相对熵逐窗极限求互信息。

第二十一章从布朗运动与桥的协方差谱导出平方能量的 Laplace 变换、负倾斜下界和运动的精确小球首项。第二十二章用区间吸收热核和真实终点窗口分别计算运动与桥的一致范数小球，说明两种范数的指数区别。

第二十三章比较 Hilbert 高斯移心小球，证明 Cameron–Martin 代价、同支撑下的零极限比及中心尾部上界。第二十四章用尾部紧性控制半径改变时的竞争中心，证明强小球众数等同于后验代价最小点，并比较线性高斯和对称非线性观测。

第二十五章构造共同可测标量白化坐标，通过高斯级数推送及恢复证明非交换有限秩相对扰动的密度与信息距离。第二十六章推广紧严格正相对扰动的 Hilbert–Schmidt 等价/奇异门槛、中心化对数密度及两向相对熵收敛。
