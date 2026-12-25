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
27. [第二十七章　两个高斯云团相差多远，配对时为什么不能各坐标随便对](27_gaussian_quadratic_transport_and_covariance_geometry.md)
28. [第二十八章　平均只搬一点点，为什么两份无限维高斯律仍会完全奇异](28_hilbert_gaussian_transport_and_singularity.md)
29. [第二十九章　每个坐标都可以有布朗运动，合起来还是 Hilbert 向量吗](29_hilbert_wiener_trace_threshold_and_cylindrical_noise.md)
30. [第三十章　热扩散把柱状噪声抹平以后，哪些空间终于装得下它](30_heat_stochastic_convolution_dimension_and_sobolev_paths.md)
31. [第三十一章　只掷独立高斯数，怎样逐层长出一条布朗路径](31_haar_schauder_brownian_construction_and_midpoints.md)
32. [第三十二章　布朗曲线离采样折线有多远，误差为何多出一个对数](32_brownian_bridge_interpolation_error_and_gumbel_limit.md)
33. [两个高斯混沌相乘，哪些指标被缩并掉了](33_wiener_chaos_product_and_contraction_moments.md)
34. [定阶高斯混沌逼近正态，为什么只需检查第四矩](34_fourth_moment_theorem_and_gaussian_stein_bound.md)
35. [第三十五章　每一层平均都保质量，为什么随机细分还是会归零](35_dyadic_lognormal_cascade_martingales_and_critical_collapse.md)
36. [第三十六章　按随机质量捡一个点：局部维数与二点能量为何不同](36_cascade_mass_biased_paths_and_local_dimensions.md)
37. [第三十七章　协方差谱按幂次衰减，整个高斯向量靠近原点的代价有多大](37_gaussian_polynomial_spectrum_small_ball_constants.md)
38. [第三十八章　当谱衰减非常快，小球概率为什么改成对数的幂](38_gaussian_stretched_exponential_spectra_and_log_small_balls.md)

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

第二十七章用正定矩阵配方证明有限维高斯二次运输的精确距离和唯一线性配对。第二十八章在共同对角的Hilbert空间给无限坐标距离，说明范数接近与概率律奇异可同时成立。

第二十九章以迹和路径最大不等式区分 Hilbert Wiener 过程与柱状噪声；第三十章用热谱给出随机卷积的尖锐空间门槛、时间连续性及平稳律。

第三十一章从 Haar 帐篷构造布朗路径，以独立正态逐层补中点。第三十二章用条件布朗桥和反射给出最大插值误差的有限尾界、Gumbel 极限及路径上的对数尺度。

第三十三章由 Hermite 生成函数推导 Wiener 混沌乘积和第四矩差的缩并平方和。第三十四章用 OU 谱权重及 Stein 方程给出定阶四阶矩总变差界，并用混合阶反例刻画其边界。

第三十五章给二叉对数正态级联的非零阈值、临界崩塌和随机测度构造。第三十六章用按质量取样的高斯倾斜求精确局部维数，并区分典型点与平均二点能量的指数。

第三十七章从一般幂律协方差谱的 Laplace 指数及倾斜后的独立高斯坐标，推出 Hilbert 小球概率的指数和显式常数。第三十八章对伸缩指数谱用有效坐标 Riemann 和证明对数幂率，比较有限秩、无穷秩小球和截断近似的极限次序。
