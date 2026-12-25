# 潜变量统计

本书从具体例子进入潜变量统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [两个已知来源的混合比例怎样估计](01_introduction_to_latent_variable_models.md)
2. [两类潜在群体何时可以从三个观测恢复](02_mixture_identifiability.md)
3. [看不见分组会少掉多少参数信息](03_mixture_observed_information.md)
4. [有限潜标签的 EM：下界、支撑与固定点](04_finite_latent_em_and_likelihood_bounds.md)
5. [正态混合：方差塌缩与有下界的 EM](05_gaussian_mixture_variance_floor.md)
6. [隐马尔可夫链的前向、后向与平滑](06_hidden_markov_forward_backward.md)
7. [Baum–Welch：用后验次数重估隐马尔可夫链](07_baum_welch_expected_counts_and_em.md)
8. [Viterbi 路径与边际决策](08_viterbi_paths_and_marginal_decisions.md)
9. [正转移与滤波的指数遗忘](09_filter_stability_and_projective_contraction.md)
10. [只看连续三次颜色，怎样认出隐藏的灯光模式](10_three_observation_hmm_identifiability.md)
11. [切片矩阵有误差时，怎样知道还能把模式分开](11_spectral_moment_perturbations_and_contrast_choice.md)
12. [从同一串读数切出的三元组，有多少独立信息](12_overlapping_hmm_window_counts.md)
13. [频数的误差怎样传到估出来的灯光模式](13_hmm_additive_clt_and_spectral_uncertainty.md)
14. [两个重合的峰要拉开多少，样本才看得见](14_symmetric_mixture_fourth_root_separation.md)
15. [分离度只能非负，似然比为何有一半机会停在零](15_symmetric_mixture_boundary_likelihood_ratio.md)
16. [两个成分合到一起，EM 每次到底走多远](16_population_em_critical_slowdown.md)
17. [同一批数据反复做 EM，为什么时钟是样本数的平方根](17_sample_em_on_the_square_root_clock.md)
18. [成分方差未知时，对称混合的八次根分辨率](18_unknown_variance_mixture_eighth_root_separation.md)
19. [八次根边界上的局部似然与峰度检验](19_local_power_and_kurtosis_in_symmetric_mixtures.md)
20. [两个高斯成分不等权时，怎样从偏度找回混合比例](20_unequal_gaussian_mixture_moment_inverse.md)
21. [同样的均值和方差，要多少样本才能看清混合权重](21_matched_variance_mixture_weight_sixth_root_resolution.md)
22. [Poisson 混合分布的阶乘矩与 Hankel 辨识](22_poisson_mixture_factorial_moments_and_hankel_identification.md)
23. [有限 Poisson 混合的矩估计、Jacobian 与渐近协方差](23_finite_poisson_mixture_moment_inference_and_jacobian.md)
24. [每组只能重复有限次试验，能识别潜在成功概率的多少信息](24_binomial_mixture_moment_equivalence_and_finite_support.md)
25. [潜在成功概率并未完全识别，下一次试验还能预测到什么程度](25_binomial_mixture_next_trial_sharp_predictive_bounds.md)
26. [非参数混合似然的有限支撑与最优性证书](26_nonparametric_mixture_likelihood_support_certificates.md)
27. [两次试验的二项混合似然与单原子边界](27_two_trial_binomial_mixture_likelihood_boundary.md)
28. [几个读数一起起伏，何时能认出同一个潜在因子](28_one_factor_covariance_tetrads_and_identification.md)
29. [多个潜在因子时，怎样靠不重叠的通道找回共享方差](29_disjoint_blocks_factor_covariance_and_stability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六、七章用前后向递推做隐状态推断，再用后验期望次数重估参数。第八、九章分别比较整条路径与逐时刻的决策，并说明正转移条件下何时能定量控制初始分布的影响。

第十章从三次观测的联合概率辨识隐藏状态参数；第十一章拆开矩阵商误差、特征间距和随机颜色权的作用。

第十二章区分重叠窗口和隐藏模式的依赖，给有限样本频数界；第十三章用 Poisson 方程与鞅计算联合波动，再传到固定基矩阵商和简单特征值。

第十四章计算对称高斯混合的四次根局部估计与测试下界；第十五章控制全局似然最大值的局部尺度，证明半点质量加半卡方的边界似然比及局部功效。

第十六章在对称高斯混合中从完整数据的二次型推导总体 EM，判定全局吸引与正间距的局部收缩，并算合并点的多项式速率。第十七章将真实样本的 EM 放到平方根样本数的迭代时钟上，得到带同一批数据随机漂移的常微分方程，并区分有限步估计与似然固定点。

第十八、十九章放开先前已知的成分方差：总方差可以隐藏二阶分离，通过四阶 Hermite 方向证明八次根检测门槛；再精确计算边界的局部似然、最优功效与分离度估计的边界分布。

第二十、二十一章在已知共同噪声方差下辨识不等权高斯混合：中心二三阶矩显式反解、固定分离协方差；匹配均值方差后的精确指数矩距离、六次根权重分辨率、达到门槛的矩估计及临界偏度极限。

第二十二章由Poisson阶乘矩和Laplace变换证明一般非负强度混合辨识，再以正定Hankel及根多项式恢复有限原子强度与权重。第二十三章以阶乘乘积组合式给联合矩协方差、Hermite节点值导数分离证明Jacobian非奇异和经验反演CLT，明确近合并病态。

第二十四章建立固定二项混合计数与截断矩的等价、连续密度不可识别与有限原子辨识所需的精确重复次数。第二十五章将同组追加试验的预测化为共享未知高阶矩，并推导前一、二阶矩下可达的锐界及联合预测约束。

第二十六章从紧凸包与仿射相关消元证明非参数混合似然存在、拟合概率唯一、有限支撑与全局方向证书。第二十七章解出两次试验的完整可行矩区域、负经验超额离散下单原子最大似然及内部混合表示非唯一性。

第二十八章从协方差三角比值辨认单因子载荷，区分模型检验、噪声非负和退化情况；第二十九章用不重叠的交叉块还原多因子共享方差，给出正交不定性和扰动界。
