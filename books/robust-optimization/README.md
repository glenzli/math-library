# 稳健优化

本书从具体例子进入稳健优化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [全年有效的线性约束如何化为范数约束](01_introduction_to_robust_optimization.md)
2. [支持函数与多面体扰动的线性证书](02_support_functions_and_polyhedral_certificates.md)
3. [预算扰动：最坏情形不是每项都到头](03_budget_uncertainty_and_exact_linearization.md)
4. [先订好的与看清需求后再补的](04_adjustable_recourse_and_information.md)
5. [用割告诉主问题：补不出来，还是补得太贵](05_feasibility_and_value_cuts_for_recourse.md)
6. [多面体上的连续分段仿射补救](06_piecewise_affine_recourse_and_triangulation.md)
7. [情景树、非前视与多阶段递推](07_scenario_trees_and_nonanticipative_recursion.md)
8. [概率可以搬动时，怎样求最坏期望](08_total_variation_ambiguity_and_mass_transfer.md)
9. [分布鲁棒性里的距离，怎样变成一张价目表](09_wasserstein_ambiguity_and_transport_pricing.md)
10. [只知道均值与方差，最多能有多少次超过阈值](10_moment_ambiguity_and_sharp_one_sided_tails.md)
11. [不只问超没超过，还想知道最多能超出多少](11_bounded_moment_ambiguity_and_excess_load.md)
12. [相对熵预算下，最坏分布为什么是指数倾斜](12_relative_entropy_balls_and_exponential_tilts.md)
13. [很小的熵预算先量到方差，两份独立风险又怎样分预算](13_small_entropy_budgets_and_independent_risks.md)
14. [只看最差的一小部分：尾部平均与稳健门槛](14_tail_average_envelopes_and_robust_thresholds.md)
15. [平方偏差预算怎样删掉低损失情景](15_chi_square_ambiguity_threshold_and_saturation.md)
16. [球内的不定二次式，什么时候不能照着逆矩阵算](16_indefinite_trust_region_duals_and_hard_cases.md)
17. [如何用一个半正定块保证椭球里的所有扰动](17_ellipsoidal_quadratic_robustness_and_exact_s_lemma.md)
18. [整体算子扰动的最坏残差和对偶证书](18_operator_norm_robust_regression_and_dual_witnesses.md)
19. [预算测量误差与排序残差罚](19_budgeted_response_errors_and_ordered_residual_penalties.md)
20. [独立测试没有一次违反，可以把风险说到多低](20_independent_scenario_validation_and_exact_binomial_bounds.md)
21. [凸情景训练并非没有保证：哪些少数情景足以重放解](21_helly_scenario_compression_and_distribution_free_bounds.md)
22. [一维 Wasserstein 共同分位数耦合](22_one_dimensional_wasserstein_monotone_quantile_couplings.md)
23. [谱型读数及上尾平均的精确运输界](23_wasserstein_spectral_functionals_and_tail_mean_exact_bounds.md)
24. [有限经验分布一阶运输的期望对偶](24_empirical_wasserstein_one_expectation_duality.md)
25. [闭事件概率的距离背包与开集边界](25_closed_event_probabilities_and_transport_knapsack.md)

26. [第二十六章　改变概率的代价不必是相对熵或平方距离，怎样统一求最坏期望](26_finite_f_divergence_duality_and_saturation.md)
27. [第二十七章　散度预算很小时，为什么先看见方差，下一阶才区分散度和偏斜](27_small_f_divergence_radius_variance_and_third_moment.md)

28. [第二十八章　当只知道若干连续矩时，最坏期望能否总由有限原子分布和一张函数上界证明](28_compact_generalized_moment_duality_and_atomic_extremizers.md)
29. [第二十九章　只知道区间随机量的前两个矩，第三个矩最多和最少可以是多少](29_interval_third_moment_bounds_and_psd_certificates.md)

30. [第三十章　前三个区间矩固定后，第四阶矩的边界为何分别由两点和三点实现](30_interval_fourth_moment_gaussian_lobatto_extremizers.md)
31. [第三十一章　从嵌套矩区间提取无量纲坐标：前四阶规范矩](31_interval_canonical_moment_width_and_reflection.md)

32. [第三十二章　任意阶区间矩怎样确定 Gaussian、Radau 和 Lobatto 三类正权求积](32_general_interval_positive_quadrature_gauss_radau_lobatto.md)
33. [第三十三章　为什么这些正权规则恰好给矩约束下函数期望的两个极值](33_hermite_sign_moment_functional_extrema_and_uniqueness.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四章区分先期决策、观测信息和第二阶段补救，并比较有限场景、单纯形顶点与仿射规则的关系。第五章用对偶区分补救不可行和预算不足。第六、七章处理分段仿射补救和多阶段非前视递推；第八、九章转到分布的变化，分别用总变差搬移与 Wasserstein 距离给最坏期望定价。

第十章从给定矩构造可达到的单侧尾界；第十一章加入有界支撑，给出最坏平均超出量的分支公式和两点达到者。

第十八章将整体算子范数扰动化为范数罚，并给可核对的最优下界；第十九章把受预算的个别测量误差化为残差次序统计量和凸二次规划。

第二十章用独立情景样本精确限制违反概率，并区别筛选与验收；第二十一章用 Helly 支撑子样本解释训练约束的统计保证及其边界。

第二十二章证明一维一次及二次 Wasserstein 距离的共同分位数最优耦合；第二十三章求非负单调加权分位数读数在运输半径下的精确上界及可达条件。

第二十六章将有限概率散度球的最坏期望统一为一般严格凸生成函数的饱和预算与标量双乘子、零概率截断；第二十七章从局部归一倾斜推导小预算的方差平方根项和由生成函数三阶导数及中心三阶矩决定的下一项，并区分退化曲率。

第二十八章用紧矩凸包证明广义矩问题的有限原子最优分布、无间隙仿射上界及相对内部达到性，给边界对偶不取等例；第二十九章精确求区间三阶截断矩的两个二原子端点、取等多项式及两个二阶 PSD 充要判据。

第三十章给出有界区间四阶矩精确条件范围、正交二次多项式的二节点下极值和区间局部化权的三节点上极值及完整半正定证书；第三十一章用前四阶规范矩统一条件区间宽度的乘积递推、坐标化、端点退化和反射奇偶法则。

第三十二章在明确的区间内部正质量假设下，由已知矩构造任意阶 Gaussian、Radau、Lobatto 正权求积并证明节点、权及精确性；第三十三章用带重数 Hermite 余项的符号给相应光滑期望的精确极值及唯一性，导出下一阶矩条件区间的正交多项式平方范数宽度表达。
