# 逼近论

从离散采样后的函数表示入手，需要极限、连续性、基本多项式与有限概率。

当前版本为扩写中的阶段稿。

## 正文

1. [Bernstein 多项式与一致逼近](01_bernstein_polynomials_and_uniform_approximation.md)
2. [最佳多项式逼近的存在性](02_best_polynomial_approximation.md)
3. [Chebyshev 多项式的首一极值问题](03_chebyshev_extremal_monic_polynomials.md)
4. [Stone–Weierstrass 定理](04_stone_weierstrass_theorem.md)
5. [Jackson 定理与逼近速度](05_jackson_modulus_and_polynomial_rates.md)
6. [等距交错与唯一的最佳多项式](06_chebyshev_alternation_and_uniqueness.md)
7. [为什么多项式在端点附近能转得更快](07_bernstein_and_markov_derivative_bounds.md)
8. [逼近得快，究竟说明哪一种光滑](08_inverse_approximation_in_cosine_metric.md)
9. [曲线穿过每个数据点，误差为什么还会放大](09_lagrange_barycentric_interpolation_and_stability.md)
10. [把点布在端部附近，能少放大多少误差](10_chebyshev_nodes_and_equispaced_growth.md)
11. [给 Taylor 逼近加一个分母，哪些条件还要重新检查](11_pade_taylor_contact_and_defects.md)
12. [高斯求积怎样同时给 Padé 找到正确的分母](12_positive_measures_gauss_pade_and_errors.md)
13. [最佳有理逼近到底要交错几次](13_rational_minimax_alternation_and_defects.md)
14. [采样点上拟合通过，怎样证明确实没漏掉整个区间](14_certified_rational_fits_and_bernstein_positivity.md)
15. [只准用指定的幂，遗漏的一项最少差多远](15_sparse_power_spaces_and_exact_gram_distances.md)
16. [先逼近导数，再收回整条曲线的一致误差](16_muntz_uniform_density_and_integrated_approximants.md)
17. [VP 滤波的均匀稳定性和近最佳多项式](17_vallee_poussin_filters_and_near_best_polynomials.md)
18. [过采样的滤波 Chebyshev 重建、噪声与混叠](18_oversampled_filtered_chebyshev_reconstruction.md)
19. [基数 B 样条及其居中格点矩](19_cardinal_b_splines_and_centered_lattice_moments.md)
20. [正权样条取样与三次准插值](20_positive_spline_sampling_and_cubic_quasi_interpolation.md)
21. [三次样条要穿过每个点，系数还能只改近处吗](21_cardinal_cubic_interpolation_and_exponential_inverse.md)
22. [三次样条的真实过冲可不可以精确算](22_exact_cubic_lebesgue_function_and_order_four_accuracy.md)
23. [Bernstein 保形与导数一致逼近](23_bernstein_shape_and_simultaneous_derivative_convergence.md)
24. [Bernstein 偏差、饱和与带符号外推](24_bernstein_bias_saturation_and_signed_extrapolation.md)
25. [Legendre 核把整组正交多项式收进一个公式](25_legendre_projection_and_christoffel_kernel.md)
26. [把两个端点留在表里：Gauss–Lobatto 正权求积](26_gauss_lobatto_endpoint_quadrature_and_signed_error.md)
27. [在一个点上加权，为什么只需改动再生核的一列](27_point_mass_uvarov_updates_and_reproducing_kernels.md)
28. [给区间一侧更多权重，正交多项式的零点怎样移动](28_christoffel_linear_weight_and_interlacing.md)
29. [强唯一性和有限交错误差证书](29_strong_unicity_and_alternation_certificates.md)
30. [单点 Remez 交换、参考间距与收敛](30_single_remez_exchange_and_reference_stability.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)
31. [Kolmogorov 宽度：椭球与加权坐标凸包](31_kolmogorov_widths_of_ellipsoids_and_coordinate_hulls.md)
32. [弱贪心低秩空间与最优宽度的衰减阶](32_weak_greedy_reduced_spaces_and_width_decay_rates.md)

33. [有理一致逼近的缺陷、交错与唯一性](33_defect_sensitive_rational_minimax_and_alternation.md)
34. [Bernstein 正分母、网格线性可行性与误差证书](34_positive_denominator_certificates_and_rational_grid_minimax.md)

35. [一个紧集的最佳首一多项式，如何由彼此最远的采样点决定](35_fekete_points_and_chebyshev_constants.md)
36. [Fekete 点变得越来越多时，极值会分布成怎样的测度](36_logarithmic_capacity_and_discrete_energy_limits.md)

37. [只测试三个函数，何时就足以证明所有连续函数的逼近](37_korovkin_positive_operators_and_moment_tests.md)
38. [正算子的极限偏差由漂移、方差和尾部共同决定](38_moment_asymptotics_and_kantorovich_saturation.md)

39. [高阶差分模量与 Jackson 核中的多项抵消](39_higher_order_moduli_and_jackson_kernel_differences.md)
40. [从最优逼近误差返回高阶模量：二进逆定理](40_dyadic_inverse_approximation_and_cosine_moduli.md)
41. [非均匀采样怎样稳定：最大空隙与三角多项式的能量](41_nonuniform_trigonometric_sampling_and_maximal_gap.md)
42. [采样误差怎样进入最小二乘：抖动、缺点与条件数](42_sampling_least_squares_jitter_and_missing_nodes.md)
43. [强唯一性的最优常数：从峰值集合到有限顶点](43_chebyshev_strong_uniqueness_and_projection_stability.md)
44. [改一点数据时，最佳误差和系数先往哪变](44_directional_best_approximation_error_and_contact_sets.md)
45. [Bernstein 椭圆与多项式在区间外的增长](45_bernstein_ellipses_and_polynomial_growth.md)
46. [几何逼近与解析延拓：两种说法为什么等价](46_geometric_approximation_and_analytic_continuation.md)
47. [可测定范集与首一多项式的锐子水平界](47_measurable_norming_sets_and_polya_sublevels.md)
48. [多项式小值的负阶矩与缺失数据稳定性](48_polynomial_negative_moments_and_partial_data_norms.md)
49. [第四十九章　Chebyshev 节点上的正 Hermite–Fejér 插值](49_hermite_fejer_interpolation_at_chebyshev_nodes.md)
50. [第五十章　Hermite–Fejér 的振荡偏差与饱和](50_hermite_fejer_oscillatory_bias_and_saturation.md)
51. [第五十一章　Szász–Mirakjan 算子与 Poisson 局部逼近](51_szasz_mirakjan_poisson_approximation_and_local_bias.md)
52. [第五十二章　Baskakov 几何采样与加权误差](52_baskakov_geometric_sampling_and_weighted_norms.md)
53. [第五十三章　三角多项式的 Nikol'skii 范数不等式与锐性](53_trigonometric_nikolskii_inequalities_and_sharpness.md)
54. [第五十四章　代数多项式的 Nikol'skii 不等式与端点尺度](54_algebraic_nikolskii_inequalities_and_endpoint_scaling.md)
55. [第五十五章　Newman 有理逼近：怎样以几何节点逼近绝对值](55_newman_rational_approximation_to_absolute_value.md)
56. [第五十六章　对数积分给尖角有理逼近的根指数下界](56_logarithmic_integral_lower_bound_for_corner_approximation.md)
57. [第五十七章　单纯形 Bernstein 多项式与多项分布偏差](57_simplex_bernstein_multinomial_and_uniform_bias.md)
58. [第五十八章　单纯形 Bernstein 的导数逼近与保形边界](58_simplex_bernstein_derivative_approximation_and_shape_limits.md)
59. [第五十九章　单纯形上的 Pólya 正系数证书](59_polya_positive_coefficients_on_simplex.md)
60. [第六十章　单纯形 Bernstein 细分与全域取值区间](60_simplex_bernstein_subdivision_and_range_certificates.md)
61. [第六十一章　单位圆盘的二进 Leja 序列](61_dyadic_leja_sequences_on_unit_disk.md)
62. [第六十二章　Leja 解析插值及完整块的稳定性](62_leja_analytic_interpolation_and_completed_block_stability.md)
63. [第六十三章　二进 Leja 任意前缀的补节点与 Lebesgue 界](63_leja_prefix_complement_and_lebesgue_bound.md)
64. [第六十四章　Leja 插值的外部圆盘误差与导数恢复](64_leja_extended_disk_and_derivative_error.md)
65. [第六十五章　圆周采样的 Taylor 系数混叠与噪声放大](65_circle_sampling_taylor_aliasing_and_noise.md)
66. [第六十六章　条件稳定的解析延拓与最坏误差数量级](66_conditional_analytic_continuation_and_minimax_rate.md)
67. [第六十七章　周期解析带的指数梯形公式与双边频谱采样](67_periodic_analytic_strip_trapezoidal_and_spectral_sampling.md)
68. [第六十八章　双边解析带延拓的有限采样最坏误差](68_two_sided_strip_continuation_finite_sampling_minimax.md)
69. [第六十九章　周期解析函数的实轴数值微分与噪声最坏误差](69_analytic_real_axis_differentiation_and_noise_minimax.md)
70. [第七十章　多维周期解析求积的最坏误差与各向异性采样预算](70_tensor_analytic_trapezoidal_minimax_and_anisotropic_budget.md)
71. [第七十一章　混合 Fourier 衰减与 Smolyak 稀疏梯形求积](71_smolyak_sparse_trapezoidal_mixed_fourier_error.md)
72. [第七十二章　稀疏梯形求积的锐性、组合式与噪声预算](72_sparse_trapezoidal_sharpness_noise_and_budget.md)
73. [第七十三章　各向异性稀疏求积的临界方向与误差锐性](73_anisotropic_smolyak_critical_directions_and_sharp_error.md)
74. [第七十四章　加权稀疏组合式、边界层计数与点噪声](74_weighted_sparse_combination_boundary_and_noise.md)
75. [第七十五章　稀疏梯形规则的合并节点权重与精确总变差](75_sparse_trapezoidal_exact_node_weights_and_total_variation.md)
76. [第七十六章　稀疏梯形规则在独立点噪声下的方差渐近](76_sparse_trapezoidal_independent_noise_variance_asymptotics.md)
77. [第七十七章　整数加权稀疏网格的合并权重与确定噪声渐近](77_integer_weight_sparse_grid_merged_weights_total_variation.md)
78. [第七十八章　整数各向异性稀疏规则的独立噪声方差与周期常数](78_integer_weight_sparse_grid_independent_noise_periodic_variance.md)
79. [第七十九章 周期秩一格点求积与随机平移精确误差](79_periodic_rank_one_lattice_shift_and_exact_errors.md)
80. [第八十章 素数秩一格点的分数幂选择与随机化比较](80_prime_lattice_fractional_power_selection_and_randomization.md)
81. [第八十一章 加权秩一格点的逐分量构造与维数无关误差界](81_weighted_lattice_component_by_component_and_dimension_bounds.md)
82. [第八十二章 快速逐分量格点构造：循环相关、FFT 与核误差证书](82_fast_component_by_component_fft_and_certified_kernel_errors.md)
83. [第八十三章 随机素数好格点与近最优随机化求积率](83_random_prime_good_lattice_shift_and_randomized_rate.md)
84. [第八十四章 周期 Sobolev 求积的确定性与随机自适应采样下界](84_periodic_sobolev_sampling_lower_bounds_with_disjoint_bumps.md)
85. [第八十五章 Frolov 代数容许格与对偶 Poisson 求积](85_frolov_admissible_algebraic_lattice_and_poisson_cubature.md)
86. [第八十六章 Frolov 混合 Sobolev 求积误差与分离频率 Bessel 估计](86_frolov_mixed_sobolev_cubature_error_and_bessel_sampling.md)
87. [第八十七章 随机 Frolov 格膨胀、平移和均方求积误差](87_randomized_frolov_dilation_and_mean_square_error.md)
88. [第八十八章 非周期边界变换与随机混合求积的最优指数](88_boundary_transformation_and_randomized_frolov_optimality.md)
89. [第八十九章 分数阶各向异性混合光滑性与 Frolov 加权 Fourier 取样](89_fractional_anisotropic_frolov_weighted_fourier_sampling.md)
90. [第九十章 分数阶混合求积的随机最优速率及插值采样下界](90_fractional_mixed_randomized_cubature_interpolated_lower_bounds.md)
91. [第九十一章 多尺度空盒与确定性混合求积的锐对数下界](91_mixed_fractional_cubature_empty_dyadic_boxes_sharp_log_lower.md)
92. [第九十二章 周期混合 Sobolev 的双曲交叉与线性信息最优逼近](92_periodic_mixed_sobolev_hyperbolic_cross_widths.md)
93. [第九十三章 双曲交叉随机点值最小二乘及 Gram 稳定性](93_hyperbolic_cross_random_point_least_squares_stability.md)
94. [第九十四章 有噪 Fourier 最小二乘的偏差—方差平衡与自适应下界](94_noisy_fourier_least_squares_bias_variance_adaptive_lower.md)
95. [第九十五章 正交基的最佳 N 项逼近与弱序列空间](95_best_n_term_orthogonal_approximation_and_weak_sequence_classes.md)
96. [第九十六章 Haar 非线性逼近、有界变差函数及线性宽度差距](96_haar_nonlinear_bv_approximation_and_linear_width_gap.md)
97. [第九十七章 自适应二进树的有界变差分片常数逼近与误差认证](97_adaptive_dyadic_tree_piecewise_constant_bv_certificates.md)
98. [第九十八章 自适应连续线性样条与导数有界变差的二次逼近阶](98_adaptive_continuous_linear_spline_bv_derivative_sharp_rate.md)
99. [第九十九章 Stieltjes 函数的 Gauss–Radau 求积、对角 Padé 与双侧证书](99_stieltjes_gauss_radau_pade_brackets.md)
100. [第一百章 Stieltjes 夹逼的变分单调性与 Chebyshev 残差收敛率](100_stieltjes_variational_monotonic_chebyshev_gap.md)
101. [第一百零一章 区间非负多项式的平方和表示与截断矩半正定判据](101_interval_polynomial_sos_truncated_moments.md)
102. [第一百零二章 偶阶矩约束下 Stieltjes 最锐 Radau 夹逼与带噪矩证书](102_stieltjes_even_moment_extremal_radau_noise.md)
103. [第一百零三章 奇阶截断矩的 Gauss–Lobatto 最锐 Stieltjes 夹逼](103_stieltjes_odd_moment_gauss_lobatto_extremizers.md)
104. [第一百零四章 下一阶截断矩的锐区间与 Schur 补计算](104_truncated_next_moment_sharp_schur_interval.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与数学分析的一致收敛、数值分析的插值、Fourier 调和分析并读。

第七章证明内部与端点的 Bernstein、Markov 导数尺度，第八章回到第五章的 Jackson 核，说明怎样在余弦角度上把逼近速度倒推为正则性。第九章用重心式和 Lebesgue 常数量出节点误差，第十章对比 Chebyshev 根节点和等距节点的增长。后续可继续学习正交多项式、样条和局部逼近、函数空间的逼近性质。

第十五章用 Cauchy–Gram 公式算稀疏幂的精确平方距离及全平方可积密度判据；第十六章用积分提升到一致误差，证明正指数趋于无穷时的经典 Müntz–Szász 定理。

第十九章用卷积和格点矩构造居中的基数样条；第二十章比较正权采样与局部曲率修正，得到三次重现、四阶误差和噪声界。

第二十一章求基数三次插值的指数衰减逆核与周期折叠；第二十二章计算精确 Lebesgue 函数并分开控制四阶误差和测量噪声。

第二十三章用网格差分给 Bernstein 曲线单调、凸和导数收敛的保证；第二十四章计算曲率偏差与饱和下界，再对照带符号外推的精度与非负性。

第二十七章用再生核和低秩线性系统更新点质量；第二十八章从相邻次数构造 Christoffel 单因子变换，证明逐根夹排并联系固定端点的求积权。

第二十九章从交错权取得强唯一常数与可核实的误差证书；第三十章用参考点间距和精确交换增量证明单点 Remez 的全局收敛。

第三十一章用奇异值与投影对角线计算紧族的精确 Kolmogorov 宽度；第三十二章通过块行列式估计，证明弱贪心空间继承宽度的代数与拉伸指数衰减。

第三十三章通过正分母极限约分证明有理最优解的存在，以交叉分子空间的实际维数解释缺陷交错、唯一性和有限下界。

第三十四章用 Bernstein 升阶的明确系数误差取得正分母证书，将固定误差预算写为线性可行性，再区分盒约束下的网格收敛与不受限最佳误差的上下夹界。

第三十五章用 Fekete 点单点最优性与首一列变换证明超限直径和 Chebyshev 常数相等。

第三十六章对经验测度的对角奇性先截断再取弱极限，证明对数容量等价及圆周、反正弦平衡测度。

第三十七章由正性及中心二次矩给Korovkin有限测试判据及紧集/周期推广。

第三十八章以中心矩统一Taylor渐近，精算Kantorovich积分Bernstein漂移、扩散项及C²饱和判据。

第三十九章用高阶差分消去和集中Jackson核证明一般阶直接逼近定理；第四十章由复条带Bernstein界和二进最佳逼近差分解推出逆定理、临界对数上界及余弦代数逼近转换。

第四十一章以最大空隙给出三角多项式的非均匀采样能量界；第四十二章把样本下界转成最小二乘误差，讨论节点抖动和等距网格缺点。

第四十三章从全部接触点求精确的强唯一常数；第四十四章在接触集上解出最佳误差方向，并在恰有一组交错峰时求最佳多项式的方向。

第四十五章用外圆最大模原理证明 Bernstein 椭圆增长界；第四十六章用 Chebyshev 尾和与多项式增量建立几何逼近和解析延拓的双向判据。

第四十七章用累积长度挑选定范节点，并得到首一多项式的锐 Pólya 小值界；第四十八章据此控制负阶矩、对数损失及缺失数据的外推误差。

第四十九章在 Chebyshev 节点构造正 Hermite–Fejér 插值并给出 Lipschitz 的对数阶；第五十章分解光滑数据的振荡偏差并刻画饱和。

第五十一章以 Poisson 核建立 Szász–Mirakjan 的正半轴逼近和首阶偏差；第五十二章比较 Baskakov 几何核并证明加权全局一致收敛。

第五十三章由大值圆弧证明三角 Nikol'skii 范数界及幂次锐性；第五十四章用端点集中解释普通与 Chebyshev 测度的不同指数。

第五十五章用 Newman 几何节点乘积构造绝对值的根指数有理逼近；第五十六章用单根对数积分及次数计数证明必要的根指数下界。

第五十七章以多项采样证明单纯形 Bernstein 一致逼近与混合偏差；第五十八章通过混合有限差分建立同时导数逼近，并给联合保凸性的反例。

第五十九章从多项下降阶乘给出 Pólya 正系数的显式升阶条件；第六十章以极形式和重心细分建立固定次数的全域取值区间证书。

第六十一章构造单位圆盘二进 Leja 贪心节点并求任意前缀的节点多项式；第六十二章证明解析插值几何收敛及完整块 Lebesgue 常数对数阶。

第六十三章由 Leja 补节点对称性导出任意前缀的 Lebesgue 界；第六十四章控制扩展圆盘误差、固定阶导数和带噪截尾。

第六十五章推导圆周 Taylor 采样的精确混叠、噪声放大与截断恢复；第六十六章证明条件解析延拓三圆界及匹配最坏误差数量级。

第六十七章证明周期解析带的指数梯形公式与双边频谱采样；第六十八章建立双边解析延拓的有限采样和噪声联合最坏误差界。

第六十九章用稳定离散滤波证明解析实轴固定阶导数噪声最坏误差；第七十章建立张量解析求积最坏误差与各向异性样本预算分配。

第七十一章用混合 Fourier 系数衰减建立 Smolyak 稀疏梯形求积与点数证书；第七十二章证明该规则最坏误差锐性、组合公式与带噪预算。

第七十三章用临界方向数建立各向异性 Smolyak 误差和点数锐阶；第七十四章以加权组合外带计数控制噪声及采样预算。

第七十五章按最小网格层精确计算稀疏梯形规则的合并权重及确定噪声放大；第七十六章以 Parseval 得到独立点噪声方差的精确渐近常数。

第七十七章以生成函数和单位根极点建立整数加权稀疏网格的总变差首项；第七十八章按最大权重分组推导独立噪声方差的周期渐近常数。

第七十九章建立周期秩一格点及均匀随机平移的精确误差；第八十章以素数碰撞概率和分数幂选择给出逼近最优指数的确定性规则。

第八十一章建立加权秩一格点逐分量构造与维数无关界；第八十二章使用循环相关及 FFT 加速，并严格预算核截断和选择误差。

第八十三章证明随机素数、好格点和随机平移的近最优随机化速率；第八十四章以不交光滑 bump 证明确定性及随机自适应点值求积的采样下界。

第八十五章建立 Frolov 代数容许格及 Poisson 求积关系；第八十六章证明分离频率 Bessel 采样和混合 Sobolev 求积误差。

第八十七章证明随机 Frolov 频率密度界与最优指数的均方上界；第八十八章建立平坦边界换元及自适应点值求积匹配下界。

第八十九章建立分数阶各向异性混合 Fourier 加权取样及临界坐标 Frolov 上界；第九十章通过整数范数插值证明随机最优及确定性点值求积下界。

第九十一章建立多尺度二进空盒和矩形频带近正交的确定性混合求积锐对数下界；第九十二章推导周期混合 Sobolev 双曲交叉格点锐阶、任意确定性线性信息恢复的精确最优误差。

第九十三章以矩阵指数 Gram 下尾、设计拒绝与 Fourier 尾混叠建立随机点值最小二乘恢复上界；第九十四章推导有界噪声平台、独立噪声偏差方差及 Gaussian 自适应查询噪声锐下界。

第九十五章建立正交最佳 N 项尾和、Stechkin 上下界、弱序列等价及硬阈值；第九十六章证明 Haar 有界变差的 N^{-1} 最佳项数速率与固定线性宽度的 N^{-1/2} 差距。

第九十七章建立自适应二进树分片常数的 BV 证书、完整祖先代价与 N^{-1} 锐阶；第九十八章建立导数 BV 下连续线性样条的 N^{-2} 自适应上界及任意分割锐下界。

第九十九章由左端点 Gauss–Radau 公式和 Padé 通分建立 Stieltjes 精确夹宽；第一百章证明变分夹逼的严格嵌套与 Chebyshev 残差几何收敛。

第一百零一章建立区间非负多项式平方和与截断矩半正定充要判据；第一百零二章证明偶阶矩最锐双端 Radau 极值及带噪多项式包络证书。

第一百零三章建立奇阶矩的 Gauss–Lobatto 最锐 Stieltjes 极值；第一百零四章以平方证书与 Schur 补推导下一阶矩的精确可行区间。
