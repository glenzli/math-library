# Fourier 分析与调和分析

用正弦和余弦分解简单信号，先修微积分、线性代数与复数。

当前版本为扩写中的阶段稿。

## 正文

1. [三角正交与 Fourier 系数](01_trigonometric_orthogonality_and_coefficients.md)
2. [Dirichlet 核与 Fejér 核](02_dirichlet_and_fejer_kernels.md)
3. [平方积分与 Parseval 恒等式](03_l2_parseval_and_projections.md)
4. [平移连续性与近似恒等核](04_translation_continuity_and_approximate_identities.md)
5. [Fejér 和与一致收敛](05_fejer_sums_and_uniform_convergence.md)
6. [实线上的 Fourier 变换与卷积](06_real_line_fourier_transform_and_convolution.md)
7. [Fourier 反演与 Plancherel 定理](07_fourier_inversion_and_plancherel.md)
8. [极大函数、弱型估计与 Lebesgue 点](08_maximal_functions_and_lebesgue_points.md)
9. [Calderón–Zygmund 分解与 Hilbert 变换](09_calderon_zygmund_decomposition_and_hilbert_transform.md)
10. [球平均如何控制分数积分](10_ball_maximal_functions_and_fractional_integrals.md)
11. [Riesz 变换用方向抵消不可积的核](11_higher_dimensional_riesz_transforms.md)
12. [把频率按二的幂拆开](12_smooth_dyadic_frequency_blocks_and_sobolev_norms.md)
13. [相乘后去哪一条频带](13_paraproducts_and_tame_sobolev_estimates.md)
14. [哪些权重允许用区间平均控制局部峰值](14_muckenhoupt_weights_and_dyadic_weak_type.md)
15. [带权极大算子的损失，最少要付多少](15_sharp_strong_maximal_bounds_and_shifted_grids.md)
16. [谱的积分指数为什么要换成共轭指数](16_fourier_integrability_via_strip_interpolation.md)
17. [位置和频率的平方宽度能同时缩小吗](17_fourier_uncertainty_and_gaussian_equality.md)
18. [非负的三角多项式，为什么能写成一个模平方](18_fejer_riesz_positive_polynomial_factorization.md)
19. [只有前几个圆周矩，怎么判断它们来自正测度](19_truncated_circle_moments_and_toeplitz_gram.md)
20. [二进 BMO 与 John–Nirenberg 指数尾界](20_dyadic_bmo_and_john_nirenberg.md)
21. [Carleson 嵌入与二进副乘积](21_carleson_embedding_and_dyadic_paraproducts.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)
22. [二进 Hardy 原子与 Haar 平方函数](22_dyadic_hardy_atoms_and_square_function.md)
23. [二进 Hardy–BMO 对偶与端点算子](23_dyadic_hardy_bmo_duality_and_endpoint_operators.md)

24. [二进鞅变换的双线性稀疏支配](24_bilinear_sparse_domination_of_dyadic_martingale_transforms.md)
25. [带权稀疏形式与锐的线性 A₂ 界](25_weighted_sparse_forms_and_sharp_linear_a2.md)
26. [Rubio 极大包络与 Jones 权重分解](26_rubio_majorants_and_jones_weight_factorization.md)
27. [带权外推与向量极大不等式](27_weighted_extrapolation_and_vector_maximal_bounds.md)

28. [Hilbert 变换的交换子与普通 BMO](28_hilbert_commutators_bmo_and_analytic_conjugation.md)
29. [CMO 的三个振荡条件与紧交换子](29_cmo_closure_and_compact_hilbert_commutators.md)

30. [Mikhlin 乘子、尺度导数与核尾估计](30_mikhlin_multipliers_and_annular_kernel_bounds.md)
31. [Marcinkiewicz 变差乘子与成组区间投影](31_marcinkiewicz_multipliers_and_interval_projections.md)

32. [Besov 的不同尺度累加，怎样在普通空间差分中读出来](32_besov_frequency_bands_and_first_difference_norms.md)
33. [同样的临界光滑度，为什么跨尺度累加决定有界性](33_besov_critical_embeddings_and_product_bounds.md)

34. [实 Hardy 原子怎样拼出一个端点空间](34_real_hardy_cube_atoms_and_bmo_duality.md)
35. [奇异积分的端点：原子变成可积函数，常数变成振荡](35_calderon_zygmund_atomic_endpoint_and_bmo.md)

36. [振荡积分：单调斜率与曲率怎样保证抵消](36_first_and_second_derivative_oscillatory_integrals.md)
37. [高阶振荡：先量低斜率的区域，再估计抵消](37_sublevel_estimates_and_higher_van_der_corput_bounds.md)

38. [只让两边漏少量质量：Fourier 集中与两个正交投影](38_fourier_support_concentration_and_two_projection_bounds.md)
39. [区间集中算子的谱：迹给规模，迹差给过渡层](39_interval_concentration_spectrum_and_logarithmic_transition.md)
40. [普通 Fourier 部分和何时收敛：局部化、Dini 与 Jordan](40_fourier_localization_dini_and_jordan.md)
41. [Gibbs 过冲：越来越靠近跳点，却没有越来越矮](41_gibbs_profiles_and_fejer_averaging.md)
42. [Herglotz 表示：每个有限矩阵都非负，为什么能恢复整份圆周测度](42_herglotz_positive_definite_sequences_and_fejer_measures.md)
43. [Bochner 表示：实轴上的正定函数，怎样变回一份频谱](43_bochner_positive_definite_functions_and_gaussian_tightness.md)
44. [Wiener 的平方平均：从频率中精确读出原子](44_wiener_square_averages_and_atomic_mass.md)
45. [Cantor 测度不衰减的频率与 Rajchman 测度](45_cantor_fourier_nondecay_and_rajchman_measures.md)
46. [Riesz 能量：把小球质量和 Fourier 频谱连起来](46_fourier_riesz_energy_and_ball_growth.md)
47. [平面投影：平均能量何时推出正长度](47_planar_projection_energy_and_l2_density.md)
48. [第四十八章　Weyl 判别与多项式等分布](48_weyl_criterion_and_polynomial_equidistribution.md)
49. [第四十九章　圆弧偏差与平滑 Fourier 检验](49_circle_discrepancy_and_smoothed_fourier_tests.md)
50. [第五十章　间隙频率的三角和与偶次矩](50_lacunary_frequency_sums_and_even_moments.md)
51. [第五十一章　Riesz 乘积、Sidon 界与连续奇异测度](51_riesz_products_sidon_bound_and_singular_measures.md)
52. [第五十二章　Wiener 局部逆与慢变化截断](52_wiener_local_inverse_by_slow_cutoffs.md)
53. [第五十三章　Wiener 平移稠密性与 Tauber 型平均](53_wiener_translate_density_and_tauberian_averages.md)
54. [第五十四章　Poisson 求和、周期化与格点求积](54_poisson_summation_periodization_and_lattice_quadrature.md)
55. [第五十五章　采样混叠、过采样与光滑重建核](55_sampling_aliases_oversampling_and_smooth_reconstruction.md)
56. [第五十六章　Hölder 正则性与 Fourier 系数的绝对可和性](56_holder_regularities_and_absolute_fourier_summability.md)
57. [第五十七章　Rudin–Shapiro 区块与临界 Hölder 反例](57_rudin_shapiro_blocks_and_critical_holder_counterexample.md)
58. [第五十八章　Zygmund 临界光滑性与对数连续模](58_zygmund_endpoint_and_logarithmic_modulus.md)
59. [第五十九章　Zygmund 类的二进频带刻画](59_zygmund_dyadic_frequency_characterization.md)
60. [第六十章　有限循环群 Fourier 变换的支撑不确定性](60_finite_cyclic_fourier_support_uncertainty.md)
61. [第六十一章　有限 Fourier 变换的熵不确定性](61_finite_fourier_entropic_uncertainty.md)
62. [第六十二章　布尔立方体 Fourier 变换、噪声算子与超收缩性](62_boolean_fourier_noise_and_bonami_hypercontractivity.md)
63. [第六十三章　布尔立方体的对数 Sobolev 不等式与有界差集中](63_boolean_log_sobolev_and_bounded_difference_concentration.md)
64. [第六十四章　布尔函数的影响度、噪声稳定性与 Tribes 例子](64_boolean_influences_noise_stability_and_tribes.md)
65. [第六十五章　KKL 型影响度下界与噪声协方差](65_kkl_influence_bound_and_noise_covariance.md)
66. [第六十六章　布尔立方体的边等周不等式及子立方体取等](66_boolean_edge_isoperimetry_and_subcube_equality.md)
67. [第六十七章　超收缩频谱截断与 Friedgut 小坐标集逼近](67_friedgut_junta_via_hypercontractive_spectral_truncation.md)
68. [第六十八章　低次布尔多项式的范数比较与 Nisan–Szegedy 坐标数界](68_low_degree_polynomial_norms_and_nisan_szegedy_juntas.md)
69. [第六十九章　FKN 型稳定性：近一次布尔函数接近常数或单坐标](69_fkn_nearly_linear_boolean_rigidity.md)
70. [第七十章　Gross 半群方法与完整超收缩](70_gross_semigroup_full_hypercontractivity_and_sharp_threshold.md)
71. [第七十一章　稀疏布尔集的层能量与小集合噪声界](71_sparse_boolean_level_inequalities_and_small_set_noise_bounds.md)
72. [第七十二章　反向超收缩与穿越零指数的幂平均](72_reverse_hypercontractivity_across_zero_exponents.md)
73. [第七十三章　反向 Hölder 与小集合噪声联合概率下界](73_reverse_holder_and_small_set_noise_lower_bounds.md)
74. [第七十四章　Talagrand 型 L¹–L² 方差不等式与影响度](74_talagrand_l1_l2_variance_and_influence_bound.md)
75. [第七十五章　噪声协方差微分、影响度幂次与频率插值](75_noise_covariance_integral_and_general_influence_powers.md)
76. [第七十六章　平衡布尔函数的分块复合与谱生成函数](76_balanced_boolean_composition_spectral_generating_functions.md)
77. [第七十七章　递归布尔谱的分枝过程与临界噪声尺度](77_recursive_boolean_noise_window_spectral_branching_limit.md)
78. [第七十八章　递归布尔噪声生成函数的线性与幂次迭代极限](78_recursive_noise_generation_function_linear_and_power_limits.md)
79. [第七十九章　谱分枝极限的 Laplace 尾、对数周期与负矩](79_spectral_branching_laplace_tail_negative_moments.md)
80. [第八十章 谱分枝的 Schröder 局部极限测度与精确周期小尾](80_spectral_branching_schroeder_measure_and_periodic_small_tail.md)
81. [第八十一章 谱分枝的极端后代事件与伸缩指数双边尾](81_spectral_branching_extreme_offspring_and_two_sided_tail_scales.md)
82. [第八十二章 谱分枝极限的特征函数衰减与绝对连续性](82_spectral_branching_characteristic_decay_and_absolute_continuity.md)
83. [第八十三章 Schröder 密度的尺度极限与倾斜 Fourier 正则性](83_schroeder_density_scaling_and_tilted_fourier_regularities.md)
84. [第八十四章 谱分枝极限在正半轴上的光滑性与严格正密度](84_spectral_branching_positive_smooth_density_away_from_zero.md)
85. [第八十五章 Schröder 密度严格正的周期首项与各阶导数缩放](85_schroeder_periodic_positive_smooth_density_asymptotics.md)
86. [第八十六章 Schröder 解析反演与尺度密度的定量收敛](86_schroeder_inverse_coefficients_and_local_density_rates.md)
87. [第八十七章 Schröder 周期卷积密度的全阶展开](87_schroeder_periodic_convolution_density_full_expansion.md)
88. [第八十八章 Schröder 对数周期的 Mellin–Fourier 系数与 Gamma 乘子](88_schroeder_log_periodic_mellin_fourier_gamma_multipliers.md)
89. [第八十九章 分枝极限的 Mellin 亚纯延拓与对数周期极点谱](89_schroeder_mellin_meromorphic_continuation_and_poles.md)
90. [第九十章 Schröder 小偏差条件下的种群规模与首次分枝时间](90_schroeder_rare_small_limit_conditioned_generation_and_first_branching.md)
91. [第九十一章 小偏差窗口中的双向条件分枝链及其缩放极限](91_schroeder_rare_conditioned_two_sided_branching_profile.md)
92. [第九十二章 Böttcher 谱分枝小偏差的精确对数周期率](92_bottcher_small_deviation_periodic_legendre_rate.md)
93. [第九十三章 谱分枝无穷端尾的精确周期 Legendre 率](93_spectral_branching_upper_tail_periodic_legendre_rate.md)
94. [第九十四章 抛物面 Fourier 延拓与两个锐 Strichartz 不等式](94_paraboloid_extension_and_sharp_strichartz.md)
95. [第九十五章 抛物线双线性延拓、频率分离与加权精确恒等式](95_parabolic_bilinear_extension_and_frequency_separation.md)
96. [第九十六章 自由 Schrödinger 的 Gaussian 传播核与色散估计](96_schrodinger_gaussian_propagator_and_dispersive_estimates.md)
97. [第九十七章 非端点 Strichartz 混合范数、TT* 与迟后 Duhamel](97_nonendpoint_strichartz_ttstar_and_retarded_duhamel.md)
98. [第九十八章 周期 Schrödinger 演化的精确四阶矩与整数共振](98_periodic_schrodinger_exact_fourth_moment_resonances.md)
99. [第九十九章 周期六阶时空矩、Eisenstein 整数与约数上界](99_periodic_schrodinger_sixth_moment_eisenstein_divisor_bound.md)
100. [第一百章 周期 Airy 波的第四矩精确式、零和共振及锐常数](100_periodic_airy_fourth_moment_resonance.md)
101. [第一百零一章 周期 Airy 的二次相互作用、正常形与一阶平滑](101_periodic_airy_quadratic_normal_form_smoothing.md)
102. [第一百零二章 周期 Airy 波的三元共振、三因子计数与六次矩估计](102_periodic_airy_sixth_moment_divisor.md)
103. [第一百零三章 Airy 的调制分解、Bourgain 空间转移与低正则度时空界](103_airy_bourgain_modulation_transfer.md)
104. [第一百零四章 实线 Airy 波的 Kato 平滑与移动观察线](104_linear_airy_kato_smoothing_and_moving_trace.md)
105. [第一百零五章 Airy 迟后 Duhamel 的双导数平滑与三次预解核](105_airy_retarded_resolvent_smoothing.md)
106. [第一百零六章 实线 Airy 的三次振荡核和色散衰减](106_real_line_airy_oscillatory_kernel_dispersion.md)
107. [第一百零七章 Airy 的混合 Strichartz、TT* 与迟后时间积分](107_airy_mixed_strichartz_ttstar_retarded.md)
108. [第一百零八章 实线 Airy 双线性频率映射与精确加权恒等式](108_real_airy_bilinear_jacobian_exact_weighted_identity.md)
109. [第一百零九章 Airy 双线性 Bourgain 调制转移与临界时间指数失败](109_airy_bilinear_bourgain_modulation_transfer_endpoint_failure.md)
110. [第一百一十章 Airy 逐点时间极大函数与振荡核](110_airy_maximal_estimate_oscillatory_kernel.md)
111. [第一百一十一章 Airy 初值逐点恢复与锐频率波包](111_airy_pointwise_convergence_and_sharp_wave_packets.md)
112. [第一百一十二章 Airy 极大估计的 Baire 反演与一般初值的逐点发散](112_airy_baire_generic_pointwise_divergence.md)
113. [第一百一十三章 一般幂色散的全时间极大估计及锐局部阈值](113_power_dispersion_sharp_global_maximal_local_threshold.md)
114. [第一百一十四章 幂色散的二进曲率估计与全频核的临界差异](114_fractional_dispersion_dyadic_curvature_sharp_kernel.md)
115. [第一百一十五章 幂色散的 Strichartz 估计及锐导数损失](115_fractional_dispersion_strichartz_derivative_loss.md)
116. [第一百一十六章 幂色散的双线性速度差与全频加权恒等式](116_power_dispersion_bilinear_velocity_transversality.md)
117. [第一百一十七章 一般奇幂色散的共振因子与二次正常形](117_fractional_odd_dispersion_resonance_normal_form.md)
118. [第一百一十八章 周期分数幂色散的 Cesàro 四次矩与偶奇几何](118_periodic_fractional_dispersion_cesaro_fourth_moment.md)
119. [第一百一十九章 周期分数幂色散的有限时间窗与离散曲率估计](119_periodic_fractional_dispersion_finite_time_windows.md)
120. [第一百二十章 多维非退化驻相法的精确二次公式与渐近展开](120_multidimensional_stationary_phase_quadratic_expansion.md)
121. [第一百二十一章 Morse–Bott 驻相、临界流形的法向 Hessian 与余维衰减](121_morse_bott_clean_stationary_phase_normal_hessian.md)
122. [第一百二十二章 球面 Fourier 限制、二进 TT* 估计与 Knapp 必要条件](122_sphere_fourier_restriction_dyadic_ttstar_knapp.md)
123. [第一百二十三章 二维抛物面的锐利四次延拓界、卷积密度与 Gaussian 取等](123_paraboloid_extension_sharp_l4_convolution_gaussian.md)
124. [第一百二十四章 球面限制的解析分布族及端点核界](124_sphere_analytic_distribution_family_endpoint_kernel.md)
125. [第一百二十五章 Tomas–Stein 端点限制：从两条竖线到双线性三线插值](125_tomas_stein_endpoint_three_lines_bilinear_interpolation.md)
126. [第一百二十六章 锐利 Strichartz 不等式的张量碰撞投影与精确亏损恒等式](126_sharp_strichartz_tensor_collision_projection_deficit.md)
127. [第一百二十七章 临界 Strichartz 全体复 Gaussian 极值的平滑反推证明](127_sharp_strichartz_all_gaussian_extremizers_smoothing.md)
128. [第一百二十八章 二维球面四次延拓的碰撞测度、反极点对称化与带权估计](128_sphere_l4_collision_symmetrization_weighted_bound.md)
129. [第一百二十九章 球面对径距离的严格负型与四次延拓锐常数](129_sphere_l4_sharp_distance_negative_type.md)
130. [第一百三十章 球面弦长与逆弦长核的精确球谐谱](130_sphere_chordal_kernels_legendre_spectral_exactness.md)
131. [第一百三十一章 球面四次延拓的复值二阶谱与平面波相位局部稳定性](131_sphere_l4_complex_hessian_local_phase_stability.md)
132. [第一百三十二章 球面四次延拓的全部复极值：可测相位与碰撞旋转刚性](132_sphere_extension_measurable_phase_rigidity.md)
133. [第一百三十三章 球面延拓亏损的分层证书与紧正则类上的全局稳定性](133_sphere_extension_deficit_and_compact_class_stability.md)
134. [第一百三十四章 有限素域抛物线的 Fourier 延拓：精确四次恒等式与全部极值](134_finite_field_parabola_sharp_extension.md)
135. [第一百三十五章 非分裂有限域抛物面的锐四次延拓与复相位分类](135_finite_field_nonsplit_paraboloid_sharp_phase.md)
136. [第一百三十六章 有限非分裂抛物面的碰撞投影 Hessian 与统一局部稳定性](136_finite_paraboloid_collision_hessian_local_stability.md)
137. [第一百三十七章 有限非分裂抛物面的定量模相位纠错与全局稳定性](137_finite_paraboloid_quantitative_phase_correction.md)
138. [第一百三十八章 有限素域球面的 Gauss 和、Fourier 谱与距离图](138_finite_field_sphere_gauss_fourier_spectrum.md)
139. [第一百三十九章 奇维有限域球面的 Salié 显式谱与距离混合](139_odd_dimensional_sphere_salie_distance_mixing.md)
140. [第一百四十章 偶维有限域零球面的精确谱与强正则图](140_even_dimensional_zero_sphere_strongly_regular_graph.md)
141. [第一百四十一章 有限二次空间的各向同性子空间、零距离团与 Hoffman 界](141_finite_quadratic_isotropic_cliques_hoffman_bound.md)
142. [第一百四十二章 有限二次空间的各向同性旗计数与最大团关联谱](142_finite_quadratic_isotropic_flag_counts_clique_incidence.md)
143. [第一百四十三章 分裂二次空间的独立集横截条件、线性构造与染色](143_finite_split_quadratic_independent_transversal_coloring.md)
144. [第一百四十四章 有限二次距离的多项式秩界与高维独立集障碍](144_finite_quadratic_distance_polynomial_rank_independence.md)
145. [第一百四十五章 三元域零距离矩阵的精确秩与系数域差异](145_ternary_zero_distance_exact_modular_rank.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与数学分析的积分和级数、PDE、信号及泛函分析并读。

第十章用高维球极大函数证明分数积分的尺度和端点；第十一章由热核建立 Riesz 变换，并证明多维奇异积分的弱、强型界。后续章节依学科主线安排如下。

1. 更一般的奇异积分与权估计
2. 局部化、波包及几何测度
3. 近年调和分析专题（与 Kakeya 导读并读）

第十二章用平滑二进频带度量 Sobolev 平滑度；第十三章追踪乘积频率并得到 Sobolev 乘积估计。

第十四章从区间测试引出 Muckenhoupt 权，证明二进弱型和幂权范围；第十五章用两次带权平均及三个平移网格给出普通极大算子的强型充要条件与最优指数。

第二十章用二进停止区间证明 John–Nirenberg 指数尾界；第二十一章用 Haar 能量与 Carleson 嵌入判定二进副乘积，并给出弱一型端点。

第二十二章用平方函数的密度停止区间拆出 Hardy 原子；第二十三章由局部抵消证明 Hardy–BMO 的精确范数对偶，并给出符号变换与零平均 Hilbert 变换端点。

第二十四章通过两个输入的联合停止和 Haar 系数不变性建立双线性稀疏支配；第二十五章用互逆权平均证明线性 A₂ 界，再用交替二进链核对锐指数。

第二十六章用单调正包络实现 Jones 因子分解；第二十七章为大小两个指数方向分别构造辅助权，建立带权外推并推得向量极大界。

第二十八章从真实带权估计和分离区间的中位数检验得到 Hilbert 交换子的有界性；第二十九章用磨光、截断和弱零列判定紧性，并比较本性范数与闭包距离。

第三十章用环带核差分和 Calderón–Zygmund 分解证明尺度导数乘子界；第三十一章用随机符号、动态区间投影和带内变差控制允许跳跃的实轴乘子，再证明多维光滑平方函数与环带合成。这条合成界在第一百一十五章把各个环带的色散估计变成全频混合范数估计。

第三十二章以频带核零平均及离散几何卷积证明非齐次 Besov 频带与一阶差分等价。

第三十三章从 Bernstein 放大界得到临界累加指数的有界连续嵌入和锐性，并在一阶差分范围内证明乘积估计。

第三十四章以任意立方体的二次原子建立实 Hardy 空间及其 BMO₂ 对偶，并以截断排除完备化的额外零元；第三十五章证明普通奇异积分原子端点和有界输入到 BMO₂ 的对偶端点。

第三十六章从单调斜率与低斜率区间建立一、二阶振荡界；第三十七章用高阶子水平集估计得到统一的 van der Corput 界，并用固定多项式相位验证衰减幂次最优。

第三十八章用两个正交投影估计 Fourier 近集中与带外能量；第三十九章计算区间集中算子的迹与对数迹差，定量控制高能与低能特征值之间的过渡层。

第四十章由局部化、对称 Dini 与有界变差证明普通 Fourier 部分和的单点收敛，并将实线半轴投影转到圆周，证明 $1<p<\infty$ 时的 $L^p$ 收敛及两个端点的范数无界。第三章证明了这一论证所需的圆周三角多项式稠密性。第四十一章在跳点附近缩放坐标，计算 Gibbs 过冲并与 Fejér 过渡比较。

第四十二章从圆周正定序列和 Fejér 型密度推出 Herglotz 表示；第四十三章结合高斯平滑与频谱紧性证明实线 Bochner 表示。

第四十四章从平方 Fourier 平均提取原子及其交叉质量；第四十五章以 Cantor 测度区分平均衰减与逐频衰减，并证明 Rajchman 测度的换权稳定性。

第四十六章用 Gaussian 分解建立 Fourier 能量公式及球增长的维数下界；第四十七章用角平均与频谱切片证明平面投影的能量和正长度结论。

第四十八章用 Weyl 判别和固定步长差分理解多项式轨道等分布；第四十九章以平滑 Fourier 检验与直接格点计数估计有限样本的圆弧偏差。

第五十章用间隙频率的唯一多重和计算偶次矩；第五十一章以 Riesz 正乘积给出 Sidon 界并构造连续奇异概率测度。

第五十二章通过带单位卷积与慢变化截断证明 Wiener 局部逆；第五十三章建立平移稠密判据与 Tauber 型平均转移。

第五十四章通过周期化推导 Poisson 求和及无穷格点求积误差；第五十五章用频率折叠刻画混叠、过采样光滑重建及噪声界。

第五十六章用平移差能量证明 Hölder 正则性的绝对 Fourier 和阈值；第五十七章以 Rudin–Shapiro 区块构造临界反例。

第五十八章从中心二阶差分推出 Zygmund 临界对数连续模并给出间隙反例；第五十九章建立二进光滑频带与该临界差分的充要范数控制。

第六十章建立有限循环群 Fourier 支撑不确定性及子群等号分类；第六十一章由 Hausdorff–Young 插值和端点微分得到 Shannon 与共轭 Rényi 熵不确定性。

第六十二章在布尔立方体上建立精确二到四超收缩估计及低次数矩控制；第六十三章由两点熵与乘积化导出对数 Sobolev 不等式和有界差集中。

第六十四章刻画布尔函数影响度与噪声稳定性及 Tribes；第六十五章用超收缩性导出 KKL 下界和噪声协方差充分条件。

第六十六章证明布尔立方体边等周及子立方体等号；第六十七章证明 Friedgut 小坐标集逼近和明确坐标数上界。

第六十八章由低次范数比较及非零支撑界证明 Nisan–Szegedy 精确坐标数界；第六十九章用低次平方缺陷证明 FKN 近一次布尔函数刚性。

第七十章由对数 Sobolev 不等式证明完整超收缩及最优阈值；第七十一章导出稀疏集合低层 Fourier 能量和噪声联合概率界。

第七十二章通过下降指数和零指数连续性证明完整反向超收缩；第七十三章利用反向 Hölder 建立小集合联合概率下界及不对称参数优化。

第七十四章由半群能量与幂范数插值证明 Talagrand 方差不等式；第七十五章建立噪声协方差微分及一般影响度幂次充分判据。

第七十六章证明平衡布尔分块复合的谱生成函数与逐坐标影响度乘法；第七十七章以谱分枝过程及二阶矩归一化极限刻画递归函数的临界噪声尺度。

第七十八章建立递归噪声生成函数的两类精确归一化迭代极限；第七十九章由谱分枝 Laplace 缩放方程推导尾部对数周期、近零尾及负矩阈值。

第八十章建立谱分枝 Schröder 局部极限测度及精确周期小尾；第八十一章以极端后代事件与矩母函数控制两端伸缩指数尾。

第八十二章建立谱分枝特征函数衰减与一般非确定极限的绝对连续性；第八十三章证明 Schröder 尺度密度局部积分极限及倾斜 Fourier 的一致正则性。

第八十四章建立谱分枝停止种群分解的正半轴光滑正密度；第八十五章分离低高卷积得到全 Schröder 指数的严格正周期首项和各阶缩放导数。

第八十六章建立 Schröder 解析局部逆与卷积密度的定量收敛率；第八十七章建立全阶周期卷积密度、累计概率与导数渐近。

第八十八章建立 Schröder 对数周期 Mellin–Fourier Gamma 乘子及逆平滑病态性；第八十九章建立分枝复阶矩的全平面亚纯延拓与周期极点谱。

第九十章建立 Schröder 小偏差阈值下条件种群及首次分枝偏移的精确双尾；第九十一章构造双向条件分枝链与截断尺度变量联合过程并证明未来缩放几乎处处极限。

第九十二章以 Böttcher 归一化二阶导数与倾斜浓缩求精确小尾周期 Legendre 对数率；第九十三章建立对应的最大后代右尾精确乘法周期对数率。

第九十四章由抛物面卷积的圆周纤维和 Cauchy–Schwarz 推导一维、二维锐 Strichartz 估计；第九十五章用两频率 Jacobian 建立双线性分离、精确加权恒等式与共频退化反例。

第九十六章建立自由 Schrödinger 的复 Gaussian 核及色散插值；第九十七章通过时间分数积分与 TT* 证明非端点混合 Strichartz 及同指数对迟后 Duhamel。

第九十八章建立周期 Schrödinger 的整数二频共振、精确四阶及双线性恒等式；第九十九章用 Eisenstein 整数的 Euclidean 分解与约数界证明六阶 N^ε 估计。

第一百章建立 Airy 周期三次共振的精确第四矩及锐常数；第一百零一章推导二次正常形、一阶锐平滑及均值共振障碍。

第一百零二章推导周期 Airy 三元共振除数界与六范数小幂次估计；第一百零三章建立 Bourgain 调制转移、二进频段及时间迹临界反例。

第一百零四章证明实线 Airy 精确 Kato 平滑与移动观察线的多支锐界；第一百零五章以三次预解核证明迟后双导数混合范数平滑。

第一百零六章证明实线 Airy 三次振荡核、色散插值与时间幂锐性；第一百零七章建立 Airy 混合 Strichartz（含空间一致端点）与迟后界。

第一百零八章建立实线 Airy 双线性速度差 Jacobian 精确加权恒等式与反射频率退化；第一百零九章建立 Bourgain 调制双线性转移、临界指数失败及有限带对数锐代价。

第一百一十章建立带权三次振荡核一致估计及全时间极大函数的锐空间导数界；第一百一十一章证明临界初值逐点恢复、局部高频波包障碍及锐调制转移。

第一百一十二章由局部波包与 Baire 类别证明低阶 Airy 泛型初值的几乎处处发散；第一百一十三章建立一般幂色散的全时间锐极大界及逐点临界阈值。

第一百一十四章建立幂色散二进曲率锐核界、全频二次门槛与高频包障碍；第一百一十五章证明环带及全频 Strichartz、齐次导数损失和迟后时间界。

第一百一十六章建立幂色散双线性速度差、全频锐加权恒等式与共速退化；第一百一十七章证明奇幂二次共振因子、周期正常形锐导数阶及时间积分分部恒等式。

第一百一十八章建立圆周分数幂色散长时 Cesàro 第四矩；第一百一十九章建立有限三角时间窗 Gram 矩阵、离散能量间隔与偶幂匹配量级。

第一百二十章建立多维二次驻相精确公式、任意阶展开及非退化主项；第一百二十一章建立 Morse–Bott 临界流形法向驻相与球面余维衰减。

第一百二十二章建立球面严格次临界 Fourier 限制、二进 TT* 估计与 Knapp 阈值；第一百二十三章建立二维抛物面锐利四次延拓及 Gaussian 取等。

第一百二十四章建立球面规范化解析分布族与端点竖线核界；第一百二十五章通过双线性三线插值完成 Tomas–Stein 球面端点限制及完整指数范围。

第一百二十六章建立临界 Strichartz 张量碰撞正交投影、精确亏损；第一百二十七章以 Gaussian 平滑和分维数微分反推完整分类非零复极值。

第一百二十八章建立三维球面 L4 碰撞测度、反极点对称与距离核上界；第一百二十九章通过距离核严格负型证明四次延拓锐常数、非负极值与复输入模刚性。

第一百三十章建立球面弦长及逆弦长全部精确球谐谱和负阶能量亏损；第一百三十一章计算球面四次延拓复值二阶谱隙及复常数与线性相位调参下的局部平方稳定性。

第一百三十二章建立球面四次延拓可测相位的碰撞旋转弱导数分类；第一百三十三章建立条件圆相位亏损、定量反极点模差、谱插值及紧正则类全局平方稳定性。

第一百三十四章建立有限素域抛物线精确四次延拓、全部模极值及双线性恒等式；第一百三十五章建立非分裂二维抛物面的圆纤维计数、锐常数和正交矩形相位完整分类。

第一百三十六章建立有限非分裂抛物面碰撞投影全谱与统一局部二次稳定；第一百三十七章建立定量循环相位纠错及显式素域大小依赖的全局稳定性。

第一百三十八章建立有限素域球面 Gauss Fourier 变换、距离图谱及密度修正混合；第一百三十九章建立奇维 Salié 显式谱、距离实现与异常中心筛选。

第一百四十章建立偶维零球面 Fourier 两值谱及强正则图精确参数；第一百四十一章建立有限二次空间 Witt 指数、最大零距离团结构及 Hoffman 独立集界。

第一百四十二章建立有限二次空间约化商、零型旗计数及最大团关联谱；第一百四十三章建立分裂图独立集横截 Fourier 判据、低维锐构造及线性染色限制。

第一百四十四章建立有限二次距离多项式秩分割与高维独立数颜色数障碍；第一百四十五章建立三元零距离矩阵精确有限域秩、二次块亏损及复 Fourier 秩对比。
