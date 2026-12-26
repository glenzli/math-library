# 随机矩阵

先处理一个可完全计算的例子，再建立随机矩阵的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [从一张随机矩阵到谱矩](01_random_matrix_theory_foundations.md)
2. [从闭路计数到半圆律](02_wigner_moments_and_semicircle.md)
3. [一个秩一扰动能把谱边推多远](03_rank_one_perturbations_and_outliers.md)
4. [样本协方差的谱矩：在行和列之间来回走](04_sample_covariance_bipartite_moments.md)
5. [Marchenko–Pastur 律：连续谱旁为什么还留着零点的质量](05_marchenko_pastur_law_and_zero_atom.md)
6. [只知道一条复变换曲线，怎样数回区间里的特征值](06_stieltjes_inversion_and_rank_bounds.md)
7. [删掉一行一列，为什么还能读出半圆](07_schur_complements_and_global_semicircle.md)
8. [半圆的边缘：最大特征值真的停在二吗](08_goe_extreme_eigenvalues_and_gaussian_comparison.md)
9. [把全部特征值加起来，波动有多大](09_goe_linear_spectral_statistics.md)
10. [GUE 的谱坐标与 Hermite 归一化](10_gue_eigenvalue_jacobian_and_hermite_norms.md)
11. [Hermite 核、特征值计数与谱方差](11_gue_hermite_kernel_and_spectral_counts.md)
12. [一个窗口里的粒子数，怎样拆成独立的投币](12_spectral_count_bernoulli_decomposition.md)
13. [窗口越来越长，特征值计数为什么只抖动一点](13_circular_kernel_and_logarithmic_counts.md)

14. [GOE 的一个方向，为什么也看见半圆](14_goe_directional_spectral_concentration.md)
15. [顶端特征向量里，还剩多少原来的信号](15_spike_alignment_and_spectral_shrinkage.md)

16. [总体协方差里的尖峰，何时把样本谱顶推开](16_spiked_sample_covariance_outlier.md)
17. [样本协方差的主方向，到底和尖峰有多近](17_spiked_covariance_eigenvector_overlap.md)
18. [矩阵元素各自抖动，为何特征值之间会互相推开](18_hermitian_diffusions_and_dyson_coordinates.md)
19. [特征值能靠得很近，为什么始终不会碰上](19_dyson_noncollision_and_two_eigenvalue_gaps.md)
20. [非 Hermitian 高斯矩阵的谱为何铺成圆盘](20_complex_ginibre_schur_and_circular_law.md)
21. [圆盘边缘还有点，怎么区分溢出和最外一颗](21_ginibre_radial_gamma_and_edge_counts.md)
22. [许多闭路相加，为什么不同次的迹有独立的高斯极限](22_ginibre_trace_wick_cycles_and_joint_gaussians.md)
23. [只读谱点半径，光滑统计量的波动有多大](23_ginibre_smooth_radial_statistics_and_centering.md)
24. [高斯 Gram 矩阵的 Bartlett 分解与行列式矩](24_gaussian_gram_bartlett_factorization_and_determinant_moments.md)
25. [复 Wishart 的 Laguerre 核与最小特征值精确分布](25_complex_wishart_laguerre_kernel_and_smallest_eigenvalue.md)
26. [第二十六章　样本协方差的对数行列式，为什么在快成方阵时更不稳定](26_wishart_log_determinant_cumulants_and_gaussian_limits.md)
27. [第二十七章　不用等矩阵变大，能否给总体对数行列式一条误差区间](27_log_covariance_determinant_pivot_and_asymmetric_bounds.md)
28. [第二十八章　把矩阵旋到随机正交基里，对角线为什么会一起变动](28_haar_diagonal_dirichlet_moments_and_orthogonal_trace_probes.md)
29. [第二十九章　随机对角元何时近似高斯，何时会记住一两个尖峰](29_haar_diagonal_clt_and_finite_eigenvalue_spikes.md)
30. [第三十章　删去一个随机方向，特征值怎样落进原来的间隙](30_haar_hyperplane_compression_and_vandermonde_density.md)
31. [第三十一章　一层层删去方向：交错谱三角形何时均匀](31_unitary_corners_interlacing_flags_and_gaussian_marginals.md)
32. [第三十二章　把两个谱随机配对，什么时候能积出一个行列式](32_unitary_orbital_integral_from_interlacing.md)
33. [第三十三章　当许多特征值相等，轨道积分的零分母怎样消掉](33_confluent_orbital_integrals_and_rank_one_edges.md)
34. [两块高斯矩阵取比值，特征值为什么落在球面系综里](34_gaussian_matrix_ratio_and_spherical_ensemble_kernel.md)
35. [把特征值放回球面：球帽计数的波动为什么更小](35_spherical_ensemble_caps_and_boundary_count_variance.md)
36. [第三十六章　两份复高斯散布作比值，为什么得到 Jacobi 谱](36_complex_jacobi_matrix_beta_and_projection_roots.md)
37. [第三十七章　Jacobi 谱一个区间里有几个根，两端的最近根又如何变化](37_jacobi_counting_determinants_and_joint_hard_edges.md)
38. [第三十八章　许多无关方向中，为什么也会找到一对很相似的方向](38_maximum_null_correlations_and_poisson_exceedances.md)
39. [第三十九章　维数和列数同时增长，最大相关在哪里发生相变](39_high_dimensional_correlation_extremes_and_phase_transitions.md)
40. [第四十章　独立方向的相关矩阵：体积与密度怎样逐列算出](40_spherical_correlation_matrix_density_and_gram_volume.md)
41. [第四十一章　把每列拉到同样长，谱会变多少](41_correlation_spectrum_under_column_normalization.md)
42. [第四十二章　矩形高斯阵的极端奇异值：两次比较，各管一端](42_gaussian_rectangular_singular_value_comparison.md)
43. [第四十三章　标准化后最外侧的特征值：谱边与条件数](43_sharp_correlation_spectral_edges_and_conditioning.md)
44. [第四十四章　逆协方差的一个方向：把其他列投影掉还剩什么](44_inverse_covariance_directional_pivots.md)
45. [第四十五章　逆迹的波动：离方阵只差几行时还会稳定吗](45_inverse_wishart_trace_fluctuations_and_small_gaps.md)
46. [第四十六章　GUE 的预解式：一个精确方程与一次虚部增益](46_gue_resolvent_loop_equation_and_ward_bound.md)
47. [第四十七章　从平滑谱到缩小区间：GUE 的介观计数](47_gue_mesoscopic_counts_from_resolvent.md)
48. [第四十八章　行列式核再压一次方差：能数到多短的区间](48_gue_determinantal_resolvent_and_near_microscopic_counts.md)
49. [第四十九章　半圆谱边的缩窗：从平方根密度数回特征值](49_gue_soft_edge_mesoscopic_counts.md)
50. [第五十章　把高斯矩阵压到三条线：哪些独立性仍在](50_gaussian_tridiagonal_reduction_and_interlacing.md)
51. [第五十一章　用特征值和首坐标作变量：一般 β 的 Hermite 系综](51_beta_hermite_tridiagonal_spectral_coordinates.md)
52. [第五十二章　矩形高斯阵的双对角化：一列和一行轮流消去](52_gaussian_bidiagonal_reduction_and_gram_matrices.md)
53. [第五十三章　把双对角自由度延伸到任意正参数：Laguerre 谱和最小点](53_beta_laguerre_bidiagonal_hard_edge.md)
54. [第五十四章　把三对角系数冻结，半圆律还在吗](54_beta_hermite_frozen_tridiagonal_semicircle.md)
55. [第五十五章　双对角 Gram 的整体谱：由局部反正弦分布拼成 MP 律](55_beta_laguerre_arcsine_mixture_mp_law.md)
56. [第五十六章　多项式谱迹的波动：从有限闭路到高斯极限](56_beta_hermite_polynomial_trace_gaussian_limits.md)
57. [第五十七章　换成 Chebyshev 多项式，谱迹波动为什么彼此独立](57_chebyshev_diagonalization_of_trace_fluctuations.md)
58. [第五十八章　只改一个条目，谱迹最多能跳多少](58_beta_hermite_lipschitz_trace_variance.md)
59. [第五十九章　不止多项式的谱迹：光滑检验函数与谱外对数行列式](59_beta_hermite_smooth_trace_clt_and_log_determinants.md)
60. [第六十章　当排斥参数随维数缩小，半圆律会变成什么](60_high_temperature_beta_hermite_moment_limit.md)
61. [第六十一章　同一个高温谱族的两端：半圆与正态](61_high_temperature_hermite_interpolation_and_moments.md)
62. [第六十二章　双对角 Gram 的高温极限：慢变的 Gamma 链](62_high_temperature_beta_laguerre_moment_limit.md)
63. [第六十三章　高温 Laguerre 从 MP 到零点：为什么均值并不随之消失](63_high_temperature_laguerre_ends_and_moment_escape.md)
64. [第六十四章　秩一增量后的全部谱点：从交错反推出方向权重](64_rank_one_addition_interlacing_jacobian.md)
65. [第六十五章　不断加入复高斯列：交错随机谱的多步转移](65_complex_rank_one_growth_gamma_transition.md)
66. [第六十六章　从重根初谱开始增长：差商怎样消去零分母](66_confluent_initial_spectrum_gamma_growth.md)
67. [第六十七章　非正交的谱核：多次添加如何得到有限秩相关函数](67_biorthogonal_kernel_for_complex_gram_growth.md)

68. [非正规矩阵的谱点有多敏感：复 Schur 条件下的重叠乘积](68_ginibre_eigenvector_overlap_schur_product.md)
69. [圆心处的非正规重叠：从径向 Gamma 到逆 Beta](69_ginibre_center_overlap_inverse_beta_law.md)

70. [在圆盘的任意位置观测重叠：行列式与 Poisson 缺口](70_ginibre_overlap_intensity_and_poisson_deficit.md)
71. [内区、圆周与外区的谱敏感性为何不同](71_ginibre_overlap_bulk_edge_exterior.md)

72. [从酉矩阵裁下一角：矩阵球与平面谱的幂权](72_haar_unitary_truncation_matrix_ball_density.md)
73. [截断酉矩阵的独立半径与非均匀极限圆盘](73_truncated_unitary_beta_radii_and_limiting_disk.md)

74. [相乘的高斯矩阵：循环 Schur 分解为何只排斥乘积谱](74_ginibre_products_cyclic_schur_jacobian.md)
75. [多张高斯阵的乘积谱：独立 Gamma 半径和幂律圆盘](75_ginibre_products_independent_gamma_radii.md)

76. [矩阵阶数固定、乘积越来越长：特征值的对数增长率](76_long_ginibre_products_eigenvalue_logarithmic_exponents.md)
77. [不跟踪特征向量的 Lyapunov 指数：用正交列的体积增长](77_long_ginibre_products_singular_lyapunov_exponents.md)

78. [确定矩阵加高斯扰动：如何控制最小奇异值](78_gaussian_perturbation_directional_inverse_small_ball.md)
79. [控制零附近的不只一个奇异值：对数行列式的可积性](79_gaussian_perturbation_intermediate_singular_log_integrability.md)

80. [Hermitization：怎样用实轴上的奇异值读回平面谱](80_hermitization_logarithmic_potential_and_resolvent.md)
81. [低秩改动会不会毁掉整片复谱：高斯平滑后的替换原理](81_gaussian_smoothed_low_rank_spectral_stability.md)

82. [逐个替换矩阵条目：正则化对数行列式的 Lindeberg 比较](82_regularized_logdet_lindeberg_entry_replacement.md)
83. [趋于零的高斯平滑也足以传递圆律吗](83_vanishing_gaussian_smoothing_circular_law.md)

84. [转置位置的相关性：椭圆高斯矩阵与平面 Hermite 多项式](84_elliptic_ginibre_schur_planar_hermite.md)
85. [把平面 Hermite 递推局部冻结：椭圆律的矩证明](85_elliptic_law_frozen_planar_recurrence.md)

86. [多张独立 GUE 如何共同取矩：带颜色 Wick 配对](86_independent_gue_colored_wick_joint_moments.md)
87. [独立高斯阵的渐近自由性：中心化交替块的配对消去](87_gue_asymptotic_freeness_centered_blocks.md)

88. [离开高斯之后，自由联合矩为何仍然存在](88_wigner_joint_moment_universality_colored_trees.md)
89. [确定背景叠加 GUE：变形半圆分布的 Pastur 方程](89_deformed_gue_pastur_equation.md)

90. [Pastur 方程的实轴边界：怎样找出变形谱的各段支撑](90_pastur_atomic_boundary_density_parametrization.md)
91. [双原子背景的谱带分离与合并：从平方根边到三次根尖点](91_pastur_two_point_band_merger_cusp.md)

92. [矩阵不同区域有不同方差：有限块 Dyson 自洽方程](92_finite_block_variance_profile_dyson_equation.md)
93. [二部块矩阵的零点原子与双侧谱：一个可精确解的 Dyson 方程](93_bipartite_dyson_equation_zero_atom.md)

94. [不交换的随机矩阵和：用高斯分部积分获得范数浓缩](94_matrix_gaussian_series_trace_moment_concentration.md)
95. [有界向量的样本协方差：为什么维数有时还要乘一个对数](95_bounded_covariance_symmetrization_coupon_threshold.md)

96. [从迹指数到矩阵 Bernstein 界：非交换和的标量方差预算](96_trace_exponential_scalar_variance_bernstein.md)
97. [半定矩阵的 Chernoff 控制：白化之后的相对协方差精度](97_matrix_chernoff_relative_covariance_concentration.md)

98. [Haar 酉矩阵的高阶矩：不变张量的 Gram 投影](98_haar_unitary_weingarten_gram_projection.md)
99. [随机旋转使两个确定矩阵族渐近自由](99_haar_conjugation_asymptotic_freeness.md)

100. [从不交叉分拆到自由累积量：为什么 R 变换是矩的另一种编码](100_free_cumulants_moment_series_r_transform.md)
101. [自由变量相加为何只需加 R 变换：混合累积量的消去](101_mixed_free_cumulants_additive_convolution.md)

102. [交替乘积的另一半分拆：Kreweras 补与自由乘积矩](102_kreweras_complement_free_product_moments.md)
103. [高斯矩阵乘积的奇异值：Fuss–Catalan 极限律](103_ginibre_singular_products_fuss_catalan_law.md)

104. [S 变换：用中心化预解式证明自由乘法公式](104_free_s_transform_centered_resolvent_identity.md)
105. [矩形 Wishart 的自由乘积：长宽比、零原子与硬边标度](105_rectangular_wishart_products_s_transform_zero_atoms.md)

106. [Wishart 自由乘积的右端点：鞍点、矩渐近与平方根边缘](106_wishart_product_right_edge_saddle_density.md)
107. [Wishart 自由乘积的硬边：零原子后面的连续谱与 Puiseux 幂](107_wishart_product_hard_edge_puiseux_zero_atom.md)

108. [两个随机子空间的夹角：自由投影与 Jacobi 整体谱](108_two_free_projections_wachter_jacobi_law.md)
109. [高维 Fisher 矩阵：由压缩 Jacobi 谱得到协方差比值律](109_fisher_ratio_matrices_global_spectral_law.md)

110. [随机压缩的一般规律：自由累积量缩放与薄压缩半圆律](110_free_compression_cumulants_thin_semicircle.md)
111. [自由压缩的预解式从属：唯一上半平面分支与原子存留](111_free_compression_resolvent_subordination_atoms.md)

112. [一般总体协方差的样本谱：伴随矩阵与 Silverstein 方程](112_general_population_sample_covariance_companion_equation.md)
113. [原子总体的样本谱支撑：实参数间隙、平方根边与三次根尖点](113_population_covariance_atomic_support_edges_cusp.md)

114. [离开高斯总体样本：用逐列替换比较负轴预解式](114_population_covariance_nongaussian_column_universality.md)
115. [总体方向的加权预解式：确定性等价与谱带内的方向份额](115_population_weighted_resolvents_deterministic_equivalent.md)

116. [高维岭回归的预测风险：从总体加权谱到最优正则参数](116_high_dimensional_ridge_prediction_weighted_spectral_risk.md)
117. [趋零正则化的预测风险：一般总体谱的双下降与临界标度](117_ridgeless_double_descent_population_critical_scaling.md)

118. [协方差谱收缩：从有限维旋转等变 oracle 到非线性谱校正](118_covariance_nonlinear_shrinkage_weighted_spectral_oracle.md)
119. [精度矩阵的谱校正与零样本根：为什么不能先收缩再简单求逆](119_precision_shrinkage_zero_modes_inverse_mismatch.md)

120. [行与列都有总体结构：可分离协方差的自由乘积矩](120_separable_covariance_two_sided_free_product_moments.md)
121. [独立加权样本的双标量预解式：唯一正解与两侧秩瓶颈](121_weighted_sample_covariance_coupled_resolvents_zero_mass.md)

122. [可分离协方差的对数行列式：从双标量方程得到驻点公式](122_weighted_covariance_logdet_stationary_scalar_transform.md)
123. [双端协方差在小正则参数下的对数体积：秩斜率、常数项与临界修正](123_separable_logdet_high_snr_constants_critical_correction.md)

124. [Haar 酉矩阵的特征角：Weyl 体积与 Fourier 迹方差](124_haar_unitary_eigenangle_weyl_fourier_covariance.md)
125. [酉矩阵幂迹的高斯极限：Schur 正交性与稳定联合矩](125_cue_schur_stable_trace_moments_linear_statistics_clt.md)

126. [Haar 酉阵的特征多项式：秩一递推与独立对数因子](126_haar_characteristic_polynomial_independent_rank_one_factors.md)
127. [CUE 特征多项式的 Mellin 矩：Gamma 乘积与精确幂阶增长](127_cue_characteristic_polynomial_mellin_moments_growth.md)

128. [单位圆内的对数特征多项式：随机解析函数与高斯场](128_haar_log_characteristic_analytic_gaussian_field.md)
129. [靠近单位圆的多点对数场：稳定矩截断与角度碰撞尺度](129_cue_log_characteristic_mesoscopic_joint_clt.md)

130. [Toeplitz 行列式与 CUE：从 Schur 基得到有限维指数矩界](130_cue_toeplitz_determinants_finite_szego_bound.md)
131. [强 Szegő 极限：从有限三角多项式延伸到平方可和的半阶边界](131_strong_szego_limit_h_half_fisher_hartwig_boundary.md)

132. [实谱系综的特征多项式积：扩充 Vandermonde 行列式](132_orthogonal_polynomial_ensemble_characteristic_products.md)
133. [改变谱权与固定谱点：Christoffel 变换及投影核降秩](133_christoffel_weight_transform_palm_kernel.md)

134. [行列式点系综的乘法倾斜：空区间条件下的投影核](134_determinantal_ensemble_multiplicative_tilt_void_condition.md)
135. [限制窗口内完整位置分布：Janossy 密度与条件计数的谱混合](135_janossy_densities_and_conditional_spectral_mixtures.md)

136. [圆谱的微观正弦核极限：从有限投影到空区间行列式](136_cue_microscopic_sine_kernel_gap_limits.md)
137. [从空区间到相邻间距：平稳谱的导数公式与二次排斥](137_stationary_gap_derivatives_spacing_repulsion.md)

138. [CUE 的极小谱间距：稀少近点对的 Gram 估计](138_cue_rare_close_pair_gram_estimates.md)
139. [最小 CUE 间距的 Poisson 极限与稀有标记计数](139_cue_smallest_gaps_poisson_marked_limit.md)

140. [Haar 酉阵整数幂的谱：独立 CUE 小块的精确分解](140_haar_unitary_power_spectrum_independent_blocks.md)
141. [酉阵幂谱的局部极限：正弦谱叠加到 Poisson 计数](141_cue_power_spectra_local_poisson_crossover.md)

142. [Haar 特殊正交矩阵的特征角：实旋转平面与三角投影核](142_haar_special_orthogonal_angles_weyl_trigonometric_kernels.md)
143. [Haar 特殊正交谱的微观端点：反射正弦核与两端独立极限](143_haar_so_microscopic_reflected_sine_edges.md)

144. [紧辛群与负行列式正交分量：相同的随机正角谱](144_haar_symplectic_negative_orthogonal_angle_laws.md)
145. [经典紧群的特征多项式：Chebyshev 平均与特殊实点的精确矩](145_classical_compact_group_characteristic_polynomial_moments.md)

146. [Jacobi 系综的精确归一化：Rodrigues 多项式与 Selberg 乘积](146_jacobi_selberg_normalization_rodrigues_moments.md)
147. [经典紧群的双端点 Mellin 矩：精确负矩边界、增长常数与对数高斯极限](147_classical_compact_group_endpoint_mellin_growth.md)

148. [Jacobi 硬边缘的 Bessel 核：从多项式级数到正交和式](148_jacobi_mehler_heine_bessel_hard_edge_kernel.md)
149. [Jacobi 两个硬边缘：Bessel 空区间分布与渐近独立](149_jacobi_bessel_hard_edge_counts_two_end_limits.md)

150. [Laguerre 硬边缘与 Wishart 最小特征值：同一个 Bessel 核](150_laguerre_hard_edge_bessel_kernel_wishart_scaling.md)
151. [整数 Laguerre 参数的最小根：有限 Laguerre 行列式与修正 Bessel 公式](151_integer_laguerre_smallest_root_modified_bessel_determinant.md)

152. [长 Ginibre 乘积的奇异值联合高斯极限：由 Haar 旗标消除方向误差](152_long_ginibre_singular_value_joint_clt_haar_flags.md)
153. [长 Ginibre 乘积的指数矩与大偏差：Haar 方向误差的精确负矩](153_long_ginibre_singular_volume_log_mgf_large_deviations.md)

154. [截断 Haar 矩阵的 QR 体积：独立 Beta 增量与乘积指数](154_truncated_haar_qr_beta_diagonal_and_product_exponents.md)
155. [非平稳截断 Haar 乘积：时变漂移、高斯波动与固定参数大偏差](155_nonstationary_truncated_haar_product_fluctuations_and_deviations.md)

156. [截断 Haar 矩阵的矩阵球密度与非正规特征值联合律](156_truncated_haar_matrix_ball_schur_eigenvalue_density.md)
157. [截断 Haar 谱的独立 Beta 半径及宏观圆盘极限](157_truncated_haar_beta_radii_macroscopic_circular_limits.md)

158. [Beta 半径的统一中等偏差：从密度展开到相对尾概率](158_beta_uniform_moderate_deviation_tail_estimates.md)
159. [截断 Haar 最大模的 Gumbel 波动：独立半径的非同分布极值](159_truncated_haar_spectral_radius_gumbel_limit.md)
160. [截断 Haar 盘内核的 Möbius 协变与微观 Ginibre 极限](160_truncated_haar_bulk_kernel_mobius_covariance.md)
161. [截断 Haar 内区局部计数、空洞与远隔窗口的独立极限](161_truncated_haar_bulk_local_statistics_separation.md)
162. [截断 Haar 谱边的复 Beta 尾与 Ginibre 边缘核](162_truncated_haar_edge_kernel_complex_beta_limit.md)
163. [截断 Haar 谱圆周的外侧点数、临界环带与高斯波动](163_truncated_haar_edge_exterior_count_fluctuations.md)
164. [Dyson 矩阵布朗运动：从特征值微分到不碰撞](164_dyson_brownian_eigenvalue_sde_noncollision.md)
165. [不碰撞布朗运动的转移行列式与 GUE 平衡](165_dyson_doob_transform_heat_kernel_ou_equilibrium.md)
166. [一般 β 的束缚 Dyson 过程：可逆平衡与同步耦合收缩](166_dyson_ou_general_beta_reversibility_contraction.md)
167. [Dyson 谱流的经验矩闭合层级与动态半圆律](167_dyson_empirical_moment_hierarchy_semicircle_flow.md)
168. [Dyson 谱流的复特征线：不要求初始高阶矩的极限](168_dyson_resolvent_characteristics_weak_initial_data.md)
169. [Dyson 宏观谱半群、Wasserstein 收缩及半圆平衡](169_dyson_hydrodynamic_semigroup_wasserstein_equilibrium.md)
170. [平衡 Dyson OU 半群的 Hermite 行列式基与精确谱隙](170_dyson_ou_hermite_slater_spectral_gap.md)
171. [平衡 Dyson OU 的两时刻线性谱统计：占据模式与跃迁协方差](171_stationary_dyson_ou_two_time_hermite_covariance.md)
172. [平衡 Dyson 谱统计的 Chebyshev 协方差模与极限](172_stationary_dyson_chebyshev_covariance_modes.md)
173. [平衡 Dyson 多项式波动的联合 Gaussian 过程极限](173_stationary_dyson_polynomial_fluctuation_gaussian_process.md)
174. [一般 β 平衡谱的 Poincaré 界与首阶均值偏差](174_general_beta_dyson_poincare_stationary_mean_bias.md)
175. [一般 β Dyson 平衡动态波动：Chebyshev 模式与非零中心修正](175_general_beta_dyson_dynamic_chebyshev_gaussian_limit.md)
176. [可逆 Dyson 谱流的正反时间鞅与整段路径最大界](176_reversible_dyson_forward_backward_martingale_maximal_bound.md)
177. [平衡 Dyson 光滑谱统计的动态 Gaussian 极限](177_smooth_dyson_dynamic_gaussian_limit_derivative_approximation.md)
178. [平衡 Dyson 的复 resolvent 波动：Gaussian 解析场与时间协方差](178_dyson_dynamic_resolvent_gaussian_analytic_field.md)
179. [平衡 Dyson 对数行列式的动态对数相关场](179_dyson_dynamic_log_determinant_log_correlated_field.md)
180. [无限正则树的邻接谱：Kesten–McKay 律及局部树极限](180_regular_tree_kesten_mckay_adjacency_resolvent.md)
181. [随机正则图的半边配对、简单性与谱律](181_random_regular_configuration_simplicity_spectral_limit.md)
182. [固定平均度 Erdős–Rényi 邻接谱：Poisson 树与确定矩](182_sparse_erdos_renyi_poisson_tree_spectral_moments.md)
183. [Poisson 树的灭绝概率、有限分量谱混合与原子](183_poisson_tree_extinction_component_spectral_atoms.md)
184. [Poisson 树的几乎必然根谱测度与随机腔方程](184_poisson_tree_almost_sure_spectral_measure_cavity_law.md)
185. [Poisson 树大平均度的根 resolvent 波动与首阶偏差](185_poisson_tree_high_degree_resolvent_fluctuations_bias.md)
186. [稀疏图最大度与谱范数发散：稠密子图排除和边定向](186_sparse_erdos_renyi_max_degree_spectral_norm_orientation.md)
187. [稀疏随机图的局部弱收敛与高连接顶点剪除](187_sparse_erdos_renyi_local_weak_degree_pruning_spectral_approximation.md)
188. [Erdős–Rényi 邻接矩阵的稀密统一半圆律：发散方差尺度](188_erdos_renyi_diverging_variance_semicircle_triangular_array.md)
189. [平均度缓慢增长时半圆支撑的失效与匹配分组 Bernstein 界](189_erdos_renyi_slow_degree_growth_spectral_edge_failure.md)
190. [非回溯矩阵与有限图的 Ihara–Bass 行列式公式](190_nonbacktracking_matrix_ihara_bass_determinant.md)
191. [正则图非回溯谱的二次对应与复圆周结构](191_regular_graph_nonbacktracking_spectral_correspondence.md)
192. [随机正则图有限长度环计数的联合 Poisson 极限](192_random_regular_short_cycles_joint_poisson.md)
193. [固定度随机正则图的非回溯迹与非 Gaussian 谱涨落](193_random_regular_nonbacktracking_trace_poisson_fluctuations.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

前面建立 Wigner 半圆律的矩法与确定性秩一外点；第四、五章转向样本协方差的二部闭路、Marchenko–Pastur 整体谱律及零点质量。第六章从 Stieltjes 变换恢复区间质量并量化有限秩变化，第七章在统一第四矩条件下从 Schur 补直接得到固定虚部的半圆变换估计。整体谱与极端特征值、边缘波动仍是不同的问题。

第八章从 GOE 的高斯比较与集中得到极端特征值的半圆谱边；第九章精确计算两个低阶谱迹，证明一般 Lipschitz 谱平均的集中。更细的谱边涨落和一般谱统计的中心极限定理不在这两章的结论内。

第十、十一章改用复 Hermitian 的 GUE，由谱坐标的 Jacobian 求精确有限维密度，再用 Hermite 投影核计算相关、计数和谱方差。

第十二章给有限投影的独立 Bernoulli 计数表示和方差发散判据；第十三章用圆上的正交模式严格算出正弦核计数的对数方差及高斯极限。固定窗口、随尺度增长的计数和最大特征值的波动仍须分别讨论。

第十四章用 GOE 正交不变性和球面加权平均验证第三章的确定性外点前提；第十五章补全临界与亚临界方向重叠，把有限阶顶点灵敏度接到单方向 Frobenius 重建。固定参数的极限不等于临界尺度的波动结论。

第十六、十七章转向高斯样本协方差中的总体秩一尖峰：从矩阵乘积换序与 Marchenko–Pastur 变换证明谱顶阈值，再换回样本坐标，定量比较顶端特征向量和总体方向。两个极限均适用于固定正尖峰，不是临界尺度的涨落定理。

第十八章从单特征值扰动微分提取实对称与 Hermitian 矩阵扩散的逆间距漂移，核对噪声归一及联合平稳谱。第十九章用对数 Vandermonde 障碍证明非碰撞，并计算两粒子间距的径向扩散、近零幂次和精确平稳律。

第二十章用酉 Schur 体积和复单项式正交推导 Ginibre 的精确谱密度，并给高斯圆律的样本概率收敛。第二十一章用独立 Gamma 的径向表示求边缘密度、外侧点数的平方根均值与四次根波动，再比较最大半径的两种尺度。

第二十二章用复 Gaussian 配对精确算出迹幂的混合矩，并从循环配对推出联合独立的高斯极限；第二十三章把光滑径向统计化成独立 Gamma 三角阵，确定常数量级的方差与中心修正。

第二十六章由独立对数Gamma和求Wishart对数行列式精确累积量和两种维数制度的正态极限。第二十七章构造总体对数行列式的有限样本枢轴及不对称指数界，并校正减去样本均值的行自由度。

第二十八章从归一化 Gamma 权重推出实与复 Haar 对角元的方差、负协方差及正交迹估计。第二十九章建立无主导特征值下的单列中心极限定理，并给有限尖峰留下 Gamma 成分的极限。

第三十章用余子式、单纯形与 Vandermonde 换元求随机超平面压缩的交错谱密度；第三十一章把相邻各级相乘，求整旗交错多面体的体积，并独立导出高斯角子矩阵边缘。

第三十二章由酉压缩的交错密度逐级积分推导 HCIZ 行列式。第三十三章用导数行处理重复谱，给出秩一二次型的指数矩、两层谱 Beta 律和顶端重数带来的幂次变化。

第三十四章对高斯矩阵比逐列消元，导出球面系综的平方 Vandermonde 密度及多项式投影核。第三十五章用立体投影刻画排斥，从 Beta 径向变量求球帽计数、空帽概率及固定面积下的平方根方差量级。

第三十六章从双复 Wishart 和随机子空间投影得到复 Jacobi 密度及行列式独立 Beta 乘积。第三十七章推导精确谱计数矩行列式，并在均匀端权下给出双边距的联合分布和独立极限。

第三十八章用独立球面方向的森林条件独立与固定阶图计数，证明最大绝对相关的稀少超阈 Poisson 极限，并推出固定维数的 Weibull 标尺。第三十九章由精确尾积分误差界统一导出次指数、指数和超指数列数增长下的相变与涨落，区分对数变换与二次近似的条件。

第四十章逐列求实球面 Gram 矩阵的独立 Beta 体积分解与联合相关密度。第四十一章用逐特征值比较与球面网区分列长度的集中、算子范数的收缩和整体相关谱律。

第四十二章通过两类高斯比较得到矩形高斯阵最外侧奇异值的非渐近期望及概率界；第四十三章把这些界与整体谱律合用，证明样本相关矩阵的精确谱边，并区分普通条件数与正谱条件数。

第四十四章从回归残差得到固定方向的逆协方差枢轴、矩门槛和精确偏差校正。第四十五章由两个残差共享的角度计算逆迹方差，区分比例缺口、增长缺口和固定缺口，说明可逆性并不保证逆谱统计稳定。

第四十六章由 Hermitian 高斯坐标分部积分导出 GUE 精确回路方程，并以 Ward 恒等式和高斯 Poincaré 控制中心化误差。第四十七章将虚部因子用于选根与缩窗去平滑，证明宽于 $n^{-2/3}$ 的介观区间计数。

第四十八章将 Hermite 投影核的复方差界代入回路方程，把体内缩窗推进到任意发散数量的平均间距。第四十九章用软边平方根衰减改进局部期望和去平滑估计，得到 $n\ell^{3/2}$ 归一化下的真实边缘计数。

第五十章以条件不变性证明 GOE/GUE 独立三对角表示，并用特征多项式递推得到严格交错。第五十一章构造 Jacobi 谱权重坐标，经由矩映射求两个 Jacobian，导出一般正参数的 Hermite 特征值密度与独立 Dirichlet 权重。

第五十二章以条件高斯不变性将实、复矩形阵谱化为独立双对角变量。第五十三章经 Cholesky 与谱权重 Jacobian 构造一般正参数的 Laguerre 系综，并求出零端幂权消失时最小点与平移谱的精确独立分解。

第五十四章使用卡方集中与慢变三对角闭路，得到一般正参数 Hermite 模型的半圆律和谱边。第五十五章冻结 Laguerre 双对角因子，以局部反正弦混合的柯西变换识别 MP 律，并将两个确定谱边转移给随机矩阵。

第五十六章将一般参数 Hermite 的多项式迹波动化成局部一次项，对精确中心化的统计证明联合高斯极限。第五十七章用两权正交多项式对角化协方差，得到独立的 Chebyshev 模态和方差公式。

第五十八章用秩一谱位移和独立坐标重抽样建立 Lipschitz 谱迹的统一方差界。第五十九章经导数逼近延续到连续可微检验函数，并给出谱外对数行列式的显式高斯协方差与中心化边界。

第六十章在 Hermite 高温尺度下用局部随机闭路、第四中心矩和指数矩确定唯一的极限谱律。第六十一章精确给出第二、第四矩，并由全部路径矩证明其两个端点分别为半圆与缩放后的标准正态。

第六十二章在 Laguerre 高温尺度下保留共享 Gamma 变量，证明慢变路径矩决定几乎必然的极限谱。第六十三章给出其前三阶矩、无界支撑、大参数 MP 极限，以及小参数下弱收敛到零点但一阶矩逃逸的分数矩证明。

第六十四章用特征多项式残数建立秩一正增量的交错双射和精确 Jacobian，并给固定强度、新谱的 Dirichlet 条件密度。第六十五章随机化强度，通过阶梯行列式与一维卷积，证明独立复高斯列连续添加的多步转移核和条件均匀中间谱。

第六十六章在核光滑性所需的步数条件下，用组内差商处理重根初谱，得到合流密度并恢复单组 Laguerre。第六十七章由矩配对构造双正交投影核，证明所有相关函数和有限计数生成行列式，并区分幂等与自伴。

第六十八章用简单特征值扰动导数定义重叠，再沿复 Schur 的独立列得到条件乘积。第六十九章在圆心条件谱中将剩余径向 Gamma 形状与指数因子配对，得到逆 Beta 精确律、二阶矩发散和逆 Gamma 极限。

第七十章通过重叠权的一点强度、三对角矩与精确行列式递推，得到条件 Poisson 缺口均值并求均匀标签的总体均值。第七十一章从内区大数律、软边正态积分与圆外几何缺口得到三个严格的固定尺度条件均值极限。

第七十二章从高斯列极分解推导全维截断 Haar 酉矩阵的矩阵球密度，并用 Schur 补逐列积分得到圆盘幂权谱密度。第七十三章求独立 Beta 半径表示和比例截断的非均匀极限圆盘，以二项尾排除固定距离的最大模离群点。

第七十四章构造循环 Schur 旗标并计算联合下三角 Jacobian，导出复 Ginibre 乘积谱及标量乘积基准测度。第七十五章由独立 Gamma 乘积半径、有限阶矩与正交核方差证明固定因子数的幂律圆盘谱和最大模极限。

第七十六章研究固定阶数的长复高斯乘积，通过独立 Gamma 对数、可求和尾界与排序联合中心极限求特征值模的指数。第七十七章用每步正交列体积的独立律、坐标外幂范数比较求全部奇异 Lyapunov 指数，并区分固定子空间高斯波动及各奇异值的联合波动问题。

第七十八章由固定右端线性方程的高斯投影小球与独立随机测试方向得到统一最小奇异值和逆分数矩界。第七十九章以矩形行距离负矩、删行交错控制中间小奇异值，导出期待计数与零端对数可积性以及对数行列式收敛判据。

第八十章建立平面对数势的分布 Laplace 反演、奇异值 Hermitization 块及正则化势预解式积分。第八十一章从非正规低秩反例出发，以奇异值秩比较、统一高斯对数尾及对数势反演证明共同高斯平滑下的低秩谱替换原理。

第八十二章通过 Hermitization 的秩二单条目方向导数、二维矩匹配 Taylor 替换及重抽样方差界控制正则化势。第八十三章用小奇异值期待计数积分定量消除正则化，证明固定或缓慢趋零的独立高斯平滑圆律，并明确未平滑与更快下降强度的结论边界。

第八十四章由两个 GUE 构造椭圆 Ginibre，计算 Schur 联合谱和各向异性平面 Hermite 正交核与乘法递推。第八十五章冻结递推并利用混合矩、投影核方差和紧支撑矩判别，完整证明固定参数高斯椭圆律。

第八十六章由带颜色 Wick 指标循环数证明独立 GUE 的全部联合非交换矩及可求和的方差界。第八十七章从内部封闭块与中心化容斥消去证明渐近自由性，构造极限迹状态并计算非交换次序的量化差异。

第八十八章用带色闭路树、指标等价模式与共享边的双闭路方差计数，将 GUE 的联合自由半圆矩推广至统一矩条件下的独立实 Wigner 族。第八十九章由高斯分部积分和秩重抽样方差直接推出变形 GUE 的 Pastur 自洽方程、上半平面唯一解及经验谱弱收敛。

第九十章对有限原子背景构造 Pastur 方程的连续辅助高度、严格递增谱坐标与实轴连续密度参数式。第九十一章计算对称双原子的谱带分离阈值及端点，给出非退化平方根边缘和临界三次根密度尖点的证明。

第九十二章由有限组方差高斯阵的局部谱投影测度、行组重抽样和加权最大值唯一性证明向量 Dyson 方程及整体极限。第九十三章显式求解二部方差结构的双侧连续谱与大小组局部零原子，核对奇异值及坐标组零模式。

第九十四章由高斯分部积分、交错迹项及矩阵平方和导出 Gaussian/Rademacher 矩阵和的迹矩与算子范数浓缩。第九十五章对有界向量协方差作独立副本对称化、自洽期待误差估计，并以坐标集齐证明一般各向同性有界样本的对数可逆门槛。

第九十六章通过 Golden–Thompson 迹指数累积和单项指数上界证明标量方差预算的矩阵 Bernstein 型浓缩。第九十七章以正谱指数弦线给出标量期待矩阵 Chernoff、白化相对协方差精度及其对逆二次型和对数行列式的传递。

第九十八章从酉张量交换子与 Haar 正交投影推导 Weingarten Gram 逆及全部平衡条目矩。第九十九章估计固定阶 Gram 逆，展开酉共轭循环迹，借中心化消去单点循环证明确定矩阵族的几乎必然渐近自由性。

第一百章从不交叉分拆首块递推定义自由累积量、矩级数和解析 R 变换，识别半圆与 MP。第一百零一章证明相邻乘积累积量公式及自由性与混合累积量消失的等价，导出加法自由卷积 R 变换相加以及 Pastur 关系。

第一百零二章由圆盘区域构造 Kreweras 补的块数与双射，推导自由乘积矩和单位 MP 因子的特殊递推。第一百零三章以条件 Haar 自由性严格控制独立 Ginibre 乘积 Gram，推导 Fuss–Catalan 矩、整体谱右端及零端无原子性质。

第一百零四章由中心化形式预解式恒等式证明 S 变换的自由乘法公式。第一百零五章建立不同长宽比的独立矩形 Wishart 自由乘积的矩公式，严格求出最大零原子规则、严格高矩形支撑下界与临界长宽比控制的负轴硬边标度。

第一百零六章以唯一正鞍点及精确 Bernoulli 系数倾斜证明多参数 Wishart 乘积的右端、精确矩渐近及平方根密度。第一百零七章反演负轴代数关系的零端重数，区分孤立零原子与连续谱的 Puiseux 幂发散，并求正谱逆矩门槛。

第一百零八章由 Haar 自由投影及 S 变换得到 Jacobi 整体谱的连续密度、零一原子和压缩归一化。第一百零九章将压缩 Jacobi 谱严格推前为矩形协方差 Fisher 比值律，计算两端、零原子、均值方差和参数边界。

第一百一十章由自由投影的 Kreweras 补确定一般 Hermitian 谱的压缩累积量、比例半群和薄压缩半圆极限。第一百一十一章从 R 变换推广到全上半平面预解式从属式，严格证明解唯一以及原子质量的存留阈值。

第一百一十二章由一般确定总体与白 Wishart 自由乘积获得伴随累积量、Silverstein 上半平面自洽与唯一性、秩亏损零点质量。第一百一十三章通过有理实参数严格判定有限原子总体的正轴谱空隙，证明常规平方根谱边、退化三阶导数的符号及三次根尖点，并显式构造双原子临界谱。

第一百一十四章用四阶二次型集中、逐列负轴预解式替换和秩一有界差异严格建立非高斯总体样本整体谱普适性。第一百一十五章获得有界测试矩阵的归一化迹确定性等价，识别总体权重谱测度和连续谱带内的方向平均份额。

第一百一十六章由有限条件风险、总体加权谱与伴随导数精确推导高维岭预测风险及各向同性随机参数下的最优正则参数。第一百一十七章在非退化总体谱下建立趋零正则化的非临界两侧公式、临界硬边标度与白总体双下降曲线，严格区分极限次序。

第一百一十八章由有限维 Frobenius oracle 及总体加权谱导数构建协方差非线性谱收缩极限和最优风险。第一百一十九章给出精度矩阵的独立谱校正、协方差与精度倒数的不等价，以及总体退化和样本不足两种零方向的精确校正。

第一百二十章通过交换两侧 Gram 和自由乘积建立双端可分离总体协方差的矩规律、S 变换及投影降维。第一百二十一章对一般独立加权列推导双标量确定性等价、正解唯一性及两侧总体的精确零原子瓶颈，并证明对应整体谱的非高斯普适性。

第一百二十二章以实际一阶矩浓缩控制对数尾部，证明双标量驻点形式的可分离谱对数行列式极限与一阶导数。第一百二十三章计算小正则参数的有效秩斜率、双侧正总体的对数矩精确常数以及临界平方根修正，并区分整体谱积分与有限矩阵伪行列式极限。

第一百二十四章从 Haar 双不变度量证明 CUE 特征角的 Weyl 密度、圆形 Fourier 投影核与幂迹精确协方差。第一百二十五章由 Schur 正交和 Cauchy 双变量恒等式证明稳定幂迹联合矩、固定阶独立复高斯极限和圆周 H^{1/2} 线性统计 CLT。

第一百二十六章由 Haar 第一列的秩一酉递推得到单点特征多项式独立复球面因子及中心化对数 CLT 和精确方差。第一百二十七章以角度 Fourier、Beta 积分与解析延拓求精确 Mellin Gamma 乘积、负矩阈值，推导固定矩的幂阶常数、经典累积量及对数尾部上界。

第一百二十八章以幂迹级数和稳定联合极限证明 Haar 对数特征多项式在圆盘内的随机解析场局部一致分布收敛、协方差及径向方差尺度。第一百二十九章通过增长频率截断和稳定精确矩，建立径向、角度移动观测点的联合对数高斯极限及碰撞尺度相关系数。

第一百三十章证明 Heine–Szegő Toeplitz 行列式恒等式及 Schur 降维特化，从稳定矩建立三角多项式有限维指数矩上界、单调性与极限。第一百三十一章以统一可积性和圆谱 CLT 严格建立实 H^{1/2} 强 Szegő 极限，附统一尾界、特征多项式正则符号和边界 Fisher–Hartwig 型例。

第一百三十二章以扩充 Vandermonde 行列式证明固定权正交多项式系综的多点特征多项式乘积、重合点导数公式、两点协方差精确核。第一百三十三章由点值约束和等距乘法推导平方 Christoffel 权的投影核 Schur 补，给出固定谱点约化条件分布、归一化比和强度降秩。

第一百三十四章从有限 Gram 行列式得到投影行列式系综的非负乘法权、空区间条件核、补集强度补偿与计数指数倾斜。第一百三十五章证明窗口恰有固定点数的位置 Janossy 行列式及包含零一特征值的独立谱子集混合，明确条件计数后的各投影权重。

第一百三十六章通过圆谱 Fourier 核的局部一致极限与各阶 Gram 支配，建立正弦核空隙 Fredholm 级数、计数生成函数及局部方差。第一百三十七章以平稳谱长度加权和两个边界导数级数严格证明单位平均间距的极限密度、均值和二次小间距排斥。

第一百三十八章以有限圆谱近点对精确均值、周期 Fourier 导数衰减、归一化 Gram 差商、生成树共享端点界建立极小间距所需的所有统一估计。第一百三十九章严格求全部及混合阶乘矩，证明极小间距 Poisson 极限、最小及第二小间距统计、尺寸位置标记窗口的独立计数。

第一百四十章由 Toeplitz 模剩余类分块证明 Haar 酉阵整数幂谱的独立 Rains 分解、线性统计方差及增长基础频率的联合幂迹 CLT。第一百四十一章证明固定幂次数的稀释正弦谱叠加、增长幂次的局部独立 Poisson 计数及典型相邻间距的指数极限。

第一百四十二章由实旋转平面伴随混合 Jacobian 推导 Haar SO 偶奇维的正角谱 Weyl 密度及余弦/半整数正弦核。第一百四十三章证明内部普通正弦核和端点反射正弦核、短端窗口线性/立方概率阶、端点计数及双端渐近独立。

第一百四十四章从四元数辛群与负正交分量的伴随 Jacobian 证明相同随机正角谱、整数正弦核与双端相减反射。第一百四十五章将各紧群的随机共轭谱变为 Chebyshev 正交系综，证明四类平均特征多项式、特殊实点与固定零导数的精确一二阶及混合矩。

第一百四十六章由 Rodrigues 首一化、范数 Beta 积分与 Gamma 消去严格证明 Jacobi 二次 Vandermonde 配分 Selberg 乘积和双端实负矩的精确边界。第一百四十七章将经典紧群去根特征因子映射为 Jacobi 双端点，给出 Mellin 精确矩、收敛级数首常数和两个对数端点联合独立高斯极限。

第一百四十八章由 Jacobi 多项式的对称微分算子、有限超几何级数及全频段 Mehler–Heine 界，严格求固定参数硬边缘的 Bessel 核加权一致极限。第一百四十九章用可积对角支配和跨端 Christoffel–Darboux 衰减证明 Bessel 空区间、短距概率、两端联合计数及极端根独立极限。

第一百五十章以 Laguerre 级数及全频统一界证明与 Jacobi 同一 Bessel 硬边核，厘清复 Wishart 三种最小特征值归一尺度。第一百五十一章以平移谱、合流行列式和 Laguerre 列差得固定整数参数最小根有限精确式与修正 Bessel Toeplitz 行列式极限。

第一百五十二章补足第七十七章仅证明 Lyapunov 指数的波动边界：全 QR 旗标独立 Gamma 增量及 Haar 重合量统一紧界导出真实奇异值联合独立高斯极限。第一百五十三章证明重合负矩精确阈值、独立方向比较给最大外幂体积对数指数矩增长，并严谨确定可达斜率上的两尾与局部大偏差率。

第一百五十四章由截断 Haar 列的条件复球面投影证明 QR 对角平方独立 Beta，导出长乘积实际奇异指数、联合高斯及条件数。第一百五十五章严格处理任意时变截断参数的累积中心/方差与实际奇异波动、扩大环境时的修正漂移和固定截断参数的大偏差。

第一百五十六章对足够深的 Haar 截断证明条件列球密度的行列式望远镜消去、矩阵球密度、Schur 自由列积分与复谱盘内核。第一百五十七章证明独立 Beta 半径、有限环境比值宏观非均匀圆盘密度与最外根界，以及极深截断放大后的圆律。

第一百五十八章用 Stirling 局部密度与对数凹远尾控制一致证明同阶 Beta 参数的相对中等偏差。第一百五十九章由最高形状尾部窗口、Gaussian算术尾和及Poisson超阈计数证明截断Haar精确中心下的Gumbel谱半径极限及第二极值。

第一百六十章以负二项核尾部指数小估计、Möbius 自同构与面积相位换元严格证明非均匀谱盘内的局部 Ginibre 核。第一百六十一章从全阶相关密度的支配级数得到局部计数、圆盘空洞概率和面积刚性周长方差，证明固定宏观分离窗口的联合独立极限。

第一百六十二章由有限核截断因子的精确多项式微分及解析 Beta 密度紧集一致估计证明谱边复 Gaussian 尾核，并区分边缘强度与二阶排斥。第一百六十三章用独立 Beta 半径的形状窗口统一近似、远形状尾和和三角阵中心极限定理严格证明边缘外侧点数及临界环带的联合波动。

第一百六十四章从简单谱的二阶微分及各向同性矩阵噪声推导 Dyson 方程，由平方半径和对数 Vandermonde 的障碍函数证明 $\beta\ge1$ 全局不碰撞。第一百六十五章以杀死布朗热核的反对称反射、调和 Vandermonde 的 Doob 变换得到复 Hermitian 谱转移核，再用束缚时间变换与矩阵 OU 证明 GUE 详细平衡和收敛。

第一百六十六章严格用杀死区域内的局部 Girsanov 路径权重及布朗桥反转，证明一般 Gaussian β 平衡可逆，再用同步耦合逐对消去建立指数收缩与唯一平衡。第一百六十七章推导有限谱经验矩精确层级和协变差，用一致高阶矩界及鞅消失证明确定性矩流及近零初值的动态半圆律。

第一百六十八章从有限粒子的精确复 resolvent 随机式、上半平面不动点唯一性和确定性特征线估计得到任意弱初值的概率谱极限与复 Burgers 方程。第一百六十九章证明宏观谱半群和缩放规律，将同步粒子耦合经分位函数逼近及弱极限传为 Wasserstein 收缩，得到半圆律唯一平衡及最优指数速度。

第一百七十章从一维 Hermite 生成函数和反对称张量投影构造完整行列式正交基，精确对角化复 Hermitian 束缚 Dyson 半群并得谱隙及 Poincaré 不等式。第一百七十一章用线性统计的单列跃迁展开精确求任意时间差协方差、迹与平方迹、多项式有限指数衰减及三次模式的低阶抵消。

第一百七十二章从固定宽度 Hermite 截断边界的递推路径精确得到 Laurent 系数时间协方差、Chebyshev 模式及固定多项式一致矩界。第一百七十三章以平衡中心迹随机方程、非线性余项消失及含初值过滤的鞅极限构造联合 Gaussian 线性扩散，由唯一平衡和四阶矩控制严格传递全部两时刻协方差。

第一百七十四章从同步谱流的梯度收缩及平衡鞅能量建立一般 Gaussian β 的最优归一 Poincaré 界、中心四阶矩，并精确推导首阶半圆均值偏差系数及反正弦表达。第一百七十五章利用一般 β 精确中心随机方程的有限尺寸修正、初值相关鞅极限和稳定 Gaussian 平衡，给出独立 Chebyshev OU 模式、β 协方差缩放及半圆中心的非零平移。

第一百七十六章用平衡路径的时间反转及正反鞅严格消去生成元，建立只依赖测试函数一阶导数的整段时间最大界和逼近稳定性。第一百七十七章以精确 Chebyshev 能量 Parseval 恒等式构造连续 Gaussian 模式级数，再用导数多项式逼近证明固定光滑函数的联合动态中心极限及协方差公式。

第一百七十八章以半圆复坐标的 Laurent resolvent 系数严格求动态复协方差及共轭协方差，并用 Cauchy 导数界与网格紧性取得时空解析Gaussian场。第一百七十九章由逐根分支对数的 Laurent 系数求动态对数相关场、与 resolvent 的微分关系及先取维数极限后谱内边界对角发散和不同内点的对数协方差。

第一百八十章用无限正则树根谱测度、前向分支Schur补及反演严格求 Kesten–McKay 密度，并证明局部树条件的确定性谱矩极限。第一百八十一章用均匀半边配对局部探索、环和双边见证下降阶乘矩与Bonferroni容斥计算简单性概率，将谱律严格传递给均匀简单正则图及固定度再大度的半圆极限。

第一百八十二章经规范闭路树支撑计数及共享边方差界得到固定平均度随机邻接矩阵矩极限，通过Poisson分枝树嵌入、指数绝对矩和截断根谱构造严格确定谱律及随后大平均度半圆极限。第一百八十三章由Borel大小分布、有限树自同构轨道计数求有限分量谱混合，在亚临界和临界证明纯点律、超临界给条件灭绝纯点子测度与显式原子下界。

第一百八十四章由闭路矩概率尾与Borel–Cantelli证明逐树截断谱测度几乎必然唯一收敛，取有限Schur补极限得随机腔方程及高虚部Wasserstein压缩唯一性。第一百八十五章以Poisson随机和分解证明大平均度根resolvent集中、各复参数共享的首阶度波动及平均变换显式1/c偏差。

第一百八十六章证明固定平均度最大度尺度、诱导稠密子图并集界和有界出度定向，从而严格确定原始及中心邻接谱范数发散量级。第一百八十七章以一个根及双根分枝探索耦合证明局部弱收敛，剪除原度过大顶点后用有限矩和秩界取得有界度谱律及显式Poisson尾分布函数误差。

第一百八十八章从中心Bernoulli三角阵的尺度敏感高阶矩及共享边协方差严格得总方差发散条件下稀密统一半圆律，并区分均值秩一与补图反射。第一百八十九章以独立跨组度尾证明缓慢增度下中心谱范数发散的边缘机制，再用完全图匹配分组保持独立和的标量方差预算，导出谱范数 Bernstein 界及精确适用限制。

第一百九十章从有向边端点关联和反转逆精确推导任意简单图 Ihara–Bass 行列式，处理森林及环图、对数迹与叶剪除不变量。第一百九十一章从正则度矩阵标量化推出完整二次谱对应及额外正负一根，建立平凡谱、Chebyshev 非回溯迹和短环计数，并将 Kesten–McKay 宏观邻接极限传递到复圆周谱。

第一百九十二章以半边固定配对公式和重叠环圈秩亏损证明所有固定短环混合下降阶乘矩、严格联合 Poisson 极限及简单性条件化和围长分布。第一百九十三章以非回溯闭路支撑最小度、并图正亏损分别控制非纯环余项的一二阶矩，经精确 Chebyshev 迹关系得到非 Gaussian 中心谱涨落、共同约数协方差与固定度后大度两重 Gaussian 极限。
