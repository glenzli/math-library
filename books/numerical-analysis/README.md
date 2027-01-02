# 数值分析与误差理论

从手工舍入、输入扰动和输出误差理解数值方法。需要实数、线性代数和初等函数。

当前版本为扩写中的阶段稿。

## 正文

1. [数值误差及问题的条件性](01_errors_and_conditioning.md)
2. [浮点数表示与舍入误差](02_floating_point_and_rounding.md)
3. [多项式插值与 Lagrange 余项](03_interpolation_and_error.md)
4. [数值求积与复合梯形公式](04_quadrature_and_trapezoidal_error.md)
5. [线性方程组的三角分解、残差与条件数](05_linear_systems_factorization_and_residuals.md)
6. [二分法与带区间保护的 Newton 迭代](06_bisection_and_safeguarded_newton.md)
7. [复合 Simpson 公式及其误差](07_composite_simpson_error.md)
8. [高斯求积与正交多项式](08_gaussian_quadrature_and_orthogonal_polynomials.md)
9. [Euler–Maclaurin 公式与梯形误差展开](09_euler_maclaurin_trapezoidal_expansion.md)
10. [Romberg 外推及误差估计](10_romberg_extrapolation_and_diagnostics.md)
11. [解析周期函数的梯形求积](11_analytic_periodic_trapezoidal_rule.md)
12. [Bernstein 椭圆与高斯求积误差](12_bernstein_ellipses_and_gaussian_quadrature.md)
13. [端点值发散，先改变量还是先减去奇项](13_endpoint_singular_quadrature_and_subtraction.md)
14. [把奇异端点送到无穷远，梯形公式还能有多快](14_tanh_sinh_and_infinite_trapezoidal_rule.md)
15. [线性相位的 Filon 求积、混叠反例与两种误差尺度](15_filon_quadrature_for_linear_oscillations.md)
16. [二次驻相、Fresnel 拟合与误差边界](16_stationary_phase_and_fresnel_fitted_quadrature.md)
17. [每个方向都能细分，为什么不必把所有方向同时细分](17_smolyak_sparse_grids_and_mixed_error.md)
18. [只有某几条轴难算，怎样把采样预算留给它们](18_anisotropic_sparse_grids_and_budget_rates.md)
19. [自适应 Simpson：两次答案很近，什么时候才能停](19_certified_adaptive_simpson_and_error_indicators.md)
20. [只取有限个样点，积分误差能小到什么程度](20_quadrature_information_bounds_and_lipschitz_minimax.md)
21. [加法树、舍入路径与加权深度](21_summation_tree_rounding_and_weighted_depth.md)
22. [FastTwoSum 的精确尾差与补偿树](22_error_free_two_sum_and_compensated_trees.md)

23. [余弦节点上的正权求积](23_clenshaw_curtis_positive_weights_and_chebyshev_aliases.md)
24. [Clenshaw–Curtis 的混叠误差和嵌套诊断](24_clenshaw_curtis_alias_error_rates_and_nested_diagnostics.md)

25. [Gauss–Radau、Lobatto 与有符号余项](25_gauss_radau_lobatto_and_signed_remainders.md)
26. [Gauss–Kronrod 嵌套、节点外逸与误差诊断](26_gauss_kronrod_nesting_and_node_escape.md)

27. [差商的分母趋于零时，如何读出真正的导数信息](27_hermite_genocchi_divided_differences_and_confluence.md)
28. [一个求积公式究竟有多坏：Peano 核与锐导数误差](28_peano_kernels_and_sharp_derivative_error_bounds.md)

29. [任意节点差分的矩条件，以及误差首项何时自动消失](29_arbitrary_node_derivative_weights_and_superconvergence.md)
30. [有界噪声下的中心差分：不仅有上界，而且有精确下界](30_noisy_central_differences_and_sharp_minimax_steps.md)

31. [割线法为何超线性，试位法为何会卡在一端](31_secant_convergence_and_false_position_stagnation.md)
32. [逆插值提出试点，二分预算守住最坏情形](32_inverse_interpolation_and_certified_bisection_budgets.md)

33. [用三个迭代值消去线性误差：Aitken 加速](33_aitken_differences_and_perturbation_guards.md)
34. [Steffensen：不求导数的局部二阶校正](34_steffensen_derivative_free_steps_and_inexact_values.md)

35. [重根附近：Newton 的误差为何只线性下降](35_multiple_root_newton_corrections_and_perturbation.md)
36. [Halley 步：三阶局部修正与分母保护](36_halley_cubic_error_and_safeguarded_steps.md)
37. [区间 Newton：抓住所有根，再证明其中一定有根](37_interval_newton_and_certified_scalar_roots.md)
38. [残差小还不够：用收缩证明非线性方程组有解](38_residual_contraction_certificates_for_nonlinear_systems.md)
39. [当正向递推偏离目标，反着算为什么能找回小解](39_recessive_recurrences_and_miller_backward_normalization.md)
40. [只递推 Bessel 函数的正比值：怎样给连分式加上证书](40_positive_bessel_ratios_and_certified_continued_fractions.md)
41. [Horner 求值很稳定，为什么仍会丢掉相对精度](41_horner_rounding_and_polynomial_conditioning.md)
42. [区间 Horner 为什么会变宽，又怎样认证多项式的符号](42_interval_polynomial_evaluation_and_certified_signs.md)
43. [Padé 逼近：系数匹配、缺失与误差证书](43_pade_coefficient_matching_and_residual_certificates.md)
44. [Stieltjes 型 Padé 逼近与 Gauss–Radau 夹逼](44_stieltjes_pade_and_gauss_radau_bounds.md)
45. [Floater–Hormann 有理插值：为什么实轴上没有极点](45_floater_hormann_partial_fractions_and_real_pole_exclusion.md)
46. [无极点之后：插值误差、对数条件数和求值检查](46_floater_hormann_error_and_logarithmic_conditioning.md)
47. [Sturm 链：不求出根也能精确数出实根](47_sturm_sequences_and_exact_real_root_counts.md)
48. [Bernstein–Descartes 隔离：分割区间时怎样更新根证书](48_bernstein_descartes_subdivision_for_real_roots.md)
49. [无误差乘积分解与补偿 Horner](49_error_free_products_and_compensated_horner.md)
50. [Horner 的运行时证书：什么时候可以确认舍入](50_horner_dynamic_error_and_rounding_certificates.md)
51. [第五十一章　复步长求导与分量舍入误差](51_complex_step_differentiation_and_roundoff_models.md)
52. [第五十二章　圆周取样提取 Taylor 系数与混叠界](52_cauchy_coefficient_sampling_aliasing_and_radius.md)
53. [第五十三章　Clenshaw 递推与 Chebyshev 系数残差](53_clenshaw_evaluation_and_chebyshev_residuals.md)
54. [第五十四章　Reinsch 的端点递推与残差过滤](54_reinsch_near_endpoint_recursions_and_error_filters.md)
55. [第五十五章　凸函数求积的中点、梯形与割线证书](55_convex_quadrature_midpoint_trapezoid_and_slope_certificates.md)
56. [第五十六章　凸数据的支持线包络与最优积分区间](56_convex_sample_envelopes_and_optimal_integral_bounds.md)
57. [第五十七章　Rouché 圆盘证书与复根聚簇](57_rouche_taylor_disk_certificates_and_root_clusters.md)
58. [第五十八章　Weierstrass 残差圆盘与连通根簇的计数](58_weierstrass_residual_disks_and_component_root_counts.md)
59. [第五十九章　Durand–Kerner 同步多项式根迭代](59_durand_kerner_simultaneous_root_refinement.md)
60. [第六十章　Aberth–Ehrlich 迭代的相互校正与三阶收敛](60_aberth_ehrlich_cubic_root_refinement.md)
61. [第六十一章　线性方程组的分量后向误差证书](61_componentwise_backward_error_for_linear_systems.md)
62. [第六十二章　迭代修正的收缩证书与残差精度](62_iterative_refinement_contraction_and_residual_accuracy.md)
63. [第六十三章　Skeel 分量条件数与行尺度不变性](63_skeel_componentwise_condition_numbers_and_scaling.md)
64. [第六十四章　加权最大范数下的收缩与向量误差包围](64_weighted_max_norm_contraction_and_vector_error_bounds.md)
65. [第六十五章　区间线性系统的残差包围与统一可逆性](65_interval_linear_systems_and_residual_inclusions.md)
66. [第六十六章　非线性 Krawczyk 箱与半径多项式证书](66_nonlinear_krawczyk_boxes_and_radius_certificates.md)
67. [第六十七章　Poincaré–Miranda 面符号证书与多变量零点存在性](67_poincare_miranda_face_sign_existence_certificates.md)
68. [第六十八章　区间排除与紧域内全部零点的有限覆盖证书](68_interval_exclusion_and_finite_global_root_covers.md)
69. [第六十九章　区间分支定界与全局最小值的有限误差证书](69_interval_branch_and_bound_global_minimum_certificates.md)
70. [第七十章　箱约束最小化的面梯度、Hessian 与唯一性证书](70_box_constrained_gradient_faces_and_hessian_minimum_certificates.md)
71. [第七十一章　约束最小化的对偶下界与残差认证](71_constrained_minimization_dual_lower_bounds_and_residual_certificates.md)
72. [第七十二章　活动集 KKT 方程与切向 Hessian 验证](72_active_set_kkt_systems_and_tangent_hessian_validation.md)
73. [第七十三章　投影梯度的全局收缩与后验残差证书](73_projected_gradient_contraction_and_residual_certificates.md)
74. [第七十四章　箱约束投影梯度的有限活动集识别](74_box_projected_gradient_finite_active_identification.md)
75. [第七十五章　复合凸优化的近端梯度、残差与收敛率](75_proximal_gradient_composite_certificates_and_rates.md)
76. [第七十六章　加速近端梯度 FISTA 的势函数与二次收敛阶](76_accelerated_proximal_gradient_fista_potential.md)
77. [第七十七章　单调加速近端梯度的接受点与势函数](77_monotone_fista_accepted_iterates_and_potential.md)
78. [第七十八章　二次增长下的周期重启加速与后验残差证书](78_restarted_acceleration_quadratic_growth_and_residual_certificates.md)
79. [第七十九章　近端梯度的局部二次上界检验与回溯步长](79_proximal_gradient_backtracking_local_majorization.md)
80. [第八十章　可变步长单调加速近端梯度的加权势函数](80_variable_step_monotone_acceleration_weighted_potential.md)
81. [第八十一章 不精确近端梯度的次梯度残差与误差预算](81_inexact_proximal_gradient_subgradient_and_error_budget.md)
82. [第八十二章 不精确变步长加速的扰动势函数](82_inexact_variable_step_acceleration_perturbed_potential.md)
83. [第八十三章 原对偶混合梯度的度量近端点与间隙界](83_primal_dual_hybrid_gradient_metric_prox_and_gap.md)
84. [第八十四章 Douglas–Rachford 分裂：反射近端算子与残差收敛](84_douglas_rachford_splitting_firm_nonexpansive_and_residual.md)
85. [第八十五章 一致性 ADMM、对偶 Douglas–Rachford 等价与残差](85_consensus_admm_dual_douglas_rachford_and_residuals.md)
86. [第八十六章 ADMM 的遍历鞍点差、可行性与目标误差证书](86_admm_ergodic_saddle_gap_and_feasibility_certificates.md)
87. [第八十七章 Korpelevich 额外梯度法、单调变分不等式及遍历差](87_korpelevich_extragradient_monotone_vi_gap_and_rates.md)
88. [第八十八章 Tseng 前向–后向–前向法及单调复合包含](88_tseng_forward_backward_forward_monotone_composite_inclusions.md)
89. [第八十九章 前向–反射–后向法与单次新映射评价的分裂迭代](89_forward_reflected_backward_single_evaluation_splitting.md)
90. [第九十章 不精确 FRB 的残差预算与遍历间隙证书](90_forward_reflected_backward_inexact_residual_and_ergodic_gap.md)
91. [第九十一章 Tseng FBF 的局部 Lipschitz 回溯与非全局光滑包含](91_tseng_fbf_backtracking_local_lipschitz.md)
92. [第九十二章 无回溯自适应 FBF 的步长比扰动与全程残差预算](92_tseng_fbf_adaptive_nonmonotone_slope_budget.md)
93. [第九十三章 双随机评价额外梯度法与真正的期望遍历间隙](93_stochastic_extragradient_adaptive_unbiased_oracle_gap.md)
94. [第九十四章 强单调随机额外梯度的末次迭代收敛与采样预算](94_strongly_monotone_stochastic_extragradient_last_iterate_and_batches.md)
95. [第九十五章 随机 Kaczmarz 法、秩亏解选择与行抽样设计](95_randomized_kaczmarz_consistent_row_projection_and_sampling.md)
96. [第九十六章 不相容最小二乘的扩展随机 Kaczmarz 法](96_extended_randomized_kaczmarz_inconsistent_least_squares.md)
97. [第九十七章 随机坐标下降的加权收敛率、采样设计与误差证书](97_randomized_coordinate_descent_weighted_rates_and_certificates.md)
98. [第九十八章 有限和优化的 SVRG 方差缩减与周期收敛](98_svrg_variance_reduction_epoch_convergence.md)
99. [第九十九章 SAGA 梯度表的条件方差、联合势函数与线性收敛](99_saga_gradient_table_lyapunov_linear_rate.md)
100. [第一百章 SARAH 递归梯度、条件鞅差误差与周期收敛](100_sarah_recursive_gradient_martingale_error_and_epoch_rate.md)
101. [第一百零一章 BFGS 拟 Newton 更新的正定割线、逆公式与二次有限终止](101_bfgs_secant_positive_quadratic_finite.md)
102. [第一百零二章 BFGS 的 Wolfe 条件、迹行列式势函数与全局线性率](102_bfgs_wolfe_trace_determinant_global_rate.md)
103. [第一百零三章 L-BFGS 的有限曲率记忆、双循环递推与隐式矩阵](103_lbfgs_two_loop_finite_memory.md)
104. [第一百零四章 有限记忆 BFGS 的统一谱界及 Wolfe 全局收敛](104_lbfgs_spectral_bounds_wolfe_convergence.md)
105. [第一百零五章 信赖域二次子问题、困难情形与 Cauchy、Dogleg 步](105_trust_region_quadratic_hard_case_cauchy_dogleg.md)
106. [第一百零六章 信赖域验收比、半径更新与全序列一阶收敛](106_trust_region_ratio_global_stationarity.md)
107. [第一百零七章 三次正则化二次模型的全局解与负曲率下降](107_cubic_regularization_global_subproblem_hard_case.md)
108. [第一百零八章 自适应三次正则化的一阶及二阶驻点复杂度](108_adaptive_cubic_second_order_complexity.md)
109. [第一百零九章 正生成方向轮询的无导数下降与评价复杂度](109_derivative_free_positive_spanning_poll_complexity.md)
110. [第一百一十章 有界噪声下的方向轮询、精度预算与驻点分辨率](110_noisy_direct_search_precision_budget_stationarity_floor.md)
111. [第一百一十一章 无导数单纯形插值梯度的几何条件与噪声证书](111_derivative_free_simplex_gradient_geometry_noise.md)
112. [第一百一十二章 认证插值梯度下降、临界性半径与评价复杂度](112_certified_simplex_gradient_criticality_complexity.md)
113. [第一百一十三章 无导数对称差分的梯度、Hessian 与噪声证书](113_derivative_free_symmetric_hessian_gradient_noise_certificates.md)
114. [第一百一十四章 无导数三次正则化的二阶容差与评价复杂度](114_derivative_free_cubic_regularization_second_order_complexity.md)
115. [第一百一十五章 球面随机方向梯度、球体平滑与噪声界](115_zeroth_order_spherical_gradient_smoothing_noise.md)
116. [第一百一十六章 正交随机双点梯度与非凸驻点复杂度](116_orthogonal_zeroth_order_gradient_nonconvex_complexity.md)
117. [第一百一十七章 投影正交无导数梯度的凸优化复杂度](117_zeroth_order_convex_projected_expected_complexity.md)
118. [第一百一十八章 强凸正交无导数梯度的线性率、噪声底与分阶段精度](118_zeroth_order_strongly_convex_noise_floor_restarts.md)
119. [第一百一十九章 Frank–Wolfe 无投影凸优化、对偶间隙与稀疏迭代](119_frank_wolfe_projection_free_gap_complexity.md)
120. [第一百二十章 单纯形远离步 Frank–Wolfe 的线性收敛](120_simplex_away_step_frank_wolfe_linear_rate.md)
121. [第一百二十一章 Bregman 镜像下降、熵乘法权重与相对光滑性](121_bregman_mirror_descent_entropy_relative_smoothness.md)
122. [第一百二十二章 非欧氏 Mirror–Prox 的单调变分不等式与熵博弈算法](122_mirror_prox_monotone_vi_entropy_matrix_games.md)
123. [第一百二十三章 随机坐标下降的加速线性耦合与根 Lipschitz 采样](123_accelerated_randomized_coordinate_descent_linear_coupling.md)
124. [第一百二十四章 并行随机坐标的 ESO 上界、稀疏行结构与加速](124_parallel_coordinate_eso_acceleration_sparse_rows.md)
125. [第一百二十五章 复合凸优化的随机块近端坐标下降](125_randomized_composite_block_proximal_coordinate_descent.md)
126. [第一百二十六章 随机块平均算子迭代、加权 Fejér 不等式与末次收敛](126_randomized_block_averaged_fixed_point_fejer_convergence.md)
127. [第一百二十七章 有界延迟的异步随机块不动点迭代与历史势函数](127_asynchronous_random_block_fixed_point_history_lyapunov.md)
128. [第一百二十八章 异步随机块迭代的误差界、线性收敛与末次迭代](128_asynchronous_block_error_bound_linear_convergence.md)
129. [第一百二十九章 Anderson 加速的线性固定点形式、GMRES 等价与停滞](129_anderson_acceleration_gmres_stagnation_equivalence.md)
130. [第一百三十章 非线性 Anderson 加速的残差模型、正则化与可靠验收](130_safeguarded_anderson_nonlinear_residual_model.md)
131. [第一百三十一章 Broyden 最小改变量割线更新与局部超线性收敛](131_broyden_least_change_local_superlinear.md)
132. [第一百三十二章 不精确 Broyden：平方可和割线误差、强迫参数与求值精度](132_inexact_broyden_secant_error_forcing.md)
133. [第一百三十三章 Gauss–Newton：非线性最小二乘中的残差曲率与局部速度](133_gauss_newton_residual_curvature_local_rates.md)
134. [第一百三十四章 Levenberg–Marquardt：秩亏时仍可解的阻尼与下降证书](134_levenberg_marquardt_regularization_global_descent.md)
135. [第一百三十五章 非线性共轭梯度：Fletcher–Reeves 递推、精确二次终止与强 Wolfe 保证](135_nonlinear_conjugate_gradient_fletcher_reeves_wolfe.md)
136. [第一百三十六章 Hager–Zhang 共轭梯度系数、方向保护与整序列一阶收敛](136_nonlinear_conjugate_gradient_hager_zhang_safeguards.md)
137. [第一百三十七章 有限记忆非单调 Armijo 搜索的全梯度收敛](137_nonmonotone_armijo_window_gradient_convergence.md)
138. [第一百三十八章 谱梯度试探步与平均参考非单调搜索](138_spectral_bb_averaged_nonmonotone_linesearch.md)
139. [第一百三十九章 带非单调参考的谱投影梯度与可行驻点证书](139_spectral_projected_gradient_nonmonotone_stationarity.md)
140. [第一百四十章 非单调谱投影梯度的凸目标次线性率与强凸线性率](140_nonmonotone_projected_gradient_convex_rates.md)
141. [第一百四十一章 凸约束问题二次增长、投影误差界与非单调线性率](141_projected_gradient_quadratic_growth_error_bounds.md)
142. [第一百四十二章 非单调谱投影的活动面识别、分数步反例与局部约化 Newton](142_spectral_projected_activity_and_reduced_newton.md)
143. [第一百四十三章 箱约束投影残差的半光滑 Newton 法与退化活动坐标](143_box_projection_semismooth_newton_degenerate_activity.md)
144. [第一百四十四章 半光滑 Newton 的全局残差保护、不精确步与后验终止](144_globalized_semismooth_newton_residual_safeguard.md)
145. [第一百四十五章 多面体投影的分片仿射结构与半光滑 Newton 法](145_polyhedral_projection_piecewise_affine_semismooth_newton.md)
146. [第一百四十六章 多面体临界锥投影与约束极小点的方向灵敏度](146_polyhedral_critical_cone_directional_sensitivity.md)

147. [第一百四十七章 强单调变分不等式的法映射与残差条件数](147_strongly_monotone_vi_normal_map_conditioning.md)
148. [第一百四十八章 多面体法映射的 Newton 法：片区误判与有限终止](148_polyhedral_normal_map_newton_finite_termination.md)

149. [第一百四十九章 非对称变分不等式的临界锥灵敏度](149_nonsymmetric_vi_critical_cone_sensitivity.md)
150. [第一百五十章 沿右端路径跟踪仿射变分不等式](150_affine_vi_piecewise_affine_parameter_path.md)

151. [第一百五十一章 用线性求解残差括住片区事件](151_certified_polyhedral_vi_event_brackets.md)
152. [第一百五十二章 整条变分不等式轨迹的插值误差证书](152_certified_vi_path_interpolation_and_sampling.md)

153. [第一百五十三章 把正部函数的折点变成光滑互补路径](153_smooth_orthant_complementarity_central_path.md)
154. [第一百五十四章 随平滑尺度缩小的 Newton 续算](154_smoothing_newton_parameter_continuation.md)

155. [第一百五十五章 用平方根平衡法映射的 Newton 线性系统](155_square_root_balancing_normal_map_newton_systems.md)
156. [第一百五十六章 平衡后怎样认证 Krylov 内层的精度](156_balanced_normal_map_gmres_residual_certification.md)

157. [第一百五十七章 障碍方程、法映射与同一个 Newton 方向](157_barrier_normal_map_scaling_and_residual.md)
158. [第一百五十八章 保持正性的原始–对偶 Newton 校正](158_positive_primal_dual_newton_fixed_barrier.md)

159. [第一百五十九章 每降一次乘积目标，只做一个短步校正](159_primal_dual_short_step_central_neighborhood.md)
160. [第一百六十章 短步续算中，线性系统只需解到哪一位](160_inexact_short_step_scaled_forcing.md)

161. [第一百六十一章 二阶锥的投影与三种曲率方向](161_lorentz_cone_projection_generalized_slopes.md)
162. [第一百六十二章 二阶锥法映射的半光滑 Newton 法](162_lorentz_cone_normal_map_semismooth_newton.md)

163. [第一百六十三章 半正定锥的投影与矩阵正部的导数](163_psd_projection_square_root_frechet_derivative.md)
164. [第一百六十四章 零特征值上的矩阵方向导数](164_psd_projection_zero_eigenspace_directional_derivative.md)

165. [第一百六十五章 用投影的方向模型计算非多面体平衡响应](165_projection_directional_model_general_vi_sensitivity.md)
166. [第一百六十六章 半正定投影的谱平滑与正定中央路径](166_psd_spectral_smoothing_central_path_bias.md)

167. [第一百六十七章 矩阵谱平滑中的曲率和续算步幅](167_matrix_smoothing_curvature_newton_continuation.md)
168. [第一百六十八章 矩阵障碍方程的双侧缩放与正定步长](168_psd_barrier_direction_balanced_operator.md)

169. [第一百六十九章 给两个非交换正定变量选出共同尺度](169_psd_primal_dual_congruence_scaling.md)
170. [第一百七十章 非交换矩阵的短步：用对称残差控制中央邻域](170_psd_short_step_symmetrized_residual_neighborhood.md)

171. [第一百七十一章 有线性等式的半正定中央路径是否存在](171_affine_constrained_psd_barrier_existence.md)
172. [第一百七十二章 等式约束下的鞍点校正与保可行短步](172_psd_affine_feasible_short_step_saddle_system.md)
173. [第一百七十三章 从中央路径恢复原问题的乘子](173_psd_affine_vi_limit_multipliers_and_bounds.md)
174. [第一百七十四章 等式略有误差的半正定点怎样修复和认证](174_psd_affine_feasibility_repair_certificates.md)
175. [第一百七十五章 已知暴露面时如何缩减半正定问题](175_psd_vi_exposed_face_compression.md)
176. [第一百七十六章 严格可行性失效时的有限面约化证书](176_psd_finite_facial_reduction_certificate.md)
177. [第一百七十七章 面约化次数怎样影响可行误差界](177_psd_facial_reduction_holder_error_bounds.md)
178. [第一百七十八章 没有全尺寸严格可行点时怎样认证原解](178_psd_reduced_vi_residual_transfer_certificate.md)
179. [第一百七十九章 Rayleigh–Ritz 残差到底能认证哪个特征值](179_symmetric_ritz_residual_spectral_certificates.md)
180. [第一百八十章 用合同分解惯性计数认证特征值序号](180_certified_symmetric_inertia_bisection.md)
181. [第一百八十一章 三项 Lanczos 递推与小矩阵 Ritz 残差](181_lanczos_krylov_ritz_residuals.md)
182. [第一百八十二章 Chebyshev 多项式为何加速 Lanczos 极值收敛](182_lanczos_chebyshev_extreme_eigen_convergence.md)
183. [第一百八十三章 移位逆变换与原特征值的误差证书](183_shift_invert_eigen_residual_transfer.md)
184. [第一百八十四章 Rayleigh 商迭代的局部三阶速度与奇异移位保护](184_rayleigh_quotient_iteration_inexact_cubic_rates.md)
185. [第一百八十五章 圆周求积怎样变成可证误差的谱投影滤波](185_circular_spectral_projector_rational_filter.md)
186. [第一百八十六章 不精确复移位求解怎样认证完整目标谱空间](186_inexact_contour_filter_subspace_certificates.md)
187. [第一百八十七章 矩形奇异值问题的扩张对称残差证书](187_svd_augmented_symmetric_residual_certificates.md)
188. [第一百八十八章 Golub–Kahan 双对角化与奇异值的末分量残差](188_golub_kahan_bidiagonal_ritz_residuals.md)
189. [第一百八十九章 LSQR 的小最小二乘与原正规残差](189_lsqr_krylov_least_squares_residuals.md)
190. [第一百九十章 Tikhonov 滤波与混合 Krylov 的正则化残差证书](190_tikhonov_hybrid_krylov_discrepancy_certificates.md)
191. [第一百九十一章 截断 SVD 的源阶、噪声界与两点不可辨识性](191_truncated_svd_source_conditions_minimax_noise.md)
192. [第一百九十二章 一般二次惩罚 Tikhonov 的共同核、稳定性与偏差](192_generalized_tikhonov_common_kernel_stability.md)
193. [第一百九十三章 Landweber 迭代的谱滤波与早停正则化](193_landweber_spectral_filter_iterative_regularization.md)
194. [第一百九十四章 Landweber 差异早停的自适应误差证书](194_landweber_discrepancy_adaptive_stopping_rates.md)
195. [第一百九十五章 迭代 Tikhonov 怎样突破一次正则化的偏差阶](195_iterated_tikhonov_qualification_saturation.md)
196. [第一百九十六章 统一的谱滤波条件与不假定源阶的正则化收敛](196_spectral_filter_qualification_regularization_convergence.md)
197. [第一百九十七章 随机低秩范围采样的确定性误差结构](197_randomized_range_finder_deterministic_bounds.md)
198. [第一百九十八章 随机低秩输出怎样获得独立的置信残差证书](198_gaussian_random_residual_certificates.md)
199. [第一百九十九章 Gaussian 过采样的期望尾谱误差](199_gaussian_oversampling_expected_range_error.md)
200. [第二百章 Gaussian 子空间嵌入与草图最小二乘的误差证书](200_gaussian_subspace_embedding_sketched_least_squares.md)
201. [第二百零一章 草图 QR 右预条件：小分解怎样加速完整最小二乘](201_sketched_qr_right_preconditioning.md)
202. [第二百零二章 杠杆分数抽行：保留少数关键数据行的概率界](202_leverage_score_row_sampling_embedding_moments.md)
203. [第二百零三章 稀疏符号哈希草图的 Gram 二阶矩](203_sparse_countsketch_gram_moment_embeddings.md)
204. [第二百零四章 低秩去噪的随机迹估计与矩阵向量积预算](204_low_rank_deflated_stochastic_trace_estimation.md)
205. [第二百零五章 Lanczos 矩等价与谱测度的 Gauss 求积](205_lanczos_gauss_spectral_measure_moments.md)
206. [第二百零六章 随机 Lanczos 求积的矩阵函数迹和对数行列式](206_stochastic_lanczos_quadrature_trace_logdet.md)
207. [第二百零七章 矩阵指数的 Krylov 作用与演化缺陷证书](207_krylov_exponential_action_defect_certificates.md)
208. [第二百零八章 常量源项的指数作用、Phi 函数与分段重启误差](208_affine_exponential_phi_restart_error_budget.md)
209. [第二百零九章 矩阵指数的缩放平方与前向、后向误差界](209_matrix_exponential_scaling_squaring_backward_bounds.md)
210. [第二百一十章 Padé 矩阵指数的线性求解证书与结构保持](210_pade_matrix_exponential_solve_and_structure.md)
211. [第二百一十一章 矩阵指数的 Fréchet 导数、非交换扰动与增广块公式](211_matrix_exponential_frechet_derivative_block_formula.md)
212. [第二百一十二章 指数灵敏度的条件数、差分误差与同步平方](212_exponential_derivative_condition_finite_difference_certification.md)
213. [第二百一十三章 正定矩阵对数的预解算子、导数与对数行列式灵敏度](213_spd_matrix_log_resolvent_derivative_logdet.md)
214. [第二百一十四章 正定矩阵对数的逆缩放平方、反双曲正切级数与残差预算](214_spd_log_inverse_scaling_squaring_error_budget.md)
215. [第二百一十五章 正定平方根的 Newton 迭代、交换条件与 Sylvester 残差证书](215_spd_square_root_newton_sylvester_residual.md)
216. [第二百一十六章 满列秩矩阵的极分解、正交化 Newton 迭代与原残差认证](216_full_rank_polar_factor_newton_residual.md)
217. [第二百一十七章 对称矩阵符号函数的 Newton 迭代与正负谱投影](217_symmetric_matrix_sign_newton_projector_certificates.md)
218. [第二百一十八章 块矩阵符号函数求解 Sylvester 方程与残差证书](218_sylvester_block_sign_solution_residual_certificates.md)
219. [第二百一十九章 连续 Lyapunov 方程的稳定性证书与残差误差转换](219_continuous_lyapunov_stability_residual_certificate.md)
220. [第二百二十章 低秩 ADI 的 Lyapunov 残差因子、误差与不精确移位求解](220_low_rank_adi_lyapunov_residual_factor.md)
221. [第二百二十一章 离散 Stein 方程、稳定性反向认证与幂传播界](221_discrete_stein_stability_residual_certificate.md)
222. [第二百二十二章 离散 Stein 方程的 Smith 倍增、低秩因子与压缩误差](222_discrete_stein_smith_doubling_low_rank_compression.md)
223. [第二百二十三章 连续代数 Riccati 方程的稳定根、Hamilton 块与残差](223_continuous_riccati_stabilizing_branch_residual.md)
224. [第二百二十四章 Riccati 的 Newton–Kleinman 迭代、稳定单调轨道与有限残差](224_riccati_newton_kleinman_monotone_certification.md)
225. [第二百二十五章 矩阵多项式特征值的伴随线性化与原残差传递](225_polynomial_eigenvalue_companion_pencil_residual.md)
226. [第二百二十六章 矩阵多项式特征对的系数后向误差和简单特征值条件数](226_polynomial_eigenvalue_backward_error_condition.md)
227. [第二百二十七章 对称定广义特征值问题的度量残差、惯性计数与子空间认证](227_definite_generalized_eigen_metric_residual.md)
228. [第二百二十八章 对称定广义特征值的双系数扰动与结构化后向误差](228_definite_generalized_eigen_two_matrix_perturbation.md)
229. [第二百二十九章 广义块反迭代的图空间收敛率与不精确移位求解](229_generalized_block_inverse_iteration_graph_bounds.md)
230. [第二百三十章 块 Ritz 局部优化、预条件下降与驻点局限](230_block_ritz_local_preconditioned_trace_descent.md)
231. [第二百三十一章 非正规矩阵的伪谱、预解范数与奇异值认证](231_nonnormal_pseudospectrum_resolvent_certificates.md)
232. [第二百三十二章 预解算子的瞬态放大下界与矩阵指数轮廓上界](232_resolvent_transient_growth_contour_bounds.md)
233. [第二百三十三章 复 Schur 块重排、Sylvester 分离量与非正规谱空间](233_schur_block_reordering_sylvester_separation.md)
234. [第二百三十四章 非正规矩阵的斜谱投影、范数与交换残差](234_schur_oblique_spectral_projector_condition.md)
235. [第二百三十五章 三角矩阵函数的 Parlett 递推与近重特征值](235_triangular_parlett_matrix_function_recurrence.md)
236. [第二百三十六章 分块 Parlett 的 Sylvester 递推与矩阵函数误差预算](236_block_parlett_sylvester_error_budget.md)
237. [第二百三十七章 非正规 Arnoldi 特征值的 Ritz 残差与双侧信息](237_nonnormal_arnoldi_ritz_two_sided_certificates.md)
238. [第二百三十八章 内部特征值的调和 Ritz 提取与精化 Ritz 向量](238_harmonic_refined_ritz_interior_eigen_residual.md)
239. [第二百三十九章 Arnoldi 的多项式重启、目标成分和有限精度证书](239_arnoldi_polynomial_restart_direction_certificates.md)
240. [第二百四十章 隐式 QR 重启的多项式方向与截断 Arnoldi 关系](240_implicit_shifted_qr_arnoldi_restart_relation.md)
241. [第二百四十一章 对称不定与奇异方程：MINRES 的多项式残量和最小二乘极限](241_symmetric_indefinite_minres_polynomial_and_singular_residual.md)
242. [第二百四十二章 对称预条件 MINRES 的度量转换与秩亏选解](242_preconditioned_minres_metric_and_rank_deficient_selection.md)
243. [第二百四十三章 FOM 与 GMRES 的残量关系、重启障碍及数值域收敛界](243_fom_gmres_residual_relation_and_restart_obstructions.md)
244. [第二百四十四章 灵活 GMRES：变预条件、搜索方向秩与不精确矩阵作用](244_flexible_gmres_variable_preconditioning_and_inexact_residual_gap.md)
245. [第二百四十五章 增广 GMRES 的粗空间消元与投影算子的可逆性](245_augmented_gmres_coarse_elimination_and_projected_invertibility.md)
246. [第二百四十六章 Krylov 回收：矩阵变化后的粗空间重认证与投影更新](246_recycled_krylov_matrix_change_and_coarse_image_update_certificates.md)
247. [第二百四十七章 块 GMRES 的多右端搜索、秩亏消减与残量 Gram 矩阵](247_block_gmres_multiple_rhs_rank_deflation_and_residual_gram.md)
248. [第二百四十八章 多移位 Krylov 方法：共用 Arnoldi 关系与重启残量共线性](248_multishift_krylov_shared_arnoldi_and_fom_residual_collinearity.md)
249. [第二百四十九章 BiCG 的双正交残量、双共轭方向与停机判据](249_bicg_biorthogonality_biconjugacy_and_breakdown.md)
250. [第二百五十章 CGS 的 BiCG 残量多项式平方与放大风险](250_cgs_squared_bicg_residual_polynomials_and_amplification.md)
251. [第二百五十一章 BiCGSTAB 的局部残量稳定化与多项式递推](251_bicgstab_local_residual_stabilization_and_polynomial_recurrence.md)
252. [第二百五十二章 双 Lanczos 与 QMR 准最小残量的基条件数证书](252_two_sided_lanczos_qmr_weighted_residual_and_basis_condition.md)
253. [第二百五十三章 主元 Cholesky 低秩逼近：半正定残余、Nyström 形式与迹证书](253_pivoted_cholesky_psd_low_rank_nystrom_residual_certificates.md)
254. [第二百五十四章 自适应交叉逼近：骨架矩阵、Schur 余量与主元证书](254_adaptive_cross_approximation_skeleton_schur_residual_and_pivot_certificates.md)
255. [第二百五十五章 列主元 QR 的数值秩证书与列插值分解](255_column_pivoted_qr_numerical_rank_and_interpolative_residual.md)
256. [第二百五十六章 列子集的体积交换：插值系数和局部秩揭示证书](256_column_subset_volume_exchange_and_interpolative_coefficient_bounds.md)
257. [第二百五十七章 Tucker 张量分解与 HOSVD 的逐模投影误差](257_tucker_hosvd_mode_projections_and_quasioptimal_error.md)
258. [第二百五十八章 张量列车 TT-SVD 的逐前缀正交接口与局部尾误差预算](258_tensor_train_svd_prefix_isometries_and_local_tail_error_budgets.md)
259. [第二百五十九章 CP 张量秩、边界秩与最佳低秩逼近的不取到现象](259_cp_tensor_rank_border_rank_and_nonattainment.md)
260. [第二百六十章 CP 交替最小二乘：Khatri–Rao 积与正则化驻点证书](260_cp_als_khatri_rao_normal_equations_and_regularized_stationarity.md)
261. [第二百六十一章 张量列车的规范变换、正交化与秩截断](261_tensor_train_gauge_orthogonalization_and_rounding_error_identity.md)
262. [第二百六十二章 TT 张量运算的秩增长、内积收缩与舍入误差传播](262_tensor_train_arithmetic_rank_growth_and_rounding_propagation.md)
263. [第二百六十三章 基二 FFT 的蝶形分解、酉尺度和逐层误差](263_radix_two_fft_butterfly_unitarity_and_roundoff_certificates.md)
264. [第二百六十四章 FFT 卷积：循环混叠、Toeplitz 嵌入与逆滤波证书](264_fft_convolution_aliasing_toeplitz_embedding_and_inverse_filtering.md)
265. [第二百六十五章 Bluestein 任意长度 FFT：二次相位、卷积嵌入与相位误差](265_bluestein_arbitrary_length_fft_chirp_embedding_and_phase_errors.md)
266. [第二百六十六章 离散正弦变换与 Dirichlet Poisson 方程的快速求解](266_discrete_sine_transform_dirichlet_poisson_solver_and_residual_bounds.md)
267. [第二百六十七章 离散余弦变换与 Neumann Poisson 方程的相容性](267_discrete_cosine_neumann_poisson_compatibility_and_mean_zero.md)
268. [第二百六十八章 周期 Fourier 谱微分与非线性乘积的去混叠](268_periodic_fourier_spectral_differentiation_and_dealiased_products.md)
269. [第二百六十九章 Chebyshev–Lobatto 谱配点微分矩阵与噪声放大](269_chebyshev_lobatto_differentiation_matrix_and_noise_amplification.md)
270. [第二百七十章 Chebyshev 边值配点：连续残量与最大值原理误差证书](270_chebyshev_bvp_collocation_continuous_residual_maximum_principle_certificates.md)
271. [第二百七十一章 Chebyshev 系数微分、积分递推与导数尾误差](271_chebyshev_coefficient_differentiation_integration_and_tail_bounds.md)
272. [第二百七十二章 Dirichlet Green 积分与谱配点的积分预条件](272_dirichlet_green_integral_preconditioning_and_collocation_stability.md)
273. [第二百七十三章 谱 Galerkin 弱形式、能量最优性与残量认证](273_spectral_galerkin_weak_elliptic_problem_and_energy_residual.md)
274. [第二百七十四章 积分 Legendre 基、稀疏谱矩阵与求积扰动](274_integrated_legendre_galerkin_basis_sparse_matrices_and_quadrature.md)
275. [第二百七十五章 平衡通量、超圆恒等式与能量误差证书](275_equilibrated_flux_hypercircle_and_energy_error_certificates.md)
276. [第二百七十六章 一维谱元静态凝聚、界面 Schur 补与误差分解](276_spectral_element_static_condensation_interface_schur_and_error_split.md)
277. [第二百七十七章 加性与乘性 Schwarz 修正、稳定分解和谱界](277_additive_multiplicative_schwarz_subspace_corrections_and_stable_splitting.md)
278. [第二百七十八章 变分两网格：平滑、粗校正与一维 Poisson 的统一收缩](278_variational_two_grid_smoothing_coarse_approximation_and_uniform_poisson_bound.md)
279. [第二百七十九章 不精确粗解、递归 W 循环与多层统一谱界](279_inexact_coarse_solves_recursive_w_cycles_and_uniform_multilevel_bounds.md)
280. [第二百八十章 多重网格工作量、嵌套迭代与残量精度预算](280_multigrid_work_nested_iteration_and_residual_accuracy_budget.md)
281. [第二百八十一章 标量守恒律有限体积、单调性、L1 收缩与迎风扩散](281_scalar_finite_volume_monotonicity_l1_contraction_and_upwind_diffusion.md)
282. [第二百八十二章 Godunov 与 Rusanov 数值通量、离散 Kružkov 熵不等式](282_godunov_rusanov_fluxes_and_discrete_kruzkov_entropy_inequality.md)
283. [第二百八十三章 Minmod 通量限制、TVD 高分辨率与线性阶数障碍](283_minmod_flux_limiting_tvd_and_godunov_linear_order_barrier.md)
284. [第二百八十四章 SSP Runge–Kutta 凸组合、TVD 时间步与阶段精度](284_ssp_runge_kutta_convex_decomposition_tvd_and_stage_accuracy.md)
285. [第二百八十五章 有限体积 WENO5 重构、候选模板与最优权重](285_finite_volume_weno5_cell_average_reconstruction_and_optimal_weights.md)
286. [第二百八十六章 WENO-JS 光滑指示器、临界点与权重渐近精度](286_weno_js_smoothness_indicators_critical_points_and_weight_asymptotics.md)
287. [第二百八十七章 不连续 Galerkin 平流、单元守恒与跳跃能量恒等式](287_discontinuous_galerkin_advection_conservation_and_jump_energy_identity.md)
288. [第二百八十八章 DG 迹与逆不等式、时间离散能量和中心通量 CFL](288_dg_trace_inverse_estimates_and_time_discrete_energy_stability.md)
289. [第二百八十九章 对称内部惩罚 DG、扩散通量与强制性证书](289_symmetric_interior_penalty_dg_coercivity_and_consistency_error.md)
290. [第二百九十章 Nitsche 弱 Dirichlet 边界、一致性与惩罚阈值](290_nitsche_weak_dirichlet_enforcement_penalty_threshold_and_consistency.md)
291. [第二百九十一章 混合 Poisson 通量与势、离散 inf-sup 和交换投影](291_mixed_poisson_flux_potential_infsup_and_commuting_projection.md)
292. [第二百九十二章 Raviart–Thomas RT0 通量基、Piola 映射与散度交换](292_raviart_thomas_rt0_flux_basis_piola_mapping_and_divergence_commutation.md)
293. [第二百九十三章 RT0 混合杂交化、局部消元与骨架 Schur 补](293_hybridized_rt0_local_elimination_and_skeleton_schur_complement.md)
294. [第二百九十四章 离散 Stokes inf-sup、压力 Schur 补与精确块预条件谱](294_stokes_discrete_infsup_pressure_schur_and_exact_block_preconditioning.md)
295. [第二百九十五章 质量加权散度约束投影、压力校正与分裂误差](295_mass_weighted_divergence_free_projection_and_pressure_splitting_error.md)
296. [第二百九十六章 增广 Lagrangian、Schur 逆恒等式与罚法误差](296_augmented_lagrangian_schur_inverse_identity_and_penalty_method_error.md)
297. [第二百九十七章 Theta 时间法的 A/L 稳定与非线性收缩边界](297_theta_methods_a_l_stability_and_nonlinear_contractivity.md)
298. [第二百九十八章 BDF2 的 G 稳定、变步长零稳定与真实缺陷预算](298_bdf2_g_stability_variable_step_zero_stability_and_defect_budget.md)
299. [第二百九十九章 隐式 Runge–Kutta 代数稳定、Gauss 与 Radau 收缩结构](299_implicit_runge_kutta_algebraic_stability_gauss_radau_contractivity.md)
300. [第三百章 Radau IIA2 配点、三阶一致性与刚性阶段残量证书](300_radau_iia2_collocation_third_order_and_stiff_stage_residual_certificate.md)
301. [第三百零一章 IMEX Euler 刚性–非刚性分裂、收缩与残量预算](301_imex_euler_stiff_nonstiff_splitting_contractivity_and_residual_budget.md)
302. [第三百零二章 Lie–Strang 流分裂、交换子缺陷和收缩误差预算](302_lie_strang_operator_splitting_commutator_defect_and_contractive_budget.md)
303. [第三百零三章 指数 Euler 与 ETD2：时变源项逼近及误差预算](303_exponential_euler_etd2_time_dependent_source_and_error_budget.md)
304. [第三百零四章 指数 Rosenbrock Euler：冻结雅可比与近似作用认证](304_exponential_rosenbrock_euler_frozen_jacobian_and_residual_certificates.md)
305. [第三百零五章 辛 Euler：保持正则辛形式与谐振子修正能量](305_symplectic_euler_canonical_two_form_and_modified_oscillator_energy.md)
306. [第三百零六章 Störmer–Verlet：对称辛积分与长时间能量预算](306_stormer_verlet_symplectic_reversibility_and_long_time_energy_budget.md)
307. [第三百零七章 Euler–Maruyama：均方矩与强收敛半阶](307_euler_maruyama_mean_square_moments_and_strong_convergence.md)
308. [第三百零八章 标量 Milstein：Itô–Taylor 余项与强一阶误差传播](308_scalar_milstein_ito_taylor_defect_and_strong_order_one.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与《微分方程与科学计算》及线性代数中的矩阵范数相接，后续处理科学模型。第十一、十二章把数值求积的指数收敛率分别追溯到周期解析带与 Bernstein 椭圆。

下一批章节依学科主线安排如下。

1. 非线性方程的迭代与停止准则（良性实函数）
2. 矩阵条件数、直接与迭代法
3. 数值特征值和奇异值
4. ODE/PDE 离散化、稳定性与收敛
5. 可复现实验与前沿科学计算

第十七章由嵌套梯形层差推导 Smolyak 的误差与出生节点数，第十八章把各轴混合光滑阶转成加权截断和采样预算界。

第十九章把自适应 Simpson 的差值诊断与有导数界的误差证书分开；第二十章给出确定性积分采样的精确 Lipschitz 最坏误差及光滑类下界。

第二十一章沿求和树量出逐项舍入，区分误差与输入相消；第二十二章用精确尾差保存局部损失，并给出平衡补偿树的二阶舍入界。

第二十三章用离散余弦变换建立 Clenshaw–Curtis 正权和频率折回；第二十四章从系数衰减得到误差率，并指出嵌套差值不能单独当作误差证书。

第二十五章以改权正交和 Hermite 余项构造 Radau、Lobatto 的正权、精确次数及有方向的误差；第二十六章从嵌套正交方程算出 Gauss–Kronrod 小公式，并以正权测度的节点外逸区分嵌套设计与误差证书。

第二十七章以 Hermite–Genocchi 单纯形导数积分统一差商的合流、Hermite 插值、节点稳定性和带重数余项。

第二十八章从 Taylor 积分证明一般 Peano 核表示与导数半范数锐误差，比较符号固定和变号的求积核。

第二十九章推导任意节点差分的矩系统、节点多项式超收敛条件与对称消去；第三十章建立含确定性有界噪声的一阶两点、二阶三点差分精确 minimax 误差和最优步长。

第三十一章用两步误差式推得割线法的黄金比例阶，并解释试位法端点冻结；第三十二章把逆插值试点限制在预算允许的范围内，证明只有连续递增假设时二分的最坏求值界。

第三十三章推导 Aitken 变换的几何误差消去和带噪分母证书；第三十四章用割线误差解释 Steffensen 校正的局部二阶、特定尺度的三阶首项及不精确求值的限制。

第三十五章比较重根 Newton 的两种校正及根对函数扰动的敏感度；第三十六章推导 Halley 的三阶首项，并用分母检查和异号夹逼分开全局保证。

第三十七章用区间 Newton 同时认证标量根和缩小包围；第三十八章由预条件残差、导数包围与收缩证明方程组的局部存在唯一性。

第三十九章分析最小解的递推方向和 Miller 反推归一；第四十章用修正 Bessel 相邻阶正比值给连分式提供区间证书。

第四十一章将 Horner 舍入归到系数扰动并区分两个条件数；第四十二章证明区间 Horner 的线性宽度界，再用中心和重写认证符号。

第四十三章将 Padé 匹配化为系数方程并划清残差证书的适用范围；第四十四章用正矩构造 Gaussian 与含零端点的 Radau 界，给出有理估计的误差方向。

第四十五章由三段符号与部分分式得到 Floater–Hormann 的无实极点插值；第四十六章证明误差阶、等距条件数的对数阶与稳定求值条件。

第四十七章用 Sturm 负余式链精确实根计数；第四十八章用 Bernstein–Descartes 变号和细分给出可终止的实根隔离。

第四十九章分解乘积及和的精确尾差，得到补偿 Horner 的二阶误差；第五十章用动态尾差和舍入中点分开符号、忠实舍入与正确舍入。

第五十一章比较复步长求导的截断误差与虚部分量舍入；第五十二章用圆周投影提取 Taylor 系数，区分高阶混叠与取样噪声。

第五十三章建立 Clenshaw 反向求值的精确残差公式；第五十四章用 Reinsch 差量递推抑制端点附近的部分舍入残差。

第五十五章以凸性控制中点与梯形夹界，用割线差分配求积预算；第五十六章将最优积分区间化为有限支持斜率的凹优化。

第五十七章用 Taylor 项支配和 Rouché 定理认证复根及聚簇；第五十八章由 Weierstrass 校正量和同伦给出全局圆盘覆盖与连通簇根数。

第五十九章证明 Durand–Kerner 同步迭代的局部二阶收敛并由根数圆盘给出可检查的入口；第六十章用对数导数的相互校正建立 Aberth–Ehrlich 三阶邻域及误差公式。

第六十一章构造线性方程分量后向误差的锐证书与前向界；第六十二章以近似逆收缩、后验校正和舍入误差地板刻画迭代修正。

第六十三章用 Skeel 分量条件数导出有限相对扰动前向界；第六十四章以加权最大范数和非负比较矩阵构造收缩及向量误差包围。

第六十五章构造区间线性系统的残差包围与统一可逆证书；第六十六章验证非线性 Krawczyk 箱及半径多项式。

第六十七章建立 Poincaré–Miranda 面符号存在证书；第六十八章论证区间排除和紧域全部零点有限覆盖证书。

第六十九章用区间分支定界认证全局最小值及停止误差；第七十章建立箱约束面梯度排除及 Hessian 最小点唯一性证书。

第七十一章建立约束最小化的拉格朗日对偶下界及残差证书；第七十二章由活动集局部坐标推导 KKT、切向二阶充分性和区间根认证。

第七十三章建立投影梯度全局收缩、距离残差与更新点目标误差证书；第七十四章证明箱约束严格互补下有限活动识别及后验分类。

第七十五章建立复合凸目标近端梯度及一步不等式、收敛率与残差证书；第七十六章证明 FISTA 加速势函数及迭代次数倒数平方误差。

第七十七章用接受点与候选点的修正外推证明单调 FISTA 的全局率；第七十八章由二次增长证明周期重启几何收敛及后验残差证书。

第七十九章由局部上界验收建立回溯近端梯度与实际步长率；第八十章用步长加权参数恒等式证明可变步长单调加速势函数及平方根步长和收敛率。

第八十一章建立不精确近端梯度的次梯度残差预算与收敛；第八十二章以扰动势函数控制变步长单调加速及误差调度。

第八十三章以度量近端点建立原对偶混合梯度收敛及平均间隙；第八十四章以坚定非扩张与反射证明 Douglas–Rachford 分裂的残差与线性收敛率。

第八十五章建立一致性 ADMM 与对偶 DRS 的等价和分裂残差率；第八十六章建立遍历鞍点差和可行、目标误差证书。

第八十七章建立 Korpelevich 额外梯度法的单调变分不等式残差及遍历差；第八十八章建立 Tseng 前向–后向–前向复合包含分裂。

第八十九章建立单次新映射评价 FRB 势函数收敛与残差证书；第九十章建立可和误差预算、全序列收敛及有界比较域的遍历间隙。

第九十一章建立局部 Lipschitz 单调 FBF 回溯验收、全序列收敛与加权差证书；第九十二章建立无回溯自适应下一步斜率的全程扰动预算及收敛率。

第九十三章由两次条件无偏随机评价及鞅差建立真正的期望统一额外梯度间隙；第九十四章建立强单调随机额外梯度的末次均方率、几乎处处收敛和小批量预算。

第九十五章建立随机 Kaczmarz 的秩亏解选择、精确逐步均方与最优行概率；第九十六章建立不相容最小二乘平台、扩展行列投影耦合及收敛/后验证书。

第九十七章建立随机坐标下降的加权强凸率、采样设计、秩亏最小二乘及后验误差；第九十八章从 SVRG 无偏控制变量及梯度差估计推出周期快照收敛和评价成本。

第九十九章构造 SAGA 梯度表联合势函数与线性率；第一百章证明 SARAH 递归梯度鞅差恒等式、估计能量预算及周期梯度平方收敛。

第一百零一章建立 BFGS 正定割线、逆公式及二次有限终止；第一百零二章由 Wolfe 下降和矩阵迹行列式势函数证明全局线性率。

第一百零三章证明 L-BFGS 双循环的隐式矩阵和复杂度；第一百零四章由统一谱界建立 Wolfe 及 Armijo 全局线性率。

第一百零五章建立信赖域二次全局判据、困难情形、Cauchy 与 Dogleg 步；第一百零六章证明验收半径更新的容差复杂度及全序列一阶收敛。

第一百零七章建立三次正则化全局最优证书、困难情形和负曲率下降；第一百零八章证明自适应验收的一、二阶驻点复杂度。

第一百零九章建立正生成方向覆盖、完整轮询失败证书、无导数评价复杂度及全序列梯度收敛；第一百一十章建立有界噪声认证、固定精度尺度与自适应精度预算及平方根信息下界。

第一百一十一章建立无导数单纯形插值梯度的几何稳定性、正单纯形框架与噪声误差界；第一百一十二章建立临界性半径、自适应精度和共享半径认证梯度下降复杂度。

第一百一十三章建立无导数对称梯度与 Hessian 的认证误差和噪声幂次下界；第一百一十四章建立无导数三次正则化的真实下降、二阶停止证书与评价复杂度。

第一百一十五章建立球面随机双点梯度、平滑偏差、理想协方差与有界噪声；第一百一十六章证明随机正交批次方差、相关噪声非凸下降及评价复杂度。

第一百一十七章建立投影正交无导数凸优化期望函数误差、评价预算与边界约束区别；第一百一十八章建立强凸几何率、分阶段精度及固定噪声不可辨识下界。

第一百一十九章建立 Frank–Wolfe 无投影、对偶间隙和不精确线性子问题复杂度；第一百二十章建立单纯形远离步的强凸平方根间隙、好步与删除步计数及线性率。

第一百二十一章建立 Bregman 镜像下降、熵乘法权重与相对光滑率；第一百二十二章建立非欧氏 Mirror–Prox 单调 VI 平均间隙和熵矩阵博弈证书。

第一百二十三章建立加速随机坐标线性耦合、平方根采样与强凸重启；第一百二十四章建立并行坐标 ESO、稀疏行常数及匹配度量加速。

第一百二十五章建立复合随机块近端坐标的期望收敛及残差验收；第一百二十六章建立随机平均算子块迭代加权 Fejér 与几乎处处收敛和误差界线性速度。

第一百二十七章建立有界延迟异步随机块不动点历史势及几乎处处收敛；第一百二十八章由全局误差界证明集合距离和实际随机极限的末次线性率。

第一百二十九章建立线性 Anderson 加速与 GMRES 的条件等价、多割线及停滞反例；第一百三十章建立非线性模型二阶误差、正则化和实际残差可靠验收。

第一百三十一章建立 Broyden 最小改变量、平方账本及局部 Dennis–Moré 方向超线性；第一百三十二章建立不精确线性求解、平方可和相对割线误差的稳健局部条件与求值精度证书。

第一百三十三章建立 Gauss–Newton 的残差曲率分解、零残差二阶速度与非零残差局部判据；第一百三十四章建立 LM 阻尼谱滤波、实际下降验收、一阶复杂度和局部退阻尼二阶速度。

第一百三十五章建立非线性共轭梯度 FR 正定二次有限终止、强 Wolfe 充分下降及梯度下极限；第一百三十六章建立 HZ 代数下降、PRP+ 反例、长度重启保护及整序列复杂度。

第一百三十七章建立有限窗口非单调 Armijo 回溯、全梯度收敛及分块线性率；第一百三十八章建立 BB 谱试探、平均参考累计下降及梯度支配下线性收敛。

第一百三十九章建立谱投影梯度非单调搜索、固定尺度驻点量与法锥证书；第一百四十章建立凸及强凸目标的参考滞后控制、次线性及线性率。

第一百四十一章建立凸约束二次增长、投影误差界及非单调迭代有限长度线性率；第一百四十二章建立可变投影端点识别、分数步反例及约化 Newton 二次率。

第一百四十三章建立箱投影残差的半光滑 Newton、退化折点的统一逆界与局部快速率；第一百四十四章建立全局残差保护、后备收缩及不精确内层精度和停机证书。

第一百四十五章建立多面体投影有限闭仿射片区、半光滑 Newton 矩阵与全局残差保护；第一百四十六章建立临界锥投影 Hadamard 方向导数、线性目标扰动的临界锥正定二次规划灵敏度。

第一百四十七章建立强单调变分不等式的法映射、双射性和原变量及方程变量的双边控制；第一百四十八章建立多面体法映射 Newton 的统一逆界、循环反例、真实残差保护与精确有限终止。

第一百四十九章建立非对称变分不等式的临界锥响应及一阶预报的二阶余量；第一百五十章建立逐片区的仿射参数轨迹、并列边界事件的前向判定与有限续算。

第一百五十一章建立分支归属的可算残差证书与有误差的片区退出事件括区；第一百五十二章建立整段插值误差、共享片区快捷认证与自适应采点的有限性。

第一百五十三章建立象限互补的光滑正乘积路径、任意尺度良定性与退化/严格互补误差阶；第一百五十四章建立平滑根的移动界、曲率尺度和精确及不精确单步 Newton 续算。

第一百五十五章建立容许零斜率的平方根平衡、无除法恢复及精确残差传递；第一百五十六章建立平衡系统 GMRES 的统一残差率、重启步数和外层精度认证。

第一百五十七章建立障碍方程与法映射的线性方向等价及无逆平方根的原残差验收；第一百五十八章建立固定正障碍尺度的保正原始–对偶 Newton、紧的乘积邻域及最终完整步。

第一百五十九章建立相对中央邻域内的一步短步续算与外层复杂度；第一百六十章建立允许小平衡和线性残差的短步不变量及内层停机证书。

第一百六十一章建立二阶锥的投影、旋转方向斜率与边界方向导数；第一百六十二章建立曲线活动面的半光滑法映射 Newton、一致余量及锥顶精确性。

第一百六十三章建立半正定投影、Sylvester 导数及曲率常数的谱隙依赖；第一百六十四章以无穷小正交变换建立零特征子空间方向导数、统一一阶预报余项，并给出临界锥投影反例。

第一百六十五章建立非多面体平衡的投影方向响应方程及二阶预测认证；第一百六十六章建立非势半正定问题的谱平滑、正定中央路径及严格互补二阶偏差。

第一百六十七章建立非交换矩阵谱平滑的统一二阶曲率及单步续算尺度；第一百六十八章建立矩阵障碍逆导数、逐谱对缩放与原线性残差无除法恢复及正定步长。

第一百六十九章建立半正定原始–对偶的唯一正定合同缩放及冻结尺度校正；第一百七十章用非交换乘积的迹平方关系建立相对中央邻域的一步短步及外层复杂度。

第一百七十一章建立严格可行仿射切片下非势半正定中央路径的存在唯一性与距离认证；第一百七十二章建立等式保可行鞍点校正、Schur 补强单调以及短步乘子消去。

第一百七十三章利用严格可行参考点建立原半正定 VI 的乘子存在与全体原乘子的定量界，并区分原解唯一与乘子唯一；第一百七十四章建立最小范数等式误差校正、严格可行参考点修复与直接不可行残差认证。

第一百七十五章建立半正定暴露面压缩、VI等距等价与近面距离认证，区分压缩与原问题的乘子；第一百七十六章证明非空切片的严格可行二择一及有限面约化，并给出多级暴露与弱不可行反例。

第一百七十七章建立有限暴露链的可行误差Hölder指数、显式修复和任意链长的锐性反例；第一百七十八章建立压缩VI残差与乘子证书到原维数的传递、正交距离锐化，解释原残差小仍可能无法认证解的原因。

第一百七十九章建立对称Rayleigh–Ritz残差、已认证谱隙的极值二阶界、多重集配对与子空间方向界；第一百八十章建立近似合同分解的稳定惯性计数、逆因子残差证书和有保护的谱序号二分。

第一百八十一章建立对称Lanczos三项递推、精确Krylov不变子空间与单分量Ritz残差、浮点递推的保护性认证；第一百八十二章建立Chebyshev过滤、依赖谱隙和起始分量的极值收敛率，处理重根、提前停止与后验认证。

第一百八十三章建立移位逆的倒数谱恢复、不精确线性求解的双残差证书和固定移位角度收敛；第一百八十四章建立Rayleigh商迭代的局部三阶性、内部根奇异移位反例及以原残差保护移位/线性精度的条件。

第一百八十五章建立圆周谱投影与离散有理滤波闭式、指数误差和近投影/重数认证；第一百八十六章建立多右端复移位求解误差预算、后验秩及正交子空间误差认证、与Ritz谱覆盖的衔接。

第一百八十七章建立矩形SVD的扩张对称谱结构、成对残差认证、正规谱平方尺度和数值秩惯性阈值；第一百八十八章建立Golub–Kahan双对角化、左右Krylov和单分量Ritz奇异残差及浮点缺陷认证。

第一百八十九章建立数据左启动LSQR及CGLS子空间关系、小到大正规残差、两类终止与最小范数误差；第一百九十章建立Tikhonov源条件偏差/噪声滤波、混合Krylov梯度残差、差异原则的可达性与三项误差预算。

第一百九十一章建立截断SVD的正交偏差噪声分解、源阶统一界、两点不可辨识性下界与对角Picard条件；第一百九十二章建立一般Tikhonov的共同核唯一性、分范数稳定证书、最小惩罚解选择与限制空间偏差二阶界。

第一百九十三章建立Landweber谱滤波、方根噪声放大、源阶偏差与先验早停、半收敛反例；第一百九十四章建立差异原则的有限首次停止、谱幂插值与自适应同阶误差，并区分模型误差、数值认证和求解收敛。

第一百九十五章建立迭代Tikhonov高次残余因子、源阶饱和、噪声与不精确线性求解预算；第一百九十六章统一谱滤波资格、无源强收敛与参数噪声条件，比较四类正则化的源阶和成本。

第一百九十七章建立低秩随机范围采样的确定性谱/尾界、幂采样与指定秩截断；第一百九十八章建立独立高斯谱残差置信认证、条件概率与多轮预算、Frobenius能量估计。

第一百九十九章建立Gaussian过采样的逆Gram二阶矩及期望尾谱/幂采样误差界；第二百章建立正态平方和浓缩、球面网络统一子空间嵌入、草图最小二乘的残差和预测误差、右端遗漏反例及近似求解证书。

第二百零一章建立草图QR右预条件谱界、完整最小二乘收缩/求解预算及秩亏空间处理；第二百零二章建立杠杆分数加权抽行、Gram二阶矩、相干性及近似杠杆的认证，并区分列空间预条件与残差空间草图。

第二百零三章建立稀疏CountSketch Gram无偏性、碰撞二阶矩与嵌入概率/固定向量方差；第二百零四章建立独立探测的低秩去噪迹估计、半正定尾谱与相对误差矩阵向量积预算。

第二百零五章借助 Lanczos 矩匹配建立谱测度的正权 Gauss 型求积、精确阶次与单侧误差；第二百零六章把确定性求积误差和随机探测误差分开，给出逆迹和对数行列式的置信区间。

第二百零七章建立非正规矩阵指数的 Krylov 演化缺陷、对数范数传播及高阶显式误差证书；第二百零八章建立奇异矩阵也适用的 Phi 源项响应、增广与分离 Krylov 两种构造、分段重启的局部至全局误差预算。

第二百零九章建立矩阵指数 Taylor 缩放平方的前向与可交换后向误差、浮点平方缺陷传播；第二百一十章严格推导低阶 Padé 矩阵指数余项、反对称生成元的正交保持及线性求解原残差认证。

第二百一十一章推导非交换矩阵指数的 Fréchet 导数、二阶余项、对称谱差商及增广块计算；第二百一十二章建立绝对与相对条件数、中心差分的截断和噪声平衡、同步平方中函数及导数的耦合误差预算。

第二百一十三章用正定矩阵预解算子积分建立对数的非交换有限扰动、严格导数及二阶余项、保序性和对数行列式凹性；第二百一十四章建立逆缩放平方反双曲正切级数及可直接利用不精确正定根原残差的全局预算。

第二百一十五章建立正定平方根的变换量平方 Newton 收敛、非交换原残差与 Sylvester 校正保正证书；第二百一十六章建立满列秩极分解、最近列正交因子、矩形 Newton 迭代及原矩阵对齐误差认证。

第二百一十七章建立对称矩阵符号函数的缩放 Newton、正负谱投影和原矩阵取向证书；第二百一十八章建立 Sylvester 方程的指数积分逆界、块符号提取、非正规尺度与原方程认证。

第二百一十九章建立连续 Lyapunov 方程积分解、不可见方向判据及正定候选的带残差稳定性反向认证；第二百二十章建立低秩 ADI 的精确残差因子、移位收缩以及有限精度线性求解的残差漂移预算。

第二百二十一章建立离散 Stein 级数解、矩阵幂及原残差界、正定候选稳定认证与有限时间尾部；第二百二十二章建立 Smith 精确倍增及低秩因子压缩误差传播和独立原残差认证。

第二百二十三章证明连续代数 Riccati 的稳定根唯一和正性、Hamilton 图空间、原残差误差及稳定性证书；第二百二十四章建立 Newton–Kleinman 的稳定单调收敛、不精确更新与局部固定点存在误差认证。

第二百二十五章给出矩阵多项式伴随铅笔的有限特征对、行列式及无穷零点、原残差传递；第二百二十六章建立原系数加权最小后向误差的达到构造、简单特征值条件数和变量尺度不变性。

第二百二十七章建立对称定广义特征值的正定度量、对偶残差、原铅笔惯性及子空间泄漏认证；第二百二十八章建立双系数扰动排序界、半正定相对矩阵序、固定度量最小对称后向误差和简单根方向导数。

第二百二十九章建立广义块反迭代的图空间收缩、谱泄漏与不精确移位覆盖保护；第二百三十章建立低端谱的预条件块迹下降、扩展 Ritz 单调优化及驻点和目标覆盖的区别。

第二百三十一章建立非正规伪谱的最小奇异值、逆范数与秩一扰动等价、Jordan平方根尺度及区域认证；第二百三十二章建立拉普拉斯预解的瞬态放大下界、全谱复轮廓传播上界与有限网格认证。

第二百三十三章建立复Schur块谱重排、Sylvester分离量及不变图空间原残差；第二百三十四章建立斜谱投影的图表示、范数和轮廓等价、目标结构下交换残差的前向证书。

第二百三十五章建立三角矩阵解析函数的Parlett递推、重复谱差商和交换残差局限；第二百三十六章建立分块Sylvester函数递推误差及不精确Schur输入的轮廓误差认证。

第二百三十七章建立非正规Arnoldi Ritz原后向残差、真实谱条件与双侧信息、浮点关系认证；第二百三十八章建立调和Ritz内谱逆变换解释、精化Ritz最小原残差和低维到原问题认证。

第二百三十九章建立Arnoldi多项式重启的空间包含、谱坐标比例、目标消去风险和滤波归一化误差；第二百四十章建立隐式移位QR、多项式首列等价、截断Arnoldi关系和浮点验收。

第二百四十一章从对称 Lanczos 三对角关系推导 MINRES 的多项式极小化、不定谱偶 Chebyshev 界与奇异残量极限；第二百四十二章阐明固定正定预条件的度量、奇异选解、截断伪逆与解集距离认证。

第二百四十三章建立非对称 FOM 与 GMRES 精确残量比例、重启停滞反例及数值域收缩界；第二百四十四章推导灵活右预条件的搜索关系、秩亏终止反例、内外层误差分离与逐列真实残量预算。

第二百四十五章推导增广GMRES粗空间精确消元、限制可逆条件及不变谱块剔除；第二百四十六章建立矩阵变化后的真实像空间重认证、QR缩放、正交投影差与粗恢复缺陷界。

第二百四十七章建立多右端块Arnoldi可变宽度、块GMRES残量Gram最优性及秩亏处理；第二百四十八章推导多移位Krylov共用关系、FOM共线重启与GMRES反例、有理组合逐移位误差预算。

第二百四十九章推导BiCG双正交残量、双共轭搜索与Petrov–Galerkin条件，区分两类零分母故障；第二百五十章从BiCG多项式推导CGS全原矩阵递推、残量平方放大反例和真实残量差额预算。

第二百五十一章推导BiCGSTAB局部残量极小化、最高次系数比例与全原算子递推，区分稳定化零步故障；第二百五十二章建立双Lanczos三项关系、QMR准最小化与真实残量质量的基条件数及关系误差证书。

第二百五十三章推导主元Cholesky半正定余量、迹及元素证书、精确Nyström关系与数值误差控制；第二百五十四章建立一般矩阵交叉逼近秩消减、骨架Schur补、围边行列式和局部主元/整体残差证书的区分。

第二百五十五章建立列主元QR截断误差、数值秩双侧奇异值及列插值分解重构证书；第二百五十六章推导局部列体积交换比例、插值系数与余量界及所选列条件性认证。

第二百五十七章建立Tucker逐模正交投影、HOSVD与顺序截断平方误差及非最优反例；第二百五十八章推导TT-SVD前缀接口等距、局部尾误差正交合计及目标秩准最优界。

第二百五十九章建立CP秩与边界秩、不闭集低秩逼近反例和正则化存在性；第二百六十章推导CP-ALS列式Kronecker Gram结构、岭正则块下降与聚点驻点证书。

第二百六十一章建立TT核心规范变换、左右正交接口、核心级rounding局部与全局平方误差身份；第二百六十二章推导TT加法/逐元素积/算子作用核心公式、内积收缩及迭代舍入误差传播。

第二百六十三章推导基二FFT酉蝶形分解、逐层旋转与舍入证书；第二百六十四章建立FFT循环/线性卷积混叠、Toeplitz循环嵌入、卷积数值误差和正则化逆滤波。

第二百六十五章建立任意长度Bluestein二次相位卷积嵌入、整数相位化简及误差证书；第二百六十六章推导DST-I奇延拓、矩形Dirichlet Poisson逐频率求解与离散/连续误差分离。

第二百六十七章建立DCT-II偶延拓Neumann差分谱及零模态相容/最小范数误差证书；第二百六十八章推导周期Fourier谱微分、差分符号比较、乘积混叠与严格去混叠频带条件。

第二百六十九章推导Chebyshev–Lobatto重心微分矩阵、端点显式与数据噪声放大；第二百七十章建立二阶Dirichlet配点及最大值原理连续残量证书、有限采样与Chebyshev系数的全区间验收。

第二百七十一章建立Chebyshev系数微积分线性递推、导数加权尾部和几何衰减精确预算；第二百七十二章推导Dirichlet Green积分逆、第二类预条件及连续/离散积分残量证书。

第二百七十三章从一维椭圆弱形式推导能量投影与真实残量的精确误差尺度，辨别离散残量与连续误差；第二百七十四章构造积分Legendre导数归一基、稀疏变系数谱矩阵，给出求积精确次数、欠积分反例及组装和代数误差预算。

第二百七十五章证明平衡通量超圆能量误差恒等式、严格正反应项的配对平衡及不精确平衡预算，并处理系数界面；第二百七十六章推导谱元内部静态凝聚、界面Schur补及纯扩散有效刚度，给出离散求解能量在局部内部与界面之间的精确分解。

第二百七十七章以能量投影推导加性和乘性Schwarz子空间修正、覆盖正性和稳定分解谱界；第二百七十八章建立变分两网格平滑/逼近收缩判据，并对一维Dirichlet Poisson逐边证明网格规模无关的收缩界。

第二百七十九章从不精确粗解能量正交分解推导对称V/W循环递推、统一W循环收缩与近似逆谱夹逼；第二百八十章分析递归工作量、嵌套迭代精度尺度、一维线性有限元相邻解差及预条件残量验收证书。

第二百八十一章建立标量有限体积守恒、CFL保序、L1收缩/TVD与迎风二项扩散、真实缺陷预算；第二百八十二章建立Godunov/Rusanov通量单调性与Burgers界面传播、离散Kružkov熵不等式和其适用边界。

第二百八十三章由Minmod受限通量严格证明TVD和增量最大值原理、局部二阶条件及线性单调阶数障碍；第二百八十四章推导SSP RK2/RK3阶段凸组合、非线性Taylor阶条件、一般SSP步长与守恒预算。

第二百八十五章从有限体积单元积分矩推导WENO5三阶候选、五阶理想权重及非线性精度条件；第二百八十六章建立Jiang–Shu光滑指示器、非临界/临界权重渐近及跨间断抑制预算，辨析正则参数和保界限制。

第二百八十七章推导不连续Galerkin平流的单元守恒、Legendre质量矩阵和中心/迎风跳跃能量恒等式；第二百八十八章建立多项式迹与逆界、显式Euler反例和隐式能量恒等式、中心通量RK3充分CFL条件。

第二百八十九章构造周期扩散SIPG一致对称型、惩罚强制性和Céa型扩充范数误差，并给出惩罚不足反例；第二百九十章构造Nitsche弱Dirichlet一致性、非齐次载荷及惩罚尺度，推导单线性单元精确正定阈值和弱边界误差证书。

第二百九十一章构造一维连续通量/分片常数势混合有限元，证明离散inf-sup、交换投影、Schur正定和局部守恒误差；第二百九十二章构造二维RT0通量基、Piola映射、散度交换及图论满射、边通量守恒与块求解。

第二百九十三章推导RT0杂交化局部消元、内部骨架Schur正定及原混合方程等价；第二百九十四章建立离散Stokes inf-sup、压力Schur质量矩阵谱夹逼、精确块预条件三点谱和粘性尺度。

第二百九十五章推导质量加权散度约束投影、整体与压力分裂度量、动量残量及能量误差证书；第二百九十六章建立增广Lagrangian逆Schur恒等式、速度/压力谱权衡和单独罚法近似误差。

第二百九十七章证明Theta时间法线性A/L稳定性、阶数、内点评价非线性耗散收缩及梯形反例；第二百九十八章推导BDF2固定步长G稳定、A稳定根、变步长比值零稳定和真实缺陷联合能量预算。

第二百九十九章证明隐式Runge–Kutta代数稳定非线性耗散收缩、Gauss与Radau IIA系数和A/L稳定；第三百章建立Radau IIA2配点系数、非线性三阶Taylor条件、全空间耗散阶段可解性和刚性无关真实阶段残量预算。

第三百零一章建立IMEX Euler分量稳定性、隐式耗散resolvent、整体收缩和实际子解残量预算；第三百零二章推导Lie/Strang精确流分裂交换子缺陷、嵌套交换子常数与全程子流近似误差认证。

第三百零三章由变常数卷积的时变源项插值证明指数 Euler/ETD2 的局部与全局阶及实现误差预算；第三百零四章冻结雅可比局部线性化，证明指数 Rosenbrock Euler 的余项、扰动与近似作用认证。两章各给出五道完整配对题解。

第三百零五章构造辛 Euler 的正则子流、谐振子修正能量与稳定范围；第三百零六章证明 Störmer–Verlet 的对称性、二阶一致性、振子长时能量/相位界与状态依赖步长边界。两章各给出五道完整配对题解。

第三百零七章建立Euler–Maruyama条件矩、连续插值强半阶及几何布朗运动精确耦合误差；第三百零八章从Itô二重积分推导标量Milstein、条件局部余项和均方传播、强一阶与精确例证。两章各给出五道完整配对题解。
