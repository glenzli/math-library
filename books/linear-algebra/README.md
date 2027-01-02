# 线性代数

把方程组和向量运算统一到线性映射的语言。开读需要高中方程和实数运算；随后进入内积、矩阵谱及数值计算。

当前版本为扩写中的阶段稿。

## 正文

1. [向量、线性方程组与消元](01_linear_systems_and_elimination.md)
2. [线性空间、基与维数](02_vector_spaces_and_dimension.md)
3. [线性映射、矩阵与换基](03_linear_maps_and_change_of_basis.md)
4. [行列式与可逆性](04_determinants_and_orientation.md)
5. [内积与正交分解](05_inner_products_and_orthogonal_bases.md)
6. [特征值、特征向量与不变子空间](06_eigenvalues_and_invariant_subspaces.md)
7. [实对称矩阵的谱定理](07_spectral_theorem_for_real_symmetric_matrices.md)
8. [奇异值分解与伸缩方向](08_singular_value_decomposition.md)
9. [最小二乘与广义逆](09_least_squares_and_pseudoinverse.md)
10. [二次型、合同与惯性](10_quadratic_forms_and_inertia.md)
11. [幂零映射的 Jordan 链](11_jordan_chains_for_nilpotent_maps.md)
12. [广义特征空间与 Jordan 分解](12_jordan_chains_general_eigenvalues.md)
13. [循环向量、伴随矩阵与主分解](13_cyclic_vectors_and_companion_matrices.md)
14. [多项式 Smith 形与有理标准形](14_polynomial_smith_form_and_rational_canonical_form.md)
15. [Schur 三角化与正规矩阵的谱定理](15_unitary_schur_and_real_quasitriangular_forms.md)
16. [极分解与最近的酉矩阵及正交矩阵](16_polar_decomposition_and_nearest_orthogonal_matrices.md)
17. [张量积、Kronecker 积与向量化](17_tensor_products_vectorization_and_singular_values.md)
18. [外幂、Cauchy–Binet 公式与体积](18_exterior_powers_cauchy_binet_and_volume.md)
19. [为什么删掉最短的奇异轴已经足够好](19_optimal_low_rank_approximation_and_equality.md)
20. [奇异值靠得住，奇异方向要看间隔](20_singular_value_perturbations_and_spectral_gap_stability.md)
21. [矩阵的特征值重了，为什么矩阵函数仍能求导](21_matrix_function_derivatives_and_divided_differences.md)
22. [矩阵平方根怎样随输入变化，接近零时又会怎样](22_matrix_square_root_sylvester_and_perturbation.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)
23. [矩阵的大小能开平方，却不一定能平方](23_loewner_order_fractional_powers_and_parallel_sum.md)
24. [两张正定矩阵之间，什么才是几何平均](24_positive_matrix_geometric_means_and_block_order.md)
25. [把两项向中间挪：优序与双随机混合](25_majorization_and_doubly_stochastic_mixing.md)
26. [知道特征值，哪些对角线仍然可以改](26_schur_horn_diagonals_and_projection_equality.md)
27. [两组子空间的夹角，要分几条方向来量](27_principal_angles_and_two_projection_blocks.md)
28. [轮流投影为何会靠近交集，以及怎样少投几轮](28_alternating_projections_and_optimal_relaxation.md)
29. [弦图、Gram 拼接与半正定补全](29_chordal_graphs_and_positive_semidefinite_completion.md)
30. [最大行列式补全与逆矩阵的零](30_maximum_determinant_completion_and_inverse_zeros.md)
31. [数值域的二阶椭圆与 Toeplitz–Hausdorff 凸性](31_numerical_range_ellipses_and_toeplitz_hausdorff.md)
32. [非正规瞬态增长与预解、伪谱](32_nonnormal_transient_growth_and_resolvent_pseudospectra.md)
33. [正元素矩阵为何只有一个占优势的正特征方向](33_positive_matrices_perron_eigenvectors_and_collatz_wielandt.md)
34. [非负不可约矩阵的周期怎样决定外围谱与矩阵幂极限](34_irreducible_nonnegative_matrices_periods_and_cyclic_limits.md)
35. [极小极大原理、交错及 Weyl 谱界](35_courant_fischer_weyl_and_hermitian_interlacing.md)
36. [任意维数的逆压缩谱](36_inverse_compression_spectra_and_nested_subspaces.md)
37. [分块消元与 Schur 补：消去一部分变量后还剩什么](37_block_elimination_and_generalized_schur_complements.md)
38. [矩阵的低秩修改：用一个小矩阵判断可逆性、行列式与解集](38_low_rank_determinants_and_small_system_updates.md)
39. [交换算子的共同特征基与联合谱投影](39_commuting_operators_and_joint_spectral_projections.md)
40. [正定度量下的广义特征值：同时合同对角化](40_definite_generalized_eigenvalues_and_joint_congruence.md)
41. [交替双线性型与成对基：为什么反对称矩阵的秩总是偶数](41_alternating_forms_and_symplectic_bases.md)
42. [Pfaffian：反对称行列式为何是一个平方](42_pfaffians_and_skew_block_elimination.md)
43. [Gershgorin 圆盘：从逐行误差估计定位矩阵的特征值](43_gershgorin_disks_and_diagonal_scaling.md)
44. [改变坐标长度如何逼近谱半径：矩阵幂的增长与收敛](44_adapted_matrix_norms_and_spectral_radius.md)
45. [矩阵指数：从幂级数到 Jordan 块和常系数方程](45_matrix_exponentials_and_constant_linear_systems.md)
46. [矩阵对数：幂零尾项、指数分支与唯一性](46_matrix_logarithms_and_branch_uniqueness.md)
47. [与给定矩阵交换的所有矩阵：从 Jordan 链逐块计算](47_matrix_commutants_and_jordan_intertwiners.md)
48. [双交换子定理：为什么与所有对称变换都交换就只剩矩阵多项式](48_single_matrix_bicommutant_and_cyclic_criterion.md)
49. [Sylvester 方程：两个矩阵之间的谱分离如何决定唯一解](49_sylvester_equations_and_spectral_separation.md)
50. [交换子方程的可解性：迹条件、循环矩阵与逐对角线恢复](50_commutator_equations_and_trace_criteria.md)
51. [斜投影与互补子空间：同一个像为什么会有不同的投影](51_oblique_projections_and_complementary_subspaces.md)
52. [投影的代数运算：交、并与联合分量什么时候可以直接从矩阵读出来](52_commuting_idempotents_and_joint_decompositions.md)
53. [复合映射的秩与满秩分解：经过中间空间时会损失多少维](53_rank_of_compositions_and_factorizations.md)
54. [对偶空间与湮灭子：用线性测量描述子空间与商空间](54_dual_spaces_and_annihilators.md)
55. [商空间与三个同构定理：忽略一个子空间后剩下什么](55_quotient_spaces_and_isomorphism_theorems.md)
56. [正合列与分裂：核与像如何组成一条可追踪的信息链](56_exact_sequences_and_splittings.md)
57. [仿射子空间与重心坐标：不指定原点也能进行线性计算](57_affine_subspaces_and_barycentric_coordinates.md)
58. [凸包与有限维分离：非负重心坐标怎样控制线段与距离](58_convex_hulls_and_finite_dimensional_separation.md)
59. [凸集的最近点投影：为什么改变输入不会被放大](59_convex_projection_and_distance_estimates.md)
60. [有限凸多胞体的顶点与支撑面：哪些点其实是冗余的](60_finite_polytopes_and_supporting_faces.md)
61. [Gram 矩阵与等距实现：知道所有两两内积，能恢复多少几何信息](61_gram_matrices_and_isometric_realizations.md)
62. [Cholesky 分解与正定枢轴：把正矩阵拆成唯一的三角因子](62_cholesky_factorization_and_positive_pivots.md)
63. [加权最小二乘与度量最短解：误差空间和参数空间可以使用不同的尺子](63_weighted_least_squares_and_metric_minimum_norm.md)
64. [等式约束下的最小二乘：从可行子空间到乘子方程](64_equality_constrained_least_squares_and_kkt.md)
65. [矩阵条件数与奇异边界：为什么有的线性方程对数据特别敏感](65_matrix_condition_numbers_and_distance_to_singularity.md)
66. [线性方程的扰动与残差：一个近似解究竟离真解多远](66_linear_system_perturbations_and_residual_bounds.md)
67. [实空间的复化与共轭不变子空间：复数计算结果什么时候能返回实空间](67_complexification_and_conjugation_invariant_subspaces.md)
68. [复空间的实化与实线性映射：怎样分开复线性和共轭线性作用](68_realification_and_real_linear_complex_maps.md)
69. [Vandermonde 矩阵与多项式插值：为什么不同节点能决定唯一多项式](69_vandermonde_and_polynomial_interpolation.md)
70. [Hermite 插值与合流 Vandermonde 矩阵：在节点上同时指定值和导数](70_hermite_interpolation_and_confluent_vandermonde.md)
71. [有限差分与二项式基：等距节点上的多项式怎样逐阶降次](71_finite_differences_and_binomial_basis.md)
72. [正交多项式与三项递推：如何在多项式空间中构造一组适合内积的基](72_orthogonal_polynomials_and_three_term_recurrence.md)
73. [高斯求积与正权重](73_gaussian_quadrature_and_positive_weights.md)
74. [多项式正交投影与有限维最小二乘](74_polynomial_orthogonal_projection_and_least_squares.md)
75. [Cauchy 矩阵与行列式](75_cauchy_matrices_and_determinants.md)
76. [指定极点的有理插值与多阶评价](76_rational_interpolation_with_fixed_poles.md)
77. [非正定正交补与根空间](77_indefinite_orthogonality_and_radicals.md)
78. [实对称型的 Witt 分解与全迷向子空间](78_real_witt_decomposition_and_null_subspaces.md)
79. [非退化对称型下的伴随算子](79_adjoints_for_nondegenerate_symmetric_forms.md)
80. [实非退化型的等距与反射](80_indefinite_isometries_and_reflections.md)
81. [离散 Fourier 矩阵与循环矩阵的对角化](81_fourier_matrices_and_circulant_diagonalization.md)
82. [多项式卷积与循环矩阵嵌入](82_polynomial_convolution_and_circulant_embeddings.md)
83. [Fitting 分解与秩的稳定](83_fitting_decomposition_and_rank_stabilization.md)
84. [Drazin 逆与群逆](84_drazin_inverse_and_group_inverse.md)
85. [Givens 旋转、Householder 反射与 QR 消元](85_givens_rotations_householder_and_qr.md)
86. [正交群的路径与 Cayley 变换](86_orthogonal_group_paths_and_cayley_transform.md)
87. [复对称矩阵的 Takagi 分解](87_takagi_factorization_of_complex_symmetric_matrices.md)
88. [复反对称矩阵的酉合同与奇异值成对](88_unitary_congruence_of_complex_skew_matrices.md)
89. [正则矩阵束与射影广义特征值](89_regular_matrix_pencils_and_projective_eigenvalues.md)
90. [正则矩阵束的 Fitting 化简](90_fitting_reduction_of_regular_matrix_pencils.md)
91. [结构秩与二分图匹配](91_structural_rank_and_bipartite_matchings.md)
92. [全幺模矩阵与整数顶点](92_total_unimodularity_and_integral_vertices.md)
93. [图关联矩阵的秩、循环与割空间](93_graph_incidence_cycle_and_cut_spaces.md)
94. [加权图 Laplacian 与矩阵树定理](94_weighted_graph_laplacian_and_matrix_tree.md)
95. [离散 Dirichlet 问题与 Schur 补](95_discrete_dirichlet_problem_and_schur_complement.md)
96. [图 Laplacian 伪逆与有效电阻](96_graph_laplacian_pseudoinverse_and_effective_resistance.md)
97. [图的代数连通度与 Rayleigh 估计](97_graph_algebraic_connectivity_and_rayleigh_bounds.md)
98. [归一化 Laplacian 与可逆随机游走](98_normalized_laplacian_and_reversible_random_walks.md)
99. [图余面积公式与阈值扫割](99_graph_coarea_and_sweep_cuts.md)
100. [有限加权图的 Cheeger 不等式](100_finite_graph_cheeger_inequality.md)
101. [Schur 逐项积与正性保持](101_schur_products_and_positive_diagonal_multipliers.md)
102. [逐项函数的正性与 Gaussian Gram 核](102_entrywise_positive_functions_and_gaussian_gram_kernels.md)
103. [欧氏距离矩阵与中心化 Gram 重建](103_euclidean_distance_matrices_and_centered_gram.md)
104. [条件负定型与指数核](104_conditionally_negative_type_and_exponential_kernels.md)
105. [主成分与中心化数据的最优投影](105_principal_components_and_centered_data_projections.md)
106. [正交 Procrustes 问题与刚性对齐](106_orthogonal_procrustes_and_rigid_alignment.md)
107. [列主元 QR 与秩揭示](107_column_pivoted_qr_and_rank_revelation.md)
108. [矩阵骨架分解与最大体积子式](108_skeleton_decomposition_and_maximum_volume_minors.md)
109. [总体最小二乘与最小值是否达到](109_total_least_squares_and_attainment.md)
110. [岭正则化与奇异值滤波](110_ridge_regularization_and_singular_value_filters.md)
111. [广义 Tikhonov 正则化与共同核](111_generalized_tikhonov_and_common_kernels.md)
112. [正则参数路径与端点极限](112_regularization_path_and_limiting_problems.md)
113. [Hankel 矩阵的秩与指数型递推](113_hankel_rank_and_exponential_recurrences.md)
114. [Prony 重建与有限数据可辨识性](114_prony_reconstruction_and_identifiability.md)
115. [重复根递推与二项式序列基](115_repeated_root_recurrences_and_binomial_sequences.md)
116. [有理生成函数与最小递推阶数](116_rational_generating_functions_and_minimal_recurrences.md)
117. [收缩矩阵的缺陷空间与酉补全](117_defect_spaces_and_unitary_completions.md)
118. [有限步幂压缩与最小酉扩张维数](118_finite_horizon_unitary_dilations.md)
119. [有限框架与典范对偶](119_finite_frames_and_canonical_duals.md)
120. [Parseval 框架与正交投影](120_parseval_frames_and_orthogonal_projections.md)
121. [框架的扰动与稳定性](121_frame_perturbation_and_stability_bounds.md)
122. [框架删去向量与杠杆值](122_frame_deletion_and_leverage_scores.md)
123. [幂迭代与移位逆迭代](123_power_iteration_and_shift_invert.md)
124. [实对称矩阵的 Jacobi 特征值法](124_symmetric_jacobi_eigenvalue_method.md)
125. [正交子空间迭代与 Ritz 值](125_subspace_iteration_and_ritz_values.md)
126. [正定矩阵的 QR 迭代](126_positive_definite_qr_iteration.md)
127. [Krylov 子空间与 Arnoldi 过程](127_krylov_spaces_and_arnoldi_process.md)
128. [Hermitian Lanczos 与矩匹配](128_hermitian_lanczos_and_moment_matching.md)
129. [GMRES 与 Krylov 最小残差](129_gmres_and_krylov_residual_minimization.md)
130. [共轭梯度与能量最小化](130_conjugate_gradient_and_energy_minimization.md)
131. [Jacobi 与 Gauss–Seidel 线性方程迭代](131_jacobi_and_gauss_seidel_linear_iterations.md)
132. [加权 Jacobi 与逐坐标松弛](132_relaxation_and_weighted_jacobi.md)
133. [正定预条件与谱等价](133_positive_definite_preconditioning_and_spectral_equivalence.md)
134. [预条件共轭梯度法](134_preconditioned_conjugate_gradient.md)
135. [三对角特征多项式与严格交错](135_tridiagonal_characteristic_polynomials_and_interlacing.md)
136. [Sturm 计数与特征值二分](136_sturm_counts_and_eigenvalue_bisection.md)
137. [Householder 相似约化与三对角化](137_householder_hessenberg_and_tridiagonal_reduction.md)
138. [移位 QR 与精确消去](138_shifted_qr_and_exact_deflation.md)
139. [矩形矩阵的 Householder 双对角约化](139_rectangular_householder_bidiagonalization.md)
140. [奇异值的对称谱表示与残差证书](140_singular_values_as_symmetric_eigenvalues.md)
141. [对称张量、齐次多项式与极化](141_symmetric_tensors_and_polarization.md)
142. [张量展开、多线性秩与张量秩](142_tensor_flattenings_and_multilinear_ranks.md)
143. [高阶奇异值分解与 Tucker 核](143_higher_order_svd_and_tucker_core.md)
144. [多线性秩近似与 HOSVD 的准最优性](144_multilinear_rank_approximation_and_quasi_optimality.md)
145. [对称张量秩与齐次多项式的幂分解](145_symmetric_tensor_rank_and_waring_decompositions.md)
146. [边界秩与张量低秩逼近的不闭性](146_border_rank_and_nonclosed_tensor_approximation.md)
147. [Hodge 星算子与有向体积](147_hodge_star_and_oriented_volume.md)
148. [外幂对偶与互补子式](148_exterior_duality_and_complementary_minors.md)
149. [可分解外向量与楔积零化子](149_decomposable_exterior_vectors_and_annihilators.md)
150. [Plücker 坐标与子空间的图坐标](150_plucker_coordinates_and_grassmann_charts.md)
151. [Plücker 角与子空间距离](151_plucker_angles_and_subspace_distances.md)
152. [子空间图坐标的变换与投影切向结构](152_grassmann_graph_transitions_and_projection_tangents.md)
153. [外乘算子与缩并算子](153_exterior_multiplication_and_contraction.md)
154. [Koszul 正合性与外代数的正交分解](154_koszul_exactness_and_orthogonal_decomposition.md)
155. [有限复形的 Hodge 分解与 Euler 维数恒等式](155_finite_complex_hodge_decomposition_and_euler_identity.md)
156. [复形上的最小二乘与调和代表](156_cochain_least_squares_and_harmonic_representatives.md)
157. [蛇引理与连接线性映射](157_snake_lemma_and_connecting_linear_maps.md)
158. [复形的短正合列与上同调长正合列](158_short_exact_complexes_and_long_exact_cohomology.md)
159. [有限余链复形的同伦与分裂](159_finite_cochain_homotopies_and_splittings.md)
160. [复形张量积与有限维 Künneth 公式](160_tensor_product_complexes_and_finite_kunneth_identity.md)
161. [有限滤过、适配基与伴随分次空间](161_filtered_vector_spaces_and_associated_graded.md)
162. [双滤过与共同适配基](162_pairs_of_filtrations_and_common_adapted_bases.md)
163. [Grassmann 空间的阶梯坐标与交维数分层](163_echelon_grassmann_cells.md)
164. [完全旗的阶梯坐标与三角双陪集](164_triangular_double_cosets_and_flag_coordinates.md)
165. [线性关系与商空间上的单值表示](165_linear_relations_and_quotient_representation.md)
166. [线性关系的复合、维数与代数对偶](166_linear_relation_composition_and_duality.md)
167. [von Neumann 迹不等式与奇异方向的匹配](167_von_neumann_trace_inequality.md)
168. [Ky Fan 变分原理与奇异值部分和](168_ky_fan_variational_principles.md)
169. [外幂、奇异值乘积与对数优序](169_singular_value_products_and_log_majorization.md)
170. [矩阵乘积的 Hölder 不等式](170_matrix_product_holder_inequalities.md)
171. [Hoffman–Wielandt 谱匹配定理](171_hoffman_wielandt_spectral_matching.md)
172. [Mirsky 奇异值稳定性与谱区间裁剪](172_mirsky_stability_and_singular_value_clipping.md)
173. [Hermitian 谱和变分与谱迹凸性](173_hermitian_eigenvalue_sums_and_trace_convexity.md)
174. [对数行列式的严格凹性与 Minkowski 行列式不等式](174_log_determinant_and_minkowski_determinant.md)
175. [逆矩阵与平方的算子凸性](175_operator_convexity_inverse_and_square.md)
176. [分数幂与对数的算子凹性](176_operator_concavity_logarithms_and_fractional_powers.md)
177. [矩阵透视与联合凸性](177_matrix_perspectives_and_joint_convexity.md)
178. [加权几何平均的联合凹性与压缩变换](178_geometric_mean_joint_concavity_and_compressions.md)
179. [矩阵多项式与伴随矩阵束](179_matrix_polynomial_companion_pencils.md)
180. [矩阵多项式的根链与无穷远特征值](180_matrix_polynomial_root_chains_and_infinity.md)
181. [非交换矩阵指数与 Lie–Trotter 乘积公式](181_lie_trotter_product_formula.md)
182. [对称矩阵指数分裂与二阶乘积逼近](182_symmetric_exponential_splitting.md)
183. [值域包含、半正定序与 Douglas 因子分解](183_range_inclusion_and_douglas_factorization.md)
184. [半正定块矩阵的收缩分解与秩](184_positive_block_matrix_contraction_factorization.md)
185. [正线性映射与单矩阵谱 Jensen 不等式](185_positive_linear_maps_and_spectral_jensen.md)
186. [完全正线性映射与 Choi 矩阵](186_complete_positivity_and_choi_matrix.md)
187. [固定秩矩阵的局部坐标与切空间](187_fixed_rank_matrix_local_coordinates.md)
188. [有界秩矩阵集合的切锥与投影](188_rank_bounded_matrix_tangent_cones.md)
189. [正矩阵的行列缩放与指定边际](189_positive_matrix_scaling_and_margins.md)
190. [Sinkhorn 交替归一化的收敛](190_sinkhorn_alternating_matrix_scaling.md)
191. [非负矩阵的同支撑缩放与完整支撑条件](191_nonnegative_matrix_scaling_and_total_support.md)
192. [支撑约束下的交替归一化与相对熵](192_support_constrained_scaling_and_relative_entropy.md)
193. [矩阵符号函数与左右半平面的谱分解](193_matrix_sign_and_spectral_splitting.md)
194. [Newton 符号迭代与 Cayley 平方变换](194_newton_matrix_sign_iteration.md)
195. [一般矩阵的主平方根与块符号函数](195_principal_matrix_square_root_and_block_sign.md)
196. [Newton 平方根迭代与 Denman–Beavers 成对迭代](196_matrix_square_root_newton_and_denman_beavers.md)
197. [Brauer 双行谱定位与 Cassini 卵形区域](197_brauer_cassini_ovals_and_spectral_counting.md)
198. [广义对角占优、比较矩阵与逆的逐项界](198_generalized_diagonal_dominance_and_inverse_bounds.md)
199. [矩阵幂迹与 Newton 系数恒等式](199_trace_powers_and_newton_identities.md)
200. [Faddeev–LeVerrier 递推与伴随矩阵谱投影](200_faddeev_leverrier_and_adjugate_projections.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

为《抽象代数》的模与张量以及《凝聚数学讲义》的分析结构提供经典有限维先修。

下一批章节依学科主线安排如下。

1. 线性映射与变换矩阵
2. 内积、正交与投影
3. 特征值、谱定理及二次型
4. 奇异值分解
5. 续册：矩阵分析、数值线性代数

第二十一章按谱块推导矩阵函数的差商导数与 Frobenius 稳定性；第二十二章用 Sylvester 方程建立平方根的一阶响应、二次余量和零谱处的半阶界。

第二十三章用逆反序、分数幂积分和最小分摊建立正矩阵序；第二十四章从块半正定刻画过渡到加权几何平均。

第三十一章以二阶椭圆证明数值域凸性并计算支持函数；第三十二章从 Hermitian 部分刻画初始瞬态增长，用预解界和 Jordan 块区分能量增长与谱扰动。

第三十五章从子空间极小极大建立压缩交错、Weyl 特征值界和低秩位置界；第三十六章由压缩多项式与嵌套超平面证明任意维数的逆压缩谱条件。

第三十七章由分块消元、Schur 补及值域条件处理线性方程、惯性与奇异半正定主块；第三十八章以 Sylvester 行列式恒等式和低维系统给出低秩修改的行列式、核、逆与全部方程解。

第三十九章用交换性与谱投影构造共同特征基、联合谱和同时上三角化；第四十章由正定度量变换证明广义谱定理、极小极大及多二次型同时合同对角化的判据。

第四十一章以交替型配对消元证明偶数秩、半维各向同性扩张与辛基补齐；第四十二章从外积推导 Pfaffian 的合同、平方和块消元恒等式。

第四十三章按最大坐标和根的连续计数证明 Gershgorin 圆盘、隔离组及对角缩放；第四十四章以适配诱导范数证明矩阵谱半径公式、幂与几何级数收敛。

第四十五章由矩阵幂级数推出指数恒等式、Jordan 块及常系数线性方程；第四十六章以幂零级数反向构造复矩阵对数、主分支唯一性及实对数条件。

第四十七章按 Jordan 块交织方程计算交换子代数维数；第四十八章用链长截断相容与多项式中国剩余定理证明单矩阵双交换子定理及循环性等价刻画。

第四十九章由差谱、Jordan 块的有限逆和迹对偶刻画 Sylvester 方程；第五十章用交换子代数建立完整迹相容条件，并给出单 Jordan 块逐副对角线的构造解法。

第五十一章用指定的互补子空间构造斜投影，并精确解释范数与最小距离的关系；第五十二章讨论交换幂等算子的联合分解、乘积判据与近邻投影的秩和相似性。

第五十三章从像与核的重叠刻画复合秩、秩界的可实现性和最小满秩分解；第五十四章以对偶基与湮灭子建立像核、和交及子空间商空间的对偶对应。

第五十五章从陪集的向量运算建立商空间、三个同构定理及不变子空间诱导算子；第五十六章从像核关系建立短正合列、分裂及其参数、交错维数与短正合交换图同构判据。

第五十七章从仿射子空间导出仿射包、重心坐标、增广秩与插值；第五十八章建立有限凸组合与单纯形、Carathéodory 降支持定理以及闭凸集最近点和外点严格分离。

第五十九章由投影变分判据建立坚定非扩张、残差平方界与平方距离的精确一阶估计；第六十章刻画有限凸包极点、最小生成集、支撑面与支撑函数半空间恢复。

第六十一章从 Gram 矩阵恢复向量组秩、最小实现和等距同构，并证明 Gram 行列式界；第六十二章用正定 Schur 补建立 Cholesky 正枢轴、前导主子式、LDL 与 QR 关系及半正定零列规范。

第六十三章用正定加权内积与参数度量扩展最小二乘及伪逆最短解，并区分半正定权；第六十四章由约束零空间、变分判据与乘子方程刻画等式约束最小二乘及块矩阵可逆性。

第六十五章从奇异值建立条件数、最坏相对扰动和最近奇异矩阵刻画；第六十六章以逆矩阵级数、同时扰动、残差双向界和秩一最小后向扰动区分数值误差的不同含义。

第六十七章从实空间复化建立核像秩、共轭不变子空间下降与实特征基判据；第六十八章从复空间实化建立复结构交换、块矩阵秩范数行列式及实线性映射的两种线性类型分解。

第六十九章从多项式评价建立 Vandermonde 行列式、Lagrange 基、Newton 增量与差商；第七十章推广到 Hermite 多阶导数评价、显式插值基和重复节点合流 Vandermonde 行列式。

第七十一章从降次有限差分与二项式基建立等距插值、无限多项式序列刻画及离散求和；第七十二章用积分 Gram 矩阵构造首一正交多项式、三项递推、实根位置及三对角谱关系。

第七十三章用正交多项式的根构造高斯求积并证明正权重、最优精确次数与唯一性；第七十四章建立积分和离散多项式投影、正规方程及高斯求积准确再现投影的次数条件。

第七十五章用公共分母和 Vandermonde 评价分解构造 Cauchy 行列式、满秩子式和显式插值逆；第七十六章建立指定极点重复倒数基、部分分式及普通和多阶评价的秩和唯一性。

第七十七章由根空间、正交补维数和限制型非退化条件刻画正交直和与投影；第七十八章用双曲平面构造实对称型 Witt 分解、全迷向子空间最大维数及任意全迷向子空间的扩张。

第七十九章从非退化配对和对偶映射建立伴随、核像及自伴投影，区分非正定型和欧氏谱定理；第八十章构造不定型等距和非迷向反射，并用归纳证明实线性等距的反射分解上界。

第八十一章用单位根几何级数建立 Fourier 矩阵幺正性、循环移位与交换矩阵共同对角化；第八十二章从多项式商环区分普通和循环卷积、补零长度和矩形 Toeplitz 循环嵌入。

第八十三章从幂的稳定核像和秩链建立 Fitting 分解及多项式投影；第八十四章用稳定像上的逆定义 Drazin 逆、证明代数唯一性和群逆判据，并区分 Moore–Penrose 伪逆。

第八十五章以 Givens 旋转和 Householder 反射构造矩形 QR 正交消元；第八十六章用旋转分解刻画实正交群连通分支及 Cayley 变换的反对称参数、逆公式和稠密性。

第八十七章用反线性对合与正半定谱建立复对称矩阵 Takagi 分解；第八十八章用反线性平方为负恒等时的正交对构造复反对称酉合同标准块与奇异值成对规律。

第八十九章由齐次行列式建立正则矩阵束射影广义特征值及移位倒数关系；第九十章以稳定核像分解有限和无穷远块，刻画无穷远几何/代数重数与移位无关子空间。

第九十一章从位置模式和行列式构造二分图匹配、结构秩与 Hall 亏量；第九十二章由列展开证明有向关联矩阵全幺模，再利用顶点列独立性和 Cramer 法则刻画整数顶点保证。

第九十三章从图关联矩阵刻画分支连通性、循环/割空间正交分解及生成森林基本循环基；第九十四章由加权图 Laplacian 能量与 Cauchy–Binet 公式建立矩阵树定理和删根正定性。

第九十五章由正权图 Laplacian 建立离散 Dirichlet 解、最大原理和边界 Schur 补；第九十六章利用 Laplacian 伪逆建立有效电阻的两个能量变分、权重单调性及树路径显式公式。

第九十七章从 Rayleigh 商建立代数连通度、割上界与边权谱单调性；第九十八章由度数归一化证明 Laplacian 谱区间、二分图端点判据及可逆懒惰随机游走的谱收敛。

第九十九章从图余面积和体积恒等式建立阈值扫割及平方能量估计；第一百章通过加权Rayleigh商、特征向量正部和扫割完整证明有限加权图 Cheeger 不等式。

第一百零一章从张量 Gram 表示建立 Schur 积正性、秩上界与正定逐项乘子；第一百零二章用非负级数证明逐项函数的正性保持，以平方根反例区分谱函数，并建立互异点 Gaussian Gram 矩阵严格正定性。

第一百零三章从双重中心化建立欧氏平方距离矩阵的正半定判据、最小实现维数及等距刚性；第一百零四章证明条件负型与全参数指数核正性的等价，包含四环反例和负型组合性质。

第一百零五章由迹优化和中心化协方差建立主成分最优投影、谱隙唯一性及数据 Gram 对偶；第一百零六章通过 SVD 求正交 Procrustes 对齐、定向旋转修正的精确代价与质心平移公式。

第一百零七章从最大剩余残差构造列主元QR、精确秩判断及误差上界；第一百零八章以可逆交叉子矩阵建立骨架分解、Schur补残差及最大体积插值系数界。

第一百零九章用增广最小奇异方向刻画总体最小二乘的最优修正、下确界及有限可达性；第一百一十章建立岭正则唯一正规方程、奇异值响应、右端稳定界与最小范数伪逆极限。

第一百一十一章以增广最小二乘、共同核和坐标变换建立广义 Tikhonov 正则化；第一百一十二章用最优性比较和有界子列论证建立参数路径单调性、残差约束最优及两个端点极限。

第一百一十三章以 Vandermonde 分解确定简单指数节点序列的 Hankel 秩与最低阶递推；第一百一十四章由两倍节点数样本建立 Prony 重建的相容性和可辨识判据及不足样本反例。

第一百一十五章从前向移位构造含重复与零根的二项式递推序列基；第一百一十六章以形式生成函数给出约分后最小递推阶数和零根重数的精确判据。

第一百一十七章由缺陷秩刻画收缩矩阵最小一步酉补全维数并给出显式双空间补全；第一百一十八章以坐标延迟和成对正交损失方向建立有限步酉扩张最小维数及多项式范数估计。

第一百一十九章从框架算子建立生成判据、最优界、典范对偶最小范数系数和全部对偶公式；第一百二十章证明 Parseval 归一化及 Gram 正交投影表征、互补框架和正交基投影表示。

第一百二十一章量化有限框架的扰动界、到非框架的精确距离及典范对偶变化；第一百二十二章由归一化子 Gram 矩阵建立删列生成性的充要判据、杠杆值与逆算子更新。

第一百二十三章由正交谱展开推导幂迭代与移位逆迭代角度收敛、Rayleigh 商误差及残差证书；第一百二十四章证明实对称 Jacobi 旋转的非对角能量精确下降与全局收敛。

第一百二十五章由图映射建立正交子空间迭代的精确投影误差与二阶 Ritz 谱界；第一百二十六章证明正定 QR 迭代与嵌套子空间等价及明确初始条件下的排序对角收敛。

第一百二十七章由 Krylov 空间增长建立 Arnoldi 上 Hessenberg 关系、精确停止与多项式向量表示；第一百二十八章由自伴结构推导 Lanczos 三项递推、Ritz 残差与最高二倍减一次的矩匹配。

第一百二十九章建立 GMRES 残差最小化、Arnoldi 小型最小二乘、有限步精确终止与多项式界；第一百三十章推导共轭梯度短递推、能量正交最优与 Chebyshev 条件数估计。

第一百三十一章建立固定矩阵迭代谱半径判据、Jacobi 与 Gauss–Seidel 对角占优收敛及正定能量下降；第一百三十二章以归一化谱和逐坐标能量推导加权 Jacobi 最优参数、SOR 精确收敛区间。

第一百三十三章由正定对称预变换与广义 Rayleigh 商建立谱等价和对角预条件界；第一百三十四章推导 PCG 原坐标递推、能量最优、谱等价误差界及整体尺度不变性。

第一百三十五章由三对角行列式递推与特征向量坐标建立不可约简单谱和严格交错；第一百三十六章从三角合同及零项规则证明 Sturm 严格/非严格计数、分块与保序特征值二分。

第一百三十七章以 Householder 相似变换建立 Hessenberg 与实对称三对角约化及谱方向恢复；第一百三十八章证明 Givens 移位 QR 结构保持、真实特征值移位的精确消去及近似分块谱界。

第一百三十九章证明矩形 Householder 左右双对角约化、Gram 三对角结构及奇异向量恢复；第一百四十章建立对称增广奇异谱、双对角增广三对角排列和严格正奇异值残差证书。

第一百四十一章由排列平均建立对称张量投影、轨道基、齐次多项式和极化纯幂张成；第一百四十二章证明各模展开的最小乘积子空间、张量秩上下界及展开秩相同而张量秩不同的反例。

第一百四十三章由各模展开谱分解建立 HOSVD 核切片正交、无损 Tucker 最小形式及非超对角反例；第一百四十四章证明多线性秩近似存在性、截断 HOSVD 误差尾界与准最优常数和非全局最优反例。

第一百四十五章刻画有系数对称秩与 Waring 幂分解、二阶秩及高阶展开下界；第一百四十六章通过显式秩二逼近秩三反例建立边界秩、普通张量秩非闭、近似不取得与分解项不紧致。

第一百四十七章以有向体积刻画 Hodge 星算子、平方及正交变换符号与广义法向量；第一百四十八章由外幂对偶推导 Jacobi 互补子式、余子式变换及各阶子式矩阵秩。

第一百四十九章由楔积零化子维数刻画可分解外向量、二向量平方外积及二次坐标关系；第一百五十章建立 Plücker 坐标单射、任意非零子式图坐标和显式可分解性核验。

第一百五十一章由外幂内积建立 Plücker 距离与投影、主角度量的比较界；第一百五十二章证明图坐标分式转换、正交投影可行一阶方向与具体投影路径。

第一百五十三章从位置交替符号建立外乘/缩并反交换、伴随及互补投影；第一百五十四章由缩并同伦证明有限 Koszul 正合、映射秩、正交分解及楔积方程最小范数解。

第一百五十五章从有限复形核像与商空间建立 Hodge 正交分解、调和代表同构和 Euler–Poincaré 维数恒等式；第一百五十六章推导 Laplacian 广义逆分量、闭向量/恰当像最小二乘与调和代表最小范数。

第一百五十七章由相容短正合列构造蛇引理连接映射、逐点证明六项正合；第一百五十八章由复形短正合列构造闭代表提升与跨次数连接映射、证明上同调长正合列及 Euler 可加性。

第一百五十九章证明余链同伦诱导映射不变、有限维复形向上同调代表分裂与拟同构的同伦逆；第一百六十章证明分次符号的张量积复形、可缩张量积和数域上 Künneth 同构及 Euler 乘法。

第一百六十一章证明有限滤过的适配基及分次映射秩的严格性判据；第一百六十二章通过交维数差分构造双滤过共同适配基并刻画完全旗的相对位置。

第一百六十三章建立 Grassmann 空间的后主元标准矩阵、交维数分层与 Plücker 零元判据；第一百六十四章证明完全旗的三角双陪集分解及逆序数坐标。

第一百六十五章证明线性关系的四个基本子空间与商同构表示；第一百六十六章通过匹配空间计算复合维数并证明代数对偶反序。

第一百六十七章由双次随机层分解证明 von Neumann 奇异值迹不等式与非退化取等，第一百六十八章建立 Ky Fan 正交标架变分、部分和范数、弱优序与扰动界。

第一百六十九章用外幂复合证明奇异值乘积、可逆对数优序及尾部乘积下界；第一百七十章证明非负乘积优序向幂和传递、矩阵乘积 Schatten Hölder 及夹乘估计。

第一百七十一章用正规特征基双随机重叠证明 Hoffman–Wielandt 谱匹配、Hermitian 有序匹配与酉轨道距离；第一百七十二章证明 Mirsky 平方误差、谱统计阈值稳定和奇异值区间裁剪最优性。

第一百七十三章由正交压缩迹变分建立 Hermitian 谱和优序、谱迹凸性与严格性；第一百七十四章用正定合同证明 logdet 严格凹性、Minkowski 行列式根不等式及取等界限。

第一百七十五章证明平方和逆的算子凸性、压缩 Jensen 与分块取等；第一百七十六章由预解积分建立分数幂及对数的算子凹性、保序和多矩阵压缩 Jensen。

第一百七十七章以归一化等距压缩证明矩阵透视的联合凸凹性与分式二次型块判据；第一百七十八章证明加权几何平均联合凹、矩形压缩和有限和压缩映射的变换界。

第一百七十九章由辅助向量构造矩阵多项式伴随束，证明多项式等价、行列式和有限谱保持；第一百八十章用截断根向量和倒序多项式证明局部根链及无穷远结构保持。

第一百八十一章用矩阵幂级数余项和非交换差分恒等式证明 Lie–Trotter 指数乘积与一阶误差；第一百八十二章通过嵌套交换子展开和对称分裂证明二阶收敛及酉性质保持。

第一百八十三章用伪逆证明有限维 Douglas 值域包含、半正定序与最小范数因子分解；第一百八十四章建立半正定块的交叉 Cauchy–Schwarz、收缩分解以及奇异值与秩的精确关系。

第一百八十五章由谱投影构造保单位正映射的单矩阵压缩 Jensen 与一般几何平均变换界；第一百八十六章建立完全正性、Choi 矩阵、最短合同和表示及二阶 Schwarz 界。

第一百八十七章用可逆子式与 Schur 消元建立固定秩矩阵的局部坐标和切空间；第一百八十八章刻画有界秩矩阵切锥、固定秩正交投影及切锥的最佳低秩近似。

第一百八十九章由对数尺度严格凸函数与紧子水平集证明严格正矩阵的边际缩放存在唯一；第一百九十章以分块最小化和下降量证明 Sinkhorn 交替归一化全局收敛。

第一百九十一章建立非负矩阵同支撑缩放、支撑分支尺度自由度与完整支撑匹配判据；第一百九十二章证明支撑约束的交替归一化收敛和相对熵最优及下降恒等式。

第一百九十三章用广义特征空间与多项式同余构造矩阵符号函数及谱投影；第一百九十四章从 Cayley 平方变换证明 Newton 符号迭代的全程合法性与收敛。

第一百九十五章由 Jordan 有限多项式和 Sylvester 方程证明主平方根存在唯一并推导块符号公式；第一百九十六章用符号迭代证明 Newton 平方根和 Denman–Beavers 成对迭代收敛。

第一百九十七章由最大与次大特征向量坐标建立 Brauer 双行谱定位、隔离根数及缩放判据；第一百九十八章用非负矩阵几何级数建立广义严格占优、比较逆的逐项界及残差估计。

第一百九十九章由形式幂级数乘积证明幂迹 Newton 恒等式与特征系数的逐级恢复；第二百章以 Faddeev–LeVerrier 递推构造余子式伴随阵多项式、逆与简单谱投影。
