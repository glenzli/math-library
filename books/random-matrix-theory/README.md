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
