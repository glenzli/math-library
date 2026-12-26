# 差分方程与泛函方程

由固定步长的数列变化入手，需要数列、矩阵和基本微积分。

当前版本为扩写中的阶段稿。

## 正文

1. [线性差分方程与初值](01_linear_recurrences_and_initial_data.md)
2. [二阶齐次差分方程](02_second_order_recurrences.md)
3. [有限差分与离散边值问题](03_finite_differences_and_discrete_boundary_values.md)
4. [差分 Green 恒等式与能量](04_discrete_green_identity_and_dirichlet_energy.md)
5. [一维差分的最大值原理](05_discrete_maximum_principle.md)
6. [高阶递推的解怎样按根和重数分开](06_higher_order_recurrences_and_resonance.md)
7. [加法关系为什么还需要正则性](07_cauchy_jensen_and_regularity.md)
8. [离散 Euler–Lagrange 方程与边界项](08_discrete_euler_lagrange_and_boundary_terms.md)
9. [一维迭代何时停在固定点，何时来回摆](09_scalar_iterations_fixed_points_and_two_cycles.md)
10. [正矩阵递推与 Perron 比例极限](10_positive_matrix_recurrences_and_perron_limits.md)
11. [不可约递推与周期类](11_irreducible_matrix_recurrences_and_cyclic_classes.md)
12. [系数每隔几步重复，怎样判断递推的长期行为](12_periodic_matrix_recurrences_and_floquet_multipliers.md)
13. [每轮输入相同，解什么时候也能每轮相同](13_periodic_forcing_and_resonance_for_recurrences.md)
14. [除以最低模态以后，差分能量为什么只剩相邻落差](14_discrete_ground_state_transform_and_gap.md)
15. [第几个差分模态，为什么正好变那么多次号](15_jacobi_eigenvector_nodes_and_signed_energies.md)
16. [只从链的左端测量，能否读回整条差分链](16_jacobi_boundary_resolvent_and_spectral_measure.md)
17. [只改一个端点，两份频率怎样确定整条链](17_boundary_rank_one_perturbation_and_two_spectra_inverse.md)
18. [Fréchet 差分与广义多项式](18_frechet_differences_and_generalized_polynomials.md)
19. [Hyers 稳定性、二进尺度与临界指数](19_hyers_stability_dyadic_scales_and_critical_exponent.md)
20. [余弦的加法公式如何逼出一个微分方程](20_dalembert_cosine_automatic_regularity_and_wilson.md)
21. [几维空间的余弦，为什么只沿一个方向变化](21_multivariate_cosines_rank_one_and_torus.md)
22. [知道所有平行四边形的平方差，就能找回双线性形式](22_quadratic_functional_equation_and_parallelogram_polarization.md)
23. [只在垂直方向相加，为什么仍能决定函数的全部形状](23_orthogonally_additive_functions_and_radial_decomposition.md)
24. [有限维平移空间与指数多项式](24_finite_translation_spaces_and_exponential_polynomials.md)
25. [采样混叠、最低递推及 Hankel 秩](25_sampled_exponentials_aliasing_and_exact_hankel_rank.md)
26. [Abel 坐标与实参数迭代](26_abel_coordinates_and_fractional_interval_iterations.md)
27. [归一化迭代与 Schröder 共轭](27_schroeder_conjugacy_by_normalized_iterations.md)
28. [缓慢收缩标量递推的幂律与临界外力](28_harmonic_step_recurrences_and_power_law_forcing.md)
29. [幂零链的对数放大与两模态共振](29_jordan_blocks_and_logarithms_in_harmonic_step_recurrences.md)

30. [第三十章　每一步的矩阵余项很小，为什么逐模态除去主幂次后仍可能变大](30_harmonic_step_systems_weighted_product_stability.md)
31. [第三十一章　逐坐标归一不能同时收敛时，怎样仍构造全部独立的幂律模态](31_summable_remainders_and_asymptotic_modal_bases.md)

32. [第三十二章　阶乘的递推关系若推广到连续自变量，怎样用对数凸性选出唯一的函数](32_gamma_function_recursion_and_log_convex_uniqueness.md)
33. [第三十三章　不用先知道 Stirling 公式，怎样从 Gamma 递推得到比值界、对数导数和细修正](33_gamma_ratio_log_derivative_and_recurrence_bounds.md)

34. [第三十四章　两个连续阶乘的乘积、倍乘关系与 Wallis 无穷积](34_beta_integral_duplication_and_wallis_product.md)
35. [第三十五章　由阶乘递推建立 Stirling 公式，并把误差精确控制在三阶](35_stirling_recurrence_remainder_and_gauss_multiplication.md)

36. [第三十六章　将整数步递推变形为 q 步尺度：q-Gamma 函数的唯一性与经典极限](36_qgamma_logconvex_recurrence_and_classical_limit.md)
37. [第三十七章　q-Gamma 的乘积关系怎样变成离散 Beta 积分：q 二项恒等式与弱收敛](37_qbinomial_jackson_beta_and_discrete_probability_limit.md)

38. [第三十八章　阶乘递推进入复平面后，怎样确定 Gamma 的全部极点及其倒数的整函数乘积](38_complex_gamma_continuation_and_weierstrass_product.md)
39. [第三十九章　Beta 积分中的互补参数为何产生正弦，Gamma 反射又如何给出三角函数无穷乘积](39_gamma_reflection_and_sine_product.md)

40. [第四十章　Gamma 对数的高阶导数为何交替变号：Hurwitz 级数、Laplace 积分与分组恒等式](40_polygamma_hurwitz_sums_laplace_integrals_and_multiplication.md)
41. [第四十一章　Gamma 比值的强单调性：Beta 积分与归一化后的 Laplace 核](41_gamma_ratio_beta_laplace_and_log_complete_monotonicity.md)

42. [第四十二章　多个 Gamma 因子的比值怎样由移位的前缀和比较](42_gamma_product_ratios_weak_majorization_and_hinge.md)
43. [第四十三章　对数完全单调性是否真的等价于核非负](43_gamma_ratio_kernel_necessity_and_integer_shift_examples.md)

44. [第四十四章　从 Gamma 比值的核非负性构造无穷可分概率分布](44_gamma_ratio_levy_density_and_infinite_divisibility.md)
45. [第四十五章　Gamma 乘积比的 Hausdorff 矩与整数移位的显式分布](45_gamma_ratio_hausdorff_moments_and_rational_laws.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与组合数学的生成函数、动力系统中的迭代及数值分析的离散化互相连接。

第六章完成高阶线性递推的重根、共振与输入卷积，第七章说明加法及中点方程在何种正则条件下只能是直线。第八章从逐段代价导出自然边界和非线性通量平衡；第九章区分局部吸引、中性收敛和单调迭代的二周期。后续可处理高维差分动力系统和更多泛函方程。

第十四章用离散正基态重写路径能量和谱隙；第十五章用带符号的能量分解核查各阶本征向量的节点数。

第十八章从等步高阶差推出混合差与广义多项式；第十九章计算近似加法的二进稳定性，并给出线性误差的反例。

第二十章证明可测余弦方程的自动正则性并求 Wilson 伴随解；第二十一章用 Hessian 秩一限制多变量频率与环面周期。

第二十二章从二次函数方程极化出对称双加映射并刻画内积范数；第二十三章通过奇偶分解与正交平面坐标，求出正交可加函数的线性、径向二次部分。

第二十四章证明有限维连续平移空间的自动光滑性及指数多项式分类；第二十五章分析等距采样的混叠，证明最小递推和 Hankel 精确秩并计算系数恢复。

第二十六章以基本轨道区间拼接 Abel 坐标和实参数迭代，区分不同迭代根；第二十七章以归一化轨道及统一导数乘积证明吸引固定点的规范 Schröder 共轭。

第三十章证明实对角主矩阵的加权可和余项乘积收敛与谱差阈值，给出普通可和却逐坐标归一发散的反例；第三十一章以相对指数的前向和、反向尾和及有界序列收缩构造所有渐近幂律基解，无需加权可和条件。

第三十二章从 Euler 积分、对数凸割线夹逼证明 Bohr–Mollerup 阶乘递推唯一性，并导出独立乘积极限；第三十三章以分数步长凸性、对数乘积导数一致收敛及带符号梯形误差求 Gamma 比值的严格界和一次相对修正。

第三十四章通过正象限和比例变量换元建立完整 Beta–Gamma 关系、Beta 矩、Legendre 倍乘、三角积分递推和独立 Wallis 极限，并由对数凸唯一性确认一般倍乘的参数依赖；第三十五章利用相邻阶乘余项的正系数级数、Wallis 归一化和尾和估计证明实 Stirling 公式，识别三阶对数修正及 Gauss 倍乘常数。

第三十六章用收敛乘积构造 q-Gamma、利用对数凸性夹逼证明递推唯一性与局部一致经典极限；第三十七章由级数系数递推证明 q 二项恒等式，建立 Jackson–Beta 积分及其准确矩，并严格区分离散概率向连续概率的弱收敛和总变差距离。

第三十八章由复 Gamma 积分及递推拼接唯一亚纯延拓，证明倒 Gamma 的整函数乘积和对数 Taylor 展开；第三十九章计算互补 Beta 积分，建立复反射及对数导数关系，再推出正弦乘积与平方、四次倒数和。

第四十章建立高阶 Gamma 对数导数的 Hurwitz 级数、严格截断尾及非负 Laplace 核，推出完全单调性与乘法恒等式；第四十一章从 Beta 积分及对数导数差严格证明 Gamma 比值和归一化比值的完全单调性，给步长一两侧的分界及首阶修正。

第四十二章把多 Gamma 比值对数导数改写为 Laplace 核，并由升序前缀和及折线函数比较证明强单调性；第四十三章以高阶 Gamma 密度局部化证明核非负为必要且充分条件，再给严格超出前缀条件的整数移位例子与失败机制。

第四十四章由 Gamma 比值非负核构造独立 Poisson 随机和、无穷可分 Laplace 变换、有限活动与原子质量及导数矩；第四十五章得到连续参数的 Hausdorff 矩递推与严格对数凸性，并证明等总和整数移位的显式有理部分分式概率密度及单位区间变换。
