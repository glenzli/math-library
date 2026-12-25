# 解析组合学

从树和有理生成函数出发，读出系数的增长与振荡，再用指数生成函数研究带标号分块和均匀置换的循环。

当前版本为扩写中的阶段稿。

## 正文

1. [解析组合学的对象与第一个例子](01_introduction_to_analytic_combinatorics.md)
2. [主极点怎样决定系数的首项](02_dominant_simple_poles.md)
3. [系数什么时候会按余数类轮流变化](03_rational_counting_periods.md)
4. [平方根型生成函数的系数为什么多一个幂次](04_transfer_square_root_coefficients.md)
5. [多极点叠加与系数振荡](05_two_pole_periodic_coefficients.md)
6. [带标号的组合、分块与指数公式](06_labelled_products_and_exponential_formula.md)
7. [置换的循环与 Poisson 极限](07_permutation_cycles_and_poisson_limits.md)
8. [Lagrange 反演与带标号树](08_lagrange_inversion_and_labelled_trees.md)
9. [Prüfer 双射与指定森林](09_prufer_codes_and_prescribed_forests.md)
10. [根树的奇点与平方根展开](10_rooted_tree_singular_expansion.md)
11. [随机带标号树的叶与最大度](11_random_labelled_tree_degree_statistics.md)
12. [带标号树的标记路径与随机距离](12_marked_paths_and_random_tree_distances.md)
13. [按度数标记与条件高斯极限](13_degree_marking_and_conditional_gaussian_limits.md)
14. [随机带标号森林，为什么平均只多出半棵树](14_labelled_forest_components_and_power_law_convolution.md)
15. [取走最大的一棵树，留下哪些小树](15_labelled_forest_giant_tree_and_poisson_remainder.md)
16. [给树多一条边以后，唯一的圈怎样计数](16_labelled_unicyclic_graphs_cycle_decomposition_and_counts.md)
17. [随机单圈图的圈长，为什么只到平方根尺度](17_unicyclic_cycle_length_half_normal_limits.md)
18. [给树多两条边后，只剩三种可以加长的内核](18_bicyclic_graphs_and_kernel_decomposition.md)
19. [随机双圈图的二核：尺度未变，分布已变](19_random_bicyclic_cores_and_weighted_square_root_limits.md)
20. [大次幂系数的鞍点与格步幅](20_large_powers_saddle_points_and_lattice_span.md)
21. [多元系数、协方差与格体积](21_multivariate_coefficients_and_lattice_covolumes.md)
22. [长循环的折棒耦合与排序极限](22_permutation_cycle_stick_breaking_and_ranked_limit.md)
23. [最长循环的 Dickman 延迟方程](23_longest_permutation_cycle_and_dickman_delay_law.md)
24. [只留单点和成对标签：对合与 Poisson 条件化](24_labelled_involutions_and_poisson_conditioning.md)
25. [对合的不动点有多少：平方根中心与奇偶格点](25_involution_fixed_point_parity_local_limits.md)
26. [有界 Dyck 路径：转移矩阵与两道反射墙](26_bounded_dyck_paths_transfer_and_two_walls.md)
27. [随机 Dyck 路径的高度尺度与 theta 分布](27_dyck_height_scaling_and_theta_distribution.md)
28. [Dyck 路径每多抬高一段，面积生成函数怎样记账](28_dyck_area_carlitz_riordan_polynomials_and_exact_mean.md)
29. [面积的方差为什么是三次量级，而不是均值的平方根](29_dyck_area_second_moment_and_sharp_variance_scale.md)
30. [带水平步的路径怎样给出 Jacobi 连分数与矩](30_weighted_motzkin_paths_and_j_fraction_moment_hankel.md)
31. [有限 Jacobi 矩阵为什么给出最高阶的求积与 Padé 近似](31_jacobi_truncation_gaussian_quadrature_and_pade_exactness.md)
32. [随机函数图的循环核心为什么只有平方根量级](32_random_mapping_cycle_rooted_trees_and_rayleigh_core.md)
33. [随机函数的分量数为什么在对数尺度上呈高斯涨落](33_random_mapping_components_conditioned_permutations_and_clt.md)
34. [Ewens 置换的循环权重：新开一圈，还是插进原来的一圈](34_ewens_permutation_weights_and_small_cycle_limits.md)
35. [Ewens 循环的 Beta 断棒：先拿走一圈，再分剩下的标号](35_ewens_beta_binomial_stick_breaking_and_power_sums.md)
36. [Dobiński 公式和空盒：先随机选盒，再得到均匀集合分拆](36_dobinski_bell_numbers_and_poisson_empty_boxes.md)
37. [Bell 数的离散鞍点：盒数的高斯涨落怎样传给块数](37_bell_discrete_saddle_and_partition_block_fluctuations.md)
38. [Bell 数的统一移位：分拆的最大块为何约为对数的 $\,\mathrm e\,$ 倍](38_bell_uniform_shifts_and_largest_block_scale.md)
39. [最大块的晶格极值：到达临界大小的块数趋于 Poisson](39_partition_largest_block_lattice_extremes.md)
40. [整数分拆的 Boltzmann 模型：先独立选各部件，再锁住总和](40_integer_partition_boltzmann_geometric_occupancies.md)
41. [分拆数的对数渐近：不求一个整数点，也能定下指数常数](41_log_partition_asymptotics_by_tilting_and_monotonicity.md)
42. [Euler 乘积的奇点与前因子：把零点附近的一格账单单独算](42_euler_partition_product_singular_trapezoid_prefactor.md)
43. [分拆总和的局部极限：从 Fourier 反演找回完整的 Hardy–Ramanujan 常数](43_partition_local_limit_and_hardy_ramanujan_asymptotic.md)
44. [彩色分拆的局部极限：把几何占位复制成几层](44_colored_partitions_local_limit_and_small_multiplicities.md)
45. [互异部件的 Bernoulli 鞍点：删去重复后，常数怎样改变](45_distinct_partitions_bernoulli_saddle_and_fixed_sizes.md)
46. [整数分拆的最大部件：从独立删尾到 Erdős–Lehner 极限](46_integer_partition_largest_part_erdos_lehner.md)
47. [极端部件的 Poisson 点数：不只最大值，整段尾巴都能保留下来](47_partition_extreme_parts_poisson_and_conditioning_tv.md)
48. [Ferrers 图的极限形状：从独立重数画出一条确定曲线](48_uniform_partition_ferrers_limit_shape.md)
49. [分拆轮廓的条件高斯波动：固定面积会减掉一条协方差方向](49_partition_profile_conditioned_gaussian_fluctuations.md)
50. [让小部件和极端部件一起穿过固定总和](50_partition_small_and_extreme_parts_joint_transfer.md)
51. [分拆的最长行和最高列：边际相同，极限却彼此独立](51_partition_largest_part_and_length_asymptotic_independence.md)
52. [多个主奇点怎样共同决定系数](52_singularity_transfer_and_multiple_dominant_points.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第四章给出幂函数的系数模型，第五章用部分分式处理多个主极点，第十章在根树例子中证明单点复域余项估计。读过这三章后，可直接读第五十二章，由单点或多个同模奇点的局部展开求系数，再用第十六章的单圈图生成函数练习对数传递。

第八、九章分别用 Lagrange 反演和 Prüfer 双射计算带标号树，再按指定的度数、边和根集细分森林计数。第十章从根树方程推出平方根奇点和带余项的系数估计；第十一章计算随机标号树的叶数、典型点度数和最大度。下一步可考察树的高度与按顶点标记的双变量生成函数。

第十二章以标记路径求出两点距离的精确分布及尺度，第十三章保留 Prüfer 占位总数约束，给出有限组度数计数的联合高斯极限。

第二十章用匹配半径、主弧展开与整数步幅求大次幂系数；第二十一章把方法扩展到协方差及格指标。

第二十八章用首次回零建立 Dyck 路径面积的 Carlitz–Riordan 多项式并精确求均值；第二十九章由二阶阶乘矩求得方差系数和非高斯的下支撑约束。
