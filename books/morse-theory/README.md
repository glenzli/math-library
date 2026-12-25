# Morse 理论

先处理一个可完全计算的例子，再建立Morse 理论的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [从临界点的 Hessian 到 Morse 指标](01_morse_theory_foundations.md)
2. [一维 Morse 引理](02_local_morse_lemma_in_dimension_one.md)
3. [多变量临界点怎样拆成独立平方项](03_morse_lemma_local_splitting.md)
4. [一张平面扫过环面时，哪一步添了一个洞](04_explicit_morse_handles_torus.md)
5. [从临界点数读出欧拉示性数](05_morse_alternating_cell_count.md)
6. [跨过临界值时添进哪一个胞腔](06_critical_bands_and_relative_homology.md)
7. [Morse 不等式：临界点怎样成对抵消](07_strong_morse_inequalities_and_perfection.md)
8. [两片低地要连起来，至少得翻过多高的山口](08_mountain_pass_and_sublevel_connectivity.md)
9. [整条曲线都是临界点，还能不能用平方项描述](09_morse_bott_normal_forms_and_perturbations.md)
10. [从一个临界点走向另一个：流线何时会断成几段](10_morse_smale_flow_lines_and_broken_limits.md)
11. [曲面上的 Morse 边界：给流线计数加上符号](11_morse_boundary_and_surface_homology.md)
12. [积流线与 Morse 边界里的次数符号](12_product_morse_flows_and_tensor_differentials.md)
13. [链复形中可逆的一项怎样消去一对生成元](13_algebraic_cancellation_and_filtration_limits.md)
14. [等高线压成一张图，为什么还能看见所有把手](14_reeb_graphs_and_surface_genus.md)
15. [两片低地连起来时，哪条出生记录留下](15_merge_trees_and_zero_persistence.md)
16. [给单形两两配对，什么时候真的能把它们折掉](16_acyclic_matchings_and_simplicial_collapses.md)
17. [两棵互不抢边的树，怎样把曲面网格压到最少几张胞腔](17_surface_tree_cotree_discrete_morse_models.md)
18. [被配掉的单形不见了，边界如何沿梯度路径改道](18_integral_morse_differentials_from_gradient_paths.md)
19. [孔洞存活多久，怎样从边界矩阵读出整组条带](19_persistence_barcodes_from_filtered_boundary_reduction.md)
20. [有限持久条带的瓶颈稳定](20_finite_barcode_bottleneck_stability_and_endpoint_paths.md)
21. [用共同对应比较 Rips 持久条带](21_rips_persistence_under_metric_correspondences.md)
22. [把 Morse 函数放进微分算子的系数，怎样从谱里读出临界点指标](22_witten_deformation_quadratic_models_and_hermite_spectrum.md)
23. [在圆周的每座局部谷底附近，为什么能找到一个低能量方向](23_witten_laplacian_on_circle_and_exponential_rayleigh_bounds.md)
24. [实 Grassmann 流形上的迹函数与 Morse 指标](24_real_grassmannian_trace_morse_hessian_and_indices.md)
25. [Grassmann 负梯度流的线性表示与主元胞](25_grassmannian_linear_gradient_flow_and_echelon_cells.md)
26. [重特征值怎样把 Grassmann 临界点连成临界子流形](26_repeated_grassmann_spectra_and_morse_bott_indices.md)
27. [复 Grassmann 流形的偶数维核心盘与整数同调](27_complex_grassmannians_even_handles_and_integral_homology.md)
28. [复二平面空间为什么含有两种完全不同的射影平面](28_plucker_quadric_and_two_families_of_planes.md)
29. [数三次几何相交，把偶维同调补成整系数杯积](29_grassmannian_integral_intersection_and_cup_ring.md)
30. [把一面完整的旗子扫过去，下降方向为什么是排列的逆序](30_full_flag_morse_indices_and_inversions.md)
31. [依次选线，怎样把完整旗的整数杯积补出来](31_full_flag_integral_ring_and_vandermonde_integration.md)
32. [让 Lagrange 平面在坐标轴间转动，下降方向为什么由符号位置计数](32_lagrangian_grassmannian_trace_and_weighted_indices.md)
33. [一串镜像固定点，怎样证明 Morse 计数在模二下刚好无损](33_lagrangian_grassmannian_smith_perfectness_and_orientation.md)
34. [只用两根轴转一点，怎样读出旋转群上的 Morse 指标](34_rotation_trace_height_and_procrustes_morse.md)
35. [奇异值重合时，零 Hessian 方向怎样变成一座临界流形](35_repeated_singular_values_and_rotation_bott_strata.md)

36. [只选出一部分正交轴时，Morse 指标怎样读出标架空间的同调](36_stiefel_rectangular_height_and_mod_two_perfection.md)
37. [只要部分轴没有被数据确定，临界点就会变成怎样一座标架流形](37_stiefel_rank_deficiency_and_bott_critical_strata.md)

38. [从实标架换成复标架，Morse 指标为什么恰好拼成一个外代数](38_complex_stiefel_trace_height_and_integral_exterior_ring.md)
39. [复标架的奇异值重复时，临界子流形的计数为何仍恰好完整](39_complex_stiefel_morse_bott_blocks_and_perfection.md)

40. [从复子空间换到四元数子空间，为什么核心盘的维数每次跳四格](40_quaternionic_grassmannian_morse_and_projective_bundle.md)
41. [把四元数空间依次拆成有序直线，Morse 指标和整数杯积怎样互相核对](41_quaternionic_flags_coinvariant_ring_and_morse_inversions.md)

42. [实完整旗的下降方向只有一维，为什么模二 Morse 复形仍然完美](42_real_full_flags_mod_two_morse_perfection_and_quaternion_cover.md)
43. [把许多连续的旗层合并成大块，怎样算出实部分旗的杯积与可定向性](43_real_partial_flags_mod_two_ring_and_orientability.md)

44. [圆球上固定两端的测地线走得越长，为什么能量下降方向就越多](44_round_sphere_fixed_endpoint_energy_and_conjugate_index.md)
45. [自由环路里的大圆每多走一圈，为什么形成整族新的 Morse–Bott 临界点](45_round_sphere_free_loop_bott_index_and_negative_bundles.md)

46. [两端之间有无穷多条测地线，怎样知道它们真的给出不同的同调类](46_path_loop_serre_homology_and_morse_indices.md)
47. [把两条环路先后走完，为什么奇偶维球面得到不同的杯积环](47_loop_sphere_pontryagin_and_divided_power_cohomology.md)
48. [断裂流线怎样给出整数 Morse 边界](48_oriented_morse_boundary_and_cellular_comparison.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第 6 章补出临界带的核心盘收缩及相对同调，第 7 章用逐层连接映射推导强弱 Morse 不等式；第 8 章从次水平集的连通性求山口临界值，第 9 章把局部平方形延伸到非孤立的临界子流形，计算切向扰动为何只改变相应的指标部分。

第十、十一章用正则截面描述梯度流线及其断裂，证明相邻指标的有限性，然后从曲面的相对核心和极大值帽盘读出带符号边界并计算整数同调。

读完这两个低维模型可接第四十八章。它用指标差二的流线紧化解释边界平方为零，再用不稳定盘边界的局部度比较一般 Morse 链与胞腔链。所需的带角紧化、定向和胞腔附加是精确列出的外部输入。实射影三空间的例子同时给出非零整数边界及一对断裂端点，适合与第十二章的积定向并读。

第十二、十三章用积流线的定向推出张量边界，并计算整数挠元；随后区分单位矩阵消对、同等级的有过滤消对，以及实际的几何消对。

第十四章把简单 Morse 函数的等值分支压成 Reeb 图，由三叉与端点读出闭定向曲面的亏格；第十五章比较子水平合并树，用早生代表与点类差证明零维持久条带及跨层秩公式。

第十六章用无环匹配的块顺序建立离散 Morse 胞腔模型；第十七章用树与对偶树在曲面三角剖分中构造这些匹配，并直接给出有边界情形的塌缩序列。

第十八至二十一章完成离散 Morse 边界和有限持久条带的计算与稳定性。第二十二、二十三章进入 Witten 变形，从 Euclidean 二次临界模型的精确谱读出指标，再在圆周上以截断形式证明指数小特征值的变分下数界及准确零核。

第二十四至二十七章用 Grassmann 流形上的迹函数把临界点、梯度流和同调连起来。由图坐标区分重谱下的切向零方向与法向下降方向，再借复子空间的偶数维核心盘计算整数同调。

第二十八章将 $\operatorname{Gr}_{\mathbb C}(2,4)$ 写成 Plücker 二次曲面并分类其线性平面；第二十九章用两族平面的横截交、超平面限制和典范丛的零集恢复整系数杯积。

第三十章在完整旗上把迹函数的指标化为两倍逆序数；第三十一章沿射影丛塔恢复整数杯积，再用 Vandermonde 取系数计算顶维交数。

第三十六章分离部分正交标架的内旋与外转 Hessian，并利用交换对合的 Smith 不等式得到实 Stiefel 流形模二完美性；第三十七章分类重复和零奇异值下的全部 Morse–Bott 临界流形、正常指标与矩形配准最优族。

第三十八章计算复 Stiefel 矩形迹高度的奇数指数权，以无 Euler 类球丛及 Leray–Hirsch 独立得到整系数外代数；第三十九章分类重复谱与亏秩 Morse–Bott 临界族，逐块多项式恒等式证明模二完美计数。

第四十、四十一章以实迹计算四元数 Grassmann 和完整旗流形的四倍 Morse 指标，由球面丛与逐次选线得到整射影丛公式、旗流形余不变式环和 Vandermonde 顶维积分。

第四十二章计算完整实旗的实Morse逆序指标、射影塔模二环及三维四元数覆盖挠同调；第四十三章证明部分实旗的模二完美性、块特征类环呈示和可定向奇偶判据。

第四十四、四十五章以球面路径能量的归一化变分及 Fourier 模态求固定端点、自由环路的精确指数与零度，再识别 Stiefel 临界族切空间、Morse–Bott Hessian 与定向负丛，计算圆球闭测地线迭代指数。

第四十六章以两列 Serre 谱序列独立计算基点环路同调，补足路径能量的紧性并验证 Morse 胞腔边界；第四十七章用环路作用的微分兼容性证明 Pontryagin 环，按奇偶符号推导整杯积与模素数除幂结构。
