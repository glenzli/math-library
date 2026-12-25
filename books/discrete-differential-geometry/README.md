# 离散微分几何

先处理一个可完全计算的例子，再建立离散微分几何的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [多边形的转角与离散曲率](01_discrete_differential_geometry_foundations.md)
2. [圆弧多边形逼近与曲率](02_polygonal_curvature_approximation.md)
3. [三角网格上曲率为何集中在顶点](03_triangulated_angle_defect.md)
4. [从三角网格换成多边形网格，角缺失账还对不对](04_polyhedral_dual_cell_curvature.md)
5. [折面测地线与展开](05_discrete_geodesic_unfolding.md)
6. [余切 Laplace 算子与离散 Dirichlet 问题](06_cotangent_laplacian_and_dirichlet.md)
7. [Delaunay 翻边与离散最大值原理](07_delaunay_flips_and_maximum_principle.md)
8. [三角面面积的一阶变分与平均曲率](08_area_variation_and_discrete_mean_curvature.md)
9. [顶点缩放怎样改变角缺失](09_vertex_scaling_and_curvature_jacobian.md)

10. [离散外微分、Stokes 公式与环路周期](10_discrete_exterior_derivative_and_periods.md)
11. [网格上的 Hodge 分解与余切权](11_discrete_hodge_decomposition_and_cotangent_weights.md)
12. [质量矩阵、顶点集中与离散谱](12_mass_matrices_and_generalized_eigenvalues.md)
13. [平面网格细化时特征值与特征函数怎样收敛](13_planar_mesh_dirichlet_spectral_convergence.md)
14. [Whitney 形式：把边上的增量重新画成场](14_whitney_forms_and_commuting_reconstruction.md)
15. [从棱上积分到调和场：绕洞的周期不能在细化时丢掉](15_whitney_interpolation_and_harmonic_periods.md)
16. [每个三角面都没有翻，整张圆盘还会折叠吗](16_oriented_triangles_and_disk_injectivity.md)
17. [逐层插点的圆盘，为什么正权调和映射不会翻面](17_positive_harmonic_maps_on_stacked_disks.md)
18. [放大一只圆，几个圆心之间的角度怎样变](18_tangential_circle_packing_curvature_jacobian.md)
19. [想要一组角缺失，怎样从半径里找回来](19_circle_packing_curvature_energy_and_flow.md)
20. [哪些边一起伸缩，才算是同一次顶点变形](20_length_cross_ratios_and_discrete_conformal_classes.md)
21. [旧对角线走到哪一步，才能无缝换成新对角线](21_delaunay_walls_and_ptolemy_flips.md)
22. [换掉共圆四边形的对角线，曲率导数会不会跳](22_curvature_and_cotangent_continuity_across_a_delaunay_flip.md)
23. [目标曲率刚好跨过翻边墙，局部求解还管用吗](23_local_curvature_inverse_and_newton_across_a_flip.md)
24. [网格只翻一条边，为什么整张边界响应只改一个方向](24_flip_dirichlet_to_neumann_and_green_rank_one.md)
25. [Delaunay 网格让刚度更小，为什么第一非零频率反而可能更大](25_global_delaunay_order_and_mesh_mass_counterexample.md)
26. [在顶点把边权配平，再用它把整张网格抬起来](26_maxwell_cremona_stresses_and_convex_liftings.md)
27. [给顶点加权，为什么有的点会从剖分里消失](27_weighted_delaunay_power_cells_and_stress_certificates.md)
28. [怎样用有根森林计算调和坐标的行列式](28_rooted_forest_harmonic_coordinate_determinants.md)
29. [让三个根的次序阻止整张圆盘翻面](29_convex_disk_tutte_embedding_via_root_paths.md)
30. [沿三角面送一根箭头，绕顶点回来为什么会转一个角缺失](30_mesh_parallel_transport_and_angle_defect_holonomy.md)
31. [箭头绕一圈对不上，连接 Laplace 算子的零频就会消失](31_connection_laplacian_and_twisted_cycle_spectrum.md)
32. [把多面曲面从各个方向看一遍，平均高度指标为什么是角缺失](32_polyhedral_height_indices_and_angle_defect_averages.md)
33. [曲面多一个把手，为什么平均绝对曲率至少多出一份](33_polyhedral_total_absolute_curvature_and_extrema.md)
34. [把多面体向外加厚，为什么面、棱和顶点分担不同次数](34_convex_polyhedral_offsets_and_normal_cones.md)
35. [沿所有方向看轮廓，怎样从平面周长认回棱上的弯曲](35_silhouette_edges_and_mean_width_projection.md)

36. [从不同方向看到的面积，除了平均值还能读出哪些曲面几何](36_polyhedral_brightness_tensor_and_projection_variance.md)
37. [若得到每个方向的投影面积，究竟可以反推出哪些面](37_projection_zonotope_and_antipodal_area_reconstruction.md)

38. [只给凸多边形的各边法向和长度，怎样把整条边界重新画出来](38_planar_polygon_normal_measure_and_minkowski_reconstruction.md)
39. [高维凸多面体的面积法向数据，如何从一个最大体积问题重建](39_polytope_minkowski_variational_existence_and_uniqueness.md)

40. [只沿固定法向移动多边形的边，面积的二次型为什么只有一个正方向](40_polygon_support_matrix_and_mixed_area_signature.md)
41. [多边形周长固定时，面积缺失怎样量出它离圆有多远](41_support_fourier_isoperimetric_deficit_and_polygon_limits.md)

42. [许多线段作 Minkowski 和以后，凸体的顶点和各维面究竟有多少](42_generic_zonotope_faces_and_central_arrangements.md)
43. [把线段和向外加一层圆角，所有 Steiner 系数为什么都能读自生成元的 Gram 行列式](43_rounded_zonotope_steiner_coefficients_and_gram_determinants.md)

44. [只量相邻三角形的外接圆交角，怎样算出反演不变的离散弯曲能量](44_circumcircle_angles_and_discrete_willmore_nonnegativity.md)
45. [平面 Delaunay 翻边的角差为何正是局部圆角能量，球上凸网格怎样达到零](45_planar_delaunay_circle_angles_and_inscribed_convex_meshes.md)

46. [空间闭合多边形总转角恰为一圈，为什么一定是按边界顺序走过的凸多边形](46_polygonal_fenchel_equality_and_convex_order.md)
47. [每个反演星都是凸多边形，为什么整个零能量网格必须成为凸的球内接曲面](47_discrete_willmore_zero_rigidity_from_inverted_stars.md)

48. [多面体的棱和顶点曲率怎样变成局部测度，为什么凸逼近时它们会收敛](48_local_steiner_curvature_measures_and_hausdorff_continuity.md)
49. [为了保留曲率方向，怎样把最近点和外法向一起记录并证明各向异性积分收敛](49_position_normal_support_measures_and_anisotropic_curvature.md)

50. [给定每个点应该分到的面积，怎样求出幂图的权重](50_prescribed_mass_power_diagrams_and_concave_dual.md)
51. [每个单元的点向质心移动，为什么能量下降，一维时又能多快收敛](51_centroidal_voronoi_energy_descent_and_interval_lloyd.md)

52. [把三角形摊开时，为什么 Dirichlet 能量减掉有向面积就是共形误差](52_triangle_conformal_distortion_and_signed_area.md)
53. [只钉住一条边的两个端点，怎样把曲面尽可能共形地铺开，又为何不能保证不重叠](53_anchored_least_squares_conformal_flattening_and_holonomy.md)

54. [一个三角形被拉成椭圆后，为什么 Beltrami 系数能同时记住长短轴比和主方向](54_discrete_beltrami_coefficients_and_anisotropic_tensor.md)
55. [给每个三角形指定各向异性后，怎样求出最接近的整体参数图，又为何局部要求未必能够拼接](55_weighted_beltrami_least_squares_anchors_and_length_holonomy.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第八、九章分别用面积变分和顶点缩放导出余切公式，区分嵌入位置的面积梯度与内在角缺失的雅可比。后续可考察内蕴 Delaunay 剖分、调和参数化，以及离散共形变形跨越剖分更新时的性质。

第十、十一章用离散 Stokes 公式识别环路周期，再用正权 Hodge 分解为同一周期选择最小能量代表，并说明余切权何时来自正的外心对偶长度。

第十二章直接积分三角形质量并建立两种离散谱的比较；第十三章在固定平面区域与形状正则细化下证明特征值和归一化特征函数的收敛。

第十四、十五章由重心函数重建 Whitney 形式，证明弱外微分交换与精确周期保留，再由正交投影比较连续和离散调和代表并给出收敛估计。

第十六章以有向覆盖数和内点局部开性证明圆盘全局无折叠的判据；第十七章消去三邻点内顶点，证明正权调和映射在逐三角形插点网格上给出嵌入。

第十八章从三圆外切与内切半径计算角缺失的正权雅可比；第十九章证明曲率势的尺度模刚性、顶点子集界与有解情形的流收敛。

第二十章通过内边交比拼接顶点缩放，并区分代数相容与非退化度量；第二十一章在逆尺度里定位 Delaunay 等号，证明 Ptolemy 翻边的几何条件和代数五边形关系。

第二十二章证明曲率雅可比在一次非退化翻边处连续。第二十三章给出过墙 Newton 步的局部误差界，接上闭标记曲面的全局离散一致化定理，并在双正方形球面上算出必须换边才能实现的一组角缺失。

第二十六章以对偶图上的仿射跳量证明内边应力与网格抬升的对应。第二十七章把凸性判据用于带权幂图，区分对偶段退化与站点被抬升隐藏。

第二十八章用消块与行展开得到调和坐标的有根森林行列式；第二十九章用不交根路径给一般三角圆盘的正权重心映射逐面证明非退化与保向。

第三十章沿对偶路径运输面向量，并把顶点回转与角缺失对应；第三十一章用闭路回转判断连接算子的核，并在均匀一圈上算出扭转频率。

第三十六章由投影亮度的方向张量恢复面法向二阶面积矩，并计算绝对余弦相关及精确方差；第三十七章将亮度化为投影 zonotope 的支撑函数，由梯度跳跃反演反向合并面积、求投影体体积，并用四面体和八面体给出不可辨识反例。

第三十八章以法向排序和平衡叉积证明有向边长数据的平面 Minkowski 重建；第三十九章通过支撑半空间体积导数、约束最大体积与 Brunn–Minkowski 等号建立高维多面体的存在与平移唯一性。

第四十、四十一章用固定法向支撑矩阵的惯性建立混合面积不等式和切圆多边形的最优性，再由圆周支撑函数的 Fourier 展开计算等周缺失与 Hausdorff 距离界。

第四十二章用一般位置中央超平面区域递推求任意维 zonotope 全部面数；第四十三章以线段挤出的 Fubini 公式推广到圆化体积，统一计算全部 Gram 行列式内在体积系数。

第四十四章用外接圆有向切角、顶点反演和空间闭链总转角证明离散 Willmore 能量非负且保角不变；第四十五章由平面共边对角精确识别 Delaunay 亏损，再用球内接凸多面体的切锥截面证明零能量。

第四十六章以删点角不增和高度极值唯一性证明非退化 Fenchel 等号、凸顶点及边界顺序；第四十七章由反演星共球传播及离散高度 Euler 指标，证明一般位置零圆角 Willmore 能量的全局凸内接刚性。

第四十八、四十九章以最近点外管推前和三个厚度逆插值建立局部Steiner曲率测度、凸体Hausdorff弱连续；保留位置–法向联合支持测度、核对光滑主曲率和各向异性收敛，再由偏移边界散度推出三项Minkowski恒等式。

第五十、五十一章用凹对偶和共享边的图 Laplace 雅可比研究指定质量幂图的存在唯一性；再由质心恒等式证明两种 Lloyd 交替优化的能量下降，并在一维均匀模型精确计算迭代谱及全局最优能量。

第五十二、五十三章从逐面 Dirichlet 能量与有向面积之差导出精确 Cauchy–Riemann 残差、轴比公式和边界消去；再建立边锚定最小二乘共形映射正定性、角缺失障碍，并计算等边三角形帽解和零误差双重覆盖反例。

第五十四、五十五章由仿射复导数推导 Beltrami 轴比及主向、行列式一正定张量；再证明各向异性共形残差与加权刚度、锚边最小二乘正定性及长度比闭路相容条件，构造三面扇的显式不可积反例。
