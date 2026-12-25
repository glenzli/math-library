# 凸几何与离散几何

由有限点集合和凸包的图形问题入手，用最近点、支撑和分离研究凸性，经 Helly 型定理与极体进入面格，最后比较 Minkowski 和下的体积，并从平行外层读出表面积。先修为欧氏空间、线性代数与基本凸性。

当前版本为扩写中的阶段稿。

## 正文

1. [凸包与支撑函数](01_convex_hulls_and_support.md)
2. [最近点与分离超平面](02_nearest_points_and_separation.md)
3. [多面体、支撑面与冗余约束](03_polyhedra_faces_and_redundant_constraints.md)
4. [Minkowski 和与支撑函数](04_minkowski_sums_and_support_functions.md)
5. [凸集分离与支撑超平面](05_supporting_hyperplane_separation.md)
6. [Radon、Helly 与线性不相交证书](06_radon_helly_and_infeasibility_certificates.md)
7. [半空间深度、中心点与彩色 Helly](07_halfspace_depth_and_colorful_helly.md)
8. [极体与点表、约束表的互换](08_polarity_and_finite_representations.md)
9. [对偶面格与顶点图形](09_dual_face_lattices_and_vertex_figures.md)
10. [把截面对齐，体积的几次方根就变成凹的](10_brunn_minkowski_by_slices.md)
11. [给凸体包一层，如何从体积读出表面积](11_steiner_parallel_volumes_and_isoperimetry.md)

12. [平面混合面积：换一种外层，读出另一种系数](12_planar_mixed_area_and_support_functions.md)
13. [按法向分账：投影、周长与平面 Wulff 不等式](13_surface_area_measures_and_wulff_inequality.md)
14. [三维外层的二阶系数：棱角、曲率与平均宽度](14_mean_width_and_total_curvature.md)
15. [不靠外层坐标的内在体积，与平均宽度的极值](15_intrinsic_volume_valuations_and_urysohn.md)
16. [最大的内接椭球，怎样由有限个接触点作证](16_john_ellipsoid_and_contact_certificates.md)
17. [内接椭球能把任意凸体夹得多圆](17_sharp_ellipsoid_rounding_and_loewner_duality.md)
18. [只给各方向的边长，能把凸图形拼回来吗](18_planar_minkowski_existence_and_balanced_measures.md)
19. [那些法向稍有测偏，拼回的图形会差多少](19_planar_minkowski_stability_and_balanced_discretization.md)
20. [只知道一部分小组相交，能推出多少凸集共用一个点](20_fractional_helly_and_weighted_depth.md)
21. [不从原样本里挑点，怎样命中所有装得很满的凸集](21_simplex_selection_and_weak_epsilon_nets.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)
22. [把点分成几组，才能让所有凸包在同一点相遇](22_tverberg_partitions_by_tensor_lifting.md)
23. [组标签不许变，删掉多少点还能留下公共交集](23_tolerant_tverberg_and_line_threshold.md)
24. [数完顶点和棱，还有哪些面的数目已经被决定](24_dehn_sommerville_and_spherical_links.md)
25. [把顶点放在矩曲线上，哪些点会合成一个面](25_cyclic_polytopes_and_gale_evenness.md)
26. [给平面上的点加权，哪些点会在剖分中消失](26_power_diagrams_lower_subdivisions_and_hidden_sites.md)
27. [用每条对角线的折差给正则剖分定坐标](27_regular_triangulation_cones_of_convex_polygons.md)
28. [面积向量把多边形的三角剖分收进一个多胞体](28_gkz_area_vectors_and_polygon_secondary_polytope.md)
29. [结合多胞体的每个面对应固定的一组对角线](29_associahedron_face_products_and_trees.md)
30. [线段和多面体的面，怎样藏在超平面排列里](30_zonotope_faces_and_hyperplane_arrangements.md)
31. [把一条线段接上去，逐层算出线段和的体积](31_zonotope_extrusion_steiner_and_gram_volumes.md)
32. [仿射超平面不再共点，怎样用有限域算出排列多项式](32_affine_hyperplane_arrangements_and_finite_field_counts.md)
33. [室数代入负一，有界室为什么还要看排列的秩](33_affine_arrangement_bounded_regions_and_recession_cones.md)
34. [格点线段和 Ehrhart 计数与删除收缩](34_lattice_zonotope_ehrhart_fiber_deletion_contraction.md)
35. [格点线段和相对内部互反与指数](35_lattice_zonotope_interior_reciprocity_and_indices.md)
36. [图的入度如何排成一座格点多面体](36_graphical_zonotope_indegrees_and_cycle_reversals.md)
37. [森林怎样数出入度格点，桥又怎样认出最早的内部格点](37_graphical_zonotope_forest_counts_and_codegree.md)
38. [把极变换的原点放在哪里，极体积才最小](38_polar_volume_variation_and_santalo_point.md)
39. [怎样让体积与极体积相乘以后，不再偏爱任何坐标轴](39_affine_volume_products_of_simplices_and_parallelotopes.md)
40. [扩展 Catalan 排列与圆间隙计数](40_extended_catalan_arrangements_and_circular_gaps.md)
41. [扩展 Shi 排列与循环下降](41_extended_shi_arrangements_and_cyclic_descents.md)
42. [分别伸缩几个凸体，体积怎样形成一个多项式](42_minkowski_volume_polynomial_and_mixed_volumes.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与优化卷的凸函数、组合图论及数学分析中的紧性相互补充。

第八、九章从支撑不等式建立极体、对偶面格和顶点图形。第十、十一章研究 Minkowski 和下的体积与平行外层。第十二、十三章导出平面混合面积、法向测度与各向异性等周不等式的等号判定。[第四十二章](42_minkowski_volume_polynomial_and_mixed_volumes.md)从多面体共同支撑面的降维计算建立一般维数的混合体积，并把平行外层的系数与混合面积接到同一个公式。在组合方向，可从中心点继续读分数 Helly 定理和弱 $\varepsilon$ 网。

第十四章识别三维二阶外层系数的棱角、曲率与平均宽度表达；第十五章证明内在体积的估值及环境嵌入不变性，并给出平均宽度固定时的体积上界。

第十六章证明 John 椭球的唯一性与有限接触证书；第十七章从一阶和二阶约束得到最锐夹逼，证明 Löwner 椭球唯一并说明极体下的内外互换。

第十八、十九章从平衡的边长测度恢复平面凸图形，给出对法向扰动的 Hausdorff 控制及保持精确闭合的网格近似。

第二十章从相交小组的比例推出公共点的覆盖深度，并处理带权样本；第二十一章由中心点和彩色选点证明单纯形选择，再构造弱 ε 网。

第二十二章以分块提升和彩色 Carathéodory 定理证明 Tverberg 分组并核查锐性；第二十三章以一般批次上界和直线切口判据求出一维耐删分组的精确门槛。

第二十四章由链环的局部 Euler 公式证明 Dehn–Sommerville 对称；第二十五章以矩曲线、Gale 偶性与邻性求循环多胞体全部面数。

第二十六章把幂图译成抬升下凸包，计算内点显隐的权重门槛；第二十七章用边折差给凸多边形的正则剖分锥写出独立坐标，并计算跨墙时何处换对角线。

第三十二章将中央排列的删限扩展到仿射排列并用有限域计数；第三十三章使用衰退锥和共同方向商，证明总室数与相对有界室数的两个代值公式。

第三十四章用闭格点纤维的删除收缩及独立集指数乘法构造格点线段和 Ehrhart 多项式；第三十五章区分同秩与增秩的开纤维递推，证明相对内部互反及边界系数奇偶筛选。

第三十六章以切割不等式和反转有向圈辨认图线段和的入度向量；第三十七章用森林饱和和强连通定向分别数格点与确定最早的内部格点。

第三十八章以极体积的严格凸性求出 Santaló 点；第三十九章用重心坐标直接计算单纯形，并比较三种仿射族的体积积。
