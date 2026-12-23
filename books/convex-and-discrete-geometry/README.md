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

[习题解答](SOLUTIONS.md)

## 继续阅读

与优化卷的凸函数、组合图论及数学分析中的紧性相互补充。

第八、九章从支撑不等式建立极体、对偶面格和顶点图形。第十、十一章研究 Minkowski 和下的体积与平行外层；第十二、十三章导出平面混合面积、法向测度与各向异性等周不等式的等号判定；往更高维可接着研究一般混合体积，组合方向亦可从中心点走向弱 ε 网和分数 Helly 定理。

第十四章识别三维二阶外层系数的棱角、曲率与平均宽度表达；第十五章证明内在体积的估值及环境嵌入不变性，并给出平均宽度固定时的体积上界。

第十六章证明 John 椭球的唯一性与有限接触证书；第十七章从一阶和二阶约束得到最锐夹逼，证明 Löwner 椭球唯一并说明极体下的内外互换。

第十八、十九章从平衡的边长测度恢复平面凸图形，给出对法向扰动的 Hausdorff 控制及保持精确闭合的网格近似。

第二十章从相交小组的比例推出公共点的覆盖深度，并处理带权样本；第二十一章由中心点和彩色选点证明单纯形选择，再构造弱 ε 网。

第二十二章以分块提升和彩色 Carathéodory 定理证明 Tverberg 分组并核查锐性；第二十三章以一般批次上界和直线切口判据求出一维耐删分组的精确门槛。

第二十四章由链环的局部 Euler 公式证明 Dehn–Sommerville 对称；第二十五章以矩曲线、Gale 偶性与邻性求循环多胞体全部面数。
