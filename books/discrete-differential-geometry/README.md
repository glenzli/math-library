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
