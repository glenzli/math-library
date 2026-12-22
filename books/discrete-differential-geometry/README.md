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

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第八、九章分别用面积变分和顶点缩放导出余切公式，区分嵌入位置的面积梯度与内在角缺失的雅可比。后续可考察内蕴 Delaunay 剖分、调和参数化，以及离散共形变形跨越剖分更新时的性质。

第十、十一章用离散 Stokes 公式识别环路周期，再用正权 Hodge 分解为同一周期选择最小能量代表，并说明余切权何时来自正的外心对偶长度。
