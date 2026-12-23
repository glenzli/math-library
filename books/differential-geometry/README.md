# 微分流形与黎曼几何

把曲线的速度与长度转为局部坐标下的几何语言。开读需一元微积分、欧氏内积，流形章节需点集拓扑。

当前版本为扩写中的阶段稿。

## 正文

1. [正则曲线与弧长](01_regular_curves_and_arclength.md)
2. [坐标图与光滑流形](02_charts_and_smooth_manifolds.md)
3. [切空间、微分与切丛](03_tangent_vectors_and_differentials.md)
4. [余切空间与一形式](04_cotangent_vectors_and_one_forms.md)
5. [交替形式与外微分](05_exterior_forms_and_exterior_derivative.md)
6. [外微分、边界取向与 Stokes 的平面版本](06_stokes_on_rectangles.md)
7. [黎曼度量与曲线长度](07_riemannian_metrics.md)
8. [坐标域内的度量联络](08_metric_connection_on_coordinate_domains.md)
9. [坐标域中的测地线](09_geodesic_equation_in_coordinates.md)
10. [曲率张量与截面曲率](10_curvature_and_sectional_curvature.md)
11. [测地线变分与 Jacobi 场](11_geodesic_variations_and_jacobi_fields.md)
12. [指数映射、法坐标与局部最短路](12_exponential_map_and_normal_neighborhoods.md)
13. [测地完备、距离完备与 Hopf–Rinow 定理](13_completeness_and_hopf_rinow.md)
14. [第二变分、指标型与共轭点](14_second_variation_and_conjugate_points.md)
15. [Cartan–Hadamard 定理与距离的凸性](15_cartan_hadamard_and_distance_convexity.md)
16. [从 Jacobi 场读出极坐标体积和小球修正](16_polar_jacobi_density_and_small_balls.md)
17. [Ricci 下界怎样限制体积增长与直径](17_ricci_volume_comparison_and_bonnet_myers.md)
18. [沿曲面转一圈，平行搬运的箭头为何没有回正](18_surface_connection_forms_and_holonomy.md)
19. [Gauss–Bonnet：把内部曲率、边缘弯曲和角点放在一张账上](19_gauss_bonnet_with_boundary_and_corners.md)
20. [让整束测地线一起走，哪种体积不变](20_hamiltonian_geodesic_flow_and_liouville.md)
21. [从边界放出测地线，怎样数遍内部方向](21_santalo_formula_and_boundary_flux.md)
22. [把每条纤维压成一点，为什么底面的曲率反而会增大](22_riemannian_submersion_horizontal_connection_and_curvature.md)
23. [只拉长 Hopf 圆，球面上的哪些截面先变弯](23_hopf_submersion_and_berger_sphere_curvature.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)
24. [每一点都按自己的倍率放大，曲率如何记账](24_conformal_changes_of_connection_and_curvature.md)
25. [怎样把常标量曲率问题改写成一个函数方程](25_conformal_laplacian_and_yamabe_variation.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library《点集拓扑》《代数拓扑与同伦论》及后续分析教材并读。

测地线方程和 Jacobi 场刻画初始方向的局部变化。第十二章从指数映射推出小法球内径向测地线的最短性；第十三章由小球面和接点无拐角推得 Hopf–Rinow 定理，分清距离完备、测地完备与最短路的存在。它们为后续的割点、共轭点与曲率比较提供距离基础。第六章的矩形 Stokes 公式也可独立推广到带边界流形。

第十四章用第二变分区分固定端点的局部改进与全局最短，第十五章由 Jacobi 场的长度凸性证明 Cartan–Hadamard 定理和平方距离不等式。

第十六章从 Jacobi 行列式与 Riccati 等式计算小球体积；第十七章处理切割测度与极坐标截断，并证明 Bishop–Gromov 比较和 Bonnet–Myers 定理。

第十八章由联络一形式推导曲面平行搬运的回转与共形曲率；第十九章求测地曲率与外转角，并将局部转角相加为带边界与角点的 Gauss–Bonnet 公式。

第二十章把测地速度写成余切丛上的动能流，建立单位切丛的 Liouville 密度；第二十一章证明沿测地轨道分解内部体积的 Santaló 公式，并计算按边界通量抽样的平均弦长。

第二十二章建立黎曼下沉的水平联络、纤维距离和 O’Neill 曲率公式；第二十三章计算 Hopf 圆丛垂直缩放后的 Berger 球截面与 Ricci 曲率。

第二十四章逐项求共形度量的联络、截面曲率、Ricci 和标量曲率；第二十五章给出共形 Laplace 算子、体积归一变分与圆球解，区分方程、变分和存在性问题。
