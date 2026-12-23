# 地图投影的数学

本书从具体例子进入地图投影的数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [圆柱投影何时保持局部角度](01_introduction_to_mathematical_cartography.md)
2. [地图上面积保持怎样约束纬向缩放](02_map_area_distortion.md)
3. [一张以某地为中心的地图能保证哪些距离](03_azimuthal_distance_map.md)
4. [为什么这张地图上的直线恰好沿着大圆](04_gnomonic_geodesic_map.md)
5. [让罗盘恒角航线变直，要怎样拉开纬线](05_mercator_local_conformality.md)

6. [Tissot 变形椭圆：怎样同时读出尺度、面积和角度](06_tissot_indicatrix_and_distortion.md)
7. [两条标准纬线：保角圆锥与正积圆锥](07_conformal_and_equal_area_conic_projections.md)
8. [把保角带转到子午线：球面横轴 Mercator](08_transverse_mercator_on_the_sphere.md)
9. [从球面到椭球：重算保角与正积圆柱图](09_ellipsoid_metric_and_cylindrical_projections.md)

10. [把一块球面摊平，半径该怎么长](10_azimuthal_equal_area_and_conformal_scales.md)
11. [两张球极图怎样拼起来读整颗球](11_stereographic_atlas_and_area_integration.md)
12. [整张世界地图做成等积时，纬线该放在哪儿](12_sinusoidal_mollweide_and_equal_area_strips.md)
13. [同一个等积椭圆，可以弯着画经纬网](13_hammer_map_composition_inverse_and_seam.md)
14. [墨卡托图上一条直线，对应多长的实地路线](14_rhumb_line_lengths_and_winding.md)
15. [椭球测地线会在什么纬度折回来](15_clairaut_turning_points_and_geodesic_quadrature.md)
16. [沿球面边界走一圈，怎样把里面的面积读出来](16_spherical_polygon_area_boundary_primitives_and_poles.md)
17. [椭球上的边界积分怎样算，等积球为什么不能替边](17_ellipsoidal_area_quadrature_and_authalic_edge_mismatch.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用变形椭圆比较任意两个局部方向；第七章把同一套尺度计算用到 Lambert 与 Albers 双标准纬线圆锥图，并接回两种圆柱图。第八章将球面的保角带移到子午线，第九章计算椭球线元，比较椭球上的保角与正积圆柱图及等积球。后续可继续研究椭球的横轴投影与局部误差。

第十章比较球面方位图的保角和等积半径；第十一章从两张球极坐标读出过渡式、面积密度与圆直线的对应。

第十四章计算墨卡托展开中不同绕数的实地弧长；第十五章用旋转对称性求椭球测地线的转点及连续经差。
