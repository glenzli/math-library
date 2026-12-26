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
18. [椭球上的保角圆锥：真尺度线应放在哪儿](18_ellipsoidal_lambert_and_minimax_scale.md)
19. [椭球等积圆锥：斜率也要跟着调](19_ellipsoidal_albers_and_minimax_anisotropy.md)
20. [地物沿斜方向延伸，怎样把保角带转过去](20_oblique_mercator_and_great_circle_fitting.md)
21. [最坏变形由哪几个点决定，中央比例又该怎样选](21_minimax_spherical_belts_and_scale_calibration.md)
22. [从直角坐标找回参考椭球的足点和高度](22_cartesian_ellipsoid_normal_height_and_inverse.md)
23. [以站点为原点：同高点为什么落在切平面下](23_local_east_north_up_and_curvature_sag.md)
24. [球面最近点划分为什么与空间凸包互为对偶](24_spherical_voronoi_normal_cones_and_delaunay_faces.md)
25. [球面最近点网格的面积和最远空白怎样精确计算](25_spherical_voronoi_area_and_covering_radius.md)
26. [球面区域的向量面积与代表点的质心改进](26_spherical_vector_area_and_centroidal_quantization.md)
27. [给球面分区预定面积：加权最近胞的凸对偶](27_weighted_spherical_cells_and_prescribed_area_duality.md)
28. [站点权重动一点，面积从哪一条边换过去](28_spherical_cell_boundary_derivatives_and_graph_laplacian.md)
29. [要求一个球面区域多分一点，代价和权重要改多少](29_prescribed_spherical_area_sensitivity_and_transport_cost.md)
30. [第三十章　把球面凸多边形的内向法向当作顶点，为什么面积会变成周长](30_spherical_convex_polygon_polar_area_perimeter_duality.md)
31. [第三十一章　沿球面凸区域的外法向移动时，面积和周长如何一起改变](31_spherical_convex_parallel_area_and_smooth_polar_law.md)

32. [第三十二章　随机大圆穿过球面图形的次数，为什么能给出边界长度](32_spherical_crofton_arc_crossing_and_convex_perimeter.md)
33. [第三十三章　两个球面凸多边形随机转动后相交的概率，如何由面积和周长决定](33_spherical_convex_polygon_random_rotation_kinematic_formula.md)

34. [第三十四章　当球面地图的区域不再凸时，随机相交公式为什么需要 Euler 特征](34_spherical_polyconvex_euler_valuation_and_kinematic_formula.md)
35. [第三十五章　多个球面区域分别随机旋转，重叠概率和覆盖区域的平均拓扑怎样递推](35_independent_spherical_rotation_multiple_intersection_and_coverage.md)

36. [第三十六章　只给球面三角形的三个单位向量，怎样用一个行列式直接算出有向面积](36_spherical_triangle_solid_angle_determinant_formula.md)
37. [第三十七章　空间线性变换再投回球面，如何准确知道每一片区域的面积变形](37_radial_spherical_projective_maps_and_area_jacobian.md)

38. [第三十八章　如果把立体投影的平面比例改一下再贴回球面，哪些地区会变大](38_axial_stereographic_dilation_and_spherical_cap_area.md)
39. [第三十九章　把球面坐标作复分式变换，怎样直接读出全域共形尺度与两点弦长](39_mobius_sphere_metric_chordal_and_global_scale.md)

40. [第四十章　在球面上只选有限个采样点，怎样使一定次数以内的多项式积分全部精确](40_spherical_gauss_longitude_cubature_and_rank_bounds.md)
41. [第四十一章　用正多面体的顶点取球面平均，为什么有的六个点已精确到三次，有的十二个点精确到五次](41_platonic_spherical_designs_and_antipodal_moments.md)

42. [第四十二章　不预设反足对称，奇次数球面求积为何仍需足够多的节点](42_positive_odd_spherical_cubature_hemisphere_rank_and_antipodality.md)
43. [第四十三章　当节点数达到秩下界，再生核怎样强制球面节点的夹角](43_tight_spherical_cubature_reproducing_kernel_and_low_degree_obstructions.md)

44. [第四十四章　不再要求节点数恰好最少，怎样用再生核能量衡量球面求积的误差](44_weighted_spherical_kernel_frame_defect_and_stability.md)
45. [第四十五章　当球面求积仅比秩下界多一个节点时，缺失的一维空间如何约束全部夹角](45_one_excess_node_cubature_rank_one_complement.md)

46. [第四十六章　把任意球面正测度的多项式积分压缩到有限节点：矩凸包与仿射消元](46_positive_cubature_compact_moments_and_affine_compression.md)
47. [第四十七章　精确积分多项式为什么足以逼近一般球面函数：正核逼近与求积误差](47_spherical_polynomial_approximate_identity_and_cubature_error.md)

48. [第四十八章　更尖锐的球面正多项式核：从平方根尺度到反次数尺度](48_spherical_jackson_positive_polynomial_kernel.md)
49. [第四十九章　正球面求积的概率耦合、运输误差与球冠偏差](49_positive_spherical_cubature_transport_and_cap_discrepancy.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用变形椭圆比较任意两个局部方向；第七章把同一套尺度计算用到 Lambert 与 Albers 双标准纬线圆锥图，并接回两种圆柱图。第八章将球面的保角带移到子午线，第九章计算椭球线元，比较椭球上的保角与正积圆柱图及等积球。后续可继续研究椭球的横轴投影与局部误差。

第十章比较球面方位图的保角和等积半径；第十一章从两张球极坐标读出过渡式、面积密度与圆直线的对应。

第十四章计算墨卡托展开中不同绕数的实地弧长；第十五章用旋转对称性求椭球测地线的转点及连续经差。

第二十二章用凸投影将椭球法线高的逆换算化为单调方程；第二十三章区分站心天坐标与椭球高，并求出东西、南北方向的局部弓高。

第二十八章把球面分区的面积导数写成活动分界组成的图 Laplace 矩阵；第二十九章求目标面积的权重灵敏度及最小分配误差的边际代价。

第三十章研究开半球内球面凸多边形的极对偶与面积–周长交换；第三十一章证明光滑严格凸球面区域的唯一外法向管坐标、Steiner 外偏移面积及光滑极形公式。

第三十二章由随机大圆的短弧相交概率证明 Crofton 长度与凸形对偶公式；第三十三章用均匀旋转的边对外角期望与 Gauss–Bonnet 求凸多边形相交的概率。

第三十四章将球面凸多边形运动公式推广到有限凸片并集，借大圆截面定义延伸周长并用 Euler 特征容斥处理低维片；第三十五章用三量归一化的截断多项式乘法计算多个独立旋转的共同交、凸片共同相交概率及覆盖并集平均几何与拓扑量。

第三十六章从北极面积原函数推导球面三角有向面积的行列式 atan2 公式及大面积分支；第三十七章求径向线性球面映射的精确 Jacobian、等积判别和首阶变形，连接三角面积复算与均匀方向变换后的密度。

第三十八章精确推导立体投影轴向放缩再映回球面的共形尺度、球冠面积重分配及均匀方向推前密度；第三十九章将其推广为复分式线性球面映射，由齐次坐标及奇异值计算全域尺度、两点弦长、弧长紧界和旋转因子分解。

第四十章从球面高度–经度面积均匀化、离散谐波平均和 Gauss–Legendre 高度求积构造任意多项式精确次数的正乘积公式，并证球面多项式求值维数节点界；第四十一章核查正多面体二、三、五次等权设计及正加权组合，由齐次多项式和反足配对给更强节点界。

第四十二章在不预设反足性的正权奇次数精确规则中证明每个一般位置半球的秩下界，并推出紧规则的反足配对及每对等权；第四十三章利用再生核方阵等距刻画紧偶次与奇次规则的统一等权及夹角约束，导出四次九节点规则不存在性。

第四十四章把带权球面再生核能量缺口化为 Gram 矩阵 Frobenius 误差，导出精确和近紧权重夹角界、秩不足障碍与独立均匀节点的平均缺口；第四十五章以一额外节点的秩一补投影得到全部核与权重的符号约束，证明等权奇偶障碍和五节点非等权二次精确规则。

第四十六章由紧支撑矩凸包与仿射消元证明任意球面概率测度的有限正求积及反足对称节点预算；第四十七章构造显式正多项式近似核，求弦距二阶矩和连续、Hölder 函数逼近界，再传递到一般正求积的积分误差。

第四十八章由有限几何级数四次模构造球面 Jackson 型正多项式核、严格集中矩和反次数 Hölder 逼近；第四十九章以正求积精确性构造均匀边缘的概率耦合，证明运输与球冠偏差上界、节点数定量下界。
