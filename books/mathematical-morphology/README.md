# 数学形态学

先处理一个可完全计算的例子，再建立数学形态学的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限像素集上的膨胀与腐蚀](01_mathematical_morphology_foundations.md)
2. [有限图像的秩滤波](02_rank_filters_on_finite_images.md)
3. [灰度模板怎样把明暗起伏也纳入形态学](03_nonflat_grayscale_adjunction.md)
4. [掩膜里的亮度如何沿路径传播](04_masked_reconstruction_and_thresholds.md)
5. [删掉一个小分量，不把大分量也削瘦](05_connected_and_area_openings.md)
6. [用到背景的距离读出每一层腐蚀](06_graph_distance_transforms_and_erosion_layers.md)
7. [把前景记成带半径的骨架](07_morphological_skeletons_and_ball_reconstruction.md)
8. [边的瓶颈与连通分量的合并](08_bottleneck_paths_and_threshold_hierarchies.md)
9. [标记分水岭：哪块区域归哪个标记](09_marker_watersheds_and_rooted_forests.md)
10. [灰度连通分量树与属性开运算](10_grayscale_component_trees_and_attribute_openings.md)
11. [峰的动态高度与减高重建](11_peak_dynamics_and_h_maxima_reconstruction.md)
12. [凸模板开族与二值尺寸谱](12_convex_structuring_elements_and_granulometry.md)
13. [灰度粒度族与尺寸谱稳定性](13_gray_granulometry_and_pattern_spectra.md)
14. [方格像素的连通、孔洞与局部 Euler 计数](14_pixel_cubical_complexes_and_local_euler_counts.md)
15. [简单像素与保拓扑的逐点细化](15_simple_pixel_deletions_and_topology_preserving_thinning.md)
16. [连续欧氏内球、中轴与距离的方向导数](16_euclidean_medial_balls_and_distance_derivatives.md)
17. [局部厚度、球形开运算与扰动下的双尺度保证](17_local_thickness_and_ball_opening_stability.md)
18. [在轮廓一条窄带里，距离怎样记下曲率](18_signed_distance_and_normal_offset_curvature.md)
19. [把边界向里外各挪一点，为什么能从面积认出孔洞](19_planar_parallel_areas_and_euler_readouts.md)
20. [三维外偏移：面长成薄层，棱长成扇筒，顶点长成球瓣](20_polyhedral_parallel_volume_and_normal_cones.md)
21. [没有锐棱的凸体，为什么也有同一个外偏移多项式](21_convex_parallel_volume_and_support_coefficients.md)
22. [朝各个方向投影，能从影子读出多少表面积](22_cauchy_projection_area_and_mean_projected_perimeter.md)
23. [影子只认正反面之和：球面余弦变换](23_brightness_and_even_spherical_cosine_transform.md)
24. [把轮廓平移一点，重叠面积读出了哪些弦长](24_directional_covariograms_and_chord_distributions.md)
25. [重叠完全消失的位置，能反推出原图形吗](25_covariogram_support_and_ellipse_reconstruction.md)
26. [各向同性截弦、长度偏置与点对距离](26_isotropic_chord_sampling_and_distance_moments.md)
27. [沿弦计算分数周长](27_chord_integrals_for_fractional_perimeter.md)
28. [两张轮廓只错开一小步，短弦会透露什么](28_short_chord_curvature_and_covariogram_corrections.md)
29. [短时间的热流失如何分清圆角与尖角](29_gaussian_heat_loss_and_corner_corrections.md)
30. [圆盘中值与规则轮廓的曲率位移](30_disk_median_and_local_curvature_displacement.md)
31. [Gaussian 阈值步与面积校正](31_gaussian_threshold_curvature_and_area_correction.md)
32. [每次热阈值之后，哪个能量真的变小了](32_heat_threshold_discrete_energy_and_volume_constraint.md)
33. [三种以上标签的热阈值，何时也有能量下降](33_multiphase_threshold_tensions_and_euclidean_embedding.md)

34. [把圆形模糊核拉成椭圆，边界会按什么曲率移动](34_anisotropic_gaussian_threshold_and_conditional_covariance.md)
35. [同样宽的模糊，为什么能有不同的表面能和移动速度](35_gaussian_mixtures_surface_tension_mobility_and_volume.md)
36. [第三十六章　一只多大的圆盘才能滚过整个凸物体的边界](36_convex_support_erosion_and_rolling_radius_threshold.md)
37. [第三十七章　凸多边形的角被圆盘磨掉以后，究竟会损失多少面积](37_convex_polygon_inner_offsets_and_opening_area_law.md)
38. [第三十八章　用有方向偏好的模板膨胀，面积的一阶变化还能给出等周不等式吗](38_planar_mixed_area_wulff_perimeter_inequality.md)
39. [第三十九章　异向模板何时能滚遍边界，曲率的变化为何会降低带权周长](39_anisotropic_opening_radius_and_area_preserving_dissipation.md)
40. [第四十章　等周亏损小，凸体离一个圆到底能够有多近](40_isoperimetric_deficit_fourier_and_sharp_support_distance.md)
41. [第四十一章　等宽凸体为什么有同样周长，中心对称化又为何总能增加面积](41_constant_width_odd_harmonics_and_minkowski_symmetrization.md)

42. [第四十二章　直径固定的平面凸体能装进多小的圆，等宽体的内切圆和外接圆为何同心](42_planar_jung_radius_constant_width_concentric_annulus.md)
43. [第四十三章　等宽体两对相反方向的曲率怎样互补，尖角形状又如何由光滑凸体逼近](43_constant_width_curvature_density_reuleaux_smooth_approximation.md)

44. [第四十四章　凸体的差体为什么更大，固定直径时又为什么圆盘面积最大](44_difference_body_area_and_planar_isodiametric_inequality.md)
45. [第四十五章　两张凸轮廓越推越远，整个重叠函数怎样限制差体的最大面积](45_covariogram_concavity_and_sharp_integral_bounds.md)

46. [第四十六章　把平行截弦逐条居中，为什么面积不变而周长和直径都不会增加](46_steiner_symmetrization_convex_slices_and_perimeter.md)
47. [第四十七章　每次挑一个仍偏离对称的方向，为什么凸体最终能被压成圆盘](47_steiner_moment_descent_and_adaptive_disk_convergence.md)

48. [第四十八章　不区分形状的拉长和压扁：协方差行列式为何由椭圆最小化](48_affine_inertia_covariance_determinant_and_ellipse_equality.md)
49. [第四十九章　接近最优的仿射惯量，究竟能保证形状离椭圆有多近](49_inertia_deficit_symmetric_difference_and_convex_hausdorff_stability.md)

50. [第五十章　凸体取极以后，为什么支撑函数的倒数成为径向函数，面积乘积又为何具有仿射不变性](50_planar_polar_body_support_radial_area_and_affine_invariance.md)
51. [第五十一章　为什么中心对称平面凸体的面积乘积由椭圆最大化，一次 Wirtinger 不等式就足够](51_symmetric_planar_santalo_wirtinger_and_fourier_deficit.md)

52. [第五十二章　原体与极体的面积乘积最小能有多小：平面中心对称 Mahler 不等式](52_symmetric_planar_mahler_quadrant_area_lower_bound.md)
53. [第五十三章　面积乘积接近八时，凸体为什么必须接近平行四边形](53_planar_mahler_deficit_normalized_parallelogram_stability.md)

54. [第五十四章　非中心对称凸体应从哪里取极：Santaló 点的存在、唯一和极体重心判据](54_santalo_center_existence_uniqueness_and_polar_centroid.md)
55. [第五十五章　凸多边形的极体怎样由边法向组成：三角形与梯形的最优极化中心](55_polygon_polar_area_triangle_and_trapezoid_centers.md)

56. [第五十六章　最大体积内接椭球如何由有限接触点决定：John 条件与凸体归一化](56_john_ellipsoid_contact_moments_and_affine_sandwich.md)
57. [第五十七章　最小体积外接椭球及其接触矩：Löwner 条件与对称极体对偶](57_loewner_ellipsoid_contact_moments_and_symmetric_polarity.md)

58. [第五十八章　凸体的体积重心为什么不会太接近任一支持面：同心缩放子集与方向宽度界](58_convex_centroid_directional_width_and_homothetic_bounds.md)
59. [第五十九章　一个凸体离中心对称有多远：Minkowski 不对称度、最优中心与多面体线性规划](59_minkowski_asymmetry_center_support_linear_program_and_simplex.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第四章把膨胀限制在掩膜内，说明它与图上的路径和连通分量如何对应。第五章用这个联系构造保留整块轮廓的开重建，再用面积在不同灰度层筛选分量。

第六章由背景距离一次读出全部腐蚀层，并区分图距离与可分离的欧氏平方变换。第七章给骨架中心保留半径，证明怎样精确重建原图，并说明局部骨架、极大球覆盖和保连通细化的区别。

第八章用带权路径构造合并层次，第九章区分标记分水岭中的无歧义区、并列区和最小根森林补全。后续可沿格值形态学及保拓扑细化继续。

第十章以灰度最大树表示超水平连通分量，并证明一般的连通属性开；第十一章用更高祖先读出峰的动态高度，精确判定减高重建中的平台与扰动门槛。第十二、十三章转到凸模板的粒度族及灰度尺寸谱，说明尺度吸收和统一灰度扰动下的稳定性。

第三十、三十一章从局部曲率推导单步中值与热阈值位移；第三十二章证明无需平滑边界的能量下降及精确面积约束；第三十三章把多标签权重的能量条件写成欧氏平方距离判据。

第三十四章把各向异性 Gaussian 的单步阈值速度写成切向条件协方差；第三十五章区分混合核的表面张力和迁移率，并用带权阈值精确校正体积。

第三十六章从凸支撑函数的二阶条件证明圆盘开运算无损尺度恰为最小曲率半径；第三十七章推出凸多边形边长、内偏移和圆盘开运算的角损失系数，并区分临界尺度跳跃与外切多边形的全范围公式。

第三十八章以混合面积的 Fourier 二次型证明异向 Steiner 公式、Wulff 等周不等式及等号；第三十九章求异向开运算的曲率比阈值，并建立光滑保面积异向曲率运动的周长耗散。

第四十章建立支撑函数等周亏损的锐 Hausdorff 稳定界与高频反例；第四十一章研究等宽体的奇谐波、Barbier 周长和 Minkowski 中心对称化精确面积收益。

第四十二章用接触点凸包平衡证明平面 Jung 半径锐界、等宽体同心最优内外圆及最佳同宽圆盘近似；第四十三章用曲率半径互补与 Fourier 范数给面积下界，直接证明 Reuleaux 三角形等宽、精确面积与半径，并构造保持宽度的光滑严格凸近似。

第四十四章将平面支撑函数混合面积推广到一般凸集，证明 Brunn–Minkowski、差体面积下界及等直径不等式；第四十五章以重叠函数根凹性、差体规范量和三角形精确公式证明 Rogers–Shephard 锐上界及各正幂重叠积分界。

第四十六章从凸截弦居中构造 Steiner 对称化，证明面积保持、直径周长非增与周长等号结构；第四十七章用固定原点面积矩精确下降、Hausdorff 紧性及适应方向选择证明收敛到同面积圆盘，给出平面等周及等号的另一证明。

第四十八章从同面积圆盘径向惯量极小性与面积保持白化证明协方差行列式的锐仿射不等式和椭圆取等，并求最小惯量变换；第四十九章通过最优内外环交换给出仿射惯量缺额的锐对称差稳定性，再在凸体类别用支撑线与三角形获得显式 Hausdorff 证书。

第五十章建立平面极体双极、径向与支撑互易、面积乘积线性不变及一般 Lipschitz 支撑的面积公式；第五十一章通过反周期角重参数化和 Wirtinger 不等式直接证明中心对称平面 Blaschke–Santaló 及椭圆取等，并给精确 Fourier 缺额和一次支撑模式误差证书。

第五十二章由最大行列式归一化、象限相对极性和两个面积比较凸包，完整证明中心对称平面 Mahler 下界八及平行四边形等号；第五十三章利用局部面积余量、公共圆盘的 Hausdorff 估计与跨象限缺额，给出小缺额下接近平行四边形的显式平方根稳定性。

第五十四章证明一般凸体极面积的严格凸性、边界发散和 Santaló 点唯一存在及极重心、误差下界与仿射相容性；第五十五章以多边形边法向求极体顶点，显式计算三角形及等腰梯形的最优中心与面积乘积。

第五十六章由闭矩锥分离与迹–行列式估计建立 John 最大内接椭球的存在唯一性、有限接触矩证书与仿射包围界；第五十七章独立证明 Löwner 最小外接椭球的相应条件、内球包围界及中心对称凸体的椭球极对偶。

第五十八章由支持点同心缩放证明均匀凸体高度分布及重心方向宽度锐界，推出重心反射包围；第五十九章定义 Minkowski 不对称度，证明最佳中心达到、仿射不变、对称判别及多面体有限线性规划，并以单纯形达到维数常数。
