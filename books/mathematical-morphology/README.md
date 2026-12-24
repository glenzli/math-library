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

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第四章把膨胀限制在掩膜内，说明它与图上的路径和连通分量如何对应。第五章用这个联系构造保留整块轮廓的开重建，再用面积在不同灰度层筛选分量。

第六章由背景距离一次读出全部腐蚀层，并区分图距离与可分离的欧氏平方变换。第七章给骨架中心保留半径，证明怎样精确重建原图，并说明局部骨架、极大球覆盖和保连通细化的区别。

第八章用带权路径构造合并层次，第九章区分标记分水岭中的无歧义区、并列区和最小根森林补全。后续可沿格值形态学及保拓扑细化继续。

第十章以灰度最大树表示超水平连通分量，并证明一般的连通属性开；第十一章用更高祖先读出峰的动态高度，精确判定减高重建中的平台与扰动门槛。第十二、十三章转到凸模板的粒度族及灰度尺寸谱，说明尺度吸收和统一灰度扰动下的稳定性。
