# 几何概率与随机截线

「随机直线」和「随机弦」不是图形自身的性质。要给一个命中概率，先得写出如何取样、怎样处理无限取值范围，然后说明数的是至少一次命中，还是每次命中都记一笔。本册由两个平面例子建立这套做法：长针可以横跨几条格线，圆弦的不同抽样规则则会给不同的长度分布。

先修是初等概率、一元积分与坐标几何；第二章的面积抽样用到 Fubini 定理。要从截线交点的积分恢复整流集长度，可另读同库《几何测度论》第十三章《Crofton 公式：平均每条直线穿过几次》；本册不重复该长度定理，而研究取样规则与概率量。

## 正文

1. [先选直线窗口，再数 Buffon 针的交点](01_random_lines_and_buffon_counts.md)
2. [同一个圆，为什么能有四种随机弦](02_bertrand_chords_and_length_biased_lines.md)
3. [同一批随机截线，怎样同时读出宽度和面积](03_projection_width_and_mean_chord.md)
4. [把凸体平移一段，为什么能量出弦长分布](04_covariogram_and_chord_length_tails.md)
5. [在圆周上随机点几下，得到的多边形有多大](05_random_circle_gaps_and_polygon_size.md)
6. [需要多少随机方向，原点才通常被围在里面](06_random_hulls_and_wendel_probability.md)
7. [圆周上最大的空弧，为什么多一个对数](07_exponential_circle_spacings_and_covering_limits.md)
8. [随机内接多边形的面积与周长，为何一起波动](08_random_inscribed_polygon_deficit_fluctuations.md)
9. [把圆的面积当时钟，最近的随机点何时出现](09_planar_poisson_neighbours_and_radial_arrivals.md)
10. [随机圆盘盖住一块地，比例怎样稳定下来](10_poisson_disk_coverage_covariance_and_area_clt.md)
11. [再扔进一个随机点，为什么只数凸包顶点就够了](11_random_hull_holdout_and_efron_identity.md)
12. [点撒在整个圆盘内，凸包漏掉的面积降得有多快](12_disk_hull_missing_area_and_vertex_order.md)
13. [随机挑一个地盘，和看脚下的地盘，是同一回事吗](13_poisson_voronoi_palm_cells_and_area_bias.md)
14. [随机直线把平面切开，脚下的一格有多大](14_poisson_line_tessellation_and_zero_cell.md)
15. [高斯曲线穿过零线多少次，怎样从转向速度读出](15_finite_gaussian_zero_counts_from_coarea.md)
16. [同样是随机实多项式，实根为何能从对数变成平方根](16_kostlan_and_kac_real_zero_scales.md)
17. [二点 Rice 公式：数开两个零点再靠近对角](17_two_point_rice_from_separated_level_counts.md)
18. [平稳高斯零点的二点密度与线性近邻排斥](18_stationary_gaussian_zero_pair_repulsion.md)
19. [只看一串正负号，能数准连续曲线的穿零次数吗](19_gaussian_sign_geometry_and_grid_crossings.md)
20. [相关越强，高斯曲线越可能一直留在零线上方吗](20_gaussian_orthant_comparison_and_persistence.md)

21. [高斯地形上的峰、谷和鞍，各有多少](21_planar_gaussian_critical_points_and_kac_rice.md)
22. [水位上升以后，岛屿和孔洞的平均差怎样算](22_excursion_euler_characteristic_on_flat_torus.md)
23. [固定高斯水平的共面积长度公式](23_gaussian_level_length_by_conditioned_coarea.md)
24. [球谐等高线长度与大圆 Crofton 公式](24_spherical_harmonic_level_length_and_great_circle_crofton.md)
25. [球面的弯曲在超阈集合里留下哪一项](25_spherical_harmonic_excursion_euler_characteristic.md)
26. [球面上的峰、谷、鞍各有多少，它们出现在哪些高度](26_spherical_harmonic_critical_counts_and_heights.md)
27. [独立撒下两个点，它们相距很近的概率由什么决定](27_uniform_point_pair_distances_and_boundary_correction.md)
28. [穿过两个随机内点的直线，为什么格外偏爱长弦](28_pair_selected_chords_and_beta_separation.md)
29. [随机三角形的面积与 Sylvester 四点问题](29_random_triangles_in_polygons_and_sylvester_four_points.md)
30. [圆盘随机三角形与面积平方的协方差公式](30_disk_triangle_mean_and_random_simplex_covariance.md)
31. [高斯单纯形的体积为什么是一串独立长度的积](31_gaussian_simplex_volumes_and_chi_products.md)
32. [高斯单纯形体积取对数后，为什么只波动到对数尺度](32_log_gaussian_simplex_volume_and_fluctuations.md)

33. [球面中心超平面格与面积偏倚](33_central_hyperplane_chambers_and_cell_bias.md)
34. [球面脚下格的面积首项与平面 Beta 分布](34_spherical_zero_cell_angles_and_asymptotics.md)
35. [把高斯点投到一只锥上，最后会落在哪一维的面](35_gaussian_faces_and_conic_intrinsic_volumes.md)
36. [不必真是子空间，也能用高斯投影量出一个平均维数](36_statistical_dimension_and_face_dimension_variance.md)
37. [单位球面上一只小球冠，面积怎样区分弧长和弦长](37_spherical_cap_measures_and_short_chords.md)
38. [从整把随机点里挑出最近的一对，为什么距离尺度会变](38_spherical_closest_pairs_and_poisson_forest_bounds.md)

39. [整张单位球面最大的空帽，为什么比固定中心的最近距离多出一个对数](39_spherical_random_covering_radius_and_empty_caps.md)
40. [撒点密度不均匀时，最大的几何空洞究竟由哪里决定](40_manifold_random_coverings_density_minimum_and_deterministic_nets.md)

41. [从一个指定位置寻找第几个近邻，为什么出现 Beta 与 Gamma 两种分布](41_manifold_nearest_neighbor_beta_gamma_limits.md)
42. [用同一批随机样本逼近所有位置，平均最近距离是否也有确定常数](42_random_quantization_distortion_covariance_and_strong_limit.md)

43. [将固定向量投到随机子空间，为什么保留的长度比例具有 Beta 分布](43_random_subspace_projection_beta_covariance_and_entries.md)
44. [为什么只需对数级个随机坐标，就能同时近似整批点之间的距离](44_gaussian_random_projections_chi_square_concentration_and_jl.md)

45. [比较一组相关高斯读数时，为什么只看两两增量的方差就能限制最大值](45_gaussian_softmax_comparison_and_sudakov_width.md)
46. [一组几何点为何不能只数一次覆盖球，用每个尺度的增量怎样控制高斯宽度](46_gaussian_width_chaining_and_dudley_entropy_integral.md)
47. [第四十七章　一组高斯读数经过非线性计算，为什么还可能很稳定](47_gaussian_semigroup_entropy_and_herbst_concentration.md)
48. [第四十八章　方向越多，最大高斯读数的波动也一定越大吗](48_gaussian_width_fluctuations_and_spectral_norm.md)
49. [第四十九章　圆周上断了一处，为什么图还可能是连通的](49_circle_geometric_graph_gaps_and_exact_connectivity.md)
50. [第五十章　同样是长空档门槛，圆周和区间的连通概率差多少](50_circle_interval_connectivity_poisson_window.md)
51. [第五十一章　乱停的小车塞满一条长街，平均还会空出多少](51_renyi_parking_expectation_and_coverage_constant.md)
52. [第五十二章　换成格点停车，连续的空隙递推变成了什么](52_lattice_dimer_parking_empty_intervals.md)
53. [第五十三章　多个指标都想更大，随机样本里有多少点无法被全面超越](53_uniform_pareto_maxima_and_two_dimensional_records.md)
54. [第五十四章　前沿覆盖了多少空间，怎样量化尚未覆盖的体积](54_pareto_uncovered_volume_and_deletion_variance.md)
55. [第五十五章　走过的路围成多长的边界：随机游走凸包的周长](55_planar_random_walk_hulls_and_spitzer_widom_perimeter.md)
56. [第五十六章　布朗路径与布朗桥围起的区域有多大](56_brownian_path_and_bridge_convex_hull_area.md)
57. [第五十七章　圆周上随机取点，内接多边形的周长和面积还有多少误差](57_random_inscribed_polygons_and_cubic_spacing_deficits.md)
58. [第五十八章　同时测量圆的周长和面积，怎样分离被掩盖的第二个误差尺度](58_inscribed_polygon_fifth_spacing_and_two_scale_fluctuations.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第五章从圆周间隔出发，计算最长空弧与随机内接多边形的尺度；第六章通过超平面的符号区域数和翻号对称，把圆心包含问题推广到更高维。

第十一章用留出快速推导凸包覆盖与顶点数的恒等式；第十二章从圆帽和局部三角下的覆盖概率，得到单位盘内抽样的漏盖面积与顶点数增速。

第十三、十四章比较按种子与按位置挑选的 Voronoi 单元，再用投影周长与空线概率研究 Poisson 直线剖分的零单元。

第十五章用一维余面积证明有限高斯和的期望零点公式；第十六章通过协方差比较 Kostlan 和 Kac 实根的平方根与对数尺度。

第十九章用随机方向和网格计数推导高斯符号公式、平均过零数与粗采样偏差；第二十章从高斯密度的边界积分比较一侧持留概率，并计算指数协方差过程的精确概率。

第二十一章由局部高斯回归和面积公式数平面峰、谷与鞍；第二十二章对平坦环面的带符号阈上临界点求欧拉示性数，并区分该期望与最大值越界概率。

第二十三章固定高斯水平，按一个系数用共面积公式取长度；第二十四章求球谐水平长度，用大圆交点复算。

第三十一章先处理共顶点差分的协方差，再用独立正交长度算出高斯单纯形体积的幂矩；第三十二章用对数 Gamma 的累积量求出对数方差和高维正态极限。

第三十九、四十章以球面分离网与空冠负相关给随机覆盖半径的精确对数常数、几乎处处及矩收敛，再推广至紧流形连续密度，确立最小密度主项、零密度支撑差别和确定性网覆盖尺度。

第四十一章用小球质量变换，从 Beta 次序统计得到固定近邻的 Gamma 尺度及全部正阶距离矩；第四十二章以空球重叠控制随机量化的方差，证明平均误差的几乎处处和均方主项。

第四十三、四十四章从旋转不变高斯子空间计算投影 Beta 律、共享方向协方差及矩阵元二阶矩；再用卡方指数集中与固定点对并合界证明 Gaussian/随机正交投影的 Johnson–Lindenstrauss 充分维数及其限制。

第四十五章用软最大值、高斯分部积分和增量协方差比较建立Sudakov–Fernique与独立极差下界，得到宽度分离下界；第四十六章通过二进覆盖链和有限高斯指数矩得Dudley熵积分及球、立方体和交叉多面体宽度。

第四十七章用高斯半群的熵耗散和 Herbst 积分建立 Lipschitz 函数集中；第四十八章比较宽度与跨度的波动，给高斯模拟误差和矩阵算子范数尾界。

第四十九章把圆周图分量化成超长间距计数，求固定样本的精确生成函数；第五十章用归一化指数间距证明 Poisson 临界窗口，并比较圆周与区间的连通极限。

第五十一章分割连续停车长度、解出 Rényi 常数并证明长街期望极限；第五十二章由格点空段方程和时钟的局部影响证明终局占用率及空间大数律。

第五十三章从上角盒和指数间隔计算随机 Pareto 前沿大小，并用独立纪录精确刻画二维。第五十四章用留出点识别未覆盖体积的均值，再由删一和对数坐标核给出相对集中。

第五十五章从方向宽度与循环纪录推出平面随机游走凸包的平均周长。第五十六章用支撑导数定位横向坐标，给出运动和桥的凸包平均面积与周长的精确区别。

第五十七章把随机圆周内接多边形的周长、面积化为有向间距和，计算三阶亏损常数及共同高斯涨落。第五十八章利用五次间距残差消除共同首项，推导有限样本联合矩和双尺度非退化高斯极限。
