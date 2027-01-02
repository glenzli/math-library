# 几何概率与随机截线

随机直线与随机弦的概率分布取决于抽样测度，而非仅由几何图形确定。计算命中概率时须明确抽样与归一化方式，并区分至少一次命中的概率和交点次数的期望。本册从 Buffon 针交点计数与 Bertrand 随机弦的不同分布出发，建立几何概率的基本抽样方法。

先修是初等概率、一元积分与坐标几何；第二章的面积抽样用到 Fubini 定理。要从截线交点的积分恢复整流集长度，可另读同库《几何测度论》第十三章《Crofton 公式：平均每条直线穿过几次》；本册不重复该长度定理，而研究取样规则与概率量。

## 正文

1. [随机直线测度与 Buffon 针交点计数](01_random_lines_and_buffon_counts.md)
2. [Bertrand 随机弦的四种抽样模型](02_bertrand_chords_and_length_biased_lines.md)
3. [凸体投影宽度、周长与平均弦长](03_projection_width_and_mean_chord.md)
4. [凸体协变图与弦长尾分布](04_covariogram_and_chord_length_tails.md)
5. [随机圆周间距与内接多边形的面积和周长](05_random_circle_gaps_and_polygon_size.md)
6. [随机方向凸包的原点包含概率：Wendel 公式](06_random_hulls_and_wendel_probability.md)
7. [指数间距表示、最大圆周间距与覆盖极限](07_exponential_circle_spacings_and_covering_limits.md)
8. [随机内接多边形的面积与周长亏损的联合波动](08_random_inscribed_polygon_deficit_fluctuations.md)
9. [平面 Poisson 点过程的近邻距离与径向到达](09_planar_poisson_neighbours_and_radial_arrivals.md)
10. [Poisson 圆盘覆盖的协方差、方差与极限律](10_poisson_disk_coverage_covariance_and_area_clt.md)
11. [随机凸包的留出法与 Efron 恒等式](11_random_hull_holdout_and_efron_identity.md)
12. [圆盘随机凸包的未覆盖面积与顶点数阶](12_disk_hull_missing_area_and_vertex_order.md)
13. [Poisson–Voronoi 单元的 Palm 分布与面积偏倚](13_poisson_voronoi_palm_cells_and_area_bias.md)
14. [Poisson 直线镶嵌与零单元的分布](14_poisson_line_tessellation_and_zero_cell.md)
15. [有限高斯和的零点计数与共面积公式](15_finite_gaussian_zero_counts_from_coarea.md)
16. [Kostlan 与 Kac 随机多项式的实零点密度及增长阶](16_kostlan_and_kac_real_zero_scales.md)
17. [零点对的二点 Rice 公式](17_two_point_rice_from_separated_level_counts.md)
18. [平稳高斯过程零点的二点密度与线性排斥](18_stationary_gaussian_zero_pair_repulsion.md)
19. [高斯符号相关与网格零点计数](19_gaussian_sign_geometry_and_grid_crossings.md)
20. [高斯同向矩形比较与持留概率](20_gaussian_orthant_comparison_and_persistence.md)

21. [平面高斯场临界点的 Kac–Rice 公式](21_planar_gaussian_critical_points_and_kac_rice.md)
22. [平坦环面高斯场超阈集的 Euler 示性数](22_excursion_euler_characteristic_on_flat_torus.md)
23. [固定高斯水平集长度的条件共面积公式](23_gaussian_level_length_by_conditioned_coarea.md)
24. [球谐函数零水平集长度与大圆 Crofton 公式](24_spherical_harmonic_level_length_and_great_circle_crofton.md)
25. [球谐超阈集的 Euler 示性数与球面曲率](25_spherical_harmonic_excursion_euler_characteristic.md)
26. [球谐函数临界点的种类计数与高度分布](26_spherical_harmonic_critical_counts_and_heights.md)
27. [均匀随机点对的距离分布与边界修正](27_uniform_point_pair_distances_and_boundary_correction.md)
28. [随机点对诱导的弦长偏倚与相对间距 Beta 分布](28_pair_selected_chords_and_beta_separation.md)
29. [随机三角形的面积与 Sylvester 四点问题](29_random_triangles_in_polygons_and_sylvester_four_points.md)
30. [圆盘随机三角形与面积平方的协方差公式](30_disk_triangle_mean_and_random_simplex_covariance.md)
31. [高斯单纯形的体积与独立卡分布乘积](31_gaussian_simplex_volumes_and_chi_products.md)
32. [高斯单纯形对数体积的方差与极限分布](32_log_gaussian_simplex_volume_and_fluctuations.md)

33. [球面中心超平面排列与单元面积偏倚](33_central_hyperplane_chambers_and_cell_bias.md)
34. [球面零单元面积的渐近式与平面 Beta 分布](34_spherical_zero_cell_angles_and_asymptotics.md)
35. [高斯凸锥投影的面维数与锥内在体积](35_gaussian_faces_and_conic_intrinsic_volumes.md)
36. [凸锥统计维数与随机投影面维数的方差](36_statistical_dimension_and_face_dimension_variance.md)
37. [球冠测度、短弧与短弦的渐近展开](37_spherical_cap_measures_and_short_chords.md)
38. [球面随机最近点对与 Poisson 极限](38_spherical_closest_pairs_and_poisson_forest_bounds.md)

39. [球面随机覆盖半径与最大空球冠](39_spherical_random_covering_radius_and_empty_caps.md)
40. [紧黎曼流形随机覆盖半径与密度下界](40_manifold_random_coverings_density_minimum_and_deterministic_nets.md)

41. [流形上的固定中心近邻距离：Beta 律与 Gamma 极限](41_manifold_nearest_neighbor_beta_gamma_limits.md)
42. [随机量化误差的积分矩、协方差与强收敛](42_random_quantization_distortion_covariance_and_strong_limit.md)

43. [随机子空间投影的 Beta 分布及协方差](43_random_subspace_projection_beta_covariance_and_entries.md)
44. [高斯随机投影的卡方集中与 Johnson–Lindenstrauss 型保距估计](44_gaussian_random_projections_chi_square_concentration_and_jl.md)

45. [高斯增量的最大值比较与 Sudakov 高斯宽度下界](45_gaussian_softmax_comparison_and_sudakov_width.md)
46. [高斯宽度的多尺度链式估计与 Dudley 熵积分](46_gaussian_width_chaining_and_dudley_entropy_integral.md)
47. [高斯半群、熵不等式与 Herbst 集中](47_gaussian_semigroup_entropy_and_herbst_concentration.md)
48. [高斯宽度的波动与随机矩阵算子范数](48_gaussian_width_fluctuations_and_spectral_norm.md)
49. [圆周随机几何图的间距与精确连通概率](49_circle_geometric_graph_gaps_and_exact_connectivity.md)
50. [圆周与区间随机几何图的 Poisson 连通临界窗口](50_circle_interval_connectivity_poisson_window.md)
51. [连续 Rényi 随机停车模型与覆盖常数](51_renyi_parking_expectation_and_coverage_constant.md)
52. [格点二聚体停车与空区间演化](52_lattice_dimer_parking_empty_intervals.md)
53. [均匀样本的 Pareto 极大点与二维纪录](53_uniform_pareto_maxima_and_two_dimensional_records.md)
54. [Pareto 支配区域的未覆盖体积与删一方差界](54_pareto_uncovered_volume_and_deletion_variance.md)
55. [平面随机游走凸包的 Spitzer–Widom 周长公式](55_planar_random_walk_hulls_and_spitzer_widom_perimeter.md)
56. [平面布朗运动与布朗桥凸包的面积和周长](56_brownian_path_and_bridge_convex_hull_area.md)
57. [随机圆周内接多边形的面积与周长三次间距亏损](57_random_inscribed_polygons_and_cubic_spacing_deficits.md)
58. [内接多边形五次间距亏损与双尺度联合波动](58_inscribed_polygon_fifth_spacing_and_two_scale_fluctuations.md)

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
