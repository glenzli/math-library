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

[习题解答](SOLUTIONS.md)

## 继续阅读

第五章从圆周间隔出发，计算最长空弧与随机内接多边形的尺度；第六章通过超平面的符号区域数和翻号对称，把圆心包含问题推广到更高维。

第十一章用留出快速推导凸包覆盖与顶点数的恒等式；第十二章从圆帽和局部三角下的覆盖概率，得到单位盘内抽样的漏盖面积与顶点数增速。

第十三、十四章比较按种子与按位置挑选的 Voronoi 单元，再用投影周长与空线概率研究 Poisson 直线剖分的零单元。

第十五章用一维余面积证明有限高斯和的期望零点公式；第十六章通过协方差比较 Kostlan 和 Kac 实根的平方根与对数尺度。

第十九章用随机方向和网格计数推导高斯符号公式、平均过零数与粗采样偏差；第二十章从高斯密度的边界积分比较一侧持留概率，并计算指数协方差过程的精确概率。

第二十一章由局部高斯回归和面积公式数平面峰、谷与鞍；第二十二章对平坦环面的带符号阈上临界点求欧拉示性数，并区分该期望与最大值越界概率。

第二十三章固定高斯水平，按一个系数用共面积公式取长度；第二十四章求球谐水平长度，用大圆交点复算。
