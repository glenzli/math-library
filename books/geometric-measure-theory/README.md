# 几何测度论

先处理一个可完全计算的例子，再建立几何测度论的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [覆盖尺度与 Hausdorff 测度](01_geometric_measure_theory_foundations.md)
2. [Cantor 集与质量分布法](02_mass_distribution_on_the_cantor_set.md)
3. [一条弯曲的线怎样用小区间量长度](03_lipschitz_arcs_hausdorff_length.md)
4. [盒维数怎样依赖覆盖尺度](04_finite_grid_box_dimensions.md)
5. [积集的网格覆盖与盒维数](05_covering_bounds_for_products.md)
6. [从覆盖代价反推出测度](06_frostman_measures_and_dyadic_content.md)
7. [Riesz 能量与平面上的典型投影](07_riesz_energy_and_planar_projections.md)
8. [把切平面的面积拼成曲面的面积](08_normalized_hausdorff_and_smooth_area.md)
9. [按水平集切开积分：标量余面积公式](09_scalar_coarea_and_level_sets.md)

10. [Lipschitz 曲线的长度公式：每次经过都要计数](10_lipschitz_curve_area_and_multiplicity.md)
11. [可数整流集：为什么放大后能看到一条直线](11_rectifiable_sets_and_approximate_tangents.md)
12. [多个切片坐标与临界纤维的余面积公式](12_vector_coarea_and_critical_fibers.md)
13. [Crofton 公式：平均每条直线穿过几次](13_crofton_formula_and_projection_widths.md)
14. [不用逐点描出边界，也能量出周长](14_distributional_variation_and_finite_perimeter.md)
15. [一张灰度图的变差，可以分给所有黑白轮廓](15_bv_coarea_and_threshold_rounding.md)
16. [从平移估计到周长极小解](16_bv_compactness_and_perimeter_minimizers.md)
17. [并集、交集与周长极小者的比较](17_perimeter_submodularity_and_comparison.md)
18. [用微分形式测量一段几何，怎样把它连到一个点](18_normal_currents_boundary_and_cone.md)
19. [两条线很近却不在同一处，怎样测量它们的差](19_flat_norm_and_current_smoothing.md)
20. [两块不一定凸的区域相加，体积至少有多大](20_open_set_brunn_minkowski_from_prekopa_leindler.md)
21. [量一层极薄的外壳，怎样得到尖锐周长界](21_sharp_isoperimetry_and_bv_sobolev_endpoint.md)
22. [周长的第一变分与常平均曲率](22_smooth_perimeter_first_variation_and_cmc.md)
23. [定体积第二变分与球面的尖锐谱隙](23_volume_constrained_second_variation_and_sphere_gap.md)
24. [离球面已经很近时，多出的周长够不够量出变形](24_nearly_spherical_isoperimetry_and_barycenter_modes.md)
25. [把中心挪对以后，怎样比较真正的近球形程度](25_recentered_radial_graphs_and_fraenkel_asymmetry.md)
26. [驻定 varifold 与径向单调公式](26_stationary_varifolds_and_radial_monotonicity.md)
27. [切 varifold 与重量测度的锥状极限](27_tangent_varifolds_and_conical_weight_limits.md)
28. [共用一条边的薄片，怎样在边上达到平衡](28_half_plane_junctions_and_force_balance.md)
29. [三个端点的最短连线，以及为什么十字结点可以拆开](29_calibrated_steiner_trees_and_crossings.md)
30. [为什么一张复曲面能给自己证明面积最小](30_wirtinger_calibrations_and_complex_currents.md)
31. [同是拉格朗日图，为什么还要检查一个相位](31_special_lagrangian_phase_and_gradient_graphs.md)
32. [平面 Kakeya 管重叠与 Minkowski 维数](32_planar_kakeya_tube_overlaps_and_minkowski_dimension.md)
33. [多尺度 Kakeya 覆盖与 Hausdorff 维数](33_multiscale_kakeya_coverings_and_hausdorff_dimension.md)
34. [点质量是搬过去，还是留在原地](34_atomic_flat_norm_and_partial_transport.md)
35. [连续的点质量如何搬运，一维又如何只看累计差](35_measure_flat_norm_duality_and_cumulative_formula.md)

36. [光滑曲面的法向短管及体积多项式](36_smooth_normal_tubes_and_curvature_polynomial.md)
37. [曲面短管体积与 Gauss–Bonnet 系数](37_surface_tube_volume_and_gauss_bonnet.md)
38. [四角 Cantor 集有一维长度，为什么哪里都没有切线](38_four_corner_cantor_pure_unrectifiability_and_cone_escape.md)
39. [同一个四角集，有的投影是零，有的却铺满一段](39_four_corner_exceptional_rational_projections_and_digit_collisions.md)
40. [把集合平移一小步，非局部周长怎样收回到普通周长](40_bv_translation_and_fractional_perimeter_limit.md)
41. [只有分数阶差分的界，能否反推出总变差并保住极小化下界](41_fractional_variation_converse_and_gamma_convergence.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第 8 章从归一化 Hausdorff 测度推导光滑单射的面积公式，第 9 章推导 C¹ 标量余面积及水平集推前密度。后续可研究 Lipschitz 参数与重数、向量值余面积及一般整流集。

第十章证明一维 Lipschitz 参数的带重数面积公式；第十一章把可数一维整流集的近似切线、密度一和放大后的长度测度逐项联系起来。

第十二章证明向量值余面积公式及临界纤维的覆盖估计；第十三章用整流集的方向投影及重数证明 Crofton 长度与凸边界的宽度积分公式。

第十六章借助网格平均与尾部估计证明 BV 紧性和定体积极小解的存在；第十七章用周长次模性证明加势能后极小集合的并交性质、比较原理与一维阈值。

[第十八章](18_normal_currents_boundary_and_cone.md)从正规流的边界和推前走到整数重数与整数锥填充。[第十九章](19_flat_norm_and_current_smoothing.md)计算两处点质量的平坦距离，用卷积控制紧支流的极限，再结合 Federer–Fleming 闭性证明整数流的紧性和给定边界的 Plateau 存在性。

第二十章按累计质量和截面证明非凸开集的 Brunn–Minkowski 不等式；第二十一章以外壳一阶体积与 BV 余面积推出尖锐等周与 Sobolev 界。

第二十二章逐点求光滑周长与体积第一变分，严格构造定体积路径并识别常平均曲率。第二十三章用法向图展开约束 Hessian，借球谐区分平移零模与其余模式的尖锐谱隙。

第二十四章从径向体积与质心条件消去低次模式，用球谐谱隙证明近球形周长稳定；第二十五章证明重新居中，比较 Fraenkel 不对称度和 Hausdorff 偏离，并检验二次指数。

第二十六章从径向第一变分推出驻定 varifold 的重量单调公式；第二十七章构造切极限并区分重量齐次与方向分布不变。

第三十二章通过平面细管重叠证明 Kakeya 的盒维数估计；第三十三章按覆盖半径给方向分类，用部分管及外测度计数获得完整的平面 Hausdorff 维数结论。

第三十四章将原子零流的平坦范数等同于带弃运成本的有限配对；第三十五章推广到紧支测度，构造达到最优的正规流，并给出一维短区间的累计差公式。

第三十八章用四角 Cantor 集区分一维质量、可整流性与近似切线；第三十九章用模四余数及前缀碰撞计算有理投影的正长度例外与掉维情形。
