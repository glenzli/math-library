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

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第 8 章从归一化 Hausdorff 测度推导光滑单射的面积公式，第 9 章推导 C¹ 标量余面积及水平集推前密度。后续可研究 Lipschitz 参数与重数、向量值余面积及一般整流集。

第十章证明一维 Lipschitz 参数的带重数面积公式；第十一章把可数一维整流集的近似切线、密度一和放大后的长度测度逐项联系起来。

第十二章证明向量值余面积公式及临界纤维的覆盖估计；第十三章用整流集的方向投影及重数证明 Crofton 长度与凸边界的宽度积分公式。

第十六章借助网格平均与尾部估计证明 BV 紧性和定体积极小解的存在；第十七章用周长次模性证明加势能后极小集合的并交性质、比较原理与一维阈值。

第十八章建立紧支正规流的边界、推前与锥填充；第十九章用扫描同伦证明平坦范数中的平移和卷积估计，并计算两处点质量的精确距离。

第二十章按累计质量和截面证明非凸开集的 Brunn–Minkowski 不等式；第二十一章以外壳一阶体积与 BV 余面积推出尖锐等周与 Sobolev 界。

第二十二章逐点求光滑周长与体积第一变分，严格构造定体积路径并识别常平均曲率。第二十三章用法向图展开约束 Hessian，借球谐区分平移零模与其余模式的尖锐谱隙。

第二十四章从径向体积与质心条件消去低次模式，用球谐谱隙证明近球形周长稳定；第二十五章证明重新居中，比较 Fraenkel 不对称度和 Hausdorff 偏离，并检验二次指数。

第二十六章从径向第一变分推出驻定 varifold 的重量单调公式；第二十七章构造切极限并区分重量齐次与方向分布不变。
