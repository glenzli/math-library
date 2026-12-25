# 分形分析

本书从具体例子进入分形分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [三角垫片一次细分为什么改变能量尺度](01_introduction_to_analysis_on_fractals.md)
2. [递归延拓为什么能给出整张图的调和值](02_fractal_discrete_harmonic_extension.md)
3. [均匀外力怎样改变分形网格的调和值](03_fractal_poisson_solver.md)
4. [消去内部节点后边界电流还看到什么](04_fractal_kron_reduction_levels.md)
5. [谢尔宾斯基垫片的能量重标](05_sierpinski_energy_renormalization.md)
6. [有限能量空间与电阻距离](06_resistance_metric_and_energy_space.md)
7. [垫片上的弱 Dirichlet 问题与 Green 核](07_weak_dirichlet_problems_and_green_kernel.md)
8. [紧 Green 算子与 Dirichlet 谱](08_compact_green_operator_and_dirichlet_spectrum.md)
9. [垫片上的热流、谱计数与热迹](09_fractal_heat_and_spectral_counting.md)
10. [拼接胞元时，角点的通量到哪里去了](10_gauss_green_and_cell_flux_matching.md)
11. [放开三个角，会多出多少低频](11_neumann_spectrum_and_boundary_interlacing.md)
12. [消去细网格顶点，特征值也要换算](12_graph_spectral_decimation_schur_complement.md)
13. [消元的三个例外，怎样从完整行列式补回来](13_exceptional_eigenvalues_and_exact_finite_multiplicities.md)
14. [谱计数的幂次相同，为何前面的系数仍会跳](14_gasket_spectral_counting_and_log_periodicity.md)
15. [热迹会把跳跃磨平，却不会把周期抹掉](15_fractal_heat_trace_and_smoothed_spectral_period.md)
16. [只看每块的平均值，能量能找回多少细节](16_cell_averages_and_sharp_nash_scaling.md)
17. [垫片上的一小团热，在原地会保留多久](17_neumann_heat_kernel_pointwise_and_near_diagonal.md)
18. [垫片的球质量、电阻尺度与欧氏路径](18_gasket_resistance_volume_and_euclidean_chains.md)
19. [由近对角界作链得到次 Gaussian 下界](19_subgaussian_heat_kernel_lower_bound_by_chaining.md)
20. [偏置 Cantor 测度的球质量与局部维数](20_biased_cantor_measure_and_local_dimensions.md)
21. [Cantor 频率集的 Hausdorff 维数与 Legendre 谱](21_cantor_frequency_sets_and_multifractal_legendre_spectrum.md)
22. [有些层只留一支，整体维数怎样读自分叉密度](22_variable_branching_cantor_hausdorff_and_box_dimensions.md)
23. [局部缩放的最密与最疏，究竟由哪一段分叉决定](23_moran_block_densities_assouad_and_lower_dimensions.md)
24. [有限状态图导向 Cantor 集的维数与路径计数](24_graph_directed_equal_ratio_cantor_dimension_and_pf_measure.md)
25. [非等比图导向分形的加权压力与停止柱](25_graph_directed_variable_ratios_pressure_and_stopping_cylinders.md)
26. [横竖压缩速度不同，怎样仍用近正方形数地毯](26_bedford_mcmullen_approximate_squares_and_box_dimension.md)
27. [同样多的格子，集中在少数列里为何改变 Hausdorff 维数](27_bedford_mcmullen_hausdorff_dimension_and_entropy.md)
28. [只看地毯的一块，为什么最密与最疏分别由一列决定](28_carpet_descendant_counts_and_local_dimensions.md)
29. [逐级放大地毯，哪一个缩放比例开始看见最拥挤的列](29_carpet_separation_and_two_scale_dimension_spectra.md)
30. [两粒 Cantor 灰尘离得很近，概率按什么幂次消失](30_cantor_pair_prefixes_and_riesz_energy.md)
31. [怎样用平移的平方误差读出 Cantor 阶梯的分数阶光滑性](31_cantor_staircase_fractional_sobolev_threshold.md)
32. [只按共同前缀收费，为什么 Haar 函数正好是跳跃特征模](32_binary_cantor_jump_energy_and_haar_spectra.md)
33. [先选随机柱再均匀取点，为什么就是这套热核](33_ultrametric_heat_kernel_mixtures_and_jump_bounds.md)

34. [缩到只剩一个点，跳跃能量还看不看得见它](34_cantor_point_capacity_and_resistance_threshold.md)
35. [把一小块柱集固定为零，缩成一个点时预解算子会变吗](35_cantor_cylinder_pinning_and_rank_one_resolvent_limits.md)

36. [同时把好几个小柱固定为一，容量为何需要一整张相互作用矩阵](36_cantor_finite_cylinder_capacity_and_equilibrium_matrix.md)
37. [一个零体积的 Cantor 子集，什么时候仍能有正容量](37_sparse_branching_capacity_and_critical_logarithms.md)

38. [Cantor 集上有很多细节，为什么 Fourier 高频仍不能全部衰减](38_cantor_fourier_products_and_set_fourier_dimension.md)
39. [两个 Cantor 集相加填满一个区间，概率密度却为什么仍然不存在](39_cantor_convolution_full_support_and_singular_powers.md)

40. [同一份平面分形转过不同角度，哪些投影几乎必然变得有长度](40_planar_projection_energy_and_l2_densities.md)
41. [影子中选定一个坐标，它背后的分形切片还能剩多少维](41_planar_slice_measures_energy_and_dimension.md)

42. [每条分支独立决定是否保留，随机 Cantor 构造何时拥有无穷路径](42_independent_branching_survival_and_l2_martingale.md)
43. [随机分支留下的无穷路径怎样携带测度，并具有确定的分形维数](43_random_cantor_martingale_measure_and_dimension.md)

44. [随机 Cantor 集虽然有固定的全局维数，为什么局部最密和最疏却达到两个极端](44_random_surviving_bushes_assouad_and_lower_dimension.md)
45. [几份独立随机 Cantor 集交在一起，为什么维数相加还必须先减去环境维数](45_random_cantor_intersections_codimension_and_survival.md)

46. [完整区间随机删去小柱后，独立分支为何能带来接近维数极限的 Fourier 衰减](46_b_adic_random_measure_fourier_martingale_and_salem_dimension.md)
47. [随机分形 Fourier 强度的平均值为什么恰为维数幂律，临界能量又为何必然发散](47_random_fourier_second_moment_and_critical_energy_obstruction.md)

48. [当分形测度真的具有 Fourier 衰减，几份分形相加何时产生平方可积密度甚至一个开区间](48_salem_convolution_sobolev_smoothing_and_sumset_thresholds.md)
49. [把所有差向量只记长度，为什么球面平均 Fourier 强度能够证明距离集有正长度](49_radialized_distance_measures_spherical_fourier_and_product_salem.md)

50. [坏投影不仅角平均很少，它们还能有多大的 Hausdorff 维数](50_exceptional_projection_directions_via_fourier_localization.md)
51. [固定一个中心只量别人到它的距离，什么时候仍得到平方可积的距离密度](51_pinned_distance_l2_frostman_trace_and_dyadic_spheres.md)

52. [Cantor 集的数字频率若永不收敛，为什么 Hausdorff 维数取决于振荡中最小的熵](52_cantor_oscillation_frequency_hausdorff_entropy_minimum.md)
53. [频率振荡的 packing 维数为什么读出最大的熵，而 Baire 典型与概率典型为何完全不同](53_cantor_oscillation_packing_entropy_maximum_and_residuality.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第二十六章用长短不同的两个前缀做近正方形，数出自仿射地毯的盒维数；第二十七章以分列质量和逐序列停止尺度求 Hausdorff 维数。第二十八章精确数一个局部窗口的细柱；第二十九章用空档条件比较欧氏与序列距离，算出上下二尺度谱。

[第二章](02_fractal_discrete_harmonic_extension.md)用有限层顶点逼近整张垫片。[第八章](08_compact_green_operator_and_dirichlet_spectrum.md)从随机地址构造等权质量，用胞元重量给出离散求积误差，再用紧 Green 算子构造 Dirichlet 谱和变分公式。第九章从谱读出热流，再用胞元夹逼得到计数和热迹指数。第十章从有限层图恢复角点通量，并给出胞元拼接条件；第十一章为零通量问题构造 Neumann 谱，比较两种边界下的计数和热迹。

第十六章将胞元平均误差与能量拼成锐阶 Nash 不等式；第十七章以同一尺度证明 Neumann 热核的连续性、逐点对角双边界和电阻近对角下界。

第十八章用同尺度格点和胞元推出球质量、电阻幂次与短路径；第十九章将近对角热核沿欧氏路径作链，解释次 Gaussian 指数从何而来。

第二十章比较左右不均的 Cantor 质量在实际球中的衰减；第二十一章用频率计数和针对性测度求 Hausdorff 维数，并与整层质量和的 Legendre 谱对应。

第二十二章允许不同层选择一支或两支，从累计分叉密度证明 Hausdorff 与盒维数公式；第二十三章将全局密度换成尺度块的最大、最小密度，精确求 Assouad 维数和下维数。

第三十四章用 Haar 评价代表读出柱容量、点容量和点差阻抗的临界；第三十五章把整个柱的零边界约束拆成平均值及细层投影，给出预解算子的秩一极限与范数误差。

第三十六章用共同前缀的评价矩阵求有限柱联合容量、非负电荷及概率能量对偶；第三十七章通过紧集概率弱极限得到容量倒数公式，并对统一稀疏分叉给出精确级数与临界维数上对数改正的阈值。

第三十八章精确计算 Cantor Fourier 乘积，用缺口上的 Fejér 核得全部支撑概率的共振下界及集合 Fourier 维数零；第三十九章算出二次卷积精确局部维数，并以有限数字块强大数定律证明所有有限卷积幂在满区间支撑时仍纯奇异。

第四十章以角平均和窗口卷积控制投影能量、长度与平方可积密度；第四十一章建立窄带切片测度及逐角逐截距平均能量，比较切片典型维数与例外方向。

第四十二章以独立二项分枝生成函数求灭绝阈值，再由归一世代数的平方可和鞅增量求正极限；第四十三章把子树极限组装成随机柱测度，以共同前缀能量和真正存活柱计数证明 Hausdorff 与盒维数。

第四十四章从条件骨架子分布与可达子树模式频率证明任意长完整分叉和单通道，得到 Assouad 与下维数极端；第四十五章用独立边指标精确还原交集分枝、余维相加与条件存活率，并计算临界右侧斜率。

第四十六、四十七章在完整b进区间随机保留下构造密度鞅，以条件集中、周期频率网格和sinc分解证明逐样本Salem衰减；精确平均Fourier强度及期望能量，并以共同小区间覆盖证明任何非零测度的临界能量发散。

第四十八章用任意维 Gaussian–Riesz 能量恒等式证明卷积 Sobolev 平滑、Salem 多重和正体积与内点阈值并区分端点条件；第四十九章将差测度旋转平均后用 Plancherel 推出距离测度平方可积判据，再精确计算坐标乘积的球面 Gamma 积分，给出乘积 Salem 距离集正长度。

第五十、五十一章用Frostman角度放射层与紧支撑Fourier局部化证明投影例外方向维数上界；再以频带迹估计和球面驻相衰减证明固定中心距离的局部L²及例外中心界，并明示临界未覆盖。

第五十二、五十三章以数字频率稀有尺度覆盖和极长独立块测度证明振荡集Hausdorff最小熵谱；用可数上盒覆盖与Borel–Cantelli证明packing最大熵谱，进一步区分全振荡Baire剩余、Bernoulli零测、零Hausdorff维和满packing维。
