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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第二十六章用长短不同的两个前缀做近正方形，数出自仿射地毯的盒维数；第二十七章以分列质量和逐序列停止尺度求 Hausdorff 维数。第二十八章精确数一个局部窗口的细柱；第二十九章用空档条件比较欧氏与序列距离，算出上下二尺度谱。

第八章用紧 Green 算子构造 Dirichlet 谱和变分公式，第九章从谱读出热流，再用胞元夹逼得到计数和热迹指数。第十章从有限层图恢复角点通量，并给出胞元拼接条件；第十一章为零通量问题构造 Neumann 谱，比较两种边界下的计数和热迹。后续可学习谱抽取与局部热核。

第十六章将胞元平均误差与能量拼成锐阶 Nash 不等式；第十七章以同一尺度证明 Neumann 热核的连续性、逐点对角双边界和电阻近对角下界。

第十八章用同尺度格点和胞元推出球质量、电阻幂次与短路径；第十九章将近对角热核沿欧氏路径作链，解释次 Gaussian 指数从何而来。

第二十章比较左右不均的 Cantor 质量在实际球中的衰减；第二十一章用频率计数和针对性测度求 Hausdorff 维数，并与整层质量和的 Legendre 谱对应。

第二十二章允许不同层选择一支或两支，从累计分叉密度证明 Hausdorff 与盒维数公式；第二十三章将全局密度换成尺度块的最大、最小密度，精确求 Assouad 维数和下维数。

第三十四章用 Haar 评价代表读出柱容量、点容量和点差阻抗的临界；第三十五章把整个柱的零边界约束拆成平均值及细层投影，给出预解算子的秩一极限与范数误差。

第三十六章用共同前缀的评价矩阵求有限柱联合容量、非负电荷及概率能量对偶；第三十七章通过紧集概率弱极限得到容量倒数公式，并对统一稀疏分叉给出精确级数与临界维数上对数改正的阈值。

第三十八章精确计算 Cantor Fourier 乘积，用缺口上的 Fejér 核得全部支撑概率的共振下界及集合 Fourier 维数零；第三十九章算出二次卷积精确局部维数，并以有限数字块强大数定律证明所有有限卷积幂在满区间支撑时仍纯奇异。

第四十章以角平均和窗口卷积控制投影能量、长度与平方可积密度；第四十一章建立窄带切片测度及逐角逐截距平均能量，比较切片典型维数与例外方向。
