# 积分变换与积分方程

使用反常积分、指数增长界和常微分方程，先从单实参数变换入手。

当前版本为扩写中的阶段稿。

## 正文

1. [Laplace 变换与增长条件](01_laplace_transforms_of_functions.md)
2. [Volterra 方程为什么不怕迭代太多次](02_volterra_resolvents_and_laplace_convolution.md)
3. [Fredholm 方程在什么条件下有解](03_fredholm_alternative_for_continuous_kernels.md)
4. [边界条件怎样进入 Green 函数](04_dirichlet_green_kernels.md)
5. [何时能把连续核按特征函数一致展开](05_positive_kernel_mercer_expansion.md)
6. [第一类积分方程：哪些数据有原像](06_first_kind_ranges_and_volterra_singular_system.md)
7. [带噪首类方程：截断与 Tikhonov 正则化](07_spectral_cutoffs_and_tikhonov_regularization.md)
8. [一个平方根核，为什么再积分一次就能反演](08_abel_equations_and_radial_projection.md)
9. [能不能只积半次，再把另半次补回来](09_fractional_integrals_and_caputo_relaxation.md)

10. [变化的是尺度，不是位置，应该怎样做变换](10_mellin_transform_and_scale_convolution.md)
11. [当二维图案只看半径时，角度去了哪里](11_radial_fourier_and_hankel_transform.md)
12. [不离开实轴，怎样从 Laplace 变换还原一个时刻](12_post_widder_real_axis_inversion.md)
13. [沿一条竖线反演，为什么跳点只读出两个极限的平均](13_bromwich_inversion_and_abel_regularization.md)
14. [把 Fredholm 核换成一张矩阵后，怎样核实误差](14_finite_rank_fredholm_approximation_and_residual_certificates.md)
15. [共振处是没有解，还是解不再唯一](15_fredholm_resonance_projection_and_jordan_poles.md)
16. [核在对角线上发散，积分方程为什么仍然好用](16_weakly_singular_fredholm_kernels_and_smoothing.md)
17. [把奇点积分掉，再判断采样矩阵是否可靠](17_product_integration_sampling_and_collective_stability.md)
18. [同一个圆周积分，从里外逼近为什么差一个原函数](18_circle_cauchy_projections_and_plemelj_jump.md)
19. [圆周上的两份解析函数怎样拼接，绕一圈又会留下什么](19_scalar_riemann_hilbert_jumps_and_winding.md)
20. [三角矩阵跳跃与缺失频率的有限方程](20_triangular_matrix_jumps_and_fourier_obstructions.md)
21. [显式内外因子与矩阵跳跃稳定性](21_elementary_matrix_factorizations_and_jump_stability.md)
22. [Landweber 谱滤波与早停](22_landweber_spectral_filters_and_early_stopping.md)
23. [Morozov 差距停步与源条件速率](23_morozov_discrepancy_and_landweber_source_rates.md)

24. [Mercer 正核展开及 Fredholm 积分级数](24_mercer_positive_kernels_and_fredholm_series.md)
25. [Fredholm 首余子式与预解积分核](25_fredholm_first_minor_and_resolvent_kernel.md)

26. [Carleman 半轴核、Mellin 对角化与连续谱](26_carleman_integral_operator_and_mellin_diagonalization.md)
27. [截断 Carleman 的迹矩与特征值数量极限](27_truncated_carleman_trace_moments_and_eigenvalue_counts.md)

28. [Stieltjes 变换的虚部，怎样还原真实轴上的质量](28_stieltjes_transform_poisson_inversion_and_atoms.md)
29. [一列数何时真的是非负测度的矩：有限差分与二项恢复](29_hausdorff_moments_and_binomial_measure_reconstruction.md)

30. [从 Laplace 变换的小参数幂律，能否反推出质量的长程增长](30_power_law_laplace_karamata_tauberian_equivalence.md)
31. [累计增长已经确定，怎样再恢复密度和单项系数的渐近](31_monotone_density_and_generating_function_tauberian_limits.md)

32. [Mittag–Leffler 松弛为什么是正指数函数的混合](32_mittag_leffler_positive_mixtures_and_tail_asymptotics.md)
33. [分数 Volterra 方程的正预解核与强迫响应](33_fractional_volterra_positive_forcing_resolvents.md)
34. [用一个走走停停的时钟，怎样解释分数阶衰减](34_inverse_stable_clock_and_laplace_mixture.md)
35. [分数热核守恒，但为什么不能把两段时间各自扩散再相接](35_fractional_heat_kernel_mass_scaling_and_memory.md)

36. [第三十六章　每一层都是平滑高斯，为什么分数热核的中心仍可能无穷大](36_inverse_clock_small_times_and_fractional_heat_singularities.md)
37. [第三十七章　分数热算子究竟能把 Lp 函数提高到什么空间](37_fractional_heat_lp_smoothing_and_endpoint_limits.md)

38. [第三十八章　交替导数的符号如何刻画非负 Laplace 混合：Bernstein–Widder 表示](38_bernstein_widder_via_hausdorff_sampling.md)
39. [第三十九章　导数完全单调的非负函数，为什么能够生成一整族非负 Laplace 混合](39_bernstein_functions_and_exponential_laplace_mixtures.md)

40. [第四十章　在 Bernstein 函数中再要求混合密度完全单调，怎样得到 Stieltjes 型积分](40_complete_bernstein_functions_and_stieltjes_representations.md)
41. [第四十一章　非零 Stieltjes 函数与完全 Bernstein 函数为什么互为倒数](41_stieltjes_reciprocals_rational_interlacing_and_measure_closure.md)

42. [第四十二章　Poisson 核的共轭核怎样在实直线上分离正负频率](42_real_line_hilbert_poisson_and_frequency_projections.md)
43. [第四十三章　上半平面解析函数的平方可积边界：Cauchy 跳跃关系与 Hardy 空间的完整频率刻画](43_half_plane_cauchy_jump_and_hardy_l2_characterization.md)

44. [第四十四章　圆盘 Hardy 空间中的解析函数，为什么有限个取值能由核函数构造最小范数插值](44_disk_hardy_reproducing_kernels_and_minimum_norm_interpolation.md)
45. [第四十五章　Hardy 函数的零点为什么受限，有限 Blaschke 因子怎样解释插值核的正交补](45_jensen_zero_condition_and_finite_blaschke_subspaces.md)

46. [第四十六章　无限 Blaschke 乘积：何时能以一个等距因子容纳所有指定零点](46_infinite_blaschke_product_and_zero_subspace.md)
47. [第四十七章　从边界模量重建解析因子，以及多项式内外分解](47_hardy_outer_integral_and_polynomial_factorization.md)

48. [第四十八章　Beurling 不变子空间定理与一般内外分解](48_beurling_invariant_subspaces_and_inner_outer_factorization.md)
49. [第四十九章　内函数的整除格与压缩移位的不变子空间](49_inner_divisibility_lattices_and_compressed_shift.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与特殊函数、微分方程、Fourier 分析和泛函分析并读。

第二章处理变上限的 Volterra 方程与卷积，第三章处理固定区间的 Fredholm 方程。第四章从二阶边值问题构造 Green 核，第五章说明正半定连续核何时有逐点且一致的谱展开。第六章用两套奇异方向分清第一类方程的有解、唯一与稳定；第七章从累计积分出发比较截断与正则化。第八章对 Abel 核给出精确值域、逆映射及弦积分例子，第九章用分数积分半群完成 Caputo 初值问题的求解。后续可继续学习 Fourier 与正交变换，以及不预知源条件时怎样选正则化参数。

第十章把对数坐标用于 Mellin 反演与尺度卷积；第十一章从二维 Fourier 的角平均推导径向 Hankel 反演、圆盘及高斯公式。

第十八章用圆周正核、奇核与正负频证明 Cauchy 主值的两侧跳跃，第十九章用对数因子与整数绕数完整分类标量圆周解析拼接。

第二十章计算三角矩阵跳跃的频率约束及其有限耦合矩阵；第二十一章构造显式内外因子并求临界参数附近的逆范数和小扰动界。

第二十二章量出 Landweber 迭代的谱偏差与噪声放大，第二十三章用差距停步和谱插值，在未知光滑阶时取得相应源条件速率。

第二十四章从采样正性和紧的谱坐标图证明 Mercer 一致展开、对角迹与正核 Fredholm 级数；第二十五章通过分片秩压缩推广至连续迹类核，并以首余子式的核恒等式恢复积分方程的预解核。

第二十六章通过对数坐标上的酉卷积化和留数积分给 Carleman 的显式 Mellin 乘子、范数、连续谱与不稳定逆。

第二十七章将正核压缩到有限对数窗，从循环积分求单位长度迹矩，经连续测试逼近恢复固定阈值的特征值计数。

第二十八章由 Stieltjes 变换的虚部还原区间及原子质量，证明 Poisson 弱反演的定量测试误差。

第二十九章由交替有限差分与二项阶乘矩证明 Hausdorff 矩存在唯一性，给离散测度和远场变换重建误差。

第三十章用非负Laplace测度缩放与指数坐标紧支撑矩，证明纯幂律Karamata Abel/Tauber双向。

第三十一章用前后区间平均证明单调密度定理，恢复生成函数部分和/单项并构造非负振荡反例。

第三十二章由割线 Stieltjes 表示证明 Mittag–Leffler 正混合、完全单调及导数尾项；第三十三章推出正 Volterra 预解核、强迫响应、精确幅度界及有限输入偏离的长时间渐近。

第三十四章构造逆稳定时钟并推导其概率变换；第三十五章用该时钟混合普通热核，核对分数扩散的守恒、尺度和非半群性。

第三十六章从稳定正跳的小运行时间跨越概率求逆时钟的精确负矩和分数热核的维数相关中心奇性；第三十七章区分核可积性、亚临界 Young 估计、临界弱型与内部强型及不可逾越的强范数端点。

第三十八章由交替差分与 Hausdorff 抽样构造完全单调函数的 Bernstein–Widder 唯一非负 Laplace 表示，借指数倾斜推广到无限质量；第三十九章积分导数表示建立 Bernstein 函数三元组刻画，用正卷积级数与紧化证明指数完全单调、表示测度卷积恒等及反向判据。

第四十章由完全单调混合密度和非负积分交换完整证明完全 Bernstein 函数、Stieltjes 函数的等价结构、紧区间有限表示及导数矩唯一性；第四十一章证明有限 Stieltjes 与完全 Bernstein 有理函数的实零点交错及留数符号，再用紧区间非负测度的点态闭性与有限原子逼近建立一般非零倒数定理。

第四十二章从指数频率积分推导实直线 Poisson 与共轭核，建立 Hilbert 的 L² 乘子、Schwartz 主值及正负频率投影；第四十三章由 Cauchy 积分得到范数边界跳跃，并以 Cauchy–Riemann–Fourier 方程证明半平面 Hardy L² 的完整正频率等距表征。

第四十四章建立圆盘 Hardy 空间 Taylor 系数及 L² 边界范数、再生核和有限 Gram 最小范数插值；第四十五章由 Jensen 圆周均值给零点必要条件，有限 Blaschke 因子等距与零点约束的闭子空间、显式正交基及 Hermite 数据最小范数解。

第四十六章证明无限 Blaschke 乘积的范数与局部收敛、零约束子空间及其完备正交基；第四十七章由有界对数权构造归一化解析外因子，证明多项式内外分解并辨明无内部零点不等于外性。

第四十八章通过移位游走空间的一维性证明 Beurling 不变子空间定理及一般循环内外因子分解；第四十九章以反向包含刻画内函数的整除格，并分类模型空间压缩移位的闭不变子空间。
