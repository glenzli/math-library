# 光学相干性的数学

本书从具体例子进入光学相干性的数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [干涉条纹的可见度取决于什么](01_introduction_to_mathematical_optical_coherence.md)
2. [有限带宽为什么缩短干涉条纹](02_temporal_coherence.md)
3. [同一时刻的两处光怎样保持相干](03_spatial_coherence_and_far_field.md)
4. [相干矩阵与可分开的场模态](04_coherence_matrices_and_modes.md)
5. [相干与不相干成像：孔径怎样传递条纹](05_coherent_and_incoherent_image_transfer.md)
6. [从强度相关读相干：高斯场与有限曝光](06_gaussian_intensity_correlations_and_exposure.md)
7. [三条基线兜一圈，哪些相位差还能留下](07_closure_phase_and_interferometer_gains.md)
8. [不直接测相位，三路亮度知道多少](08_third_order_intensity_and_closure_information.md)
9. [连续相干算子与模态](09_continuous_coherence_operators_and_modes.md)
10. [Gaussian–Schell 主模与有效模态数](10_gaussian_schell_coherent_fraction.md)
11. [光斑在传播中变宽，为什么相干模态没有变多](11_gaussian_schell_phase_space_and_free_shear.md)
12. [透镜的焦平面不一定是光束最窄的地方](12_gaussian_coherence_lens_waist_and_width_inference.md)
13. [总光强的分布能认出几个相干模态](13_gaussian_mode_energy_law_and_spectral_identification.md)
14. [从随机曝光到光子计数：几何模与泊松极限](14_photocount_generating_functions_and_split_detectors.md)
15. [相干位移、总曝光与带符号协方差](15_displaced_gaussian_energy_and_signed_intensity_covariances.md)
16. [位移光计数的极点与本底歧义](16_displaced_photocount_poles_and_background_aliases.md)
17. [哪一些光计数分布，根本不可能来自随机泊松曝光](17_mixed_poisson_moment_tests_and_count_law_characterization.md)
18. [纯损失与暗计数，怎样改变混合泊松的判断](18_thinning_dark_counts_and_factorial_witnesses.md)
19. [两条闭合相位共用一条基线，误差就不独立](19_correlated_closure_phase_noise_and_profiled_likelihood.md)
20. [闭合振幅为什么通常要四条边，而不是一只三角形](20_closure_amplitudes_unsigned_incidence_and_gauge.md)
21. [三点相干圆盘与闭合相位可行域](21_triangle_coherence_disk_and_closure_phase_feasibility.md)
22. [树状相干的最大行列式补全与稀疏逆矩阵](22_tree_coherence_completion_and_sparse_inverse.md)
23. [相交相干团块的拼接、行列式和逆矩阵](23_clique_separator_coherence_completion_and_sparse_precision.md)
24. [四点闭环的相干圆盘交集与闭合相位](24_four_cycle_coherence_disk_intersection_and_closure_phase.md)
25. [如果把全部亮度分布都测下来，还会忘掉什么](25_joint_gaussian_intensity_laplace_and_principal_minors.md)
26. [两条闭环可以各自反向，亮度分布还是一模一样吗](26_cactus_coherence_intensity_and_independent_cycle_reversals.md)
27. [两个频率各自都能过镜头，为什么却不一定能合成条纹](27_partial_coherence_transmission_cross_coefficients.md)
28. [把照明方向反过来，怎样从亮度中分出物体的相位](28_weak_object_transfer_and_opposite_illumination_phase.md)
29. [第二十九章　有限区间上的带限相干核，究竟拥有多少接近完整的模态](29_bandlimited_sinc_coherence_trace_and_spectral_transition.md)
30. [第三十章　为什么一张带限积分核也能由微分方程的本征模态来描述](30_prolate_commuting_legendre_operator_and_common_modes.md)
31. [第三十一章　有限 Fourier 变换与共同微分模态，如何读出小带宽时的谱阶数](31_finite_fourier_common_modes_and_small_bandwidth_asymptotics.md)
32. [第三十二章　带限积分谱的增长率，为什么精确地由本征函数的端点值决定](32_sinc_eigenvalue_derivative_endpoint_and_monotonicity.md)

33. [第三十三章　sinc 积分算子的一串非整数谱权重，怎样组成一个整数计数的概率分布](33_sinc_fredholm_spectral_count_bernoulli_and_clt.md)
34. [第三十四章　整数谱计数不仅有中心极限，单个整数的概率和较远尾部也能被定量](34_sinc_spectral_count_local_clt_and_moderate_deviation.md)

35. [第三十五章　谱计数的 Gaussian 局部近似怎样加入第一个偏斜修正](35_bernoulli_spectral_count_local_edgeworth_expansion.md)
36. [第三十六章　不只得到中偏差的指数率，还能求出谱计数远尾概率前面的乘法因子](36_tilted_lattice_saddlepoint_and_precise_tail_asymptotics.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

先掌握复振幅的平均与可见度，再比较频谱造成的时间相干和光源形状造成的空间相干。第四章用相干矩阵整理多点观测；第五章区分复振幅与强度的成像传递，第六章用高斯四阶矩解释强度相关和曝光平均。第七章用闭环乘积区分光路相位和源相位，第八章从高斯六阶矩读出三路强度中的闭合信息及其符号限制。第九、十章从有限矩阵转到连续相干算子，计算 Gaussian–Schell 光斑的首模占比及有效模态数。

第十五章加入确定相干振幅并计算各路曝光协方差；第十六章用极点分开随机模态与相干能量，标出未知计数本底的歧义。

第十九章用基线协方差核对闭合相位与消去台站误差的加权拟合；第二十章用无符号关联矩阵刻画闭合振幅、二分分量和奇环组合。

第二十一章推导第三条相干边的精确可行圆盘与闭合相位锐界；第二十二章证明树状边资料的唯一最大行列式补全及其局部逆矩阵。

第二十五章证明联合亮度分布等价于全部有标签主子式；第二十六章区分可独立反向的闭环和共享边后相互约束的闭环。

第二十七章从非相干叠加的倾斜照明推导部分相干传递交叉系数，区分各级透过与共同成纹；第二十八章借零级与弱侧带的配对，证明相反照明的和差分离并解出半孔径相衬传递频带。

第二十九章由带限积分算子的迹、平方迹控制有限区间相干模态计数和对数谱过渡；第三十章明确 Legendre 型自伴微分算子的定义域，证明与 sinc 核交换并得到共同本征基。

第三十一章建立有限 Fourier 与 sinc、Legendre 扰动的共同模态，给出小参数谱首项；第三十二章证明共同谱分支的端点导数公式与严格递增性，核对小带宽对数导数和迹。

第三十三章引入由 sinc 谱构造的独立 Bernoulli 整数计数与 Fredholm 行列式，证明对数涨落尺度中心极限；第三十四章用全频率特征函数界和指数倾斜证明统一局部中心极限与精确中偏差率。

第三十五章利用 Bernoulli 因子的统一累积量四阶余项推导首个局部 Edgeworth 偏度修正与统一误差界；第三十六章以匹配整数均值的指数倾斜求局部鞍点和精确格点尾概率，区分中偏差指数率及乘法近似有效尺度。
