# 反问题与正则化

先处理一个可完全计算的例子，再建立反问题与正则化的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [对角反问题的噪声放大](01_mathematical_inverse_problems_foundations.md)
2. [对角模型中的 Tikhonov 正则化](02_diagonal_tikhonov_regularization.md)
3. [什么信号被截断奇异值丢掉，又怎样选截断点](03_truncated_svd_discrepancy.md)
4. [噪声预算给定时，怎样选一把软的滤波尺](04_finite_discrepancy_quadratic_filter.md)
5. [正则化的偏差与方差](05_inverse_regularization_bias_variance.md)
6. [能把读数拟合好，不一定真有解](06_compact_singular_system_and_picard.md)
7. [对真解知道多少，就能保证多快](07_source_conditions_and_rates.md)
8. [不求逆，逐步改正读数，也要知道何时停](08_landweber_iteration_filters_and_rates.md)
9. [残差够小就停，能否替代事先知道真解的光滑度](09_landweber_discrepancy_stopping.md)
10. [用实际残差选 Tikhonov 参数](10_tikhonov_discrepancy_in_hilbert_spaces.md)
11. [反复校正残差，怎样利用更光滑的真解](11_iterated_tikhonov_and_qualification.md)
12. [奇异值之间有大缝，最坏误差究竟是多少](12_exact_ambiguity_radius_and_spectral_gaps.md)
13. [把折线的斜率变成一个精确最优的重建规则](13_supporting_line_filters_and_exact_minimax_error.md)
14. [不知道真解的平滑程度，怎样选截断位置](14_adaptive_ordered_spectral_cutoff_and_oracle_bound.md)
15. [噪声没有固定上界，怎样同时为所有截断设门槛](15_gaussian_noise_simultaneous_spectral_cutoff_bounds.md)
16. [有限噪声下的标量线性目标、最坏精度与对偶](16_linear_functional_recovery_and_noise_modulus.md)
17. [高斯噪声下的标量目标、精确线性风险与两点下界](17_gaussian_functionals_and_linear_minimax_risk.md)
18. [直线积分怎样拼回平面上的图像](18_radon_fourier_slice_and_filtered_backprojection.md)
19. [方向没有量全，何时看不见，何时只是看不清](19_finite_and_limited_angle_radon_data.md)
20. [圆盘上的脊多项式与 Chebyshev 投影](20_disk_ridge_polynomials_and_chebyshev_projections.md)
21. [圆盘 Radon 的奇异值与最优次数截断](21_disk_radon_singular_values_and_optimal_spectral_cutoff.md)
22. [稀疏凸正则化、软阈值与可核查对偶证书](22_l1_regularization_soft_threshold_and_dual_certificates.md)
23. [凸 Bregman 误差、源条件与稀疏支撑的定量稳定](23_convex_bregman_source_condition_and_sparse_error_bounds.md)
24. [相邻温度读数有噪声，怎样抹去毛刺而不抹掉台阶](24_one_dimensional_tv_denoising_and_prefix_certificates.md)
25. [把累计数据画成一条管，为什么里面最短的折线就是去噪结果](25_taut_string_geometry_and_tv_comparison_principle.md)

26. [用共轭梯度逐步消残差，实际选出了什么滤波多项式](26_krylov_least_squares_and_residual_orthogonal_polynomials.md)
27. [残差越小为什么不一定越接近真解，迭代停止保护了哪些谱点](27_cgls_filter_roots_chebyshev_and_discrepancy_examples.md)
28. [热扩散把初温细节抹掉后，测量精度究竟能换回多少](28_backward_heat_sobolev_logarithmic_minimax_constant.md)
29. [只回看一半的扩散时间，为什么误差有幂律上界却没有统一的幂律等价](29_intermediate_heat_recovery_holder_envelope_and_spectral_gaps.md)
30. [第三十章　一张半径对称的投影，怎样还原每层圆环的密度](30_radial_abel_projection_and_half_order_inversion.md)
31. [第三十一章　有噪的 Abel 投影应当在多宽的范围上作差](31_abel_uniform_noise_regularization_and_sharp_holder_rate.md)
32. [第三十二章　给出区间上所有的矩，怎样知道它们确实属于一个非负测度](32_hausdorff_moment_sequences_and_bernstein_reconstruction.md)
33. [第三十三章　有限矩代数上可以反解，为何 Hilbert 矩阵的误差却按指数放大](33_shifted_legendre_moment_inversion_and_hilbert_conditioning.md)

34. [第三十四章　截断 Hausdorff 矩问题的半正定充要条件](34_truncated_hausdorff_moments_and_interval_polynomial_positivity.md)
35. [第三十五章　正交多项式给出的 Gauss 求积与下一阶矩极小值](35_gauss_quadrature_positive_moment_extremum.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第六章将对角及有限维公式推广到 Hilbert 空间中的紧算子，区分精确可解、最小残差是否取到和正则化极限。第七章给出源条件下的收敛率及谱间距适用条件。第八章从谱滤波解释 Landweber 步数与正则化的关系；第九章用已知噪声预算和实际残差实现后验选步，分别证明无源条件一致性及有源条件的速率。第十章在紧算子框架下证明 Tikhonov 后验参数的存在性、范数一致性及半阶源条件的速率边界；第十一章用固定次数残差校正提高滤波资格阶数，分别处理先验及后验选参的速率。

第二十四章将稀疏惩罚作用在一维差分上，用前缀证书核对去噪台阶；第二十五章把证书转成累计管内的最短折线，并证明最大标定误差不会被放大。

第二十六章将共轭梯度最小二乘写成数据谱上的正交残差多项式；第二十七章用正根和 Chebyshev 对照判断小谱滤波，并算出两坐标反例中的半收敛和噪声停止。

第二十八章给反热初温恢复的对数极限及最坏误差首项；第二十九章用中间温度的精确最优滤波区分 Hölder 包络、谱节点与间隙。

第三十章从径向弦投影推导 Abel 半阶积分、精确反演和值域判据与不稳定性；第三十一章利用相邻积分核抵消得到确定性均匀噪声下的差分正则化，并以局部 Hölder 凸起证明匹配的最坏误差率。

第三十二章证明 Hausdorff 全矩非负差分判别及 Bernstein 格点测度逼近；第三十三章以移位 Legendre 多项式精确反演低阶矩、求 Hilbert 条件数指数率及先验约束下的截断误差。

第三十四章从实轴平方分解推导区间非负多项式的次数精确表示、有限矩分离与奇偶截断 Hausdorff 半正定充要条件；第三十五章证明 Gauss 求积节点与正权、最大统一精确次数以及下一阶矩最小值和唯一实现。
