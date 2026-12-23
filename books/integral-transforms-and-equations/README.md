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

[习题解答](SOLUTIONS.md)

## 继续阅读

与特殊函数、微分方程、Fourier 分析和泛函分析并读。

第二章处理变上限的 Volterra 方程与卷积，第三章处理固定区间的 Fredholm 方程。第四章从二阶边值问题构造 Green 核，第五章说明正半定连续核何时有逐点且一致的谱展开。第六章用两套奇异方向分清第一类方程的有解、唯一与稳定；第七章从累计积分出发比较截断与正则化。第八章对 Abel 核给出精确值域、逆映射及弦积分例子，第九章用分数积分半群完成 Caputo 初值问题的求解。后续可继续学习 Fourier 与正交变换，以及不预知源条件时怎样选正则化参数。

第十章把对数坐标用于 Mellin 反演与尺度卷积；第十一章从二维 Fourier 的角平均推导径向 Hankel 反演、圆盘及高斯公式。

第十八章用圆周正核、奇核与正负频证明 Cauchy 主值的两侧跳跃，第十九章用对数因子与整数绕数完整分类标量圆周解析拼接。
