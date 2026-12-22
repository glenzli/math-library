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

[习题解答](SOLUTIONS.md)

## 继续阅读

与特殊函数、微分方程、Fourier 分析和泛函分析并读。

第二章处理变上限的 Volterra 方程与卷积，第三章处理固定区间的 Fredholm 方程。第四章从二阶边值问题构造 Green 核，第五章说明正半定连续核何时有逐点且一致的谱展开。第六章用两套奇异方向分清第一类方程的有解、唯一与稳定；第七章从累计积分出发比较截断与正则化。第八章对 Abel 核给出精确值域、逆映射及弦积分例子，第九章用分数积分半群完成 Caputo 初值问题的求解。后续可继续学习 Fourier 与正交变换，以及不预知源条件时怎样选正则化参数。
