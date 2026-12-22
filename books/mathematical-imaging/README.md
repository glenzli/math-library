# 数学成像

先处理一个可完全计算的例子，再建立数学成像的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [离散图像的扩散和平滑](01_mathematical_imaging_foundations.md)
2. [一排像素的哪些变化会被卷积抹掉](02_finite_convolution_and_fourier_modes.md)
3. [反卷积里，为什么不把每个读数拟合到底](03_deconvolution_and_tikhonov_regularization.md)
4. [总变差去噪：哪几块像素会真正变得一样](04_discrete_total_variation_and_flux_certificates.md)
5. [一维总变差：把累计读数穿进一根细绳](05_weighted_taut_string_and_levels.md)
6. [数到的是几个光子，为什么不先做最小二乘](06_poisson_counts_and_nonnegative_likelihood.md)
7. [把计数分给可能的来源，再改一次亮度](07_photon_allocation_and_multiplicative_em.md)
8. [从一张张投影，怎样拼回平面的频谱](08_radon_slices_and_filtered_backprojection.md)
9. [少照一段角度，还能知道图像是什么吗](09_limited_angle_identifiability_and_instability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第二章把已知模糊当作正向成像算子，区分不可辨认的分量与容易放大误差的分量。第三章讨论两种二次正则化。第四章改用离散总变差并给出边流证书；第五章用带权累计折线与管道约束求一维去噪解。第六章转向泊松光子计数及非负似然；第七章推导乘法更新，并区分损失下降、边界的固定点和真正的最优解。第八章由 Fourier 切片推导滤波反投影；第九章区别有限角数据下的唯一性、稳定性与缺角置零。
