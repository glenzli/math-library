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
10. [怎样判断一叠投影是否来自同一幅图](10_radon_range_and_moment_consistency.md)
11. [只拍有限个角度时，角向细节怎样混在一起](11_angular_sampling_and_aliasing.md)
12. [从 Fourier 相位读位移，哪种花纹会给出多个答案](12_fourier_phase_registration_and_periodic_aliases.md)
13. [同时允许变亮和偏移，哪些位移还看得见](13_local_translation_and_brightness_nuisance_projection.md)
14. [先忘记平移：把旋转和缩放变成对数极坐标上的平移](14_log_polar_fourier_magnitude_for_rotation_and_scale.md)
15. [用复频谱区分正反朝向，再把位移放回来](15_centered_complex_spectra_and_exact_similarity_ambiguities.md)
16. [像素分箱与高斯光点的定位信息](16_pixel_quantization_and_gaussian_localization_information.md)
17. [微移曝光和通量背景的得分投影](17_dithered_poisson_exposures_and_nuisance_information.md)
18. [拍一条直边，为什么能测出一个方向的清晰度](18_edge_spread_projections_and_directional_mtf.md)
19. [把直边斜着拍：子像素相位、差分与混叠](19_slanted_edge_sampling_and_difference_transfer.md)
20. [一张 Bayer 原始图里，三个颜色放在哪些频带](20_bayer_mosaic_modulation_and_color_band_separation.md)
21. [彩色伪影来自哪里：频带重叠与噪声可以分开算](21_bayer_color_aliasing_noise_and_residual_diagnostics.md)
22. [像素重叠积分、守恒重采样与复合损失](22_pixel_overlap_conservative_remapping_and_composition_loss.md)
23. [像素内部的分片线性重建与精确再积分](23_piecewise_linear_pixel_reconstruction_and_exact_remapping.md)
24. [旋转照片时，斜着切过的像素怎样守住通量](24_polygon_overlap_moments_and_conservative_affine_pixels.md)
25. [分几次推同样远，为什么图像反而更糊](25_fractional_pixel_translation_and_accumulated_blur.md)
26. [第二十六章　两个亮点挤成一团，光里还留着多少间距的信息](26_gaussian_two_point_sources_and_spatial_mode_information.md)
27. [第二十七章　模态中心偏了一点，系统会不会把偏心误以为两个光点](27_mode_misalignment_crossover_and_two_reference_identifiability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第二章把已知模糊当作正向成像算子，区分不可辨认的分量与容易放大误差的分量。第三章讨论两种二次正则化。第四章改用离散总变差并给出边流证书；第五章用带权累计折线与管道约束求一维去噪解。第六章转向泊松光子计数及非负似然；第七章推导乘法更新，并区分损失下降、边界的固定点和真正的最优解。第八章由 Fourier 切片推导滤波反投影；第九章区别有限角数据下的唯一性、稳定性与缺角置零。第十章用投影矩和频率原点的光滑性刻画相容数据；第十一章用角向 Fourier 模分开讨论离散角度混叠和带限测量噪声。

第十六章用条件方差衡量像素积分丢掉的定位信息；第十七章在固定光子预算下比较微移相位，并从共有通量与背景中提取可区分的局部位移。

第十八章把直边扩展的导数接到方向传递函数，区分光学和像素积分；第十九章说明斜边子像素采样、差分频率修正、混叠与差分噪声。

第二十章用周期滤阵的调制分离强度与色差；第二十一章逐项核对超带宽细纹被误认作颜色的过程，并比较同量副本的噪声。

第二十四章通过多边形面积和一阶矩做二维守恒重采样；第二十五章将反复亚像素平移和一次平移的额外模糊分开。

第二十六章推导高斯双点源直接成像与空间模态计数的 Fisher 信息差异；第二十七章对比单基准的精确歧义、双基准辨识和小偏移下的条件／联合信息。
