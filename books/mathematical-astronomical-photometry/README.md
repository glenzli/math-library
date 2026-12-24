# 天体测光的数学

本书从具体例子进入天体测光的数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [凌星深度与不完整遮挡](01_introduction_to_mathematical_astronomical_photometry.md)
2. [两条不同时间采样的光变怎样比较](02_photometry_baseline.md)
3. [透镜为什么让背景星暂时变亮](03_lensing_light_curve.md)
4. [从星像孔径的计数里扣掉天空](04_aperture_counts_and_photometric_noise.md)
5. [从每秒电子数到宽带星等](05_photon_bandpasses_and_magnitude_calibration.md)
6. [两颗星挤在一起，哪一份光还能量出来](06_blended_stars_and_identifiable_fluxes.md)
7. [连续曝光不独立时，怎样量凌星深度](07_correlated_light_curve_and_transit_depth.md)
8. [两张照片的星点不一样宽，应该怎样相减](08_matched_psfs_and_difference_image.md)
9. [差分图消掉了恒星，怎样计算剩下的噪声](09_difference_noise_and_reference_covariance.md)
10. [宽波段消光与曲率](10_broadband_atmospheric_extinction_and_curvature.md)
11. [颜色与气团量的交互校准](11_color_airmass_calibration_and_cycle_identifiability.md)
12. [一张曝光记住了多少凌星的形状](12_finite_exposure_transit_integrals.md)
13. [读出噪声和快门拖尾之间，怎样选择计时的曝光长度](13_exposure_duration_and_transit_timing_information.md)
14. [临边昏暗时，凌星深度不再只是面积](14_limb_darkening_flux_and_interior_small_occultations.md)
15. [遮挡盘贴着星边时，减光可以不再按半径平方缩放](15_limb_contact_boundary_layer_and_missing_brightness.md)
16. [遮住半边自转星盘，为什么谱线中心会向另一侧移](16_transit_spectral_centroids_and_rotation_parity.md)
17. [遮挡盘会平均速度，一个凌星弦究竟能看清几种自转](17_occulted_velocity_averages_and_chord_identifiability.md)
18. [偏心有限源点透镜的尺度与亮度矩](18_finite_source_point_lens_scaling_and_radial_averages.md)
19. [折叠焦散的接触幂律及条带反演](19_fold_caustic_contact_exponents_and_strip_inversion.md)
20. [两幅像没分开，为什么星点的位置还是会动](20_point_lens_image_centroids_and_blended_baselines.md)
21. [光心画出的椭圆，怎样不被恒星本身的自行盖住](21_astrometric_ellipses_and_proper_motion_projection.md)
22. [两张星图错半个像素，原本叠在一起的频率能分开吗](22_dithered_exposures_and_exact_spectral_alias_blocks.md)
23. [微移解得开，为什么噪声还可能把它冲掉](23_dither_variance_optimal_phases_and_calibration.md)
24. [未分辨随机星源的点扩散图像与亮度协方差](24_unresolved_marked_poisson_star_field_and_psf_covariance.md)
25. [光子阶乘累积量与表面亮度涨落的尺度](25_photon_factorial_cumulants_and_surface_brightness_fluctuations.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

前五章从凌星几何和基线辨识，走到微引力透镜、孔径计数与宽带星等。第六章联合处理邻星和背景，辨认混光带来的方差与偏差；第七章在相关噪声下估计凌星深度，分开固定模板与搜索多份模板的误报率。第八章先匹配两张照片的点扩散函数，辨别配准残差与真实变光；第九章把差分噪声的相关性及共用参考的误差纳入测量。第十、十一章转向气团量：先从宽带权重推导消光曲率，再用颜色交互与观测循环判断校准参数何时可辨识。

第十六章用谱线的一阶矩核对凌星速度偏移和弦对称；第十七章追踪有限遮挡的权重修正以及单弦和双弦的参数可辨识。

第十八章由有限星面平均求点透镜的偏心缩放与亮度矩；第十九章用局部折叠模型求第一接触指数，并由 Abel 积分恢复条带。

第二十章从点透镜双像求未分辨光心并区分混光基线；第二十一章推导天体测量椭圆，用自行剖面识别爱因斯坦角。
