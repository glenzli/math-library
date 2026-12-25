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
26. [两份曝光的交叉协方差，怎样无偏地估出星野涨落](26_split_exposure_covariance_estimator_and_finite_sample_variance.md)
27. [知道总光子数后，分曝光标签还提供信息吗](27_pooled_photon_factorials_and_variance_reduction.md)
28. [天文观测不是整点打卡时，如何给一段周期信号公平打分](28_weighted_floating_mean_periodogram_and_fixed_frequency_null.md)
29. [周期图上两个峰几乎一样时，是真有两个周期还是采样造成的](29_periodogram_spectral_window_aliases_and_scan_significance.md)
30. [两次观测隔了很久，中间到底漏掉多少圈](30_transit_ephemerides_epoch_aliases_and_gap_cost.md)
31. [一条很慢的凌星计时波，有多少会被直线吃掉](31_detrended_transit_timing_and_long_period_sensitivity.md)
32. [圆轨道接触几何与恒星密度反演](32_circular_transit_contact_geometry_and_stellar_density.md)
33. [短时长光度偏心效应与密度偏差](33_photoeccentric_density_shift_and_short_transit_error.md)
34. [第三十四章　只比较两种颜色，为什么就能得到一个黑体温度](34_blackbody_color_temperature_and_ordered_bandpasses.md)
35. [第三十五章　星光既可能因为温度较低而偏红，也可能沿途被削弱，能不能区分](35_three_band_planck_curvature_and_reddening_identifiability.md)
36. [第三十六章　圆对称恒星亮度的频率曲线为什么会记录不同的径向矩](36_radial_brightness_hankel_visibility_and_limb_profiles.md)
37. [第三十七章　平方可见度的精确唯一性，为什么并不保证亮度反演稳定](37_radial_squared_visibility_analytic_uniqueness_and_moment_instability.md)
38. [第三十八章　薄的球对称发光体，从一张亮度剖面能否恢复其径向发光率](38_spherical_emissivity_abel_projection_and_inversion.md)
39. [第三十九章　亮度测量有一点误差时，能把局部发光率恢复到什么精度](39_abel_noisy_inversion_cumulative_and_sharp_holder_rate.md)

40. [第四十章　越向中心越亮的球对称发光体，为什么可以看成许多个均匀发光球](40_monotone_emissivity_uniform_ball_mixture_and_half_light.md)
41. [第四十一章　只知道投影亮度的二阶矩，累计光度还能被限制得多紧](41_monotone_emissivity_moment_bounds_convex_envelopes.md)

42. [第四十二章　投影光度的所有高阶径向矩怎样对应非增球状发光率的混合半径](42_monotone_ball_mixture_beta_product_and_moment_identification.md)
43. [第四十三章　有限精度的投影矩可以把混合半径分布恢复到怎样的空间分辨率](43_photometric_moment_transport_resolution_and_noise_bounds.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

前五章从凌星几何和基线辨识，走到微引力透镜、孔径计数与宽带星等。第六章联合处理邻星和背景，辨认混光带来的方差与偏差；第七章在相关噪声下估计凌星深度，分开固定模板与搜索多份模板的误报率。第八章先匹配两张照片的点扩散函数，辨别配准残差与真实变光；第九章把差分噪声的相关性及共用参考的误差纳入测量。第十、十一章转向气团量：先从宽带权重推导消光曲率，再用颜色交互与观测循环判断校准参数何时可辨识。

第十六章用谱线的一阶矩核对凌星速度偏移和弦对称；第十七章追踪有限遮挡的权重修正以及单弦和双弦的参数可辨识。

第十八章由有限星面平均求点透镜的偏心缩放与亮度矩；第十九章用局部折叠模型求第一接触指数，并由 Abel 积分恢复条带。

第二十章从点透镜双像求未分辨光心并区分混光基线；第二十一章推导天体测量椭圆，用自行剖面识别爱因斯坦角。

第二十二、二十三章区分微移采样的频谱辨识与估计方差；第二十四至二十七章由随机星源的点扩散图像走到光子涨落、交叉曝光协方差与合并计数的精确误差。

第二十八章从加权最小二乘推导浮动均值周期图和固定频率零分布；第二十九章区分谱窗、错时后的精确混叠和频率扫描误报。

第三十章从单条带权凌星历表走到跨观测空档的未知圈数，定量区分编号混叠和给定编号的外推误差；第三十一章剔除直线历表再做周期检测，求长周期在两个相位上不同的弱化幂次。

第三十二章从圆轨道的两对接触时长反演尺度与密度；第三十三章用椭圆轨道的局部展开说明速度造成的密度偏差、接触偏移及偏心率下界。

第三十四章证明理想黑体两色温度对逆温度的单调性，推广至分离的宽带积分并给出灵敏度；第三十五章在仿射消光的三频模型中用 Planck 曲率证明三参数识别，区分冷热端退化、噪声与额外频带检验。

第三十六章由圆对称亮度的径向 Fourier–Bessel 可见度求精确矩展开、幂律临边与均匀盘尺度；第三十七章证明紧支撑平方数据连续区间的解析唯一性、有限数据非唯一性及总变差不稳定反例。

第三十八章对光学薄球对称发光体推导 Abel 投影、唯一反演、边缘幂律及三维光度矩；第三十九章利用差分核绝对积分，求累积与局部反演的确定性噪声界，并证明 Hölder 类上的尖锐恢复误差阶。

第四十章用均匀球混合刻画非增球对称发光率，推出中心亮度、全光度集中及半光度半径界；第四十一章利用凸下包络和凹上包络精确求固定二阶矩下的累计光度范围。

第四十二章从均匀球的 Beta 投影乘积求全阶矩变换及完整矩唯一性，给两半径模型显式恢复；第四十三章证明精确有限矩的混合半径概率运输距离锐阶，构造正的有限差分匹配谱，并用正三角核逼近给逐矩噪声下的确定性运输上界。
