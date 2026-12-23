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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

前五章从凌星几何和基线辨识，走到微引力透镜、孔径计数与宽带星等。第六章联合处理邻星和背景，辨认混光带来的方差与偏差；第七章在相关噪声下估计凌星深度，分开固定模板与搜索多份模板的误报率。第八章先匹配两张照片的点扩散函数，辨别配准残差与真实变光；第九章把差分噪声的相关性及共用参考的误差纳入测量。第十、十一章转向气团量：先从宽带权重推导消光曲率，再用颜色交互与观测循环判断校准参数何时可辨识。
