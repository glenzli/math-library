# 数学光学与波动

使用几何距离、三角函数和一元最优化。研究范围是理想数学光学模型。

当前版本为扩写中的阶段稿。

## 正文

1. [光学路径与平面界面折射](01_optical_paths_and_refraction.md)
2. [平面波、波前与波动方程](02_plane_waves_and_wavefronts.md)
3. [薄透镜的近轴成像](03_thin_lens_paraxial_imaging.md)
4. [傍轴高斯束的传播](04_gaussian_beam_paraxial_model.md)
5. [两面之间有厚度时，透镜的焦点怎么算](05_ray_transfer_and_thick_lenses.md)
6. [孔径的远场为什么是一张 Fourier 图](06_fresnel_propagation_and_fourier_diffraction.md)
7. [非相干成像为什么看瞳孔的重叠](07_incoherent_imaging_and_pupil_autocorrelation.md)
8. [圆孔的截止频率与像素的采样界](08_circular_aperture_mtf_and_pixel_sampling.md)
9. [折射角已经知道，界面两侧的振幅怎样算](09_tangential_admittance_and_fresnel_scattering.md)
10. [有时反射恰好消失，有时全反射却仍有场](10_brewster_angles_and_total_internal_reflection.md)

11. [一片透明平板，为什么有时几乎不反光](11_coherent_slab_transmission_and_phase_average.md)
12. [用一层薄膜消掉两面反光：四分之一波增透](12_quarter_wave_antireflection_and_detuning.md)
13. [把透明薄膜叠起来，怎么反而做成镜子](13_multilayer_transfer_and_quarter_wave_bragg_mirrors.md)
14. [布拉格镜挡住哪些频率，禁带边缘又怎样衰减](14_bloch_stop_bands_and_finite_stack_attenuation.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与微分方程、Fourier 分析、数学分析及 [Curio《摄影成像科学》](https://github.com/glenzli/curio/tree/main/books/photographic-imaging-science) 的物理背景并读，专注数学推导。

第五、六章分别补足近轴矩阵与标量衍射；第七、八章定量区分非相干光学传递、有限像素面积和离散采样。第九章从 Maxwell 切向条件推导 Fresnel 振幅，第十章区分 Brewster 消反射和全反射的倏逝能流。后续可将瞳孔相位像差、部分相干及偏振进一步纳入成像模型。

第十一章把相干平片的多程反射算成透射谱，区分半高宽与相位平均；第十二章在两侧不同的单层膜上证明零反射条件，再辨认相位与膜料失配。
