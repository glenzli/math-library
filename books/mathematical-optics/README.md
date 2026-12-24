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
15. [两面布拉格镜之间，为什么反而能透过一个频率](15_mirror_symmetric_defects_and_localized_center_modes.md)
16. [扫的是整个频率时，缺陷峰有多窄](16_defect_resonance_frequency_line_shape_and_width.md)
17. [两束光通过直线偏振片都一样亮，怎么还会不一样](17_polarization_coherency_and_stokes_geometry.md)
18. [只测四次亮度，怎么把偏振的四个数分清](18_tetrahedral_polarimetry_and_noise_projection.md)
19. [一块透光片为什么可能改变偏振度，却不能磨掉纯态的偏振](19_jones_mueller_determinants_and_diattenuation.md)
20. [不同光路的读数叠在一起，真实的退偏振如何认出来](20_incoherent_mueller_mixtures_and_positivity_tests.md)
21. [把无损偏振元件读成转动：波片的顺序为什么重要](21_lossless_jones_rotations_and_composed_waveplates.md)
22. [绕过三种偏振后，干涉条纹为何移位](22_polarization_triangle_and_pancharatnam_phase.md)
23. [圆环瞳孔的重叠几何与归一化反差差异](23_annular_pupil_overlap_and_normalized_contrast_tradeoff.md)
24. [光瞳相位差方差与小像差时的传递函数](24_pupil_phase_variance_and_small_aberration_transfer.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与微分方程、Fourier 分析、数学分析及 [Curio《摄影成像科学》](https://github.com/glenzli/curio/tree/main/books/photographic-imaging-science) 的物理背景并读，专注数学推导。

第五、六章分别补足近轴矩阵与标量衍射；第七、八章定量区分非相干光学传递、有限像素面积和离散采样。第九章从 Maxwell 切向条件推导 Fresnel 振幅，第十章区分 Brewster 消反射和全反射的倏逝能流。后续可将瞳孔相位像差、部分相干及偏振进一步纳入成像模型。

第十一章把相干平片的多程反射算成透射谱，区分半高宽与相位平均；第十二章在两侧不同的单层膜上证明零反射条件，再辨认相位与膜料失配。

第二十一章从复矩阵导出偏振球转动与波片的合成轴；第二十二章把三个偏振态之间的相角连接到球面三角形与干涉读数。
