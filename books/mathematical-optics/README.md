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
25. [圆孔离焦时，接近截止的条纹为何又接近理想反差比例](25_circular_pupil_defocus_and_cutoff_scaling.md)
26. [按哪一段条纹对焦，决定应补多少二次相位](26_weighted_contrast_focus_and_aberration_projection.md)
27. [圆孔点像的包围能量和长尾](27_circular_pupil_encircled_energy_and_long_tails.md)
28. [均方光斑宽度与圆孔的 Dirichlet 基态](28_apodized_pupil_rms_width_and_dirichlet_ground_state.md)

29. [在圆光瞳上，怎样把倾斜、离焦和高阶像差真正分开](29_zernike_disk_orthogonality_and_aberration_projection.md)
30. [为什么一张对焦照片看不出某些像差的一阶符号](30_zernike_fourier_bessel_transform_and_focus_diversity.md)

- [第三十一章　粗糙面上的亮暗颗粒，为什么多看几个像素也未必能平均掉](31_gaussian_speckle_siegert_relation_and_detector_averaging.md)
- [第三十二章　把曝光时间拉长，怎样从斑点变淡读出场的涨落](32_speckle_exposure_kernel_shot_noise_and_correlation_recovery.md)
33. [强度输运与加权相位反演](33_transport_of_intensity_and_weighted_phase_inversion.md)
34. [对称离焦的相位传递与盲频](34_symmetric_defocus_contrast_transfer_and_blind_frequencies.md)
35. [第三十五章　光束的一条边向哪走，能不能用同一张图看到位置和方向](35_paraxial_wigner_marginals_and_exact_quadratic_transport.md)
36. [第三十六章　光束越收越窄时，最小的束腰为什么不一定在焦距处](36_beam_second_moments_emittance_and_finite_focus.md)
37. [把发散的光束缩回同一尺度，Gouy 相位就变成振子谱](37_paraxial_lens_transform_hermite_gaussian_modes_and_gouy_phase.md)
38. [涡旋模的圆环不会转，两种角向模的干涉条纹却会](38_laguerre_gaussian_vortex_basis_and_interference_rotation.md)
39. [第三十九章　笔直的遮光边缘，为什么不能给出一条笔直的明暗分界](39_fresnel_halfplane_edge_and_oscillatory_tail.md)
40. [第四十章　为什么一块圆形不透明遮挡的影子正中间会有亮点](40_fresnel_disk_aperture_babinet_and_poisson_spot.md)
41. [第四十一章　Fourier 变换怎样从谐振子谱自然地延伸为任意实角度的酉变换](41_fractional_fourier_hermite_spectral_group_and_mehler_kernel.md)
42. [第四十二章　分数 Fourier 群怎样在位置和频率之间旋转，并保持二阶不确定性面积](42_fractional_fourier_phase_space_rotation_and_uncertainty.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与微分方程、Fourier 分析、数学分析及 [Curio《摄影成像科学》](https://github.com/glenzli/curio/tree/main/books/photographic-imaging-science) 的物理背景并读，专注数学推导。

第五、六章分别补足近轴矩阵与标量衍射；第七、八章定量区分非相干光学传递、有限像素面积和离散采样。第九章从 Maxwell 切向条件推导 Fresnel 振幅，第十章区分 Brewster 消反射和全反射的倏逝能流。后续可将瞳孔相位像差、部分相干及偏振进一步纳入成像模型。

第十一章把相干平片的多程反射算成透射谱，区分半高宽与相位平均；第十二章在两侧不同的单层膜上证明零反射条件，再辨认相位与膜料失配。

第二十一章从复矩阵导出偏振球转动与波片的合成轴；第二十二章把三个偏振态之间的相角连接到球面三角形与干涉读数。

第二十三、二十四章比较瞳孔面积与相位扰动对传递的作用；第二十五章计算圆瞳离焦在截止附近的比例和绝对量；第二十六章用相位方差投影区分中心强度与加权条纹反差的最佳焦点。

第二十九章构造均匀圆光瞳的 Zernike 正交基和像差投影；第三十章精确计算模态的 Fourier–Bessel 图样，解释焦面强度的偶相位盲区与已知离焦的作用。

第三十一章从适当复高斯场得到散斑强度的相关、有效样本数和空间相关面积；第三十二章求出曝光时间的三角核，分离光子散粒噪声，并说明反推强度相关能辨认什么。

第三十三章从亮度沿光轴的变化求周期视场的相位，并分清绕转与暗区的限制；第三十四章分离对称离焦的振幅与相位，比较有限差分偏差、传递零点和多距反演稳定性。

第三十五章从 Wigner 两点数据恢复强度和角谱，并推导二次系统的精确光线输运；第三十六章求二阶矩守恒、衍射极限、实际束腰和不相干混合的发射度。

第三十七章把自由旁轴传播精确变为振子演化，建立 Hermite–Gaussian 基及 Gouy 相位；第三十八章构造 Laguerre–Gaussian 基，比较角动量和相干干涉旋转。

第三十九章从有截断极限的 Fresnel 积分求直边精确场、互补关系与亮暗两侧渐近；第四十章计算圆孔轴上振荡、圆片的 Babinet 互补泊松亮斑以及近轴 Taylor 系数和环形孔径。

第四十一章从 Hermite 基定义分数 Fourier 酉群并用 Gaussian 生成函数严格验证 Mehler 核；第四十二章求位置频率算子的旋转、二阶协方差和不确定性行列式等号条件。
