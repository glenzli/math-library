# 色彩表征的数学

本书从具体例子进入色彩表征的数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [同一种颜色可以来自不同光谱吗](01_introduction_to_mathematics_of_colour.md)
2. [一次重新定标如何改变三通道色度](02_chromatic_adaptation_geometry.md)
3. [三盏原色为什么不能配出所有颜色](03_gamut_convex_mixtures.md)
4. [为什么黑白各一半不是代码正中间](04_srgb_encoding_and_linear_light.md)
5. [相对于哪一个白：CIELAB 与色差](05_cielab_reference_white_and_colour_distance.md)
6. [换灯的三个读数，何时真能由旧读数算出](06_relighting_factorization_and_metamer_error.md)
7. [只有三个旧读数，新颜色还能落在哪些位置](07_reflectance_fibres_and_sharp_channel_bounds.md)
8. [超出屏幕能显示的范围，最近的颜色怎么找](08_gamut_projection_and_neutral_rays.md)
9. [一点代码的舍入，会变成多大的色差](09_local_lab_metric_and_quantisation.md)

10. [纸面之下的光：双通量如何形成反射率](10_diffuse_two_flux_layer_and_substrate.md)
11. [用反射和透射分开估计吸收与散射](11_two_flux_parameter_identification_and_conditioning.md)
12. [两层纸交换上下，哪一种排法更亮](12_two_flux_layer_order_and_pairwise_swap.md)
13. [周期叠层要多厚，才能忘掉最下面的底色](13_periodic_diffuse_stacks_and_backing_memory.md)
14. [两种油墨各印多少，不等于知道它们怎样重叠](14_halftone_spectral_area_and_overprint_overlap.md)
15. [为什么先取幂再平均，可能更接近实际印样](15_yule_nielsen_power_means_and_identifiability.md)
16. [两两叠印面积都一样，三墨同叠还能差多少](16_three_ink_overlap_bounds_and_spectral_interactions.md)
17. [网点错开以后，重叠怎样从掩膜频谱读出](17_periodic_registration_pair_and_triple_mask_correlations.md)
18. [换几盏灯再拍，哪些光谱成分就能分开](18_multiple_illuminants_and_spectral_identifiability.md)
19. [总曝光时间固定，怎样把灯照在最缺信息的地方](19_illumination_exposure_design_and_noise_models.md)
20. [纸面发出较长波的光，反射率为什么不再是一列数](20_fluorescent_bispectral_matrices_and_power_units.md)
21. [发出来的荧光又被吸收，怎样把每一轮的去向算清](21_fluorescent_reabsorption_paths_and_energy_accounting.md)
22. [连续光谱反射率怎样确定物体色立体的边界](22_continuous_reflectance_zonoid_support_faces_and_discretization.md)
23. [物体色立体的体积与最优反射带的条件](23_object_colour_solid_volume_and_conditional_optimal_spectral_bands.md)
24. [旧照明下完全一样，换灯以后最多能差多少](24_metamer_fibre_diameter_and_row_distance.md)
25. [旧照明还有测量误差，在哪些颜色上怎么猜都不可能更准](25_bounded_noise_minimax_colour_readout.md)

26. [第二十六章　换灯后的多通道颜色不能分别猜时，最小的误差球怎样确定](26_vector_colour_minimax_chebyshev_radius_and_variance_duality.md)
27. [第二十七章　只测反射率的总和时，为什么最难恢复的颜色未必在中间记录处](27_sum_readout_cube_slices_and_vector_minimax.md)

28. [第二十八章　有限波段产生的三维物体色立体，为什么只有二次多的外部顶点](28_discrete_colour_zonotope_chambers_and_face_counts.md)
29. [第二十九章　有限色立体的表面积、方向投影及体积灵敏度，为什么能从每对或每组三个向量直接得到](29_colour_zonotope_surface_projection_and_volume_sensitivity.md)

30. [第三十章　中心对称凸体的最大内接椭球，怎样由有限接触方向精确认证](30_symmetric_john_ellipsoid_contact_certificate.md)
31. [第三十一章　最小外接椭球与最大内接椭球的极对偶，以及 zonotope 的显式上下界](31_loewner_ellipsoid_polarity_and_zonotope_frame_bounds.md)

32. [第三十二章　不让重复生成元改变椭球归一化：zonotope 的加权各向同性位置](32_zonotope_lewis_position_and_weighted_isotropic_frames.md)
33. [第三十三章　从有限线段和到连续 zonoid：内禀均值宽度目标与归一化的稳定性](33_zonoid_lewis_position_continuous_measure_and_stability.md)

34. [第三十四章　平面中心对称凸体的生成方向为何可由支撑函数唯一恢复](34_planar_cosine_transform_curvature_measure_and_unique_generators.md)
35. [第三十五章　支撑函数几乎相同，生成方向测度能差多大：余弦变换的弱反演稳定性与二阶频率损失](35_cosine_transform_weak_inverse_stability_and_sharp_frequency_loss.md)

36. [第三十六章　三维余弦支撑变换的球面谐波谱](36_spherical_cosine_transform_legendre_eigenvalues.md)
37. [第三十七章　三维余弦反演的五半阶损失与弱稳定性](37_spherical_cosine_transform_sobolev_and_weak_stability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

前三章把光谱、色度与原色的可配范围分开。第四章辨认线性光与数字编码；第五章在固定参考白下构造 CIELAB，说明它的可逆范围及色差度量。第六章用最小列依赖分类可精确换灯的照明倍数，并给出球模型的最坏误差；第七章在有界反射率集合上求给定读数的新通道范围。第八章比较线性显示色域的最近投影与保方向映射；第九章在固定白下推导编码舍入对 Lab 色差的最坏与均方影响。

第十章用两股通量计算纸层等散射材料怎样反射和透射，第十一章给出两种有效光学厚度的唯一反演、可行域和变暗时的误差界限。

第二十章把纸面荧光的输入/输出波段拆成双谱表，核对光子与功率、逐行辨识；第二十一章以内部再吸收路径、出口可达性及几何尾界核对能量账。

第二十四章求同色异谱在更换读数后的最大歧义；第二十五章加入有界读数误差，求全盒上的精确最坏误差与一条最优仿射规则。

第二十六章将标量同色异谱最坏误差拓展到向量目标，以最小包围球的活动点和加权方差给精确对偶及半直径/Jung界；第二十七章完整求总和测量的立方切片半径、奇偶维中心记录反例和含误差时一维凸约化。

第二十八章用有限生成向量的球面大圆符号区域建立一般位置三维色立体的顶点/棱/二维面计数及顶点反射率唯一性；第二十九章在任意全维生成组中以叉积求表面积和方向投影，以三重积求体积的单波段灵敏度，并区分方向宽度、面积与体积。

第三十章以支持函数和最大行列式证明中心对称凸体 John 最大内接椭球的存在、唯一性、有限接触外积证书及尖锐维数放大界；第三十一章以极体证明唯一 Löwner 最小外接椭球及其接触证书，再给有限 zonotope 的生成元平方和显式包围、重复表示的局限及正六边形精确椭球。

第三十二章用保行列式的矩阵插值证明有限 zonotope 生成长度优化的存在唯一性、一阶加权各向同性证书与维数夹逼；第三十三章在连续 zonoid 中以球面平均支持函数表达内禀目标、证明归一化的线性协变性及有限生成方向逼近的稳定性。

第三十四章由绝对余弦核的分布二阶恒等式反演唯一偶生成测度，并证明所有二维中心对称凸体的生成表示；第三十五章证明弱反演连续性、频率二阶损失和 Lipschitz 测试的平方根稳定界及高频正测度的最优性反例。

第三十六章以绕轴平均和 Legendre 公式建立三维余弦支撑变换的偶次精确谱及方向测度唯一性；第三十七章证明五半阶谱 Sobolev 同构、弱收敛等价及正概率测度的 Lipschitz 测试定量稳定性。
