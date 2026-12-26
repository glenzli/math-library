# 偏振光学

本书从具体例子进入偏振光学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [投影为什么给出马吕斯定律](01_introduction_to_polarization_optics.md)
2. [同样的两束分量为何能出现椭圆偏振](02_polarization_phase.md)
3. [四种读数怎样拼回一束光的偏振状态](03_stokes_parameters_measurement.md)
4. [一块理想波片怎样在偏振球上转动光](04_polarization_jones_mueller.md)
5. [部分偏振片怎样同时改变强度和偏振](05_jones_mueller_and_diattenuation.md)
6. [单次都不退偏，平均以后为什么会退偏](06_incoherent_mixtures_and_depolarization.md)
7. [检偏方向怎样决定 Stokes 重建的稳定性](07_stokes_measurement_frames_and_conditioning.md)
8. [把带噪读数重建为合法的 Stokes 向量](08_stokes_cone_constrained_least_squares.md)
9. [偏振球转一整圈，振幅为什么可能变号](09_su2_sphere_rotations_and_synthesis.md)
10. [偏振回到了原点，干涉条纹为什么没有回去](10_pancharatnam_geometric_phase.md)
11. [怎样判断一张 Mueller 表真能由 Jones 分支平均出来](11_jones_mixture_covariance_and_branch_rank.md)
12. [测出来的 Mueller 表不合法，怎样改动最少](12_noisy_mueller_fits_and_intensity_constraints.md)
13. [无损 Jones 混合的带符号四面体](13_lossless_jones_mixtures_and_signed_tetrahedron.md)
14. [均匀介质中的退偏速率和连续叠层](14_homogeneous_depolarization_rates_and_embedding.md)
15. [偏振一边转、一边退，哪些生成速率可实现](15_rotating_depolarization_and_the_generator_cone.md)
16. [测几个层厚，才能分清连续旋转和退偏](16_thickness_embedding_and_rotational_aliases.md)
17. [从 Mueller 矩阵剥离二向衰减](17_mueller_diattenuation_removal_and_singular_input.md)
18. [退偏与相位延迟的带符号极分解](18_mueller_polar_decomposition_and_retarder_identifiability.md)
19. [不分辨频率的固定轴延迟与谱特征函数](19_spectrally_unresolved_retardance_and_characteristic_function.md)
20. [窄带频率旋转色散与去偏阶](20_narrowband_rotation_dispersion_and_depolarization_orders.md)
21. [整数延迟矩与 Toeplitz 正性](21_integer_retardance_moments_and_toeplitz_positivity.md)
22. [有限相位测度消去多项式及混叠](22_finite_phase_measure_annihilators_and_aliasing.md)
23. [相位矩没有退化时，怎样找一个不会在圆上消失的多项式](23_positive_phase_moments_minimum_polynomial_and_zero_geometry.md)
24. [同一组相位矩能配许多谱，怎样选出平均对数最大的一份](24_phase_moment_log_spectrum_extension_and_recurrence.md)
25. [第二十五章　测得前几阶相位矩后，下一个复数读数能落在哪里](25_circular_moment_extension_disk_and_reflection_recursion.md)
26. [第二十六章　正定圆周矩的多步延拓如何累积平均对数的损失](26_toeplitz_determinant_product_and_phase_entropy_extensions.md)

27. [第二十七章　同一批偏振相位矩可以用最少几个离散相位精确实现](27_phase_unitary_quadrature_and_christoffel_atom_bound.md)
28. [第二十八章　转动一个边界相位，离散谱的节点为何交错，又怎样平均回连续谱](28_paraorthogonal_interlacing_and_continuous_spectrum_mixture.md)

29. [第二十九章　越来越多的圆周矩怎样揭示整个谱的平均对数：Szegő 极限](29_circle_log_density_duality_and_szego_limit.md)
30. [第三十章　最大平均对数谱的密度究竟如何收敛，奇异质量又到哪里去了](30_circle_szego_density_convergence_and_singular_mass.md)

31. [第三十一章　圆周正交多项式如何构造统一的五对角酉算子](31_circle_orthonormal_laurent_bases_and_cmv_factorization.md)
32. [第三十二章　有限 CMV 矩阵如何精确终止，怎样从局部酉块验证离散相位谱的稳定性](32_finite_cmv_termination_moments_and_normal_spectral_stability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章从理想投影读数推导 Stokes 测量矩阵、噪声与条件数；第八章用数据给出的度量约束重建到物理锥。仪器误差和非等方差噪声须另选观测模型。第九章从无损 Jones 矩阵导出偏振球双覆盖与波片合成；第十章用三态重叠和连续路径解释有向干涉相位。

第十五章用对称衰减锥刻画带转动的无损混合生成元；第十六章比较单厚度候选、整数圈别名与不通约双厚度的精确唯一性。

第十九章推导频率不分辨的固定轴相位延迟谱平均与特征函数；第二十章用向量方差恒等式证明窄带光滑旋转的二阶及四阶去偏。

第二十一章由整数阶相位读数的 Toeplitz 正性判定共同相位谱的相容性；第二十二章以秩亏损和消去多项式恢复唯一有限相位分布，并区分近节点与整周频率混叠。

第二十三章从严格正相位矩求极小多项式并定位零点；第二十四章构造相容的最大平均对数谱和高阶矩递推。

第二十五章求圆周矩下一阶可行圆盘、反射递推与边界有限原子唯一性；第二十六章建立 Toeplitz 行列式和平方范数乘积、严格反射参数的无限相容性及最大平均对数圆心补全。

第二十七章从有限矩 Hilbert 空间的酉补全得到最少原子求积及指定原子的 Christoffel 尖锐质量；第二十八章证明节点严格交错、再生核对角恒等式以及参数均匀混合恰好恢复最大平均对数连续谱。

第二十九章建立一般圆周测度平均对数的连续变分表示与上半连续性，由有限最大平均对数谱弱收敛得到 Szegő 极小范数、反射参数乘积和 Toeplitz 行列式一阶极限；第三十章在有限平均对数下证明密度比值的定量强收敛、依测度收敛及含奇异质量的精确 L¹ 和总变差缺口，并由点质量混合例核验。

第三十一章以标准化圆周反射递推构造两套交替 Laurent 正交基，精确证明无限 CMV 五对角酉块因子分解及循环矩读数；第三十二章在奇偶末索引上以标量边界相位精确终止有限 CMV，并证明局部块误差对正常谱节点集合及指定相位矩的稳定性证书。
