# 谱几何

先处理一个可完全计算的例子，再建立谱几何的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [圆与区间上的 Laplace 谱](01_spectral_geometry_foundations.md)
2. [区间和圆的热迹](02_heat_traces_for_one_dimensional_spectra.md)
3. [矩形的两条边怎样共同决定鼓面振动](03_rectangle_spectral_product.md)
4. [方形鼓上两种等频振型叠加，零线会变成什么](04_square_drum_mode_nodes.md)
5. [同一矩形的两种谱边界](05_dirichlet_neumann_rectangle_comparison.md)
6. [缩放区域后谱怎样变化](06_spectral_scaling_on_domains.md)
7. [不解振型，也能比较谱表](07_minimax_and_spectral_bracketing.md)
8. [高频振型怎样数出体积](08_weyl_law_by_cube_bracketing.md)

9. [平直环面的频率与热核](09_flat_torus_spectrum_and_heat_kernel.md)
10. [圆球面怎样给振动排等级](10_round_sphere_spectrum_and_counting.md)

11. [闭流形上的紧预解算子与 Laplace 谱](11_compact_manifold_resolvent_and_laplace_spectrum.md)
12. [闭流形的谱计数粗界与平方可积热核](12_counting_bounds_and_hilbert_schmidt_heat_kernels.md)

13. [正时间的光滑热核：为什么能逐点看温度](13_smooth_heat_kernel_and_markov_semigroup.md)
14. [Bochner 与 Li–Yau：沿时空路径比较温度](14_bochner_li_yau_and_heat_harnack.md)
15. [只有短时热迹，怎样找回高频计数](15_heat_trace_and_tauberian_weyl_law.md)
16. [给谱计数做一次平均，能保留多少信息](16_spectral_riesz_means_and_second_terms.md)
17. [一条细腰怎样限制最低振动频率](17_cheeger_constant_and_coarea_bound.md)
18. [一段热扩散怎样把切口变成谱上界](18_heat_semigroup_and_buser_upper_bound.md)
19. [把对称的位置认成一点，哪些振型还能留下](19_finite_quotients_and_character_heat_traces.md)
20. [旋转商的两个极点，在短时热迹里留下多少](20_spherical_rotation_quotients_and_cone_heat_term.md)
21. [局部相位都能消去，振动为何仍能辨认绕行](21_flat_holonomy_and_twisted_torus_heat_traces.md)
22. [模长怎样看见扩散，却看不见绕行的相位](22_magnetic_ground_state_and_diamagnetic_heat_comparison.md)
23. [越压越薄的矩形，在哪些时间里还是二维的](23_thin_product_spectral_bands_and_heat_crossover.md)
24. [薄条带的厚度不均匀，降到一维后为什么还留着权重](24_weighted_neumann_limit_in_variable_thickness_strips.md)
25. [一阶都没变，振膜为什么仍能在二阶变调](25_second_dirichlet_shape_variation_and_reduced_resolvent.md)
26. [一阶斜率全相同，共用的频率还能在二阶分开吗](26_degenerate_second_order_spectral_splitting.md)
27. [Robin 边界罚项与 Dirichlet 极限](27_robin_boundary_penalty_and_dirichlet_limit.md)
28. [吸引型 Robin 边界层与区间的双峰分裂](28_attractive_robin_boundary_modes_and_interval_splitting.md)
29. [区间预解迹与归一化谱乘积](29_interval_resolvent_trace_and_normalized_spectral_product.md)
30. [Dirichlet 切口修正与行列式拼接](30_dirichlet_cut_green_correction_and_determinant_gluing.md)
31. [等长的边把一张连续图变成怎样的矩阵谱](31_equi_length_metric_graphs_and_kirchhoff_spectra.md)
32. [边长各不相同时，怎样用往返的波读出谱](32_metric_graph_scattering_and_closed_walk_determinants.md)

33. [度量图顶点型、穿插与固定顶点极限](33_metric_graph_vertex_forms_and_interlacing.md)
34. [度量图顶点的 Dirichlet–Neumann 函数与负谱](34_metric_graph_vertex_dirichlet_to_neumann_and_bound_states.md)
35. [把热源沿两面墙照镜子，为什么有些角里只需有限张镜像](35_dihedral_wedge_heat_kernels_and_image_sums.md)
36. [热迹的角点常数，来自旋转镜像而不是墙的总长](36_wedge_corner_heat_trace_and_reflection_perimeter.md)
37. [把圆盘边界质量摆正，第一 Steklov 特征值为何不超过圆](37_disk_mobius_balance_and_weinstock_equality.md)
38. [圆环的两条边可以同动也可以反动，哪一个振型最先出现](38_annular_steklov_modes_and_balanced_maximum.md)

39. [圆盘边界质量多一点、少一点，哪两种等频振型先分开](39_weighted_disk_steklov_mode_splitting.md)
40. [边界质量越来越快地振荡，低频振型为何只看见它的平均值](40_oscillatory_boundary_weights_and_steklov_homogenization.md)

41. [两群不同的对称识别，为什么能留下完全一样的频谱](41_sunada_almost_conjugacy_and_fano_plane_quotients.md)
42. [七点与七条线之间的一张关联矩阵，怎样把振型整个搬到另一曲面](42_fano_incidence_unitary_transplantation_and_form_spectra.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第十一、十二章在一般闭流形上构造紧预解和完整弱本征系，给出谱计数的双边粗界、平方可积热核及热迹；第十三、十四章构造光滑热核并证明非负 Ricci 下的 Li–Yau 与 Harnack 比较；后续再研究局部热核系数、带精确主系数的 Weyl 律与等谱问题。

第十九、二十章由有限等距作用的投影得到商热迹，再从球面方位振型直接算出循环旋转商的短时锥点修正。

第二十一章用相位绕行计算平直环面的联络谱与热迹；第二十二章以模长估计证明闭流形上的零基态判据和抗磁热核比较。

第二十九章从区间 Green 核计算完整预解迹与归一化谱乘积；第三十章由单切口秩一修正推广至有限界面矩阵，证明相对谱乘积的行列式拼接。

第三十一章从区间的端点值读出等长度量图的 Kirchhoff 谱，单独计算整数半波重数；第三十二章放开边长，用行波散射求谱零点阶数，并在上半平面把对数行列式展开为闭游走和。

第三十九章用 Fourier 有限维归约算圆盘加权 Steklov 双频率的一、二阶分裂，并核对 Möbius 权全谱不变；第四十章按快速振荡权的能量型误差及高频预解，给定固定幅度的低频收敛与精确首阶下降。

第四十一章从不变空间的字符投影证明 Sunada 判据，计算 Fano 点线稳定子的等置换迹并构造非同构等谱覆盖；第四十二章用关联矩阵和 Gram 归一化显式移植振型，并给 Hodge 形式谱及不变势算子的相容移植。
