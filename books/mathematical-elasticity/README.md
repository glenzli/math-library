# 弹性与连续固体力学的数学基础

从有限维线性变形及矩阵的对称部分入手，需要线性代数、偏导和初等积分。

当前版本为扩写中的阶段稿。

## 正文

1. [形变、位移梯度与小应变](01_deformation_and_infinitesimal_strain.md)
2. [二次弹性能量与正定条件](02_quadratic_elastic_energy.md)
3. [线弹性应力与平衡方程](03_stress_hooke_law_and_equilibrium.md)
4. [夹紧边界后，为什么应变能控制位移](04_korn_identity_with_zero_displacement.md)
5. [给定边界位移时，弱解为什么存在](05_weak_dirichlet_solutions_and_coercivity.md)
6. [纯牵引问题：先扣除刚体位移，再问解是否存在](06_pure_traction_and_rigid_motion_quotients.md)
7. [平面应变的相容条件与 Airy 应力函数](07_planar_compatibility_and_airy_potentials.md)
8. [各向异性能量、坐标旋转与强椭圆](08_anisotropic_energy_and_acoustic_tensor.md)
9. [平面应变、平面应力与 Schur 补](09_plane_stress_and_schur_reduction.md)

10. [有限变形里，怎样不把转动错认成应变](10_frame_indifference_and_small_strain_limits.md)
11. [能量不是凸的，为什么仍可能取得最小值](11_planar_polyconvexity_and_direct_method.md)
12. [两种变形能不能接成一层一层](12_rank_one_interfaces_and_laminate_tests.md)
13. [两个低能态若接不上，平均以后还能免费吗](13_two_well_compatibility_and_determinant_gap.md)
14. [有孔区域的 Airy 势：合力、合矩与绕路增量](14_global_airy_potential_force_and_moment_periods.md)
15. [轴对称圆环：双调和模态与单值位移](15_axisymmetric_annulus_and_compatible_airy_modes.md)
16. [梁的哪一层不伸不缩，为什么不总在几何中线](16_graded_beam_neutral_axis_and_axial_constraint.md)
17. [悬臂一端受力时，怎样从边界条件算到任一点挠度](17_beam_boundary_work_and_cantilever_green_kernel.md)
18. [轴向力不直接横推，为什么仍会使直梁失去二次稳定性](18_ideal_beam_buckling_quadratic_forms_and_first_modes.md)
19. [两段刚度不同，界面应该接上哪两条量](19_nonuniform_buckling_interface_and_layer_order.md)
20. [同样的转角，截面为什么会沿杆轴翘曲](20_saint_venant_torsion_and_prandtl_potential.md)
21. [空心杆多了一圈内壁，为什么不能把应力势也设成零](21_hollow_section_torsion_and_warping_periods.md)
22. [平板有一个圆孔，为什么孔边应力不是远处的拉力](22_circular_hole_airy_modes_and_uniaxial_stress.md)
23. [圆孔解能否绕一圈仍接得回来](23_circular_hole_displacement_and_biaxial_response.md)
24. [圆孔填进另一种材料以后，哪一部分应变会被放大](24_bonded_circular_inclusion_under_bulk_loading.md)
25. [给圆夹杂裹一层材料，能不能让远处察觉不到它](25_coated_circular_inclusion_and_bulk_neutrality.md)
26. [圆夹杂遇到面内剪切，哪几种径向项真正留下](26_circular_inclusion_in_plane_shear_and_m2_modes.md)
27. [面外剪切只剩一个标量，但环壳并不会抹去所有角向模式](27_coated_antiplane_modes_neutrality_and_radial_screening.md)
28. [自由表面不受牵引，为什么还能留住一束弹性波](28_rayleigh_surface_wave_secular_equation_and_unique_speed.md)
29. [表面波下方某个深度，质点椭圆为什么会换转向](29_rayleigh_wave_polarization_and_depth_reversal.md)
30. [热弹性的等温绝热刚度与热容量互易](30_thermoelastic_isothermal_adiabatic_stiffness_and_reciprocity.md)
31. [热扩散的频率模量和声学模态](31_thermoelastic_diffusive_modulus_and_acoustic_modes.md)
32. [薄板不只是把许多梁并排摆放，边缘也会传递扭曲](32_kirchhoff_love_plate_energy_and_natural_boundaries.md)
33. [给简支矩形板一个点载荷，为什么挠度有限而曲率无界](33_simply_supported_rectangle_sine_green_function_and_point_load.md)

- [第三十四章　晶体里的波前朝这里走，能量却可以流去别处](34_christoffel_modes_group_velocity_and_energy_flux.md)
- [第三十五章　立方晶体里的两条剪切波，在哪些方向会走出同一个相速](35_cubic_crystal_acoustic_axes_and_conical_splitting.md)

- [第三十六章　薄板的弯曲波，为什么短波可以追上长波](36_kirchhoff_love_flexural_dispersion_and_energy_flux.md)
- [第三十七章　让截面可以转动，薄板为什么多出一个振动分支](37_mindlin_plate_two_branches_and_finite_propagation.md)
- [第三十八章　没有加装导轨，薄板的自由边为什么也能导波](38_free_plate_edge_wave_and_poisson_loss_of_localization.md)
- [第三十九章　两条自由边彼此听得到时，弯曲波怎样分岔](39_plate_strip_even_odd_edge_splitting_and_beam_limit.md)
40. [第四十章　上下都没有载荷，一块有厚度的板能让哪些波通过](40_lamb_waves_traction_determinants_and_thickness_cutoffs.md)
41. [第四十一章　薄板为什么一支近似直线，另一支却近似抛物线](41_lamb_long_wave_extensional_and_flexural_corrections.md)
42. [第四十二章　周期弹性位移的横向与纵向分量，为什么可以分别求逆](42_periodic_korn_and_lame_fourier_projections.md)
43. [第四十三章　体积变形越来越昂贵，周期弹性极限中的压力从哪里出来](43_periodic_incompressible_elastic_limit_and_pressure.md)

44. [第四十四章　从体积惩罚走向精确约束时，怎样在一般 Hilbert 空间内理解压力与能量误差](44_hilbert_quadratic_constraint_penalty_and_pressure_schur.md)
45. [第四十五章　剪切模量随位置变化后，不可压缩弹性的压力误差仍能控制到一阶](45_variable_shear_periodic_incompressible_elasticity_schur_bounds.md)

46. [第四十六章　给定一张周期对称应变场，怎样精确判断它是不是某个周期位移的对称梯度](46_periodic_symmetric_tensor_compatibility_airy_orthogonal_decomposition.md)
47. [第四十七章　给定一个不能由周期位移完全实现的应变场，最小二次能量和对应平衡张量可以怎么算](47_periodic_strain_quadratic_projection_and_stress_duality.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与经典力学、凸优化、PDE 和微分几何的微分接口并读。

当前进度与后续阅读方向：

1. 一阶变分与线性弹性平衡（见第三章）
2. Korn 型不等式、全位移与纯牵引弱解（见第四至六章）
3. 平面应变相容、闭路障碍与 Airy 应力势（见第七章）
4. 各向异性二次型
5. 非线性弹性与变分理论

第八章已展开各向异性刚度、材料轴旋转和强椭圆；第九章从三维能量比较平面应力与平面应变，并用 Schur 补给出清楚的块矩阵换算。

第十章从有限转动推到小应变；第十一章给出平面多凸能量的直接法，并说明行列式约束及仿射边界的含义。

第二十八章证明自由半平面 Rayleigh 表面速度的存在与唯一；第二十九章求质点的椭圆极化、深度翻转和长尾。

第三十二章从薄板能量读出夹紧、简支与自由边及角上扭转；第三十三章证明矩形简支模态、点荷载 Green 函数及局部曲率对数奇性。

第三十四章从功率守恒与 Christoffel 特征值推导群速度，区分相位和能量的传播方向；第三十五章判定一组立方材料的声轴，并比较坐标轴和体对角线附近的剪切支分裂。

第三十六章比较张力膜和弯曲薄板的相速、能流和简支模态数；第三十七章加入截面转动惯量与剪切，推导两条色散分支和有限信号锥。

第三十八章从自由边缘的弯矩和有效剪力推导经典弯曲边缘波，说明泊松比趋零时的长尾；第三十九章比较宽条带上奇偶边缘波的指数分裂与窄条带的梁极限。

第四十章从全厚度弹性与自由牵引导出两组无极点的 Lamb 行列式，识别厚度驻波截止；第四十一章去掉静态势的零因子，求伸缩、弯曲波的长波首项和首个修正。

第四十二章在周期均值零空间证明 Korn 恒等式、Lamé 横纵投影逆及精确极小能量；第四十三章构造周期不可压缩约束解与压力，给出体积惩罚的尖锐误差及能量差。

第四十四章建立 Hilbert 二次能量的抽象约束惩罚 Schur 补、精确乘子和能量差；第四十五章用周期 Korn 与等距散度右逆推得变剪切系数不可压缩极限及压力谱界和单坐标加权响应。

第四十六章用二维周期 Fourier 对称矩阵分解证明全局相容判据、周期 Airy 势及精确不可相容距离；第四十七章将普通正交投影推广到材料二次能量，求常系数各向同性的双调和势与准确最小值，建立变系数平衡张量对偶及统一比较界。
