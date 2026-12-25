# 数学电磁学

本书从具体例子进入数学电磁学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [静电通量、球对称场与势](01_introduction_to_mathematical_electromagnetism.md)
2. [导体几何如何改变同样电荷的电势](02_electric_capacitance.md)
3. [两层介质中的电场为什么不按同一比例变化](03_dielectric_layer_boundary.md)
4. [规定边界电势以后，里面的电势怎样选出来](04_electrostatic_dirichlet_energy_and_weak_solutions.md)
5. [多块导体的电荷为什么互相对称](05_reciprocity_and_capacitance_matrices.md)
6. [周期空间里的稳恒电流与磁矢势](06_periodic_magnetostatics_and_vector_potential.md)
7. [真空 Maxwell 方程怎样限制传播速度](07_vacuum_maxwell_energy_and_domain_of_dependence.md)
8. [场能流出去、变成热，还是由电流送进来](08_maxwell_energy_sources_and_conductivity.md)
9. [把电流按一个频率驱动，什么时候场有唯一响应](09_lossy_periodic_maxwell_resolvent.md)

10. [每层都各向同性，叠起来为什么有了方向](10_periodic_cell_energy_and_layered_dielectrics.md)
11. [把场与通量各转九十度：平面棋盘的精确有效值](11_planar_reciprocal_duality_and_checkerboards.md)
12. [高折射率薄层怎样把光留在中间](12_symmetric_dielectric_slab_te_modes_and_cutoff_count.md)
13. [TM 模：界面权重、交错次序与截止渐近](13_tm_slab_boundary_weights_and_cutoff_asymptotics.md)
14. [上下包层不是同一种介质，最薄的导模还存在吗](14_asymmetric_dielectric_slabs_phase_count_and_cutoffs.md)
15. [接近截止时，哪一边的光场尾巴占了多数](15_asymmetric_slab_cutoff_and_symmetry_crossover.md)
16. [介电界面明明没有自由电荷，点电荷为何还会受力](16_planar_dielectric_image_charges_and_reaction_energy.md)
17. [两道介电界面夹成薄层，镜像为什么变成一整列](17_finite_dielectric_film_reflection_and_image_series.md)
18. [可极化介电片上的点电荷：近处为什么是对数势](18_polarizable_sheet_and_logarithmic_screening.md)
19. [真实薄膜会在多近的地方重新变成三维库仑场](19_thin_dielectric_film_sheet_limit_and_core_crossover.md)
20. [一侧接地之后，为什么远处的电势变成偶极尾](20_single_ground_plane_continuum_and_dipolar_tail.md)
21. [两侧都接地，为什么低谱缺口把远处变成指数尾](21_two_ground_planes_discrete_screening_and_k0_modes.md)
22. [球面不是镜子，为什么一个球内像电荷就够了](22_grounded_conducting_sphere_kelvin_image_and_force.md)
23. [把地线拔掉，中性球为什么还吸引外面的电荷](23_neutral_conducting_sphere_charge_constraint_and_dipole_tail.md)

24. [一个像电荷只能照顾一个球面，两个导体球的电容怎样求](24_two_conducting_spheres_alternating_images_and_capacitance.md)
25. [两球快接触时，为什么等势电容有限而差势电容发散](25_near_touching_sphere_capacitance_common_and_difference_modes.md)
26. [极化跟不上电场时，迟到的那部分怎样在每个周期耗能](26_causal_dielectric_polarization_debye_lorentz_and_passivity.md)
27. [如果知道各频率吸收了多少，还能反推出怎样的色散](27_kramers_kronig_contour_dielectric_sum_rules_and_lossless_limit.md)
28. [两块平行板之间的零点能发散，为什么板间吸引力仍能算出来](28_dirichlet_plate_casimir_zero_point_energy_and_bulk_subtraction.md)
29. [温度升高之后，为什么零频模式主导平板之间的力](29_finite_temperature_casimir_and_boundary_covariance.md)
30. [没有高折射率波导，金属和介质的接缝为什么也能留住光](30_planar_tm_surface_plasmons_and_power_flux.md)
31. [同一片金属膜的两个表面，怎样把一支光分成两支模](31_metal_film_plasmon_parity_and_splitting.md)
32. [第三十二章　两块平板之间夹进第三种介质，为什么能把吸引变成排斥](32_three_medium_lifshitz_pressure_and_dielectric_ordering.md)
33. [第三十三章　只差一点点电阻，为什么热零频项会差一个偏振](33_thermal_zero_mode_drude_plasma_and_penetration_limits.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章说明稳恒电流何时能在周期空间中生成磁场，第七章从真空 Maxwell 方程证明能量输运与有限传播。第八章纳入外加电流、导电耗散与空间材料系数，第九章用变分形式构造正损耗下的同频场。介质界面条件和其他波动边值问题可接着阅读。

第十章从静态周期单胞推导平行层的各向异性，第十一章用平面对偶算出反相、旋转对称棋盘的有效值。

第二十二章用球面反演构造接地导体球的外势；第二十三章换成孤立中性约束，比较单极与感应偶极力的距离幂次。

第二十四章交替用 Kelvin 反演满足两个球面电势，求同势与差势的两种电容；第二十五章解释接近接触时同势仍有限、差势为什么对数发散，并用间隙场能核对首项。

第二十六章用 Debye 松弛与 Lorentz 振子对齐因果核、平均功率和储能；第二十七章证明被动介质的色散主值关系、两种吸收和规则与零阻尼集中极限。

第二十八章用标量 Dirichlet 板分清零点能的体积、端点和相互作用项；第二十九章用 Gaussian 边界协方差得到有限温度收敛公式，比较低温连续谱与高温零频首项。

第三十章给出平面 TM 表面等离激元的存在条件及两侧相反、净向前的功率流；第三十一章匹配金属膜的磁场奇偶支，比较静电分裂和完整传播方程下的厚膜分裂。

第三十二章在三介质 Lifshitz 模型中由虚频反射的符号推导不同介电排序下的吸引或排斥；第三十三章严格比较两种金属零热频率的偏振贡献和穿透极限。
