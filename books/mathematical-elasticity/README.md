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
