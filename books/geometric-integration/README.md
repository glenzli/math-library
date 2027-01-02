# 几何数值积分

从线性振子的相位、振幅与相空间面积出发，研究保持微分方程几何结构的时间离散方法。全书由正则 Hamilton 系统扩展至完整约束、Lie 群、Poisson 叶及波动方程，分别讨论离散方法的精度、稳定性与守恒性质。

## 先修与阅读路线

入门需要矩阵乘法、行列式、二阶 Taylor 展开和常微分方程的初值问题。可先复习《线性代数》的[行列式与取向](https://github.com/glenzli/math-library/blob/main/books/linear-algebra/04_determinants_and_orientation.md)、《数学分析》的 [Taylor 公式](https://github.com/glenzli/math-library/blob/main/books/mathematical-analysis/07_taylor_formula_and_remainders.md)，以及《微分方程与科学计算》的[显式中点误差](https://github.com/glenzli/math-library/blob/main/books/differential-equations-and-computation/07_midpoint_time_stepping_and_error.md)和[线性振子](https://github.com/glenzli/math-library/blob/main/books/differential-equations-and-computation/08_linear_oscillators_and_energy.md)。

- **固定步长与长时间。** 第 1–5 章依次建立辛 Euler、Verlet、分裂和修正 Hamilton 量。由第 4 章的解析截断进入长时间能量估计时会用到[全纯函数的 Cauchy 系数估计](https://github.com/glenzli/math-library/blob/main/books/complex-analysis/04_holomorphic_power_series_and_liouville.md)。读完第 18 章的精确快振荡子步，可接第 55 章看快慢分裂的步长共振。
- **辛形式、离散变分与约束。** 从[正则 Hamilton 方程](https://github.com/glenzli/math-library/blob/main/books/classical-mechanics/04_hamiltonian_form_and_energy.md)与[余切标准一形式](https://github.com/glenzli/math-library/blob/main/books/symplectic-geometry/05_cotangent_lifts_canonical_form.md)进入第 7–8 章，可跟到离散 Noether 动量、约束反力和 RATTLE 的误差估计。第 11–12 章把步长视作状态函数或引入独立物理钟，第 25–26 章则处理隐式方程仅近似求解的情形。
- **Runge–Kutta 与能量。** 第 9–10 章引入辛配点法，第 37–40 章扩展到分区、离散伴随和任意阶段 Gauss 法。第 6 章的离散梯度可接第 41–42 章的多项式投影和第 53–54 章的共同守恒量及对称投影。
- **Lie 群、Poisson 与空间网格。** 第 43–50 章用到[矩阵 Lie 群及切空间](https://github.com/glenzli/math-library/blob/main/books/lie-groups-and-algebras/02_matrix_lie_groups_and_tangent.md)与[伴随作用](https://github.com/glenzli/math-library/blob/main/books/lie-groups-and-algebras/04_adjoint_action_and_matrix_commutators.md)，可从无穷小运动跟到群内更新、矩阵谱与余伴随叶。第 51–52 章从空间与时间两个方向的差分出发，计算盒内的二形式通量和周期波动方程的相位。

按 [MSC2020](https://msc2020.org/) 的学科索引，全书围绕 65P10 的 Hamilton 系统数值方法展开。配点、稳定性和误差的内容与 65L06、65L20 相接，第 8 章是完整约束在 65L80 的一个入口，第 51–52 章是 65M06 的结构保持差分例子。

## 正文

1. [单摆线性化中的辛 Euler 方法](01_geometric_integration_foundations.md)
2. [蛙跳法的相位误差与可逆性](02_verlet_harmonic_oscillator.md)
3. [精确子流分裂与 Strang 二阶法](03_exact_flow_splitting_and_order.md)
4. [有限阶修正 Hamilton 量与长时能量误差](04_modified_hamiltonians_and_energy_drift.md)
5. [对称二阶方法的四阶复合与负子步](05_fourth_order_symmetric_composition.md)
6. [离散梯度法的能量守恒与辛性](06_discrete_gradient_energy_preservation.md)
7. [离散作用量、辛映射与离散动量](07_discrete_variational_integrators_and_momentum.md)
8. [完整约束与 RATTLE 方法](08_holonomic_constraints_and_rattle.md)
9. [辛 Runge–Kutta 方法与二次不变量](09_symplectic_runge_kutta_and_quadratic_invariants.md)
10. [两阶段 Gauss 配点法的四阶精度与稳定性](10_two_stage_gauss_collocation.md)

11. [状态依赖步长与辛形式的拉回](11_state_dependent_steps_and_symplectic_pullback.md)
12. [扩展 Hamilton 量与时间重参数化](12_extended_hamiltonians_and_time_reparametrization.md)
13. [角动量球面的辛形式与轴旋转分裂](13_angular_momentum_spheres_and_axis_splitting.md)
14. [中间轴稳定性与离散迹判据](14_middle_axis_and_discrete_trace_stability.md)
15. [辛预后处理、修正 Hamilton 量与轨道平均障碍](15_symplectic_processing_and_orbit_average_obstructions.md)
16. [正子步四阶分裂与力梯度修正](16_forward_force_gradient_fourth_order_steps.md)
17. [非负漂移与踢步分裂的阶数障碍](17_positive_splitting_order_barrier_and_staircase_defect.md)
18. [谐振子的精确剪切分解与频率依赖步长](18_exact_oscillator_shears_and_mode_dependent_steps.md)
19. [保持作用量的辛映射与相位误差](19_action_preserving_symplectic_twists_and_phase_drift.md)
20. [径向平均向量场法的作用量守恒与辛性条件](20_radial_average_vector_field_actions_and_phase_curl.md)
21. [Cayley 正交共轭与二阶等谱中点法](21_cayley_orthogonal_isospectral_midpoint_and_second_order.md)
22. [双交换子等谱积分与离散迹泛函的单调性](22_centered_double_bracket_step_exact_energy_gain_and_convergence.md)
23. [Kahan 二次极化、修正能量与带权体积](23_kahan_polarization_hamiltonian_and_measure.md)
24. [Euler 刚体的 Kahan 方法与修正二次曲面](24_kahan_euler_top_and_modified_quadrics.md)
25. [隐式中点法的残差与辛形式亏损](25_implicit_midpoint_residual_and_symplectic_defect.md)
26. [有限次 Picard 迭代与振子的能量误差](26_finite_picard_iterations_and_oscillator_energy_drift.md)
27. [磁 Lagrange 函数的边积分与规范不变性](27_magnetic_variational_edge_integrals_and_gauge_invariance.md)
28. [常磁场的 Cayley 更新与相位误差](28_uniform_magnetic_cayley_motion_and_electric_kicks.md)
29. [球面中点法与面积形式恒等式](29_spherical_midpoint_and_area_identity.md)
30. [乘积球面上的耦合中点法与总自旋守恒](30_coupled_spherical_midpoint_and_spin_momentum.md)
31. [阻尼分裂、共形辛形式与体积守恒](31_damping_splitting_and_conformal_symplectic_forms.md)
32. [阻尼振子的离散迹判据与振荡阈值](32_damped_oscillator_trace_test_and_phase_threshold.md)

33. [松弛 Runge–Kutta 法的二次不变量与实际时间](33_relaxation_runge_kutta_quadratic_invariants_and_effective_time.md)
34. [严格凸不变量的标量松弛与实际时间网格](34_relaxation_strictly_convex_invariants_and_time_grid.md)

35. [线性辛矩阵回缩与反演相容性](35_symplectic_polar_correction_and_reversibility.md)
36. [非线性辛形式亏损与局部 Moser 修正](36_nonlinear_symplectic_defect_and_local_moser_correction.md)

37. [分区 Runge–Kutta 法与辛共轭系数表](37_partitioned_runge_kutta_and_symplectic_conjugate_tableaux.md)
38. [Runge–Kutta 法的离散伴随与协切提升](38_runge_kutta_discrete_adjoint_and_cotangent_lift.md)

39. [一般 Gauss 配点法的辛性与端点超收敛](39_general_gauss_collocation_symplecticity_and_superconvergence.md)
40. [Gauss 配点法的 Padé 稳定函数与相位滞后](40_gauss_pade_stability_and_oscillator_phase_lag.md)

41. [Legendre 投影、离散能量线积分与精确守恒](41_legendre_projected_line_integral_and_polynomial_energy.md)
42. [投影 Runge–Kutta 法的低秩结构、稳定性与辛形式亏损](42_projected_runge_kutta_rank_stability_and_symplectic_defect.md)

43. [中心化 Magnus 对数与矩阵群结构保持](43_centered_magnus_logarithm_and_matrix_group_invariants.md)
44. [双指数无交换子四阶方法](44_two_exponential_commutator_free_fourth_order.md)

45. [指数坐标中的四阶 Runge–Kutta–Munthe-Kaas 法](45_exponential_chart_runge_kutta_munthe_kaas_and_dexp.md)
46. [Cayley 坐标的四阶群积分法与相位误差](46_cayley_chart_runge_kutta_group_constraints_and_phase.md)

47. [矩阵 Lax 方程的等谱中点法与 Cayley 相似变换](47_matrix_lax_isospectral_midpoint_and_cayley_similarity.md)
48. [等谱中点法的迹 Poisson 约化与余伴随叶的辛性](48_trace_poisson_reduction_and_coadjoint_leaf_symplecticity.md)

49. [Lie 群离散变分、Legendre 变换与余伴随更新](49_lie_group_discrete_variational_legendre_and_coadjoint_update.md)
50. [SO(3) 上的离散迹作用量、谱参数与能量守恒](50_so3_trace_discrete_lagrangian_spectral_parameter_energy.md)

51. [偏微分方程的多辛中点盒式与局部守恒律](51_multisymplectic_pde_box_scheme_local_conservation.md)
52. [周期标量波动方程的多辛离散、能量与色散](52_periodic_scalar_wave_box_dispersion_and_midpoint_energy.md)

53. [多不变量的离散梯度与共同切空间投影](53_multiple_invariant_discrete_gradient_tangent_projection.md)
54. [守恒量的对称投影与单端投影的反演障碍](54_symmetric_invariant_projection_and_reversibility_counterexample.md)
55. [脉冲积分法的数值共振与平滑力修正](55_impulse_method_and_numerical_resonances.md)

[全书习题解答](SOLUTIONS.md)

## 继续阅读

第 3 章由子流拼接推导一阶、二阶及辛性。第 4 章通过有限阶修正量给出速度 Verlet 的条件性长时能量估计，并用解析截断将其延长至指数时间尺度。第 5 章给出二阶对称步的四阶三段组合，第 6 章用离散梯度得到另一种精确保能量而通常不辛的方法。第 7 章由离散作用量推出辛形式与动量守恒，第 8 章把它用到正则完整约束及 RATTLE，证明其近端分支的反步与全局二阶误差。第 9 章从二次守恒量得到辛 Runge–Kutta 条件，第 10 章用两阶段 Gauss 配点把全向量场的四阶精度、振子相位和线性稳定性分开检验。

第十一章计算状态变步对原辛形式的偏差，第十二章用附加的物理钟与共轭动量实现重参数化，并区分原空间和扩展空间的几何结论。

第二十三章借助 Jacobian 与三阶 Taylor 项得到 Kahan 步的带权体积和精确修正能量；第二十四章独立推导 Euler 刚体的有理二次积分，比较原始守恒量与修正量。

第二十五章区分中点残差的值与导数，并写出后者造成的精确辛亏损；第二十六章在归一化振子上计算固定轮数迭代的能量漂移和反步误差。

第二十七章把磁项沿边精确积分，得到规范不变的变分步和带磁辛形式；第二十八章在平面常磁场中读出 Cayley 转角、精确圆心、相位误差以及与势能子步的对称组合。

第三十一章从共形辛的阻尼步走到无散度场的坐标平面分裂，并用三维线性例说明为什么逐步保体积需要检查所用的离散映射。第三十二章对阻尼振子计算迹判据、衰减率和相位误差。

第三十三章由二次守恒项明确计算松弛标量，并区分名义时刻与实际时刻的精度；第三十四章以凸函数沿线的二阶曲率证明非二次守恒根的存在，再处理多约束限制和实际时间全局误差。

第三十五章用辛伴随的解析平方根建立线性辛群回缩并证明反演相容性与局部误差；第三十六章从逐点 Jacobian 修正的不可积反例出发，用闭亏损形式的径向原形式及局部 Moser 流给出真正的非线性修正。

第三十七章按阶段展开辛亏损，推导分区 Runge–Kutta 辛共轭表及 Lobatto 配对的二阶、反步性质；第三十八章从原阶段线性化得到任意表的精确离散伴随，并识别为协切提升，区分连续伴随直接离散与原数值步真实导数。

第三十九、四十章由 Gauss 正交求积证明任意阶段 Gauss 配点的精确辛性、对称性及端点2s阶收敛，并独立证明左半平面阶段可逆、Padé稳定函数及振子精确模长与相位滞后首项。

第四十一章将 Legendre 投影与 Gauss 积分节点数分离，证明多项式 Hamilton 守能、一般能量误差及端点超收敛；第四十二章给出低秩阶段表、与 Gauss 一致的线性稳定函数和显式秩二辛条件缺失，构造非线性守能非保辛反例。

第四十三章从非自治矩阵流的迭代积分推导中心化三阶 Magnus 对数、保持形式的矩阵指数及反演；第四十四章以两个时间采样匹配两指数乘积的交换子，构造精确保持形式的四阶步，验证错误顺序及上三角模型的精确局部误差。

第四十五章推导指数右平凡化微分及逆交换子级数，建立非自治非线性 Lie 群四阶 RKMK 与一次截断反例；第四十六章推导 Cayley 逆微分的精确三因子式，证明四阶有理图积分及常旋转相位误差首项。

第四十七、四十八章在纯抽象矩阵空间建立Lax等谱中点、Cayley精确相似与二阶/反步；再用Q转置乘P的正则Poisson约化证明迹Lie–Poisson保持及相似叶辛性，并给出了非谱Hamilton能量不保的代数反例。

第四十九、五十章由群增量端点变分推出离散 Legendre 与余伴随更新、辛性及负 Lie–Poisson 约化；再由正交群迹函数的谱参数因子交换证明特殊二次 Hamilton 量精确守恒，同时检验局部正则性、对称二阶及相位差。

第五十一、五十二章由离散乘积规则证明多辛方盒的局部二形式通量守恒、周期全局守恒与偶网格退化；再在抽象奇节点周期标量波动模型中建立有理反对称空间导数，精确消元到守能中点步，并区分相位准确、约束一致与连续初值演进。

第五十三、五十四章以共同离散梯度核投影构造正则多不变量精确保留的对称二阶步，并推广正定加权；再通过双端点同乘子修正证明保阶与反步，构造单端投影即便基础步对称也有五次往返缺损的三次守恒反例。

第五十五章由精确快流与慢势脉冲的乘积定位所有步长失稳带及端点，证明平滑脉冲的正定二次不变量，并用半周期算例比较有界振幅和相位误差。
