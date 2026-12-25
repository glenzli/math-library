# 几何数值积分

从线性振子的相位、振幅和面积三个读数入手，研究怎样让离散时间步保留微分方程的几何结构。全书从正则 Hamilton 方程出发，进到约束、Lie 群、Poisson 叶和波动方程；精度、稳定性与守恒量都有各自的判据。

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
5. [为什么四阶对称组合要有一段往回走](05_fourth_order_symmetric_composition.md)
6. [每步精确保能量，为什么仍可能不辛](06_discrete_gradient_energy_preservation.md)
7. [离散作用量、辛映射与离散动量](07_discrete_variational_integrators_and_momentum.md)
8. [完整约束与 RATTLE：同时修正位置和动量](08_holonomic_constraints_and_rattle.md)
9. [用几个中间点走一步，怎样仍保持辛形式](09_symplectic_runge_kutta_and_quadratic_invariants.md)
10. [只在两处配上斜率，为什么能有四阶精度](10_two_stage_gauss_collocation.md)

11. [每个固定步长都辛，按状态选步后还辛吗](11_state_dependent_steps_and_symplectic_pullback.md)
12. [把钟放进相空间：扩展 Hamilton 量与重参数化](12_extended_hamiltonians_and_time_reparametrization.md)
13. [把角动量留在球面：用轴转动拼出一步](13_angular_momentum_spheres_and_axis_splitting.md)
14. [中间轴为什么不稳：看清离散步的迹](14_middle_axis_and_discrete_trace_stability.md)
15. [辛预后处理、修正 Hamilton 量与轨道平均障碍](15_symplectic_processing_and_orbit_average_obstructions.md)
16. [正时间四阶分裂、力梯度补偿及加工版本](16_forward_force_gradient_fourth_order_steps.md)
17. [纯漂移与纯踢步，全向前为何卡在二阶](17_positive_splitting_order_barrier_and_staircase_defect.md)
18. [已知振动频率时，三次剪切可以走到精确位置](18_exact_oscillator_shears_and_mode_dependent_steps.md)
19. [每个作用量都保住了，相位还会走错吗](19_action_preserving_symplectic_twists_and_phase_drift.md)
20. [径向 AVF 保住每个作用量，什么时候仍是辛步](20_radial_average_vector_field_actions_and_phase_curl.md)
21. [用 Cayley 正交变换构造二阶等谱中点步](21_cayley_orthogonal_isospectral_midpoint_and_second_order.md)
22. [等谱双交换子步怎样同时保留精确的单调量](22_centered_double_bracket_step_exact_energy_gain_and_convergence.md)
23. [Kahan 二次极化、修正能量和带权体积](23_kahan_polarization_hamiltonian_and_measure.md)
24. [Euler 刚体的 Kahan 步与两张修正二次曲面](24_kahan_euler_top_and_modified_quadrics.md)
25. [中点方程只解到一个容差，辛性还剩多少](25_implicit_midpoint_residual_and_symplectic_defect.md)
26. [中点方程只迭代几轮，振幅为什么会系统地变大或变小](26_finite_picard_iterations_and_oscillator_energy_drift.md)
27. [磁项究竟该沿整条边积分，还是只看中点](27_magnetic_variational_edge_integrals_and_gauge_invariance.md)
28. [常磁场下，离散圆能保半径，却仍会走慢一点](28_uniform_magnetic_cayley_motion_and_electric_kicks.md)
29. [归一化以后再取中点，为什么球面上的面积没变](29_spherical_midpoint_and_area_identity.md)
30. [几个球面一起取中点，哪些交换量真的不会漂移](30_coupled_spherical_midpoint_and_spin_momentum.md)
31. [有阻尼时不再保辛，怎样让形式仍按正确比例缩小](31_damping_splitting_and_conformal_symplectic_forms.md)
32. [面积收缩以后振幅未必收缩，阻尼振子怎样看出界限](32_damped_oscillator_trace_test_and_phase_threshold.md)

33. [普通 Runge–Kutta 步走完了，再调整整一步的长度能保住什么](33_relaxation_runge_kutta_quadratic_invariants_and_effective_time.md)
34. [守恒曲面不再是二次曲面，标量松弛还能不能找到正确的根](34_relaxation_strictly_convex_invariants_and_time_grid.md)

35. [线性一步只有少许辛亏损，能否直接把它修到辛群上](35_symplectic_polar_correction_and_reversibility.md)
36. [每一点的 Jacobian 都修成辛矩阵，为什么还得重新找一张映射](36_nonlinear_symplectic_defect_and_local_moser_correction.md)

37. [位置与动量用不同的 Runge–Kutta 表，怎样仍精确保辛](37_partitioned_runge_kutta_and_symplectic_conjugate_tableaux.md)
38. [原方程已经离散成一步，反向灵敏度为什么不能另选一张表](38_runge_kutta_discrete_adjoint_and_cotangent_lift.md)

39. [任意多个 Gauss 配点为什么既精确保辛，又能将端点精度加倍](39_general_gauss_collocation_symplecticity_and_superconvergence.md)
40. [Gauss 配点的有理稳定函数为什么近似指数，而且振子走过的角度仍差一点](40_gauss_pade_stability_and_oscillator_phase_lag.md)

41. [把 Hamilton 向量场投影到少数多项式上，为什么多取求积点就能精确守能](41_legendre_projected_line_integral_and_polynomial_energy.md)
42. [守能投影法有更多求积节点，为什么线性稳定函数却没有变](42_projected_runge_kutta_rank_stability_and_symplectic_defect.md)

43. [随时间变化的矩阵为什么不能先取平均再指数化，首个交换子从哪里来](43_centered_magnus_logarithm_and_matrix_group_invariants.md)
44. [只在两个时间点取矩阵，用两次指数怎样得到无显式交换子的四阶步](44_two_exponential_commutator_free_fourth_order.md)

45. [当矩阵向量场还依赖当前位置，怎样把普通四阶 Runge–Kutta 搬进 Lie 群](45_exponential_chart_runge_kutta_munthe_kaas_and_dexp.md)
46. [若矩阵指数比较昂贵，能否用有理 Cayley 坐标仍得到四阶的保群步](46_cayley_chart_runge_kutta_group_constraints_and_phase.md)

47. [矩阵只沿相似轨道运动时，怎样设计一步更新使整个谱精确不变](47_matrix_lax_isospectral_midpoint_and_cayley_similarity.md)
48. [等谱中点步何时还是 Poisson 映射，怎样从一对共轭矩阵变量严格推导](48_trace_poisson_reduction_and_coadjoint_leaf_symplecticity.md)

49. [构形空间本身是 Lie 群时，怎样用离散作用量约化出余伴随步](49_lie_group_discrete_variational_legendre_and_coadjoint_update.md)
50. [一个正交群上的离散 Lagrange 函数，为什么能以谱参数同时守住两个二次量](50_so3_trace_discrete_lagrangian_spectral_parameter_energy.md)

51. [若 Hamilton 方程还在空间方向传播，怎样把辛守恒变成每个网格方盒上的通量等式](51_multisymplectic_pde_box_scheme_local_conservation.md)
52. [周期标量波动方程的多辛盒式如何变成一个守能中点步，它的相位误差有多大](52_periodic_scalar_wave_box_dispersion_and_midpoint_energy.md)

53. [当一条轨线同时位于几张守恒曲面上，怎样造出一步严格留在共同水平集的更新](53_multiple_invariant_discrete_gradient_tangent_projection.md)
54. [走完一步再投影为什么可能破坏反步，怎样把约束修正分到两个端点](54_symmetric_invariant_projection_and_reversibility_counterexample.md)
55. [快振子每一段都走得精确，为什么合起来仍会共振](55_impulse_method_and_numerical_resonances.md)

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
