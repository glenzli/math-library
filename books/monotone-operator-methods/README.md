# 单调算子与分裂方法

本书从具体例子进入单调算子与分裂方法，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [旋转型单调场中的外梯度校正](01_introduction_to_monotone_operator_methods.md)
2. [单调方程怎样改写成一次隐式更新](02_proximal_point_resolvents.md)
3. [近端一步究竟减少了多少凸目标](03_proximal_descent_convex.md)
4. [极大单调与 Minty 满射定理](04_minty_surjectivity.md)
5. [前向一步，后向一步](05_forward_backward_splitting.md)
6. [两个预解算子怎样合成一次分裂](06_douglas_rachford_splitting.md)
7. [子空间夹角决定分裂收敛速度](07_subspace_angles_and_relaxation.md)
8. [怎样把一个尖点磨平而不移动最小点](08_moreau_envelope_and_yosida_gradient.md)
9. [走完近端一步，剩下的那一段去了哪里](09_moreau_duality_and_polar_projections.md)

10. [显式映射会把点转开，如何加一次校正](10_forward_backward_forward_monotone_lipschitz.md)
11. [两个近端更新，为什么可以合成一次隐式步](11_preconditioned_primal_dual_splitting.md)
12. [反复修正可能来回摆，怎样收敛到离起点最近的解](12_halpern_anchors_and_strong_fixed_point_selection.md)
13. [近端更新只算到近似值，哪一项还能当成解的证书](13_anchored_resolvent_certificates_and_inexact_steps.md)
14. [多项损失共享一个决定：在乘积空间并行做近端步](14_product_space_consensus_and_parallel_proximal_steps.md)
15. [从一个点到最近的公共可行点：半空间的 Dykstra 修正](15_dykstra_halfspaces_dual_coordinate_projection.md)
16. [反射预解的严格收缩与最优步长](16_reflected_resolvent_contractions_and_optimal_steps.md)
17. [收缩反射分裂与后验残差证书](17_contracting_reflection_splittings_and_residual_certificates.md)
18. [Fitzpatrick 凸表示与单调算子扩大](18_fitzpatrick_functions_and_monotone_enlargements.md)
19. [扩大证书的输运与相对误差近端步](19_enlargement_transport_and_relative_error_proximal_steps.md)
20. [循环单调性与 Rockafellar 路径凸势](20_cyclic_monotonicity_and_rockafellar_potentials.md)
21. [牢固非扩张、对称 Jacobian 与近端判别](21_smooth_proximal_maps_and_symmetric_jacobians.md)
22. [隐式 Euler 极限与非线性收缩半群](22_nonlinear_contraction_semigroups_from_implicit_euler.md)
23. [次梯度流、演化变分不等式与能量恒等式](23_subgradient_flow_evi_and_energy_bounds.md)
24. [预解极限与非线性半群的稳定性](24_resolvent_limits_and_nonlinear_semigroup_stability.md)
25. [有外力的单调演化与可积误差控制](25_forced_monotone_evolution_and_l1_stability.md)

26. [最小位移向量、平均漂移与单步极限](26_minimal_displacement_and_nonexpansive_orbit_drift.md)
27. [无交凸集 Douglas–Rachford 间隙与影点](27_inconsistent_douglas_rachford_gap_and_bounded_shadows.md)

28. [平均预解算子，而不是直接平均原来的单调图](28_resolvent_averages_and_inverse_duality.md)
29. [让多个近端映射的平均真正对应一个凸函数](29_proximal_averages_envelopes_and_conjugate_duality.md)

30. [Bregman 距离的三点恒等式与广义预解映射](30_bregman_three_point_and_generalized_resolvents.md)
31. [镜像下降、相对光滑性与 Bregman 收敛率](31_mirror_descent_and_relative_smoothness.md)
32. [投影外梯度、Fejér 下降与 Minty 间隙](32_projected_extragradient_fejer_and_minty_gap.md)
33. [Bregman 镜像外梯度、相对 Lipschitz 与鞍间隙](33_bregman_mirror_prox_relative_lipschitz_and_saddle_gap.md)
34. [每次只更新一个随机块，为什么还能收敛到同一个固定点集合](34_randomized_block_averaged_operators_and_weighted_fejer.md)
35. [随机分块每一步省了工作，怎样选概率才不让某一块拖慢](35_random_block_error_bounds_and_sampling_rate_balance.md)

36. [第三十六章　在近端更新前先沿旧速度走一小步，怎样证明惯性不会破坏收敛](36_inertial_resolvent_lyapunov_and_residual_convergence.md)
37. [第三十七章　在强凸二次问题中，惯性近端参数怎样由谱精确选定](37_quadratic_inertial_proximal_spectral_optimality.md)

38. [第三十八章　非扩张映射为什么需要松弛迭代，怎样同时证明残差衰减与弱收敛](38_krasnoselskii_mann_fejer_residual_and_weak_convergence.md)
39. [第三十九章　误差界怎样将弱收敛改成线性范数收敛，而平面旋转为何阻止普遍更快的残差幂次](39_nonexpansive_error_bounds_and_rotation_worst_case_residual.md)

40. [第四十章　多个平均映射复合后还可以平均到什么程度：参数合成与共同不动点](40_averaged_operator_composition_parameters_and_common_fixed_points.md)
41. [第四十一章　多个凸集的投影何时线性收敛：循环、同步与集合相交的几何正则性](41_cyclic_and_simultaneous_projection_linear_regularity_rates.md)

42. [第四十二章　原问题、对偶问题与 Douglas–Rachford 不动点的精确配对](42_attouch_thera_dual_and_douglas_rachford_fixed_point_pairs.md)
43. [第四十三章　为什么某些原解与对偶解可以任意配对，以及最近不动点如何分解](43_paramonotonicity_and_orthogonal_solution_projection.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第二章把 Minty 满射用作经典输入，第四章给出完整证明并用它处理投影。第五章将显式梯度步和隐式预解步合在一起，证明固定步长下的收敛。第六章从两个预解构造 Douglas–Rachford 分裂，第七章计算子空间问题的精确收敛因子。第八章证明近端最低总价的光滑性，第九章算出共轭函数的互补近端点及极锥投影。

第十章将 Lipschitz 单调项的显式修正与弱收敛接起来；第十一章把原始对偶近端分裂写成一次度量预解步，并估计平均鞍点差。

第十二章用锚定权重选择离参考点最近的固定点；第十三章区分近端证书、误差累积与可行性。

第十六章区分一般强单调与光滑梯度的反射收缩界，并求各自的最优步长；第十七章给出两次反射的松弛范围、后验误差和近似迭代界。

第十八章用 Fitzpatrick 函数读出偏离单调图的误差额度；第十九章输运近似图证书，推导相对误差近端步。

第二十章从闭路不等式重建凸势，刻画极大循环单调图；第二十一章从预解图和对称 Jacobian 判别真正的近端映射，并给出含退化方向的仿射公式。

第二十二章比较两套隐式时间网格并用 Minty 图测试传递极限；第二十三章从次梯度流得到演化变分不等式、精确耗散及一般和强凸条件下的误差。

第二十四章先稳住初始速度，再把固定尺度的预解收敛传给整条非线性半群轨道；第二十五章用时间上可积的外力差估计运动，允许同时近似算子和外力。

第二十六章以正则化证明非扩张位移闭值域的凸性，恢复与初值无关的平均漂移及牢固非扩张的单步位移极限。

第二十七章用正则化最近点对识别 Douglas–Rachford 的最小间隙向量，区分内部线性漂移、最近点对存在时的有界影点以及距离未达到时的影点逃逸。

第二十八章从牢固非扩张映射逆图恢复预解平均，证明逆对偶、公共零点及调和尺度强单调界。

第二十九章以重心方差极小化构造近端平均，证明包络/近端映射精确平均以及互逆尺度的 Fenchel 共轭恒等式。

第三十章用 Bregman 三点恒等式与单调性控制广义预解及有限维近端收敛；第三十一章证明镜像下降的有界次梯度平均率、相对光滑最后点率和相对强凸几何收缩，并给出单纯形熵的显式更新。

第三十二章证明两次投影外梯度的Fejér下降、最后点收敛和平均Minty间隙；第三十三章用三点Bregman预算及相对Lipschitz条件得到镜像外梯度的平均间隙与凸凹鞍点函数差的速率。

第三十四章说明随机分块更新在概率加权度量中的条件下降与几乎处处收敛；第三十五章用残差误差界给出均方速率，并精确比较独立线性块的配额。

第三十六章以两时刻距离和旧速度构造惯性牢固非扩张迭代的严格 Lyapunov 预算、有限维强收敛及近端图残差界；第三十七章在对称强凸二次问题中求精确两步谱半径最优惯性、临界重根的多项式因子，并区分一般收缩的保守条件。

第三十八章由 Hilbert 平方恒等式完整证明 Krasnosel'skiĭ–Mann 松弛的 Fejér 下降、单调残差和可和尾界、弱–强闭性及弱收敛；第三十九章将局部残差误差界转化为线性集合距离与具体极限的范数收敛，并给平面旋转族的精确最佳最坏残差、固定序列与一致估计的极限差异。

第四十章给平均映射的平方判据、复合与凸组合参数及共同固定点和轮残差界；第四十一章用线性正则性从投影 Fejér 下降得到循环与同步投影的几何距离及强迭代尾误差，展示相切凸集的正则性反例。

第四十二章由原对偶解对建立 Attouch–Théra 包含式与 Douglas–Rachford 不动点双射、配对距离和 skew 反例；第四十三章证明次微分参数单调性、全部交叉配对与正交仿射解空间，再给最近不动点的独立投影公式。
