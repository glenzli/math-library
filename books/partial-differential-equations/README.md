# 偏微分方程

从一维热扩散的物理图景建立偏导数、边界条件与解的假设。需一元微积分和 ODE，多元分析陆续补足。

当前版本为扩写中的阶段稿。

## 正文

1. [热方程、初值与边界](01_heat_equation_and_boundaries.md)
2. [热方程的最大值原理](02_heat_maximum_principle.md)
3. [一维波动方程与能量](03_wave_equation_and_energy.md)
4. [Laplace 方程与调和函数的平均值](04_laplace_equation_and_harmonic_means.md)
5. [Poisson 方程与 Dirichlet 能量](05_elliptic_dirichlet_energy.md)
6. [一维弱 Dirichlet 问题](06_weak_dirichlet_problem_on_an_interval.md)
7. [圆周热方程的模态衰减](07_periodic_heat_modes_and_smoothing.md)
8. [弱导数与 Sobolev 空间](08_weak_derivatives_and_sobolev_spaces.md)
9. [Sobolev 嵌入与 Poincaré 不等式](09_sobolev_and_poincare_inequalities.md)
10. [立方体上的边界迹与紧性](10_traces_and_compactness_on_the_cube.md)
11. [Lax–Milgram 定理与高维椭圆弱解](11_lax_milgram_and_weak_elliptic_problems.md)
12. [Neumann 与 Robin 弱边界](12_weak_neumann_and_robin_boundary_conditions.md)
13. [椭圆紧逆与极小极大](13_compact_elliptic_resolvent_and_minmax.md)
14. [可以先平移，不能先求两次导：差商与局部能量](14_difference_quotients_and_local_energy_estimates.md)
15. [弱解真的多了一阶导：椭圆内点的二阶正则性](15_interior_elliptic_h2_and_poisson_bootstrapping.md)
16. [在平边上先做切向差商，再由方程找回法向导数](16_flat_dirichlet_boundary_tangential_differences.md)
17. [把曲边拉平以后，为什么一个凹角仍会漏掉二阶正则性](17_curved_boundary_h2_and_reentrant_corner.md)
18. [Burgers 特征、弱守恒与跳跃](18_burgers_characteristics_and_weak_jumps.md)
19. [Burgers 熵解与局部收缩](19_burgers_entropy_shocks_and_local_l1_contraction.md)
20. [一个点源的总量，怎样由小球上的外流决定](20_laplace_fundamental_solution_and_newton_potential.md)
21. [把源放进球里，怎样让边界恰好归零](21_ball_green_function_poisson_kernel_and_harnack.md)
22. [调和点奇性、负径向通量与 Bôcher 分解](22_removable_harmonic_singularities_and_bocher.md)
23. [Kelvin 反演与球外 Dirichlet 解](23_kelvin_transform_and_exterior_dirichlet_problem.md)
24. [Perron 上包络与调和替换](24_perron_method_and_harmonic_lifting.md)
25. [外球障壁、边值恢复和点容量](25_boundary_barriers_and_point_capacity.md)
26. [半空间 Poisson 延拓、法向通量与迹能量](26_half_space_poisson_and_dirichlet_to_neumann.md)
27. [分数阶 Laplace 的加权延拓与非局部能量](27_fractional_laplacian_weighted_extension_and_energy.md)
28. [球面单层、双层势与跳跃](28_spherical_single_double_layers_and_jumps.md)
29. [球面边界积分方程与内外能量](29_boundary_integral_solvers_and_spherical_trace_energy.md)
30. [边界几乎不漏时，解中是哪一部分在发散](30_weak_robin_limit_and_neumann_constant_pole.md)
31. [边界越绑越紧，距离零边值还差哪一项](31_strong_robin_limit_and_boundary_resolvent_correction.md)
32. [每个小球上的平均起伏不大，能不能恢复点值](32_campanato_oscillation_and_morrey_regularities.md)
33. [右端只是连续，Poisson 解就一定有连续二阶导数吗](33_newtonian_gradient_modulus_and_dini_hessian.md)
34. [量没有变少，为什么弱极限里却什么都没留下](34_critical_sobolev_bubbles_and_loss_of_compactness.md)
35. [若能量不够一整个气泡，近似临界点还能逃掉吗](35_brezis_lieb_and_critical_palais_smale_threshold.md)

36. [Pohozaev 恒等式与星形域临界无解](36_pohozaev_identity_and_critical_nonexistence.md)
37. [圆环临界径向解、长度与边界通量](37_annulus_critical_profiles_and_boundary_flux.md)

38. [椭圆 Moser 迭代和温和幂截断](38_elliptic_moser_iteration_and_soft_power_tests.md)
39. [抛物 Moser 迭代与向后柱局部平滑](39_parabolic_moser_iteration_and_local_smoothing.md)

40. [对数能量、John–Nirenberg 与椭圆 Harnack](40_elliptic_harnack_via_log_bmo_and_reciprocal.md)
41. [Harnack 振荡衰减与 Hölder 连续代表](41_harnack_oscillation_and_holder_representatives.md)

42. [反向 Hölder 与 Gehring 自提升](42_gehring_self_improvement_and_reverse_holder.md)
43. [Meyers 梯度高阶可积与显式尖点](43_meyers_gradient_integrability_and_a_sharp_cusp.md)

44. [Lipschitz 图域的 Sobolev 反射延拓](44_sobolev_extension_by_lipschitz_graph_reflection.md)
45. [边界迹、零延拓与 Hardy 距离权](45_boundary_trace_zero_extension_and_hardy_distance.md)
46. [Lorentz 端点、Sobolev 连续性与尖锐常数](46_lorentz_endpoint_sobolev_continuity_and_sharp_constant.md)
47. [临界对数反例与尖锐 Moser 指数](47_logarithmic_sobolev_profiles_and_critical_moser_bound.md)
48. [Hopf–Lax 半群、起点搜索与折角](48_hopf_lax_infimum_semigroup_and_corner_profiles.md)
49. [黏性解的比较原理与 Cole–Hopf 极限](49_viscosity_comparison_and_cole_hopf_limit.md)
50. [ABP 梯度像最大值估计与临界漂移](50_abp_gradient_image_and_critical_drift.md)
51. [Aleksandrov–Monge–Ampère 测度与比较](51_aleksandrov_monge_ampere_measure_and_comparison.md)
52. [p-Laplacian 的单调性、Dirichlet 能量和稳定性](52_plaplacian_monotonicity_and_dirichlet_energy.md)
53. [径向 p-Laplacian、点容量与 Dirac 通量](53_plaplacian_radial_flux_and_point_capacity.md)

54. [波方程收缩能量锥与球面 Kirchhoff 公式](54_wave_energy_cones_and_kirchhoff_spherical_means.md)
55. [双端 Dirichlet 弦的轮廓与最短观测时间](55_dirichlet_string_profiles_and_sharp_observation_time.md)

56. [正热方程解的对数梯度，怎样记录初始质量的条件方差](56_heat_kernel_covariance_and_euclidean_li_yau.md)
57. [热流的熵功率为什么以越来越小的斜率增加](57_heat_flow_fisher_dissipation_and_entropy_power.md)

58. [上下解怎样围出半线性椭圆方程的极小解](58_semilinear_subsupersolutions_and_monotone_iteration.md)
59. [一维 Bratu 方程的精确折叠与线性化符号](59_bratu_exact_fold_and_principal_linearization.md)
60. [同一个参数有多个正解时，最小解支为何首先能验证稳定](60_exponential_dirichlet_minimal_branch_and_stability.md)
61. [单位球里的极限解为什么能在一点发散](61_singular_exponential_solution_hardy_dimension_and_extremality.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

使用《微分方程与科学计算》的初值问题和《数学分析》《测度与积分》《泛函分析》的先修，避免重复 ODE。

下一批章节依学科主线安排如下。

第十二章处理立方体上的 Neumann 与 Robin 弱边界，第十三章用紧逆解释离散谱和特征值的极小极大原理。

第十四章用有限差商识别弱导数并建立局部能量估计；第十五章证明椭圆弱解的内点二阶正则性与 Poisson 方程的高阶提升。

1. 更一般的椭圆边界正则性
2. Green 函数与谱展开的点态条件
3. 非线性 PDE 及可核验现代研究

第十六、十七章把二阶估计推到平坦及 $C^{1,1}$ 的 Dirichlet 边界；内凹角反例给出了二阶可积性失败的明确尺度。

第十八章从 Burgers 特征线的交叉进入弱守恒、跳跃与稀疏扇；第十九章用熵不等式和局部 L¹ 收缩选出唯一 Riemann 解，并验算黏性过渡层。

第二十章从单位小球通量核对 Laplace 基本解与全空间 Newton 势；第二十一章通过反演构造球的 Green 核，推得 Poisson 表示、边界恢复与正调和函数的显式比较。

第二十二章由穿孔通量确定临界增长的点源，并用 Harnack 比较给出 Bôcher 分解；第二十三章用 Kelvin 反演求球外 Dirichlet 解，区分二维和高维的无穷远条件。

第二十四章用连续次调和比较与球内替换证明 Perron 包络内部调和；第二十五章用外球障壁恢复边值，并精确计算同心容量与孤立穿孔的边值丢失。

第二十六章用半空间 Poisson 半群求边界法向通量并核对精确迹能量；第二十七章推导分数阶加权延拓、主值积分的 Gamma 归一化与能量恒等式。

第二十八章以基本解和球谐匹配计算球面层势跳跃；第二十九章分清四类内外边界方程的常数方向，并从球谐系数核对迹阶与内外能量。

第三十章分离弱 Robin 的常数极点与零加权边界平均余项；第三十一章用边界预解量化强 Robin 向 Dirichlet 的算子及简单谱修正。

第三十二章用平均振荡恢复 Hölder 代表并导出 Morrey 估计；第三十三章由 Newton 核相消说明 Dini 二阶正则及连续数据的角向反例。

第三十四章以临界缩放、点能量集中和 Talenti 气泡分辨弱极限与临界商；第三十五章用 Brézis–Lieb 分裂证明一份气泡以下的 Palais–Smale 紧性及阈值尖锐性。

第三十六章用 Pohozaev 恒等式辨别星形域的临界与超临界阻碍；第三十七章在圆环构造唯一正径向解，精确平衡内外通量并恢复长区间的临界气泡。

第三十八章用温和幂截断和空间 Sobolev 证明椭圆局部上界；第三十九章经时间平均合法化抛物检验，并从切片和时空能量推出向后柱平滑。

第四十章用对数能量、二进制指数可积与倒数次解建立可测系数的 Harnack；第四十一章以两次比较量化振荡衰减，构造 Hölder 代表并推出强最小值原理。

第四十二章用停球覆盖和截断层积分证明反向 Hölder 的局部自提升；第四十三章从 Caccioppoli–Sobolev 得到 Meyers 内点梯度估计，并核对平面各向异性尖点的精确可积端点。

第四十四章证明半空间反射、Lipschitz 图形拉平与有限图剖分的有界延拓；第四十五章由迹读出零延拓的边界项，并把一维 Hardy 积分推广到边界距离权。

第四十六章从近场核与 Lorentz 尾积分恢复临界连续性及最优常数；第四十七章算出对数峰的端点反例，并以水平集控制证明临界 Moser 指数和尖锐性。

第四十八章以路径费用构造 Hopf–Lax 半群，刻画最优起点与梯度折角；第四十九章以测试函数和比较原理辨认唯一黏性解，并核对 Cole–Hopf 的消失黏性极限。

第五十章用支撑斜率和面积公式建立 ABP 积分估计，并以斜率权控制临界漂移；第五十一章构造 Aleksandrov 测度，证明弱稳定、比较与边界深度估计。

第五十二章按幂指数区分通量单调性，证明 p-Laplacian 的 Dirichlet 解、比较和数据稳定；第五十三章计算球环容量与归一化点通量，区分有限能量下的点可去与非可去。

第五十四章以收缩球的能量通量证明有限传播，再由球平均和降维辨别三维无尾迹与二维尾迹；第五十五章在定长弦上将反射折叠为周期轮廓，计算单端与双端最短可观测时间和锐常数。

第五十六章由正热核混合的条件均值、协方差给出欧氏矩阵及标量 Li–Yau 微分 Harnack 并积分得到锐两点界。

第五十七章严格计算热流熵与 Fisher 耗散，导出熵功率凹性、等号高斯及初始方差控制。

第五十八章以弱比较和移位保序证明标量半线性椭圆上下解的极端强收敛；第五十九章求一维 Bratu 方程全部解、精确折叠及线性化主特征值的换号。

第六十章验证指数 Dirichlet 最小支的严格谱稳定和有界端点；第六十一章用 Hardy 临界与有序比较，证明高维单位球中该支可以趋于一个明确的奇异解。
