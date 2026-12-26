# 图上扩散的数学

本书从具体例子进入图上扩散的数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [热量守恒和图连通性怎样控制平衡](01_introduction_to_graph_diffusion_mathematics.md)
2. [图上点热源如何展开成转移核](02_diffusion_time.md)
3. [图的一段边界固定后内部怎样达到平衡](03_dirichlet_boundary_energy.md)
4. [图上哪条边删掉，会让电流改道？](04_resistor_effective_transient.md)
5. [来回走一趟的平均步数为何由有效电阻决定](05_effective_resistance_commute_time.md)
6. [图热方程的最大值原理](06_graph_heat_maximum_principle.md)
7. [矩阵树定理与有效电阻的森林公式](07_matrix_tree_and_resistance_forest_ratios.md)
8. [带根森林与拉普拉斯预解核](08_rooted_forests_and_laplacian_resolvent.md)
9. [随机生成树的边如何相互牵制](09_weighted_spanning_tree_edge_correlations.md)
10. [从一刀分图到扩散谱隙](10_normalized_spectral_gap_and_cheeger_bounds.md)
11. [游走何时不再记得起点，样本何时还记得彼此](11_variation_mixing_and_autocorrelation.md)
12. [把边界当作出口，离开之前会经过哪些点](12_killed_walk_green_and_hitting_times.md)
13. [只接触边界端子，能把内部网络换成什么](13_boundary_response_and_kron_reduction.md)
14. [只在端子上记一次，怎么换回原来的时间](14_trace_chain_and_excursion_times.md)
15. [图热流的熵耗散与对数 Sobolev 常数](15_finite_graph_entropy_dissipation_and_log_sobolev.md)
16. [Gross 超收缩与乘积张量化](16_graph_hypercontractivity_and_log_sobolev_tensorization.md)
17. [非可逆游走与时间块奇异值收缩](17_nonreversible_chains_and_singular_value_contraction.md)
18. [反对称环流与平稳渐近方差](18_skew_drift_and_stationary_asymptotic_variance.md)
19. [超立方体上的混合突降及高斯剖面](19_hypercube_diffusion_cutoff_and_gaussian_profile.md)
20. [异质乘积扩散：总偏置决定何时能分辨](20_heterogeneous_product_chains_and_likelihood_profiles.md)
21. [分离距离与强平稳刷新](21_separation_and_strong_stationary_refresh_times.md)
22. [生灭链吸收对偶与分离谱表](22_birth_death_absorption_duality_and_spectral_separation.md)
23. [边界刚改温度，删掉的内部节点还记得什么](23_dynamic_boundary_response_and_thermal_memory.md)
24. [哪些内部热模式能从边界测出来](24_visible_thermal_modes_and_effective_capacity.md)
25. [热链伸向无穷远，边界为什么出现平方根导纳](25_half_line_thermal_admittance_and_square_root_memory.md)
26. [加热后，什么时候能看出远端是恒温还是绝热](26_finite_heat_chain_boundaries_and_diffusive_crossover.md)
27. [无限格热核与统一局部极限](27_lattice_heat_kernel_fourier_local_limit.md)
28. [格点复返与质量 Green 渐近](28_lattice_recurrence_and_massive_green_asymptotics.md)
29. [只在原点放一个热汇，怎样求整个格上的剩余质量](29_single_site_heat_sink_and_survival_resolvent.md)
30. [同样会被完全吸收，为什么一维和二维要等不同长的时间](30_recurrent_heat_sink_tauberian_survival_asymptotics.md)

31. [第三十一章　把单个占据时钟推广到有限点集，为什么仍只需求一个有限维线性系统](31_finite_set_occupation_resolvent_and_transient_capacity.md)
32. [第三十二章　复返维数里的 Green 值都发散，怎样从有限差中恢复一组点的精确长尾系数](32_recurrent_finite_set_potential_energy_and_survival_asymptotics.md)

33. [第三十三章　从到达某个节点的时间，怎样估计首次走遍所有节点的时间](33_matthews_cover_time_and_permutation_bounds.md)
34. [第三十四章　用删点 Green 矩阵精确算覆盖时间分布，再看完全图与环图的波动](34_cover_time_inclusion_exclusion_and_exact_cycle_moments.md)

35. [第三十五章　把目标按平稳分布随机抽取，为什么平均击中时间竟然与起点无关](35_fundamental_matrix_and_kemeny_random_target_identity.md)
36. [第三十六章　懒惰步和独立坐标混合怎样改变随机目标时间，超立方体中又会出现怎样的尺度](36_product_chain_kemeny_spectral_scaling_and_hypercube.md)

37. [第三十七章　把图上的多个状态合成一个状态时，什么时候仍得到精确的 Markov 链](37_reversible_markov_lumping_conditional_projection_and_spectrum.md)
38. [第三十八章　分块 Markov 性只有近似成立时，怎样认证块动力学误差与完整谱隙](38_approximate_lumping_residual_and_coarse_fine_gap_bounds.md)

39. [第三十九章　将谱隙限制在局部支持集上：谱轮廓与热核的短时平方平滑](39_support_spectral_profile_and_heat_smoothing.md)
40. [第四十章　只用 Fourier 频率切分证明 Nash 不等式：整数格与有限环面热核](40_lattice_fourier_nash_and_finite_torus_plateau.md)

41. [第四十一章　有限图的电阻距离为何既是度量又是平方欧氏距离，怎样由全部距离恢复图](41_resistance_metric_negative_type_and_graph_reconstruction.md)
42. [第四十二章　从局部电阻距离到全图谱和：Foster 恒等式、Kirchhoff 指数及带权平方离散度](42_resistance_trace_sum_foster_and_weighted_variance.md)

43. [第四十三章　图上的高斯随机函数：电阻距离恰是差值的方差](43_graph_gaussian_field_resistance_and_markov_property.md)
44. [第四十四章　树上的高斯差值独立，环上则成为一个高斯桥](44_tree_gaussian_increments_and_cycle_bridge.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七、八章把加权生成树、有效电阻和图热核连成一条线。第九章由交叉电压判定生成树的边相关；第十章证明归一化扩散的谱隙与最窄割之间的上下界。

第十一章把归一化谱隙化为总变差混合与平稳读数平均的方差界；第十二章用吸收 Green 核解释访问次数、首次出界时间与 Dirichlet 谱控制。

第十三章用 Schur 补保留边界通量和两端电阻；第十四章解释相应的游走迹链，并从单段占据恢复真实的击中时间与平稳访问比例。

第十五章给出有限可逆图热流的熵耗散及两点锐常数；第十六章证明对数 Sobolev 与 Gross 超收缩等价，并计算乘积游走的最佳常数。

第十七章用乘法可逆化检验非可逆链的时间块收缩；第十八章比较相同对称耗散下的反对称环流与平稳渐近方差。

第二十一章以重叠块刷新的覆盖时间给出分离距离的强平稳尾式；第二十二章在生灭链构造前缀吸收对偶，将端点分离化成由谱决定的指数和。

第二十五章计算半无限热链的平方根导纳和正谱阶跃尾；第二十六章比较固定与绝热远端的长链响应、静态极限及扩散时间尺度。

第二十七章从 Poisson 跳跃及 Fourier 积分严格推导无限整格热核的统一局部极限；第二十八章用访问次数几何律判断复返，并推导质量 Green 值的维数依赖渐近。

第二十九章求单点热汇的秩一剩余量变换；第三十章用单调密度逆向结论，给出一维、二维剩余质量的不同长尾及常数。

第三十一章推广有限点集占据泛函的矩阵 Laplace 变换，推导暂留软容量的最小二次能量及相互作用；第三十二章分离复返 Green 矩阵公共发散量，由条件正定势差问题得到有限点集长尾的严格正主系数和一维双点例子。

第三十三章以独立目标排列及强 Markov 性建立 Matthews 覆盖时间上下界、调和数因素与电阻比较；第三十四章用删点核容斥求覆盖尾及 Green 矩阵前两阶矩，通过独立新增节点阶段精确计算完全图与环图的均值和方差。

第三十五章从有限不可约转移矩阵的常数投影精确推导基本矩阵、全部击中时间、Kemeny 随机目标恒等式和可用于周期链的 Abel 极限，并连接电阻与谱；第三十六章求懒惰链和随机坐标乘积链的精确谱尺度、唯一最佳混合比例，使用 Walsh 谱及二项式尾部和矩估计给出超立方体高维随机目标时间的首个渐近修正。

第三十七章用平稳加权条件投影构造可逆粗链，严格刻画精确合并与子空间不变性，给粗细能量及谱交错；第三十八章量化近似分块残量，证明有限时刻提升动力学误差、块均值二阶残量界以及粗细谱隙和耦合的整体谱隙证书。

第三十九章从支持受限的 Dirichlet 谱轮廓与截断平方质量证明热核下降时间及与全局谱隙的连接，计算完整图和离散圆环轮廓；第四十章用 Fourier 频率切分严格证明整数格 Nash 不等式和有限周期格局部版，得到热核平方平滑、有限体积平台和支持集谱能量界。

第四十一章证明有限图电阻度量与平方欧氏嵌入、割顶三角等号、严格条件负型及双中心化的图权重唯一重建；第四十二章由边空间投影给 Foster 恒等式和桥判据，并计算 Kirchhoff 指数、加权概率平均及总权重固定的精确谱下界。

第四十三章建立图中心化与锚定 Gaussian 法、差值电阻方差和 Dirichlet 条件独立性；第四十四章由边差投影证明树的独立增量、环的闭合 Gaussian 桥及累计差协方差。
