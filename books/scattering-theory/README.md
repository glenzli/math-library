# 散射理论

先处理一个可完全计算的例子，再建立散射理论的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [一维界面的反射与透射](01_scattering_theory_foundations.md)
2. [把整个势区压进一张转移矩阵](02_stationary_scattering_and_transfer_matrices.md)
3. [势区压成一点之后还留下什么](03_delta_interaction_and_bound_states.md)
4. [两边同时入射时，为什么只剩两个相移](04_parity_channels_and_phase_shifts.md)
5. [波数变到零，什么样的势还能让波透过](05_zero_energy_threshold_and_resonance.md)
6. [波包走远之后，怎样比较自由演化与真实演化](06_wave_packets_and_cook_wave_operators.md)
7. [波数大时，第一笔反射和剩下的误差各有多大](07_outgoing_resolvent_and_born_remainders.md)
8. [两端的外行解何时拼成束缚态](08_jost_wronskian_and_bound_state_poles.md)
9. [出射波的流量怎样读出连续谱密度](09_resolvent_boundary_values_and_spectral_density.md)
10. [势阱明明不为零，为什么可以完全没有反射](10_darboux_factorization_and_one_reflectionless_well.md)
11. [能否每次添一个束缚态，仍让正能量全部透过](11_reflectionless_pt_hierarchy_and_threshold_states.md)
12. [沿着散射相位走，怎样数出束缚态](12_dirichlet_jost_phase_and_levinson_count.md)
13. [偶通道如何修正阈值，整条线又怎样合账](13_neumann_phase_and_full_line_levinson.md)
14. [反射相位随能量转得快，波包的时间读数会差多少](14_reflection_phase_and_wavepacket_time_centroids.md)
15. [延迟是负的，是否意味着波在势区待了负时间](15_halfline_dwell_time_and_wronskian_bounds.md)
16. [有限周期段的转移矩阵与精确透射](16_finite_periodic_cells_and_exact_transmission.md)
17. [周期点晶格的 Bloch 波、带边与带隙](17_periodic_point_comb_and_bloch_band_edges.md)
18. [周期点作用的自伴算子、Bloch 截断与谱隙 Green 核](18_periodic_point_operator_selfadjoint_spectrum_and_green_gaps.md)
19. [周期点晶格的单调谱带与积分态密度](19_periodic_point_bands_monotone_dispersion_and_integrated_density.md)
20. [周期链只改一个点，为什么会多出一个局域振型](20_lattice_green_function_and_single_defect_bound_state.md)
21. [两个缺陷靠得太近时，为什么可能只剩一个束缚态](21_two_lattice_defects_parity_threshold_and_splitting.md)
22. [主链没有断，为什么接上一个旁支就能让透射归零](22_side_coupled_impurity_and_fano_transmission_zero.md)
23. [两个旁支之间为什么反而能全通过，暗态又藏在哪里](23_multi_mode_side_graph_dark_states_and_perfect_transmission.md)
24. [每个格点只散射一点，为什么一条随机链会几乎不透射](24_random_lattice_transfer_growth_and_exponential_transmission.md)
25. [只把无序格点两两绑在一起，为什么会出现一个全透射的能量](25_random_dimer_resonance_and_exact_finite_transparency.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第四章把对称一维势分成奇偶相移通道，第五章用端点矩阵直接判断零能量附近是否有阈值共振，并辨认它与平方可积束缚态的差别。第六章从自由波包在势区的衰减构造入射和出射波算子；第七章回到定态，用出射积分方程算高波数反射、透射的首阶与余项。第八章用 Jost 解的 Wronskian 表示束缚极点与预解核，第九章从正能量边界值和出射流量推导连续谱密度。波算子渐近完备性及两种表示的完整对应仍留待后续。

第十四章从探头时间质心提取反射相位导数；第十五章以波数 Wronskian 区分停留量、自由参照与端点干涉。

第十六章用同一胞元的转移矩阵幂区分有限周期段的共振、指数衰减和带边行为；第十七章求排斥点晶格的允许带、带隙及它们与有限透射的关系。

第二十章改用离散链，先从自由 Green 核求单缺陷束缚态；第二十一章把两个缺陷分解为同相和反相通道，求反相门槛和远距离的能量分裂。

第二十二章算出离散主链在旁支共振处的全反射和弱耦合凹口尺度；第二十三章用投影谱分解刻画完全透明点与带内暗态，并区分合并极点的透射极限。

第二十四章把有限格点链的透射与转移矩阵范数相联，并用独立二值无序核对正 Lyapunov 指数；第二十五章用完整二聚单元的精确共振区分全透射、有界、幂次衰减和指数衰减。
