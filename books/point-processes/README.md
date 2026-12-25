# 点过程

本书从具体例子进入点过程，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [泊松计数的独立标记和拆分](01_introduction_to_point_processes.md)
2. [平面上的随机点为什么没有典型邻居距离](02_poisson_spatial_counting.md)
3. [随机点上的函数和为何有可算的波动](03_campbell_integral_variance.md)
4. [保留每个点的机会不同，留下的还是泊松过程吗](04_spatial_point_process_thinning.md)
5. [泊松叠加与标记](05_poisson_superposition_marking.md)
6. [泊松过程的 Laplace 泛函与随机和](06_poisson_laplace_functional_and_integrals.md)
7. [从过程点看点图：Mecke 公式与 Palm 律](07_mecke_identity_and_palm_laws.md)
8. [先抽一层强度，再抽一张点图](08_cox_processes_random_intensity.md)
9. [点成群出现时，怎样认出同一簇](09_poisson_cluster_pairs.md)
10. [哪些点越像，越少同时被留下](10_finite_determinantal_point_processes.md)
11. [硬核点图：贴得太近不行，稍远却更常见](11_matern_hard_core_priority_thinning.md)
12. [按预计到达率走钟，等候时间还能比较吗](12_conditional_clock_and_time_rescaling.md)
13. [每个到达都可能带来新一串到达](13_subcritical_hawkes_clusters.md)
14. [一串跟随的到达怎样改写波动频谱](14_hawkes_covariance_spectrum.md)
15. [读数窗口拉长后，计数还能按平方根计算吗](15_hawkes_count_fluctuations.md)
16. [把随机斑块叠起来，空白和覆盖如何分布](16_poisson_boolean_coverage_and_contact.md)
17. [地图越大，测到的覆盖率能精确到多少](17_boolean_covered_volume_fluctuations.md)
18. [有限 DPP 的包含、排除与混合条件核](18_finite_dpp_conditioning_and_schur_complements.md)
19. [投影 DPP 的逐点抽样与一般核的谱混合](19_projection_dpp_sampling_and_spectral_mixture.md)

20. [反复稀释再补点，怎样从加一个点的影响读出方差](20_poisson_thinning_semigroup_and_poincare.md)
21. [同一张泊松点图，哪些波动会比另一些忘得更快](21_poisson_chaos_and_add_one_energy.md)
22. [原有点会排斥新点，怎样写出加点强度](22_finite_gibbs_papangelou_and_gnz_identity.md)
23. [不算整张点图的归一常数，也能估局部排斥](23_point_process_pseudolikelihood_and_dummy_score.md)
24. [强制插入一条短边，会在原点图上多添几条](24_poisson_close_pair_insertion_and_stein_bound.md)
25. [很多距离共享端点，为何最短的几对仍像泊松到达](25_shortest_distances_and_poisson_order_limits.md)
26. [用添加与删除动态保持 Gibbs 点图](26_spatial_gibbs_birth_death_reversibility.md)
27. [共享同一批提议，点图差异何时会消失](27_common_proposal_disagreement_contraction.md)
28. [旧脉冲有时促进、有时抑制，怎样构造一个不会乱长的点过程](28_signed_nonlinear_hawkes_and_shared_poisson_clock.md)
29. [一段旧记录留下的影响，会不会很久以后再带来新的不同](29_nonlinear_hawkes_memory_resolvent_and_future_coupling.md)
30. [只存每段的事件数，究竟丢掉哪些统计信息](30_poisson_event_likelihood_and_binning_information.md)
31. [计数格应该在哪里切得更密](31_poisson_high_resolution_optimal_time_bins.md)
32. [点的位置各自随机移动，两张泊松点图之间还剩什么联系](32_joint_displaced_poisson_marginals_and_cross_covariance.md)
33. [许多独立扩散粒子怎样保持泊松平衡并忘掉局部波动](33_stationary_poisson_diffusion_and_fourier_correlations.md)
34. [Poisson–Voronoi 典型胞的体积矩](34_poisson_voronoi_palm_cell_volume_moments.md)
35. [Poisson–Voronoi 零胞与体积偏倚](35_poisson_voronoi_zero_cell_and_length_bias.md)
36. [第三十六章　距离越近影响越大，泊松场的总影响会不会发散](36_singular_poisson_potentials_and_stable_laws.md)
37. [第三十七章　总读数偶尔特别大，是一个点造成的还是许多点一起造成的](37_poisson_potential_one_big_jump_and_cutoff_limits.md)
38. [第三十八章　总点数相同，为什么这一排点在长窗口里更均匀](38_cyclic_fourier_projection_and_log_window_variance.md)
39. [第三十九章　一个窗口接近正态，两个相邻窗口可不可以分开看](39_determinantal_window_gaussian_fluctuations_and_adjacent_counts.md)
40. [第四十章　按质量抽走一个伽马原子，剩下的会怎样](40_gamma_poisson_atoms_and_size_biased_deletion.md)
41. [第四十一章　稳定原子依次被抽走，为什么每次删除都改变参数](41_stable_poisson_atoms_tilted_deletion_and_partition_growth.md)
42. [第四十二章　极大的粒子偶尔出现，还能按体积开平方吗](42_unbounded_boolean_grains_second_moment_and_clt.md)
43. [第四十三章　大粒子很少，为什么却支配覆盖率的方差](43_pareto_boolean_long_range_covariance_and_window_variance.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章从随机强度解释过离散与窗口依赖，第九章把泊松簇的同簇点对从普通强度中分离出来，比较何时得到 Cox 过程。接下来可用相同的一阶、二阶观察尺度研究有排斥的点图。

第十章在有限候选集用行列式构造负点对关联，区分子集权重、包含概率与点数分布。第十一章用标记泊松过程构造 Matérn II 型硬核点图，算出禁止近邻但在更远一圈增强点对的规律。

第十二章用条件速率重标等待时间，说明永久等待和标记的处理，并证明事件历史下的等待危险率与可预测补偿等价。泊松候选的补偿公式用于第十三章的亲子时钟和第二十八章的历史依赖抽稀。《随机微积分》第十六章用同类公式构造平方可积的补偿泊松积分。第十三章用亚临界泊松簇构造平稳线性自激过程，区分背景、直接后继和整簇强度，并计算指数核的启动过程。第十四章通过整簇复振幅推导平稳协方差谱，第十五章用窗口交叠得到长窗方差、正态波动与多个窗口的联合极限。

第十六章用标记泊松点过程处理随机集合覆盖，计算空隙、两点协方差与接触距离；第十七章用窗口重叠和有限程独立推导覆盖率方差与中心极限，并区分平均覆盖和形状相关性。

第二十章用可逆的泊松稀释补点半群和 Mecke 对称能量式证明 Poincaré 界；第二十一章在有限强度下以指数生成函数构造全部正交混沌，计算半群衰减及添点能量的阶数权重。

第二十二章以 Poisson 参考构造有限斥性 Gibbs 点图，用加点相容性和 GNZ 公式控制阶乘矩。第二十三章从同一等式推出伪似然与独立虚拟点得分的无偏性、凹性和密集虚拟点的条件均方极限。

第二十四章通过二阶 Mecke 强制插入一条短边，计算精确方差并给出有限窗的 Poisson 总变差误差。第二十五章用匹配与重叠图分类推导多距离窗的 Poisson 过程极限与最短距离次序，继而区分真实边界和固定点数的影响。

第二十六、二十七章把有限窗口的 Gibbs 点图接到时间演化：由加删点等式证明空间过程可逆，再用公共提议与共同寿命估计差异数、混合速度和稳定平均。

第二十八章用公共泊松候选构造允许有符号记忆的非线性 Hawkes 过程并证明有限强度平稳唯一。第二十九章由差异卷积和加权矩定量比较整段未来时间表，区别瞬时记忆和多次传播。

第三十章比较 Poisson 精确到达时刻和分格计数的似然、充分性与信息损失，分开计数和位置相对熵。第三十一章由格内得分变化推导高分辨率二次总损失与立方根格点规则，并在正权重情形证明任意划分的渐近最优性。

第三十二章从配对标记泊松测度推导随机位移的边缘强度、跨图协方差和共享计数条件分布。第三十三章在保守独立扩散的泊松平衡下建立半群两时协方差、Fourier 模衰减和时间平均方差，区分随机总粒子数与局部空间波动。

第三十四章由 Palm 加点及空球并集精确积分典型 Voronoi 胞体积矩、强度缩放与无维数依赖指数尾。第三十五章以 Mecke 公式建立零胞体积偏倚、胞内位置联合分布和一维 Gamma 长度及独立均匀相位。

第三十六章把幂核贡献映到大小轴，证明几乎必然有限、平均发散及精确正稳定律。第三十七章证明极端大读数由一份贡献主导，并以截平区泊松点数划分稳定、正截平与高密度正态极限。

第三十八章以有限 Fourier 投影构造圆周点过程，把计数方差变成穿越窗口边界的核能量并证明对数首项；第三十九章用窗口谱得到单窗正态波动，再计算两个相邻窗口的主要负相关。

第四十章以 Mecke 公式推导归一化伽马点图的质量偏置删点、独立断棒与标签分割；第四十一章用总量负幂倾斜建立稳定原子的删点闭合，并得到不同的块增长规律。

第四十二章识别无界布尔球的二阶体积矩阈值，以独立标记截断证明覆盖的中心极限定理。第四十三章精算 Pareto 长程重叠，并区分非可积、临界对数及通常体积方差的三种尺度。
