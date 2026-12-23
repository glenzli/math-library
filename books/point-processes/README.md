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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章从随机强度解释过离散与窗口依赖，第九章把泊松簇的同簇点对从普通强度中分离出来，比较何时得到 Cox 过程。接下来可用相同的一阶、二阶观察尺度研究有排斥的点图。

第十章在有限候选集用行列式构造负点对关联，区分子集权重、包含概率与点数分布。第十一章用标记泊松过程构造 Matérn II 型硬核点图，算出禁止近邻但在更远一圈增强点对的规律。

第十二章用条件速率重标等待时间，说明永久等待和标记的处理。第十三章用亚临界泊松簇构造平稳线性自激过程，区分背景、直接后继和整簇强度，并计算指数核的启动过程。第十四章通过整簇复振幅推导平稳协方差谱，第十五章用窗口交叠得到长窗方差、正态波动与多个窗口的联合极限。

第十六章用标记泊松点过程处理随机集合覆盖，计算空隙、两点协方差与接触距离；第十七章用窗口重叠和有限程独立推导覆盖率方差与中心极限，并区分平均覆盖和形状相关性。

第二十章用可逆的泊松稀释补点半群和 Mecke 对称能量式证明 Poincaré 界；第二十一章在有限强度下以指数生成函数构造全部正交混沌，计算半群衰减及添点能量的阶数权重。

第二十二章以 Poisson 参考构造有限斥性 Gibbs 点图，用加点相容性和 GNZ 公式控制阶乘矩。第二十三章从同一等式推出伪似然与独立虚拟点得分的无偏性、凹性和密集虚拟点的条件均方极限。
