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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七、八章把加权生成树、有效电阻和图热核连成一条线。第九章由交叉电压判定生成树的边相关；第十章证明归一化扩散的谱隙与最窄割之间的上下界。

第十一章把归一化谱隙化为总变差混合与平稳读数平均的方差界；第十二章用吸收 Green 核解释访问次数、首次出界时间与 Dirichlet 谱控制。

第十三章用 Schur 补保留边界通量和两端电阻；第十四章解释相应的游走迹链，并从单段占据恢复真实的击中时间与平稳访问比例。

第十五章给出有限可逆图热流的熵耗散及两点锐常数；第十六章证明对数 Sobolev 与 Gross 超收缩等价，并计算乘积游走的最佳常数。

第十七章用乘法可逆化检验非可逆链的时间块收缩；第十八章比较相同对称耗散下的反对称环流与平稳渐近方差。
