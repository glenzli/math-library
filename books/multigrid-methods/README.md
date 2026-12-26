# 多重网格方法

本书从具体例子进入多重网格方法，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [差分 Jacobi 迭代为何先消去高频误差](01_introduction_to_multigrid_methods.md)
2. [为什么还要把误差拿到粗网格上处理](02_two_grid_error.md)
3. [粗网格为什么能从能量里消掉一个正交分量](03_galerkin_semidefinite_projector.md)
4. [粗解也用迭代：V 循环和 W 循环](04_recursive_v_w_cycles_and_energy.md)
5. [网格越细，V 循环仍然快吗](05_uniform_v_cycle_for_1d_poisson.md)
6. [哪一段边更硬，延拓就该少在那一段改变](06_harmonic_interpolation_and_variable_conductances.md)
7. [粗格跟着边权变，收缩常数能否不变](07_contrast_independent_multigrid_on_chains.md)
8. [拿掉一批网格点后，原来不相邻的点怎样连起来](08_harmonic_elimination_on_grounded_graphs.md)
9. [粗矩阵省掉一些边，怎样知道收敛不会变慢太多](09_schur_preconditioning_and_coarse_edge_certificates.md)
10. [粗网格看不到、逐点平滑又不动的误差](10_anisotropic_smoothing_and_invisible_modes.md)
11. [只在一个方向变粗，能否得到统一的 V 循环](11_semicoarsening_and_uniform_block_vcycles.md)
12. [加性子空间校正的稳定分解与谱界](12_additive_subspace_correction_and_stable_decomposition.md)
13. [乘法子空间校正的收缩恒等式](13_multiplicative_subspace_correction_and_exact_contraction.md)
14. [几次平滑一起设计，为什么比反复用同一步更快](14_chebyshev_smoothing_and_certified_spectral_windows.md)
15. [低谱有一截不在粗空间，会给两网格留下多少误差](15_coarse_space_angles_and_polynomial_two_grid_certificates.md)
16. [粗网格把哪两条波纹看成同一条](16_periodic_poisson_alias_pairs_and_exact_coarse_symbols.md)
17. [周期两网格的一轮误差，为什么恰好剩九分之一](17_weighted_jacobi_two_grid_exact_factor_and_many_sweeps.md)
18. [调和帽函数的全层次能量正交](18_hierarchical_harmonic_hats_and_energy_orthogonality.md)
19. [加权链的格林矩阵、行列式与分层协方差](19_weighted_chain_green_kernel_and_hierarchical_covariances.md)
20. [图聚合加权近似与两网格收缩](20_graph_aggregation_weak_approximation_and_two_grid_convergence.md)
21. [谱聚合自适应特征方向与高对比度证书](21_adaptive_aggregate_eigenmodes_and_contrast_independent_bounds.md)
22. [平滑聚合基的局部性与逼近界](22_smoothed_aggregation_locality_and_approximation.md)
23. [Galerkin 粗矩阵的符号及预条件](23_signed_galerkin_coarse_edges_and_preconditioning.md)

24. [第二十四章　粗系统只含少量减能量边，能否用一个更小的矩阵核准全部稳定性](24_signed_coarse_low_rank_schur_and_inverse_corrections.md)
25. [第二十五章　粗系统的少数减项接近临界时，怎样避免每个方向都多花工作](25_signed_coarse_inverse_series_and_deflated_preconditioners.md)

26. [第二十六章　粗空间和检验空间不一样时，粗校正还是能量投影吗](26_petrov_galerkin_oblique_coarse_projection.md)
27. [第二十七章　斜粗校正额外放大能量时，怎样判断带平滑的两网格过程仍然收缩](27_oblique_two_grid_and_symmetric_error_certificates.md)

28. [第二十八章　每次随机选择一个子空间修正，怎样给出准确的一步平均能量](28_random_subspace_correction_conditional_energy_and_sharp_one_step.md)
29. [第二十九章　独立随机正交投影的长期平均能量怎样由二阶矩算子精确决定](29_random_projection_second_moment_operator_and_two_line_rate.md)

30. [第三十章　局部投影校正不按固定顺序时，贪心选择和有界覆盖窗口仍怎样保证收缩](30_greedy_projection_and_covering_window_contraction.md)
31. [第三十一章　相关的随机投影序列怎样仍然收敛，状态条件协方差又如何给出精确速率](31_markov_projection_schedules_and_conditional_covariance_rates.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章通过一维边权的串联关系得到调和粗化，第七章证明匹配边权时两网格与 V 循环的能量界不依赖正边权对比，并用直线插值构造对照。

第八章把调和消去从一维链推广到一般接地图；第九章用能量比较验证粗矩阵删边、块近似与延拓误差。第十章讨论矩形各向异性网格的松弛盲点与整行改进；第十一章证明半粗化及块松弛 V 循环的统一收缩。

第十二章把加性校正的逆能量写成最小稳定分解；第十三章借三角因子精确求出顺序乘法校正的收缩量。

第十四章用连续谱窗上的切比雪夫极小极大多项式设计平滑；第十五章叠合低谱粗空间角给对称两网格及预条件谱证书。

第十八章在累积阻力坐标上构造所有层的正交调和帽函数，得到精确能量截断误差；第十九章从层次基推出逆矩阵、行列式和格林核，再解释高斯二次型中的独立偏差与节点协方差。

第二十章用块内加权路径常数证明粗空间逼近性和对称两网格收缩；第二十一章用局部广义特征方向建立不依赖权重对比度的收缩及预条件证书。

第二十四章由减项边的低秩小 Schur 矩阵建立带符号粗能量的惯性、临界零空间和精确逆修正，附残差正定性证书；第二十五章引入截断逆、预条件谱和残差能量包围，并证明对少数近临界方向作低秩精确补偿即可按其余谱控制收缩。

第二十六章以试探与检验子空间交叉奇异值刻画 Petrov–Galerkin 粗系统的可解性、斜投影准最优常数及数据误差，分离额外能量；第二十七章将斜粗校正与平滑后的误差方向结合，给精确收缩谱判据、伴随对称过程的正定预条件证书与最坏界锐性。

第二十八章证明独立随机正交子空间校正的条件能量恒等式、锐一步平均平方能量、全步与几乎处处收敛，并区分均值与均方；第二十九章建立对称矩阵二阶矩算子的精确长期谱率、半正定最大特征矩阵及非正交两直线的显式收敛因子。

第三十章由投影能量下降和加性谱下界建立近似贪心选择的确定性收缩，并由首次访问时刻给任意覆盖窗口的统一收敛；第三十一章用给定历史的覆盖概率控制相关访问的均方和几乎处处收敛，构造有限 Markov 选择的状态条件协方差递推，以及两条直线在对称、非对称切换下的精确长期因子。
