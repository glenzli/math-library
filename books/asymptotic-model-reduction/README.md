# 渐近模型降阶

本书从具体例子进入渐近模型降阶，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [小参数前的导数能直接删掉吗](01_introduction_to_asymptotic_model_reduction.md)
2. [内层和外层近似怎样在同一方程接合](02_matched_layer_model.md)
3. [周期振荡什么时候能用平均效应代替](03_averaging_periodic_forcing.md)
4. [快变量在追慢变量，慢变量也会被它推走](04_coupled_fast_relaxation.md)
5. [给慢图加一阶补偿，能省下一阶误差吗](05_first_order_slow_graph_correction.md)
6. [快变化不止一个方向，怎样保证它们都跟得上](06_vector_fast_relaxation_and_lyapunov_metrics.md)
7. [初始层怎样挪动慢运动的起点](07_initial_layer_shift_and_composite_error.md)
8. [折叠分支：慢跟踪何时失去统一尺度](08_fold_branches_and_critical_tracking.md)
9. [动态折叠：平衡消失之后还要等多久](09_dynamic_fold_riccati_delay.md)
10. [振荡已开始增长，为什么还要很久才看得到](10_delayed_hopf_and_entry_exit_balance.md)
11. [半径开始长大后，怎样接上新的振荡分支](11_delayed_hopf_cubic_saturation_and_matching.md)
12. [快速切换的状态，能不能换成一条平均方程](12_fast_markov_switching_and_averaged_dynamics.md)
13. [平均方程忽略的波动，怎样传到慢轨迹](13_markov_averaging_fluctuations_and_affine_response.md)
14. [快链加性驱动的路径中心极限定理](14_fast_markov_additive_functional_path_limits.md)
15. [非线性平均轨道及其加性涨落过程](15_nonlinear_additive_averaging_and_fluctuation_process.md)
16. [平均为零的周期驱动，也可能在很久以后把状态推走](16_zero_mean_periodic_drives_and_second_order_averaging.md)
17. [闭合驱动围出的面积，如何变成 Lie 括号漂移](17_signed_areas_lie_brackets_and_stroboscopic_cancellation.md)
18. [有限时间出发，与在固定阈值离开，分别改动多少延迟](18_dynamic_fold_finite_entry_and_threshold_asymptotics.md)
19. [扫过折叠时，哪些小余项不会挪走首项延迟](19_fold_delay_under_small_nonautonomous_remainders.md)
20. [同宿分离有多少，先沿旧轨道记一笔能量账](20_homoclinic_splitting_and_melnikov_first_variation.md)
21. [Duffing 分界线上，阻尼和周期推力哪一项占上风](21_duffing_separatrix_integrals_and_transverse_homoclinic.md)
22. [单摆周期的小振幅展开与分界对数渐近](22_pendulum_period_small_amplitude_and_separatrix_asymptotics.md)
23. [慢变谐振子的作用量与长时间相位近似](23_slow_harmonic_oscillator_action_and_uniform_phase_approximation.md)
24. [非线性振子的作用量，怎样同时读出周期和参数响应](24_nonlinear_action_period_and_parameter_derivatives.md)
25. [把非线性势阱慢慢改形，什么量能在许多个周期内保持](25_adiabatic_invariance_in_slowly_varying_single_wells.md)
26. [第二十六章　扫过一个窄能隙，原来的两态振幅会留下多少](26_two_level_avoided_crossing_and_weber_scattering.md)
27. [第二十七章　扫过能隙再扫回来，为什么两个概率不能直接相乘](27_coherent_double_pass_phase_and_finite_window_bounds.md)

28. [第二十八章　如果一簇特征空间始终有统一谱隙，缓慢演化的误差怎样由交换子严格控制](28_uniform_gap_adiabatic_transport_and_commutator_bound.md)
29. [第二十九章　特征空间转一圈回到原处，为什么里面的向量却可能没有回到原相位](29_projection_parallel_transport_and_geometric_holonomy.md)

30. [第三十章　移动特征空间的局部曲率怎样决定微小闭环的返回矩阵](30_projection_connection_curvature_and_rectangle_transport.md)
31. [第三十一章　球面上的复直线为什么可能不能用一个全局单位向量描述](31_line_projection_sphere_chern_integer_and_nontriviality.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用共同正定度量给出多维快变量的跟踪界；第七章把初始层的推动量写进修正慢初值。

第八章在静态折叠找出恢复率与临界尺度，第九章由 Riccati 方程刻画动态离开延迟。后续可研究含高阶项的通用折叠、匹配误差和多快变量的临界情形。

第十章用积分区分稳定性换号与可见振荡的出现；第十一章以三次饱和模型连接延迟区、窄过渡和有限半径。

第二十四章在非线性单阱中由作用量读出周期与势参数响应；第二十五章构造冻结轨道修正，证明慢变阱中的长时间绝热不变量界。

第二十六章由 Weber 联结完整求两态线性避免交叉的复散射振幅；第二十七章计算反向双通过的相干干涉、随机相位及有限窗误差。

第二十八章在有限维统一谱隙及单一可简并特征值簇下构造投影交换子输运与严格 O(ε) 误差界；第二十九章从内禀平行条件推导标架连接与规范变化，计算闭环秩一几何相位并说明多秩返回矩阵。

第三十章从抽象正交投影束的局部标架建立曲率的投影表示和规范协变，严格给出微小正方形返回矩阵的二阶展开；第三十一章在球面秩一复投影束中由相位绕数证明曲率积分整数、全局标架障碍与变形不变量，并计算具体球面投影的非零整数。
