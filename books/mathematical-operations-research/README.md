# 运筹学的数学基础

由两种课堂活动的资源分配例子入手，需要线性代数、线性不等式和凸性。

当前版本为扩写中的阶段稿。

## 正文

1. [线性规划的可行域与对偶界](01_linear_programs_and_feasible_polyhedra.md)
2. [顶点、活跃约束与线性目标](02_vertices_and_active_constraints.md)
3. [线性规划对偶与互补松弛](03_linear_programming_duality_small_dimensions.md)
4. [单纯形法怎样换一列继续走](04_feasible_bases_and_simplex_pivots.md)
5. [没有起点时，先消掉人为缺口](05_two_phase_simplex_and_certificates.md)
6. [改变右端以后，最优价格还能用多久](06_parametric_values_and_shadow_prices.md)
7. [有界整数模型的分支与取整割](07_bounded_integer_models_branching_and_cuts.md)
8. [从局部方案生成列](08_dantzig_wolfe_and_column_generation.md)
9. [局部响应怎样生成两类约束](09_benders_feasibility_and_optimality_cuts.md)
10. [把共享约束定价，得到的是哪一个上界](10_lagrangian_relaxation_and_convexified_menus.md)
11. [调价格时，怎样恢复原问题的方案](11_dual_prices_and_averaged_primal_recovery.md)
12. [把每个误差都算进去，还是只防最坏的几项](12_robust_linear_constraints_and_budgeted_uncertainty.md)
13. [有场景概率以后，怎样控制最坏一段尾巴](13_finite_scenario_cvar_and_recourse.md)
14. [确定性批量、零库存订货与区间动态规划](14_deterministic_lot_sizing_and_inventory_intervals.md)
15. [随机需求的临界分位数与有限期基库存策略](15_newsvendor_quantiles_and_base_stock_policies.md)
16. [每订一次都要付固定费，为什么只差一点不值得立刻补货](16_fixed_order_fees_and_k_convex_thresholds.md)
17. [明天的订货费也算进去，为什么今天仍然有两道库存线](17_finite_horizon_stochastic_sS_inventory_policies.md)
18. [把相邻两件工作换一换，哪些单机排序真的最优](18_single_machine_smith_ratios_and_due_date_exchange.md)
19. [同一段时间到底塞得下多少工作：可抢占截止期的过载证书](19_preemptive_edf_and_overloaded_interval_certificates.md)
20. [补货和库位都有上限时，什么时候真的会断货](20_capacitated_inventory_interval_feasibility.md)
21. [每次下单有固定费，库存递推怎样少做一整层枚举](21_fixed_setup_inventory_and_sliding_window_dp.md)
22. [两机流水、关键前缀与 Johnson 排序](22_two_machine_flow_shop_and_johnson_exchange.md)
23. [三机流水、对角化条件与最优间隙证书](23_three_machine_flow_shop_diagonal_reduction_and_gap.md)
24. [相同并行机的列表贪心与 LPT 近似界](24_identical_parallel_machine_list_scheduling_and_sharp_bound.md)
25. [双机划分的精确子集和递推与舍入近似](25_two_machine_partition_dynamic_programming_and_rounding.md)
26. [工期会波动时，平均关键路径还会低估什么](26_random_precedence_projects_and_expected_critical_paths.md)
27. [指数工期的依赖项目，能否只用已完成任务来算剩余时间](27_exponential_job_networks_and_completion_state_recursion.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与优化和变分、组合数学、概率统计及博弈论互补。

第六章在第三章强对偶的基础上分析值函数与价格切换，第七章处理有界整数模型的分支定界及取整割。后续可并读《网络流优化》，再考察排队与随机决策、多目标优化。

第八章用资源价格生成块线性规划的候选列，第九章分别用可行性与成本证据生成主问题的约束行。第十章证明耦合资源的拉格朗日价格精确界定哪一个凸化问题；第十一章从超额量更新价格，并用平均与可行混合恢复凸化原问题的近似方案。

第十六章以有向 K 凸性证明一次固定费订货阈值；第十七章保持这一结构并回溯有限期随机库存策略。

第十八章用相邻交换证明单机加权完工与最大延误的两条不同排序；第十九章证明可抢占 EDF 的精确区间过载判据并给出流量见证。

第二十章用连续日段给出带容量库存的可行性证书；第二十一章把固定开单费保留在整数递推里，并用滑动窗口合并重复比较。

第二十二章用关键前缀和相邻交换证明两道工序的 Johnson 排序；第二十三章用两处分界写出三道工序的最长链，给出可退化为两机排序的条件与间隙证书。

第二十四章从最后完工工作和大小件交换证明相同并行机列表贪心锐界及 LPT 近似界；第二十五章用子集和可达表给双机最优证书，缩放舍入后得到有相对误差保证的完全多项式近似。

第二十六章从依赖图的实际最长路径区分平均工期与平均关键路径，并核对共享任务的截止风险；第二十七章用指数剩余时间将任意依赖图化为已完成集合上的精确递推。
