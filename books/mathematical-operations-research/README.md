# 运筹学的数学基础

由两种课堂活动的资源分配入手，练习把一份计划写成数学模型，再用对偶价、不可行证书、整数下界和可行方案核对结果。库存、调度、设施选址和线路规划分别展示这些方法在何处有效。

第一至十一章用到矩阵秩、线性方程组和凸组合，可查[《线性代数》](https://github.com/glenzli/math-library/blob/main/books/linear-algebra/README.md)及[《优化与变分方法》的凸性一章](https://github.com/glenzli/math-library/blob/main/books/optimization-and-variational-methods/01_convexity_and_minimization.md)。随机需求与随机工期用到有限分布、条件期望和指数分布，可查[《概率论与数理统计》](https://github.com/glenzli/math-library/blob/main/books/probability-and-statistics/README.md)。项目依赖与线路模型需要路径、圈和树，可先读[《组合数学与图论》的图与树一章](https://github.com/glenzli/math-library/blob/main/books/combinatorics-and-graph-theory/02_graphs_and_trees.md)。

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
28. [先决定开哪些站，再决定货怎么送](28_facility_location_capacity_and_covering_cuts.md)
29. [每站都有来路和去路，为什么巡回还会断开](29_route_planning_assignment_relaxation_and_metric_tours.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

每条应用线都可以从相应的模型读起。要串联原问题、松弛与证书，先读第一至十一章，再选一条应用线复做例题。

第六章在第三章强对偶的基础上分析值函数与价格切换，第七章处理有界整数模型的分支定界及取整割。《网络流优化》可在这之后并读，分别从[最大流与最小割](https://github.com/glenzli/math-library/blob/main/books/network-flow-optimization/01_introduction_to_network_flow_optimization.md)、[最短增广与指派](https://github.com/glenzli/math-library/blob/main/books/network-flow-optimization/04_successive_shortest_paths_and_assignment.md)和[流整数性](https://github.com/glenzli/math-library/blob/main/books/network-flow-optimization/06_total_unimodularity_and_flow_vertices.md)进入。

第八章用资源价格生成块线性规划的候选列，第九章分别用可行性与成本证据生成主问题的约束行。第十章证明耦合资源的拉格朗日价格精确界定哪一个凸化问题；第十一章从超额量更新价格，并用平均与可行混合恢复凸化原问题的近似方案。

第十二章按不确定集合计算稳健约束，第十三章在给定场景概率时处理尾部风险、完美信息价值和均值方案的实际评价。逐期观测后才决策的问题，可接读[《稳健优化》的情景树](https://github.com/glenzli/math-library/blob/main/books/robust-optimization/07_scenario_trees_and_nonanticipative_recursion.md)及[《随机控制》](https://github.com/glenzli/math-library/blob/main/books/stochastic-control/README.md)。长期需求与处理时间引出的等待和拥堵，见[《排队论》](https://github.com/glenzli/math-library/blob/main/books/queueing-theory/README.md)。多个目标间的取舍，见[《多目标优化》](https://github.com/glenzli/math-library/blob/main/books/multiobjective-optimization/README.md)。

第十六章以有向 K 凸性证明一次固定费订货阈值；第十七章保持这一结构并回溯有限期随机库存策略。

第十八章用相邻交换证明单机加权完工与最大延误的两条不同排序；第十九章证明可抢占 EDF 的精确区间过载判据并给出流量见证。

第二十章用连续日段给出带容量库存的可行性证书；第二十一章把固定开单费保留在整数递推里，并用滑动窗口合并重复比较。

第二十二章用关键前缀和相邻交换证明两道工序的 Johnson 排序；第二十三章用两处分界写出三道工序的最长链，给出可退化为两机排序的条件与间隙证书。

第二十四章从最后完工工作和大小件交换证明相同并行机列表贪心锐界及 LPT 近似界；第二十五章用子集和可达表给双机最优证书，缩放舍入后得到有相对误差保证的完全多项式近似。

第二十六章从依赖图的实际最长路径区分平均工期与平均关键路径，并核对共享任务的截止风险；第二十七章用指数剩余时间将任意依赖图化为已完成集合上的精确递推。

第二十八章把[第九章](09_benders_feasibility_and_optimality_cuts.md)的两类证书用于设施选址，分别用客户子集检验供货能力、用价格检验配送成本。第二十九章从指派下界建立巡回的连通性约束，再用生成树构造可走的路线，并把[第八章](08_dantzig_wolfe_and_column_generation.md)的列生成接到多车路线选择。

## 有限容量收益管理

30. [今天卖出一席，会放弃哪一种明天](30_finite_capacity_booking_thresholds.md)
31. [先报一个价，再看还有没有人买](31_finite_horizon_posted_pricing.md)
32. [按预测容量定价，实际可以赚到多少](32_network_revenue_linear_bounds.md)

这三章从单席请求的接受门槛进入先报价再成交的模型，最后用多场次容量和随机需求构造网络收益上界。可结合第三章的对偶、第六章的影子价格和第十三章的事后信息价值阅读。

## 分式规划

33. [把每单位处理时间的产出变成线性目标](33_linear_fractional_homogenization.md)
34. [用产出减去标价后的时间，逐步找到最佳比值](34_fractional_value_roots_and_dinkelbach.md)

这两章从正分母下的线性分式模型出发。第三十三章用齐次变换和反解区分有限方案与无界射线上的极限。第三十四章对参数差值求零点，通过内层最优值验证误差，在线性多面体上用有限顶点证明终止。

## 混合整数建模

35. [设备切换状态以后，哪些界要一起变](35_indicator_constraints_and_binary_products.md)

第三十五章接回第七章的混合整数松弛，计算单条指示约束的最小有效常数，证明二元开关与有界连续量乘积的凸包，并核对两个分别精确的松弛在共同容量下的间隙。

## 数据包络分析

36. [同样的产出，投入能按同一比例减到多少](36_input_oriented_data_envelopment_analysis.md)

第三十六章从有限观测构造规模报酬可变的自由处置包络，求投入导向效率及其乘子证书，并用投入和产出松弛检验 Pareto 有效性。
