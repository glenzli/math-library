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

[习题解答](SOLUTIONS.md)

## 继续阅读

与优化和变分、组合数学、概率统计及博弈论互补。

第六章在第三章强对偶的基础上分析值函数与价格切换，第七章处理有界整数模型的分支定界及取整割。后续可并读《网络流优化》，再考察排队与随机决策、多目标优化。

第八章用资源价格生成块线性规划的候选列，第九章分别用可行性与成本证据生成主问题的约束行。第十章证明耦合资源的拉格朗日价格精确界定哪一个凸化问题；第十一章从超额量更新价格，并用平均与可行混合恢复凸化原问题的近似方案。
