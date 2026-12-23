# 网络流优化

本书从具体例子进入网络流优化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [从有向搬运路线读出最大流与最小割](01_introduction_to_network_flow_optimization.md)
2. [带下界的环流何时可行](02_lower_bound_circulation.md)
3. [运量已经合格，费用还能不能下降](03_min_cost_flows_and_residual_optimality.md)
4. [逐次最短路与最便宜的指派](04_successive_shortest_paths_and_assignment.md)
5. [最短增广与分层阻塞流](05_shortest_augmentations_and_blocking_flows.md)
6. [全幺模与流多面体的整数顶点](06_total_unimodularity_and_flow_vertices.md)
7. [容量缩放：一轮还差多少，由残量割告诉我们](07_capacity_scaling_and_residual_cuts.md)
8. [从生成树读出网络单纯形的一步](08_tree_bases_and_network_simplex_pivots.md)
9. [怎样读出全部最小割](09_all_minimum_cuts_and_residual_order.md)
10. [资源改变时，最小割怎样换边](10_parametric_cuts_and_nested_breakpoints.md)
11. [左边为什么一定有人落空：二部匹配的缺额与覆盖](11_bipartite_matching_hall_and_konig_witnesses.md)
12. [把偏序拆成最少的链：用左右副本做匹配](12_poset_chain_decompositions_by_matching.md)
13. [运输线路也有限时，怎样算准一组需求的缺口](13_capacitated_hall_deficits_and_transportation.md)
14. [非二部图的分数匹配，为什么总剩下一串半边](14_fractional_matching_vertices_and_odd_cycle_rounding.md)
15. [删去一些顶点，就能看见一般图的配对缺口](15_tutte_odd_components_and_maximum_matching_deficiency.md)
16. [把奇割补进去，分数匹配就能拆成真匹配](16_odd_cut_perfect_matching_and_matching_polytopes.md)
17. [极大缺额集、因子临界分量与最大匹配计数](17_maximal_barriers_and_factor_critical_components.md)
18. [从分量交错路得到 Gallai–Edmonds 规范分解](18_gallai_edmonds_from_alternating_component_paths.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三、四章从费用最优性切入，先用负圈和顶点势检验，再用最短路增广构造解。第五章回到不计费用的最大流，比较广搜增广与分层算法；第六章由自由弧森林和全幺模解释整数性。第七章给出整数最大流的容量缩放界；第八章用树基与换基步骤解释网络单纯形，区分正步、换界与退化。

第九章从残量图读出全部最小割；第十章在单调容量参数下，把嵌套源侧及最优值折点连起来。

第十一章从最小割读出二部匹配的 Hall 缺额及最小覆盖，第十二章用偏序的两份副本构造最少链与最大反链。
