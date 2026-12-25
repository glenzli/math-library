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
19. [把每条边写成变量，矩阵秩就能认出最大匹配](19_tutte_matrix_rank_and_perfect_matchings.md)
20. [平面图的定向让每一份完全匹配同号](20_planar_pfaffian_orientations_and_dimer_counts.md)
21. [只算一次逆矩阵，怎样读出几条指定边的联动](21_weighted_dimer_inclusion_and_pfaffian_minor_identities.md)
22. [二部匹配的行列式，怎样随已知的一条边而更新](22_bipartite_dimer_determinants_and_conditioning.md)
23. [多米诺铺法为什么能记成一张整数高度图](23_domino_signed_edges_and_height_reconstruction.md)
24. [一次翻转只动一个高度：两种铺法最少翻几次](24_domino_flip_height_lattice_and_exact_distance.md)
25. [多米诺轮廓转移及窄矩形递推](25_domino_profile_transfer_and_thin_rectangle_counts.md)
26. [矩形格图 Pfaffian 与正弦谱乘积](26_rectangular_grid_pfaffian_and_sine_spectral_product.md)
27. [第二十七章　全幺模的子行符号判据：不列举行列式，改做正负配平](27_total_unimodularity_and_row_sign_balancing.md)
28. [第二十八章　连续一与区间装填：时间表为什么不需要分数任务](28_consecutive_ones_and_weighted_interval_packing.md)
29. [第二十九章　全对偶整数性：在最优面的紧约束中寻找整数证书](29_total_dual_integrality_and_face_hilbert_bases.md)
30. [第三十章　多拟阵的盒约束：怎样把贪心解翻译成整数对偶](30_box_tdi_polymatroids_and_greedy_dual_lifting.md)
31. [树度量的一阶运输与切口净流](31_tree_wasserstein_distance_and_edge_mass_balance.md)
32. [树运输重心与中位数兼容性](32_tree_wasserstein_barycenters_and_median_compatibility.md)

33. [第三十三章　一般图上的一阶运输如何化成边净流，为什么总有一棵树承载一个最优解](33_graph_wasserstein_flux_dual_and_forest_support.md)
34. [第三十四章　两份质量不一样或不值得远距离搬运时，怎样把创建和丢弃纳入同一个运输模型](34_unbalanced_graph_transport_reservoir_and_flat_norm.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三、四章从费用最优性切入，先用负圈和顶点势检验，再用最短路增广构造解。第五章回到不计费用的最大流，比较广搜增广与分层算法；第六章由自由弧森林和全幺模解释整数性。第七章给出整数最大流的容量缩放界；第八章用树基与换基步骤解释网络单纯形，区分正步、换界与退化。

第九章从残量图读出全部最小割；第十章在单调容量参数下，把嵌套源侧及最优值折点连起来。

第十一章从最小割读出二部匹配的 Hall 缺额及最小覆盖，第十二章用偏序的两份副本构造最少链与最大反链。

第二十三章把多米诺配对写成格边增量并从整数高度反推铺法；第二十四章用高度格证明局部翻转的精确最短距离及三点中位铺法。

第二十五章由轮廓有限状态建立矩形多米诺精确转移及窄矩形递推；第二十六章以奇向定向和反交换平方分离证明矩形格图 Pfaffian 的正弦谱乘积，并复核加权与薄矩形公式。

第三十三章证明一般图最短路一阶运输的边净流表示、Lipschitz 势对偶与最优森林支撑，解释最优运输树与最小生成树的区别；第三十四章用虚拟储备顶点严格平衡部分运输，得到局部余量和有界 Lipschitz 势范数及惩罚阈值。
