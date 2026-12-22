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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三、四章从费用最优性切入，先用负圈和顶点势检验，再用最短路增广构造解。第五章回到不计费用的最大流，比较广搜增广与分层算法；第六章由自由弧森林和全幺模解释整数性。第七章给出整数最大流的容量缩放界；第八章用树基与换基步骤解释网络单纯形，区分正步、换界与退化。
