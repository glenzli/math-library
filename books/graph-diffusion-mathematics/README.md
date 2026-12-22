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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七、八章把加权生成树、有效电阻和图热核连成一条线。第九章由交叉电压判定生成树的边相关；第十章证明归一化扩散的谱隙与最窄割之间的上下界。

第十一章把归一化谱隙化为总变差混合与平稳读数平均的方差界；第十二章用吸收 Green 核解释访问次数、首次出界时间与 Dirichlet 谱控制。
