# 渗流理论

先处理一个可完全计算的例子，再建立渗流理论的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [方格上的独立边与连通概率](01_percolation_theory_foundations.md)
2. [有限矩形的开路与对偶闭路](02_crossing_duality_on_finite_grids.md)
3. [什么时候局部连接多也长不成无限簇](03_bond_cluster_branching_bound.md)
4. [关键边与连通事件的正关联](04_pivotal_edges_and_positive_association.md)
5. [闭对偶环、无限簇与有限盒误差](05_closed_dual_circuits_and_finite_size_bounds.md)
6. [一小片网格怎样给出整个大盒子的衰减率](06_finite_set_exploration_and_exponential_decay.md)
7. [有限盒的导数怎样找准亚临界的边界](07_russo_boundary_clusters_and_sharp_threshold.md)
8. [格点上的无限簇为什么至多只有一个](08_infinite_cluster_uniqueness_in_lattices.md)
9. [树上可以同时有无穷多个无限簇](09_many_infinite_clusters_on_regular_trees.md)

10. [树上没有无限簇，平均簇大小仍可能发散](10_tree_cluster_susceptibility_and_moments.md)
11. [给树上的簇撒一点标记，临界响应是平方根](11_marked_tree_clusters_and_critical_response.md)
12. [知道近方形能跨过去，怎样控制长方形](12_planar_duality_and_finite_crossings.md)
13. [层层对偶环如何挡住临界开簇](13_rsw_annuli_and_critical_nonpercolation.md)

14. [两条开路各有证据，为什么不能当成普通的同时发生](14_bk_disjoint_connections_and_susceptibility.md)
15. [把一个大簇拆成树图，为什么能压住体积的长尾](15_tree_diagrams_and_exponential_cluster_volume.md)
16. [边不再独立时，连通事件为什么仍会互相促进](16_random_cluster_fkg_and_monotone_boundary_comparison.md)
17. [开边换成对偶闭边以后，簇的权重怎样一起换](17_planar_random_cluster_duality_and_self_dual_parameters.md)
18. [给每个随机簇涂上正负号，就得到一张 Ising 自旋图](18_edwards_sokal_ising_cluster_coupling.md)
19. [把两份随机整数流叠在一起，自旋相关为何出现平方](19_random_current_switching_and_four_point_sign.md)
20. [随机簇删除收缩与 Tutte 多项式](20_random_cluster_deletion_contraction_and_tutte.md)
21. [随机簇的生成树极限与有效电阻](21_random_cluster_spanning_tree_limit_and_effective_resistance.md)
22. [随机簇怎样退化为无根森林：双参数的不同尺度](22_random_cluster_scaling_and_unrooted_spanning_forests.md)
23. [每片树指定一个根以后，Laplacian 行列式还能数什么](23_rooted_forest_determinant_and_joint_inclusion_law.md)
24. [临界树走到第几层，以及一条关键边值多少概率](24_critical_tree_height_and_pivotal_response.md)
25. [重抽极少的边，临界树的那条长路还在吗](25_critical_tree_noise_overlap_and_refresh_scale.md)
26. [第二十六章　三角形可以换成一颗星吗：先对齐三个边界点的连通律](26_bond_star_triangle_partition_law_and_monotone_coupling.md)
27. [第二十七章　边并不独立时，换一块图还要保留连通分量权重](27_random_cluster_star_triangle_boundary_weights_and_stability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第六章用有限集合内部开簇探索建立指数判据，第七章用外部簇和 Russo 公式证明这个判据恰好识别亚临界区。这个锐性结果不直接给出二维精确临界值，后续第十二、十三章再完成平面情形。

第八章通过有限改边与边界计数证明格点上无限簇至多一个。第九章给出正则树上无限簇共存的显式见证，区分存在阈值与唯一阈值，并说明体积与边界的差异。

第十章计算正则树簇大小的期望和方差；第十一章用独立顶点标记把簇大小变成有界读数，并求临界平方根响应。

第十二章从有限对偶和接头概率拼接不同比例的矩形；第十三章在独立尺度上构造闭对偶环，给单臂概率的粗幂界、临界无穷簇判定，并与第七章合得方格阈值恰为二分之一。

第十四章证明递增事件的 BK 不交见证界，拆分关键边并用有限盒判据证明临界易感性发散及逆线性下界；第十五章由无根三度树图控制簇体积的所有矩，并导出亚临界体积指数尾。

第二十章按开闭边分组建立随机簇删除收缩及 Tutte 配分坐标；第二十一章用双参数最低幂选择生成树，从加权矩阵树公式得到有效电阻边际及两边非正协方差。

第二十四章由独立分支和关键边公式给临界树的高度衰减常数与参数导数极限；第二十五章建立两次重抽观测的精确联合递推，分出 $n$ 乘重抽比例很小与很大的两个极端。

第二十六章匹配三端点的星—三角 Bernoulli 划分并构造近似耦合；第二十七章保留内部组件的随机簇权重，证明一般参数下的局部等价与误差界。
