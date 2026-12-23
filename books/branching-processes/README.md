# 分支过程

本书从具体例子进入分支过程，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [灭绝概率为什么取最小不动点](01_introduction_to_branching_processes.md)
2. [永不灭绝的家系长多快](02_supercritical_branching_growth.md)
3. [临界家系还能坚持多少代](03_critical_branching_survival_limit.md)
4. [一棵最终会断的家系总共出现多少人](04_total_progeny_and_cyclic_lemma.md)
5. [分支有多种类型，哪条家系会延续](05_multitype_extinction_and_mean_matrix.md)
6. [许多棵临界家系加起来，为什么只剩几棵大树](06_many_ancestor_compound_poisson_limits.md)
7. [只看最终活得很久的树，根附近会长成什么样](07_critical_size_biased_spine.md)
8. [无限方差临界纯幂族的存活与条件尺度](08_critical_branching_infinite_variance.md)
9. [共享随机环境中的灭绝与对数阈值](09_branching_in_random_environments.md)
10. [给不同类别合适的权重，才能看清增长](10_multitype_perron_martingale.md)
11. [分枝越长越大，各颜色会稳定在什么比例](11_multitype_population_composition.md)
12. [子代方差无限，归一化增长还能保住均值吗](12_supercritical_spine_and_l_log_l_sufficiency.md)
13. [归一化比例消失了，家系也一定长不大吗](13_l_log_l_necessity_and_truncated_growth.md)
14. [每代只偏离临界一点，许多代之后会怎样](14_near_critical_branching_fixed_time_limits.md)
15. [持续加入的新家族，为什么会形成 Gamma 极限](15_branching_immigration_gamma_and_stationary_limits.md)
16. [临界家系的存活率，怎样读出慢变尾部](16_critical_survival_under_regular_variation.md)
17. [只看活到这一代的家系，尾部还留下什么](17_slack_conditional_scaling_limits.md)
18. [在随机树上走很多条路，怎样只算一条路](18_branching_random_walk_many_to_one_and_martingales.md)
19. [用可延续的分支块求最右顶点速度](19_extremal_branching_speed_via_good_blocks.md)

20. [沿着一棵均匀平面树走一圈，高度会停在哪里](20_uniform_plane_tree_contours_and_dyck_bridges.md)
21. [从桥的最低处切开，怎样得到一棵大树的整段轮廓](21_cyclic_bridge_to_brownian_excursion.md)
22. [两条路有同一段祖先，不能各自重走](22_many_to_two_and_pair_ancestry.md)
23. [两条路径各有偏好，共同行走的一段会被看重多少](23_tilted_pairs_and_cross_martingale_moments.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四章把家系总人数化成登记队列，证明 Dwass 公式；第五章用均值矩阵处理有限类别的灭绝门槛。第六章从大量祖先得到复合 Poisson 转移族；第七章把远世代存活条件变成可明确构造的尺寸偏置树，并核对其脊柱与代人数。第八章处理纯幂族的无限方差临界尺度，第九章给出有限随机环境的对数均值灭绝阈值。第十章构造多类型 Perron 鞅，求极限方差并判定正极限。第十一章用原始均值矩阵与正交增量求得类型构成，并对照周期反例。只需对数矩的单类型增长判别见第十二、十三章；临界纯幂族之外的慢变尾部见第十六、十七章。

第十二章用超临界脊柱证明对数矩的充分性；第十三章用倒数超鞅证明必要性，再由截断子树建立只需有限均值的指数增长率。

第十六章由积分时钟证明正则变化下的临界存活尺度，并给出无限方差且仍属二次阶的对数例。第十七章用同一时钟推出 Slack 条件极限及存活条件下的中间代读数。

第二十章把均匀平面树编码成 Dyck 轮廓，用反射核求根深度的有限精确律及中间时刻尺度极限。第二十一章通过首次最低点旋转和布朗桥收敛证明整轮廓极限，并由此读出树高、平均深度与直径。

第二十二章把多对一推进到同胞相关下的多对二，区分按对数选树并求共同祖先的三种尺度。第二十三章让两个端点各有指数倾斜，分开公共边、成对同胞边与后续，得到分叉深度和两个鞅的交叉矩。
