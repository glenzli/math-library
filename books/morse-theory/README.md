# Morse 理论

先处理一个可完全计算的例子，再建立Morse 理论的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [从临界点的 Hessian 到 Morse 指标](01_morse_theory_foundations.md)
2. [一维 Morse 引理](02_local_morse_lemma_in_dimension_one.md)
3. [多变量临界点怎样拆成独立平方项](03_morse_lemma_local_splitting.md)
4. [一张平面扫过环面时，哪一步添了一个洞](04_explicit_morse_handles_torus.md)
5. [从临界点数读出欧拉示性数](05_morse_alternating_cell_count.md)
6. [跨过临界值时添进哪一个胞腔](06_critical_bands_and_relative_homology.md)
7. [Morse 不等式：临界点怎样成对抵消](07_strong_morse_inequalities_and_perfection.md)
8. [两片低地要连起来，至少得翻过多高的山口](08_mountain_pass_and_sublevel_connectivity.md)
9. [整条曲线都是临界点，还能不能用平方项描述](09_morse_bott_normal_forms_and_perturbations.md)
10. [从一个临界点走向另一个：流线何时会断成几段](10_morse_smale_flow_lines_and_broken_limits.md)
11. [曲面上的 Morse 边界：给流线计数加上符号](11_morse_boundary_and_surface_homology.md)
12. [积流线与 Morse 边界里的次数符号](12_product_morse_flows_and_tensor_differentials.md)
13. [链复形中可逆的一项怎样消去一对生成元](13_algebraic_cancellation_and_filtration_limits.md)
14. [等高线压成一张图，为什么还能看见所有把手](14_reeb_graphs_and_surface_genus.md)
15. [两片低地连起来时，哪条出生记录留下](15_merge_trees_and_zero_persistence.md)
16. [给单形两两配对，什么时候真的能把它们折掉](16_acyclic_matchings_and_simplicial_collapses.md)
17. [两棵互不抢边的树，怎样把曲面网格压到最少几张胞腔](17_surface_tree_cotree_discrete_morse_models.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第 6 章补出临界带的核心盘收缩及相对同调，第 7 章用逐层连接映射推导强弱 Morse 不等式；第 8 章从次水平集的连通性求山口临界值，第 9 章把局部平方形延伸到非孤立的临界子流形，计算切向扰动为何只改变相应的指标部分。

第十、十一章用正则截面描述梯度流线及其断裂，证明相邻指标的有限性，然后从曲面的相对核心和极大值帽盘读出带符号边界并计算整数同调。

第十二、十三章用积流线的定向推出张量边界，并计算整数挠元；随后区分单位矩阵消对、同等级的有过滤消对，以及实际的几何消对。

第十四章把简单 Morse 函数的等值分支压成 Reeb 图，由三叉与端点读出闭定向曲面的亏格；第十五章比较子水平合并树，用早生代表与点类差证明零维持久条带及跨层秩公式。

第十六章用无环匹配的块顺序建立离散 Morse 胞腔模型；第十七章用树与对偶树在曲面三角剖分中构造这些匹配，并直接给出有边界情形的塌缩序列。
