# 拓扑数据分析

先处理一个可完全计算的例子，再建立拓扑数据分析的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限点云的连通分支条形码](01_statistical_topology_foundations.md)
2. [四点正方形的持续一维环](02_degree_one_rips_persistence_of_square.md)
3. [哪些一生一灭的环真的属于同一条杆](03_persistence_interval_decomposition.md)
4. [小条形码之间的瓶颈距离](04_bottleneck_metric_small_barcodes.md)

5. [Rips 滤过的交错与距离扰动](05_rips_interleaving_and_metric_stability.md)
6. [从交错到瓶颈：有限持久模的等距定理](06_finite_persistence_isometry_and_induced_matching.md)

7. [Čech 滤过与最小包围球的 Jung 界](07_cech_filtration_and_jung_bound.md)
8. [闭凸神经、alpha 滤过与偏移的持久性](08_closed_convex_nerve_and_alpha_filtration.md)
9. [持久度地景：把条形码放到同一个函数空间](09_persistence_landscapes_and_mean_stability.md)
10. [二维持久模：相同的秩可以有不同的汇合](10_multiparameter_rank_and_branch_intersections.md)
11. [每个相邻方格，怎样直接读出二维持久模的生成与关系](11_bigraded_persistence_betti_and_local_koszul_squares.md)
12. [秩表总能拆成带正负号的矩形，但这还不是条形码](12_signed_rectangle_inversion_of_persistence_rank.md)
13. [一粒离群点，能不能不把整张距离图拉出一个新坑](13_distance_to_measure_and_wasserstein_stability.md)
14. [样本条形码里，哪些长杆能在总体里找到伙伴](14_dtm_filtrations_and_finite_sample_barcodes.md)
15. [有时加一块，有时删一块，还能画持久条形码吗](15_zigzag_interval_decomposition_by_reflections.md)
16. [遇到反向箭头，怎样检验一根杆穿过了整段](16_zigzag_generalized_rank_and_barcode_recovery.md)
17. [短条形越来越多，瓶颈距离的极限还算一张图吗](17_bottleneck_completion_and_countable_diagrams.md)
18. [每根短杆都很便宜，加起来为什么仍可能很贵](18_wasserstein_diagram_completion_and_total_persistence.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第五、六章从点云对应推出 Rips 交错，再用满射与单射的配对证明有限条形码的瓶颈稳定性。第七章用最小包围球比较 Čech 与 Rips 滤过；第八章证明闭凸神经对包含的自然性，比较 alpha 滤过与偏移，并给出 Hausdorff 扰动界。第九章用持久度地景比较与平均条形码，第十章用实际滤过反例说明二维秩表和逐链切片不能读出支路汇合。后续可进入多参数交错和模的表示。

第十三章把点支持的距离换成到一份质量的距离；第十四章把随机抽样误差传到同一网格上的条形码。

第十五章用汇点反射把有限之字持久模化成单向链；第十六章从相容向量到商空间的广义秩恢复唯一的区间重数。

第十七章用逐层匹配链构造有限持久图的瓶颈完备化；第十八章比较图的 Wasserstein 代价与总持久度，给出完备性和插值界。
