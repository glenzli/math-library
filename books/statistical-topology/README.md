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
19. [可数条形码的地景，哪一阶总高度才能控制积分误差](19_countable_landscape_norms_and_sharp_interpolation.md)
20. [整张地景能找回条形码，均值却能藏住不同的样本规律](20_landscape_reconstruction_and_mean_nonidentifiability.md)
21. [把持久点涂成高斯斑点，像素值能稳定到什么程度](21_persistence_images_gaussian_l1_stability.md)
22. [整张高斯曲面还记得持久图，有限像素却一定会丢掉什么](22_gaussian_persistence_surfaces_and_pixel_nonidentifiability.md)
23. [两张高斯持久曲面相乘，怎样不用像素就算出相似度](23_persistence_surfaces_l2_kernels_and_metric_stability.md)
24. [平均曲面相同，怎样用外层高斯核区分有限分布](24_outer_gaussian_kernels_and_finite_diagram_law_mmd.md)
25. [欧拉特征的高度扫描与下链接](25_euler_characteristic_height_scans_and_lower_links.md)
26. [球面欧拉反演与有限方向的限制](26_euler_transform_spherical_inversion_and_direction_limits.md)
27. [知道最多有多少点，有限个方向就能把它们找齐](27_bounded_point_clouds_and_finite_direction_reconstruction.md)
28. [投影只错一点，点的位置与配对各能错多远](28_projection_errors_hausdorff_and_bottleneck_matching.md)
29. [一个孔后来裂成两个，持久映射究竟记下了什么](29_persistent_alexander_duality_and_complement_components.md)
30. [把点放在同一个圆上，哪个角间隔决定孔的诞生](30_cocircular_offsets_angular_gaps_and_exact_barcodes.md)

31. [滤过链正规形与同步乘积条带](31_filtered_chain_normal_form_and_synchronous_products.md)
32. [总和滤过的乘积与升一次的条带](32_sum_filtered_products_and_shifted_tor_bars.md)
33. [允许在后一个时刻填洞，哪个调和方向还留在原处](33_persistent_laplacian_and_harmonic_representatives.md)
34. [让外部坐标先自己调好，旧网格上才出现正确的算子](34_persistent_laplacian_schur_complement_and_kron_reduction.md)
35. [永不死亡的环，怎样也能配到一个有限高度](35_extended_persistence_absolute_relative_bridge_and_cycles.md)
36. [高度表每处都只错一点，扩展条带会移动多远](36_extended_persistence_interleavings_and_endpoint_stability.md)
37. [从零维条带读聚类合并，为什么只需一棵最小生成树](37_single_linkage_ultrametrics_and_zero_barcodes.md)
38. [把距离改成层级距离，最坏误差到底能压到多小](38_ultrametric_correspondence_stability_and_chebyshev_fit.md)

39. [滤过边界矩阵中一对生成元能否直接消去](39_elementary_filtered_chain_cancellation_and_zero_gap.md)
40. [消去一对出生时刻不同的基元，误差可以控制到多大](40_positive_gap_chain_cancellation_and_shifted_interleavings.md)

41. [同一张对象与见证的关系表，从两边建立拓扑为何得到相同持久条带](41_dowker_relation_complexes_and_persistent_duality.md)
42. [当对象和见证都换了一批，关系持久图怎样用共同对应控制误差](42_dowker_correspondence_interleavings_and_witness_sampling.md)

43. [两条环持续存在时，为什么还要问它们的上同调杯积是不是同一个面](43_persistent_cohomology_ring_cup_length_and_product_ranks.md)
44. [杯积也怕测量误差吗，为什么稳定性必须把整段时间向内收缩](44_persistent_cup_erosion_stability_and_same_barcode_examples.md)

45. [把持久图投影到每条直线上，怎样用对角线补点得到真正的距离](45_sliced_wasserstein_signed_projection_metric_and_stability.md)
46. [切片距离为何自然生成正定核，又怎样把无穷多个投影方向化成有限个角区间](46_sliced_wasserstein_negative_type_exact_angles_and_compactness.md)
47. [只看见有限样本，什么时候能找回分开的连通部分](47_sample_coverage_and_exact_component_recovery.md)
48. [不只问点连不连，还要问它们在多高的密度处连上](48_density_merge_heights_and_weighted_sample_graphs.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第五、六章从点云对应推出 Rips 交错，再用满射与单射的配对证明有限条形码的瓶颈稳定性。第七章用最小包围球比较 Čech 与 Rips 滤过；第八章证明闭凸神经对包含的自然性，比较 alpha 滤过与偏移，并给出 Hausdorff 扰动界。第九章用持久度地景比较与平均条形码，第十章用实际滤过反例说明二维秩表和逐链切片不能读出支路汇合。后续可进入多参数交错和模的表示。

第十三章把点支持的距离换成到一份质量的距离；第十四章把随机抽样误差传到同一网格上的条形码。

第十五章用汇点反射把有限之字持久模化成单向链；第十六章从相容向量到商空间的广义秩恢复唯一的区间重数。

第十七章用逐层匹配链构造有限持久图的瓶颈完备化；第十八章比较图的 Wasserstein 代价与总持久度，给出完备性和插值界。

第二十一、二十二章把持久图变成加权高斯曲面与像素向量，分别量化稳定性、证明连续曲面的唯一性，并刻画固定有限像素必然漏掉的信息。

第二十三章直接计算持久曲面的 L² 核并量化其度量稳定性；第二十四章用外层高斯核严格区分有限支撑的持久图分布，并比较平均曲面和核均值的可辨认性。

第二十五章沿高度计算欧拉扫描、顶点跳量和有权开面；第二十六章用方向球上的欧拉特征恢复原形状和权重，并构造固定有限方向的扫描盲点。

第二十七章在点数有上界时给出有限方向的精确重建和三点反例；第二十八章把投影误差分别转化为 Hausdorff 差和瓶颈匹配差，并明确方向条件数的影响。

第二十九章用自然 Alexander 对偶把孔洞映射写成补集分支的限制；第三十章由间隔中线算出共圆样本的精确 alpha 条带，并说明大间隔怎样使中心孔无法出生。

第三十五章将绝对和反向相对滤过接成扩展持久模，用四顶点环分解三类条带；第三十六章用共同拼接参数建立一致误差交错及原高度端点的稳定性。

第三十九章从任一非零链主元建立显式链收缩与零时差精确滤过约化，并给正间隔精确分块条件；第四十章使用实际像子空间继承滤过，证明非对称受控同伦及原时钟、半步前移后的尖锐瓶颈保证。

第四十一章以关系的两份反单调面映射证明 Dowker 同伦等价及其持久自然性；第四十二章用双侧对应和邻接同伦构造交错，给出单侧见证抽样、时钟前移和与 Čech/Rips 半径比较的误差界。

第四十三、四十四章从上链杯积与 Leibniz 公式建立持久像环、杯长和乘积秩；用空间交错的两端向内收缩证明侵蚀与持续长度稳定，再以环面/球圆楔和的锥化滤过区分完全相同的普通条形码。

第四十五章以持久图对角补偿有符号测度、一维累积差和投影排序证明切片Wasserstein度量及W1稳定性；第四十六章从整数阈值获得平方Hilbert表示与严格正定核，建立有限角区间积分和紧有界图族的逆拓扑连续性。

第四十七章用小球质量和覆盖半径给分离连通分支的有限样本恢复及遗漏下界；第四十八章以分数超水平集定义合并高度，分开估计分数偏差与图的几何虚接误差。
