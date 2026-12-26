# 多目标优化

本书从具体例子进入多目标优化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [加权和能找到哪些 Pareto 点](01_introduction_to_multiobjective_optimization.md)
2. [限制一个目标怎样找回加权和看不到的解](02_pareto_epsilon_constraints.md)
3. [怎样用有限个点展示一条可行前沿](03_dominance_front_epsilon_net.md)
4. [凸上像与弱有效点的支撑](04_convex_upper_images_and_supports.md)
5. [有界交换率与严格正权重](05_proper_efficiency_and_positive_weights.md)
6. [非凸前沿上的 Chebyshev 标量化](06_chebyshev_scalarization_and_ties.md)
7. [参考点剖面与近似前沿的证书](07_reference_level_profiles_and_stability.md)
8. [在哪段前沿上值得多算一个点](08_adaptive_epsilon_front_certification.md)
9. [支配超体积能衡量什么](09_dominated_hypervolume_and_stability.md)
10. [前沿上只能留几个点，应该把它们放在哪里](10_anchored_hypervolume_and_finite_point_placement.md)
11. [点多起来以后，哪里应该排得更密](11_asymptotic_hypervolume_loss_and_slope_density.md)
12. [梯度意见不一致时，怎样找到共同下降方向](12_gradient_hulls_and_pareto_stationarity.md)
13. [每步都下降，离 Pareto 临界点还有多远](13_common_armijo_descent_and_stationarity_certificates.md)
14. [凸目标的共同下降与全列收敛](14_convex_common_descent_and_full_sequence_convergence.md)
15. [共同改善缺口与凸问题的迭代速率](15_multiobjective_merit_gap_and_convergence_rates.md)
16. [目标有折角或硬约束时，也能一起走一步吗](16_composite_common_proximal_gradient.md)
17. [带折角的目标，怎样给最后一步一个缺口](17_composite_merit_gap_and_proximal_convergence.md)
18. [权重挪一点，最优决策与最优值各怎样动](18_weight_sensitivity_and_scalarized_value_hessians.md)
19. [两个目标的光滑前沿，斜率只看权重，曲率却不是](19_smooth_biobjective_pareto_front_slopes_and_curvature.md)
20. [最优点贴着多面体的面时，权重变化怎样传到决策](20_polyhedral_active_face_weight_sensitivity.md)
21. [贴住的面松开时：用临界锥给出一侧导数](21_critical_cone_directional_pareto_sensitivity.md)
22. [加权 Nash 谈判与比例公平](22_weighted_nash_bargaining_and_proportional_fairness.md)
23. [幂公平及最大最小极限界](23_power_fairness_and_max_min_limit_bounds.md)
24. [字典序最大最小的逐层瓶颈冻结](24_lexicographic_max_min_and_universal_bottlenecks.md)
25. [多面体上幂效用的分层极限](25_polyhedral_power_fairness_convergence_to_leximin.md)

26. [第二十六章　分配总量相同时，怎样判断一种分配比另一种更均衡](26_majorization_lorenz_order_and_symmetric_concave_welfare.md)
27. [第二十七章　总量不固定时，怎样寻找 Lorenz 有效前沿并用线性规划计算它](27_generalized_lorenz_efficiency_and_ordered_sum_linear_programs.md)

28. [第二十八章　子集上的资源上限具有边际递减时，Pareto 前沿怎样化为贪心基多面体](28_polymatroid_pareto_bases_and_greedy_support.md)
29. [第二十九章　子集约束下的最大最小公平，为什么能逐层冻结瓶颈并等于最小范数基](29_polymatroid_principal_partition_and_minimum_norm_base.md)

30. [第三十章　离散子集函数如何延拓成连续凸函数：Lovász 延拓](30_general_submodular_base_lovasz_extension_and_threshold_minima.md)
31. [第三十一章　Lovász 延拓的近端点为什么同时给出一族嵌套最小集合](31_lovasz_proximal_base_projection_and_nested_set_minimizers.md)

32. [第三十二章　资源只能按整数单位移动时，一般次模基仍具有什么交换性质](32_integer_submodular_bases_and_unit_exchange.md)
33. [第三十三章　为什么在整数次模基上，只检查单位交换就能判定分离凸目标的全局最优](33_exchange_matching_and_discrete_convex_fairness.md)

34. [第三十四章　次模基多面体的和、最优面与边方向：从集合函数恢复凸几何](34_submodular_base_minkowski_sums_and_exposed_edge_directions.md)
35. [第三十五章　图割基多面体为何是线段和：无环定向与最优面的精确维数](35_graph_cut_zonotope_acyclic_orientation_and_face_dimension.md)

36. [第三十六章　拟阵的秩函数、基多面体与线性贪心最优性](36_matroid_rank_base_polytope_and_greedy_optimization.md)
37. [第三十七章　拟阵基多面体的权重旗标、子式分解与最优面维数](37_matroid_flag_faces_minor_decomposition_and_dimension.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四、五章用支撑面解释加权和能选中谁；第六章改用逐项上限盒，在非凸前沿上找回被遗漏的点。第七章把参考点移动、有限候选切换和代表集误差放到同一个剖面里。读过这两章，可以继续研究怎样自适应地加密代表点，以及如何消化求解器给出的上下界。

第八章按门槛区间的宽度和纵向落差自适应取点；第九章计算支配盒的超体积，并给出加性覆盖所能保证的体积精度。

第十章在端点已保留时把超体积损失变成分割代价，第十一章证明最优损失常数和平方根斜率密度。

第十二章用梯度凸包找共同下降方向，第十三章给出回溯步长、残差界和近似梯度证书。

第十六章在不同非光滑项与硬约束下建立共同近端步；第十七章用三点不等式建立最后步缺口、全列收敛和强凸几何界。

第二十章把权重灵敏度计算限制到稳定活跃面的切空间，并重算值函数曲率；第二十一章用临界锥推导折点的单侧导数与二阶值展开。

第二十二章证明加权 Nash 乘积与比例公平正权支撑，计算截顶资源分配；第二十三章推导幂效用与对数衔接、最大最小极限和有限参数误差界。

第二十六章从升序前缀建立相等总量时的 majorization / Lorenz 次序、排列凸包及双随机矩阵等价，并刻画所有对称凹福利；第二十七章以不足量函数推广到一般总量，论证广义 Lorenz 有效支撑、有序加权与线性规划扩张，并区分字典序最大最小。

第二十八章从归一单调次模上限的边际递减构造贪心基，证明任意序线性支持、前缀紧约束以及 Pareto 前沿恰为基凸包；第二十九章用最小子集平均比率及紧面收缩构造严格递增主分割，证明其为唯一字典序最大最小分配和唯一 Euclidean 最小范数基，并给平方范数锐证书。

第三十章去掉单调性建立一般次模基的贪心支持、Lovász 延拓凸性与次模性的等价、阈值最小化及图割的全变差表示；第三十一章用基多面体欧氏投影严格求近端点，并同时刻画所有参数阈值下的极小集合及其包含极端解，给出两点显式算例和稳定性证书。

第三十二章从贪心支撑与紧集合交并闭包推出整数基凸包、单位交换精确判据、最短交换图距离及拟阵秩的二值特例；第三十三章以紧集合证容量匹配，建立分离离散凸目标的单位交换充要证书，并证明平方范数最小的整数基具有普遍凸目标与 majorization 最小性质。

第三十四章证明一般次模基的 Minkowski 加法、最优面的收缩限制直积分解及坐标交换边方向；第三十五章将图割基表示成对称边线段的和，证明顶点与无环定向一一对应，并用平局图的连通分量精确计算面维数。

第三十六章从拟阵独立集公理证明秩次模性、基及独立集多面体的完整凸包描述与带权贪心；第三十七章建立收缩秩、权重旗标最优面的限制收缩直积分解及元素交换图仿射维数。
