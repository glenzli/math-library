# 点集拓扑

在区间上把两个端点粘起来，就能得到一个圆。对一个紧空间取越来越细的有限开闭分割，又可以反过来从这些有限数据恢复空间。这两类构造都要求我们说明哪些映射连续，以及空间上的拓扑由什么决定。

本书从度量、开集和连续映射开始，依次建立积与商、紧致性、连通性、分离性质和函数空间。后段用有限逆极限、Stone 对偶和投射性研究紧 Hausdorff 测试空间。开读需要集合、函数、实数的基本运算和存在唯一性证明。涉及从可数个非空集合中选元素时会指出所用的选择原则。

## 正文

1. [度量与收敛](01_metric_spaces_and_convergence.md)
2. [拓扑空间、基与子基](02_topological_spaces_and_bases.md)
3. [子空间、积与商](03_subspaces_products_and_quotients.md)
4. [网、滤子与选择](04_nets_filters_and_choice.md)
5. [分离性与可数性](05_separation_and_countability.md)
6. [紧致性](06_compactness.md)
7. [任意积与 Tychonoff 定理](07_products_and_tychonoff.md)
8. [连通与道路连通](08_connectedness_and_paths.md)
9. [局部紧致性与紧化](09_local_compactness_and_compactification.md)
10. [连续实值函数与度量化](10_continuous_functions_and_metrization.md)
11. [完备性与函数空间](11_completeness_and_function_spaces.md)
12. [Profinite 空间与有限商](12_profinite_spaces_and_finite_quotients.md)
13. [Boolean 代数与 Stone 对偶](13_boolean_algebras_and_stone_duality.md)
14. [极不连通空间与投射覆盖](14_extremal_disconnectedness_and_projective_covers.md)

15. [一致结构：不选一把尺子也能比较远近](15_uniformities_and_pseudometrics.md)
16. [一致完备化与全有界性](16_uniform_completion_and_total_boundedness.md)

17. [仿紧性：不能只留有限块，就让每点只遇上有限块](17_paracompactness_and_locally_finite_refinements.md)
18. [单位分解与向量值延拓：用局部权重拼成一份全局函数](18_partitions_of_unity_and_dugundji_extension.md)
19. [有限循环同一拍走：里程表空间与柱集频率](19_odometers_and_uniform_cylindrical_frequencies.md)
20. [看不散的轨道怎样变成周期钟：等度连续与里程表分类](20_equicontinuous_minimal_systems_and_odometer_classification.md)
21. [把一个紧集当作一个点，怎样定义它的邻域](21_vietoris_hyperspaces_and_hausdorff_completeness.md)
22. [让几个收缩一起迭代，最后留下怎样的集合](22_hutchinson_contractions_and_symbolic_coding.md)
23. [把所有有界连续读数保留下来，得到什么紧空间](23_stone_cech_compactification_by_continuous_functions.md)
24. [怎样用同一个超滤子，持续选出同色的有限和](24_ultrafilter_addition_and_hindman_theorem.md)
25. [子空间漏掉了极限点，换一把尺能不能把它补回来](25_polish_subspaces_and_complete_metrics.md)
26. [删掉一批拓扑上很薄的点，哪里还能读出连续性](26_baire_property_residual_continuity_and_pettis.md)
27. [拓扑群的左不变度量化](27_left_invariant_metrization_of_topological_groups.md)
28. [双边群完备化与置换的极限](28_two_sided_group_completion_and_permutation_limits.md)

[习题解答](SOLUTIONS.md)

第 3–11 章建立积、紧致性、度量化与函数空间，第 12–14 章证明 profinite 源空间的重建、Stone 对偶和 Gleason 投射覆盖。

第 15–16 章将度量的小球推广为一致关系，以伪度量链生成原一致结构，并用 Cauchy 滤子构造任意分离一致空间的完备化，说明何时完备化紧致。

第 17–18 章从逐尺度细化证明度量仿紧性，再用严格从属的单位分解构造向量丛度量与 Dugundji 向量值延拓。

第 19–20 章用有限循环商研究零维紧空间的同胚：从里程表的柱频率，走到极小等度连续系统的共轭分类。

第 21–22 章建立非空紧集的 Vietoris 拓扑与 Hausdorff 完备性，再从有限收缩构造不变紧集、符号编码及精确的扰动估计。

第 23–24 章从有界连续函数构造一般 Stone–Čech 紧化，再以超滤子加法和紧性证明 Hindman 有限和定理。

第二十五章用开集补集的距离倒数证明 Polish 子空间的 $G_\delta$ 判据；第二十六章证明 Baire 性质、余贫限制上的连续性与 Pettis 自动连续性。

第二十七章将拓扑群的局部邻域写成左不变度量；第二十八章同时控制左右两种接近关系，完成群运算并解析置换的一侧极限。
