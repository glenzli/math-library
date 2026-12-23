# 拟阵论

本书从具体例子进入拟阵论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [拟阵论的对象与第一个例子](01_introduction_to_matroid_theory.md)
2. [添进基的一个元素为何只产生一个回路](02_fundamental_matroid_circuits.md)
3. [把每个基取补以后会得到什么](03_matroid_dual_complement_bases.md)
4. [先强制选一批元素还剩多少选择自由](04_matroid_contraction_rank.md)
5. [拟阵贪心与交换证书](05_matroid_greedy_intersection_certificates.md)
6. [Tutte 多项式：用删除和收缩组织子集计数](06_tutte_polynomial_and_deletion_contraction.md)
7. [特征多项式：从图着色到断圈相消](07_characteristic_polynomial_and_broken_circuits.md)
8. [基的活动数与 Tutte 展开](08_basis_activity_and_tutte_expansion.md)
9. [闭集格与几何格](09_flat_lattices_and_geometric_lattice_axioms.md)

10. [矩阵表示、对偶与底域](10_matrix_representations_duals_and_fields.md)
11. [全幺模矩阵、图拟阵与余图拟阵](11_totally_unimodular_graphic_and_cographic_matroids.md)
12. [独立集、基与秩不等式](12_independence_and_base_polytopes.md)
13. [最大权基的面与单元素交换](13_base_polytope_faces_and_exchange.md)
14. [拟阵交、最短增广路与极小极大证书](14_matroid_intersection_and_exchange_paths.md)
15. [拟阵并、边集分配与生成树打包](15_matroid_union_and_spanning_tree_packing.md)
16. [行列式基分布与负相关](16_determinantal_basis_weights_and_negative_dependence.md)
17. [生成树投影核与条件包含](17_spanning_tree_projection_kernel_and_conditioning.md)
18. [共同可选元素有不同权重，怎样给最优解定价](18_weighted_matroid_intersection_and_dual_uncrossing.md)
19. [两组层叠约束为什么不需要分数解](19_two_laminar_families_and_integral_intersection.md)
20. [赋值拟阵：让基交换也比较代价](20_valuated_bases_and_tropical_plucker_exchange.md)
21. [热带线性空间：找到不会被排除的元素](21_tropical_linear_spaces_as_loop_free_initial_matroids.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章按基的内、外活动分解 Tutte 多项式；第九章刻画闭集格，并用几何格的原子重构简单拟阵。第十章说明对偶怎样由矩阵的核给出、可表示性何时受底域限制；第十一章用全幺模矩阵讨论图拟阵与余图拟阵。第十二、十三章从贪心给出秩不等式的凸包刻画，再用删收和交换说明最大权面、棱和仿射维数。后续可研究更多正则拟阵与其他表示类型。

第十四章用最短交换路径增广共同独立集，并从不可达顶点得到极小极大证书。第十五章将彩色副本的交转成拟阵并，进而给出森林分配与边不交生成树的判据。
