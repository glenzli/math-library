# 形式化数学与可检查证明

从人人能手算的定理追踪命题、证明和检查器之间的关系，逐步学习逻辑、类型和 Lean。

当前版本为扩写中的阶段稿。

## 正文

1. [从纸笔证明到 Lean 核检查](01_paper_proof_to_lean.md)
2. [命题、量词与证明构造](02_propositions_and_quantifiers.md)
3. [集合谓词与外延等式](03_sets_predicates_and_equality.md)
4. [归纳对象与结构归纳](04_inductive_types_and_structural_induction.md)
5. [依赖类型与带指标的命题](05_dependent_types_and_indexed_statements.md)
6. [等号、替换与依赖类型中的传输](06_equality_substitution_and_transport.md)
7. [合取的证明项与消去规则](07_proof_objects_and_conjunction_elimination.md)
8. [析取的构造与分情况证明](08_logical_disjunction_and_elimination.md)
9. [存在消去：临时见证与可计算数据](09_existential_elimination_and_witness_data.md)
10. [可以判定、可以分情况，不是一回事](10_decidability_classical_logic_and_kripke_examples.md)
11. [不必沿构造子的原路回退：良基递归](11_well_founded_recursion_and_decreasing_measures.md)
12. [排序以后谁仍在谁前面：稳定归并的可检查规格](12_stable_merge_sort_and_a_checkable_specification.md)
13. [二分搜索返回的是哪个位置，凭什么不可能漏掉更早的一个](13_binary_search_partition_invariant_and_optimal_queries.md)
14. [中点的符号说不准，还能放心缩小实根区间吗](14_certified_root_brackets_with_inexact_oracles.md)
15. [线性方程的有解见证与无解证书](15_exact_linear_system_consistency_certificates.md)
16. [矩阵秩与完整仿射解集的证书](16_rank_and_affine_solution_space_certificates.md)
17. [有理线性不等式与 Farkas 证书](17_rational_linear_inequalities_and_farkas_certificates.md)
18. [线性目标的精确最优和无界证书](18_exact_linear_objective_and_optimality_certificates.md)
19. [有理半正定、平方证书和负向量](19_rational_positive_semidefinite_and_negative_witness_certificates.md)
20. [单变量区间平方和与有理 Gram 表](20_univariate_interval_sum_of_squares_and_rational_gram_certificates.md)
21. [区间里究竟有几个根：带符号余式链的精确证书](21_signed_remainder_sturm_count_certificates.md)
22. [用两个有理端点指明一个实代数数，能检查它的等式与符号吗](22_real_algebraic_root_identity_and_sign_certificates.md)
23. [不先列出根，能数出哪些根上的函数值为正吗](23_sturm_tarski_queries_and_signed_root_sums.md)
24. [把几个符号条件放在一起，怎样证明同一个根满足它们](24_finite_sign_tables_and_univariate_certificates.md)
25. [多元 Gram 证书与 Motzkin 非平方和反例](25_multivariate_gram_certificates_and_motzkin_non_sos.md)
26. [张量 Bernstein 正性证书与次数预算](26_tensor_bernstein_positivity_and_degree_certificates.md)
27. [理想成员与 Gröbner 有限证书](27_polynomial_ideal_membership_and_grobner_certificates.md)
28. [有限商代数坐标与乘法矩阵](28_finite_quotient_normal_forms_and_multiplication_matrices.md)
29. [二分图匹配、覆盖与 Hall 缺额证书](29_bipartite_matching_and_vertex_cover_certificates.md)
30. [最小费用指派、换位圈与价格证书](30_minimum_cost_assignment_and_potential_certificates.md)
31. [证明一个矩阵多项式能消去容易，证明次数不能更低怎么办](31_krylov_and_minimal_polynomial_certificates.md)
32. [不换基也能验证矩阵真的分成了几块](32_polynomial_projectors_and_crt_certificates.md)
33. [While 语义与 Hoare 循环不变式](33_while_semantics_and_hoare_invariant_certificates.md)
34. [最弱前置与终止证书](34_weakest_preconditions_and_total_loop_certificates.md)
35. [删掉拉普拉斯矩阵的一行一列，为什么数到了生成树](35_laplacian_cofactors_and_spanning_tree_certificates.md)
36. [给单位流出具证书，再把电阻写成两棵树的比值](36_effective_resistance_and_two_forest_certificates.md)
37. [不重跑原搜索，怎样核验一份强连通分量划分](37_strong_component_two_tree_and_order_certificates.md)
38. [怎样证一条路走得到，也怎样证它确实走不到](38_directed_reachability_table_and_cut_certificates.md)
39. [命中概率的方程解出来以后，怎样确认它真是概率](39_markov_hitting_probability_and_residual_certificates.md)
40. [目标有时永远到不了，成功条件下的耗时怎样计算](40_conditioned_hitting_rewards_and_doob_transform_certificates.md)
41. [整数线性方程与 Smith 证书](41_integer_linear_systems_and_smith_certificates.md)
42. [模线性方程与精确解数](42_modular_linear_systems_and_solution_counts.md)
43. [有理合同与惯性证书](43_rational_congruence_and_inertia_certificates.md)
44. [移位惯性与广义特征值证书](44_shifted_inertia_and_generalized_eigenvalue_certificates.md)
45. [怎样逐节点核对一份自然演绎证明](45_natural_deduction_certificate_checker.md)

- [习题解答](SOLUTIONS.md)
- [形式化校核记录](LEAN_REVIEW.md)
- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)

## 继续阅读

先读第一至第十章，熟悉命题构造、结构归纳、证明项和临时假设。随后可读第四十五章，在纸上运行一个自然演绎检查器，并证明它为何能核对推导。第十一至第十四章把检查的思路用到递归、排序和搜索。学过《数学分析》或《抽象代数》的读者，也可以把本书的声明核对方法用到已有的定理中。

第九、十章区分存在量词与见证数据，比较构造推理、有限 Kripke 模型和经典原理。第十一、十二章分别给出良基递归的纸笔证明与稳定归并排序的完整规格和验证。读过基本方法后，可以结合近年研究导读中的实例，练习核对大型数学库中的声明、假设与证明依赖。

第十三章验证离散边界搜索的可计算规格；第十四章用可靠求值区间和斜率条件证明实根搜索的证书。

第十五章区分线性方程有解见证与无解证书；第十六章用上下两侧的秩证书，验证仿射解族的方向不多也不少。

第十七章以有理消元与行来源给出线性不等式的二择一证书；第十八章证明线性目标的最优匹配、可行射线和近似值差的精确检查。

第十九章用有理平方和及负向量验证半正定性；第二十章把区间上的多项式非负变成可逐系数核对的 Gram 证书。

第二十一章用带负余式的 Sturm 链验证一元多项式隔离和根数完备性；第二十二章用公因式证书与隔离细化决定实代数根的相等、次序及代入符号。

第二十三章扩展带负余式证书，按根上的正负贡献计算符号查询；第二十四章恢复联合符号模式，再以有限单元表核对一元实区间上的判断。

第二十五章定义多元有理 Gram 检查并通过 Newton 支撑限制证明 Motzkin 非平方和；第二十六章以张量 Bernstein 系数误差证明严格正多项式的有限有理盒证书。

第二十七章用唯一余式和 S-多项式恒等式证明可有限核查的 Gröbner 理想成员证书；第二十八章构造标准单项式基与商代数乘法矩阵，区分公共复零点和幂零代数信息。

第二十九章用交替可达给出可独立核对的最大匹配、覆盖与亏缺见证；第三十章用换位圈和差分势构造最小费用指派证书，并检验唯一性及整数误差界。

第三十一章用 Horner 等式和独立 Krylov 列分别核验消去与最小性；第三十二章从逐因子余式认证矩阵投影、直和与分块计算。

第三十三章以有限执行推导验证循环不变式和部分正确性；第三十四章把最弱前置写成最大/最小不动点，再用自然数下降核对结束。

第三十五章用关联子式和根余子式给出生成树权重证书；第三十六章用势与环流核对最小能量，再由标记边得到有效电阻的两分森林比值。

第三十七章用向根和出根的两树及块位次验证强连通分量；第三十八章以凝聚图反向递推表复原原图游走与前向封闭割。

第三十九章用正概率路径与不可达边界给命中方程唯一性和残差证书；第四十章区分普通耗时与成功条件均值，用分子方程和条件链互相核验。

第四十一章以幺模整数逆与 Smith 乘积核验全部整数解和模障碍；第四十二章将各对角约束按最大公因数计数，再处理不同模数的统一和扩展整数证书。

第四十三章以精确非零主元及特殊换基构造任意有理合同证书，核验正负惯性与核；第四十四章通过正定权矩阵的移位惯性精确计数谱值重数、端点及二分区间。
