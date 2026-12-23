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

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)

[形式化校核记录](LEAN_REVIEW.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

以《数学分析》《抽象代数》的已有定理为练习材料，随章节扩展到类型论与大型证明工程。

第九、十章区分存在量词与见证数据，比较构造推理、有限 Kripke 模型和经典原理。第十一、十二章分别给出良基递归的纸笔证明与稳定归并排序的完整规格和验证。后续可继续研究数学库与证明重构，再进入大型形式化项目的可检查接口和语义审计。

第十三章验证离散边界搜索的可计算规格；第十四章用可靠求值区间和斜率条件证明实根搜索的证书。

第十五章区分线性方程有解见证与无解证书；第十六章用上下两侧的秩证书，验证仿射解族的方向不多也不少。

第十七章以有理消元与行来源给出线性不等式的二择一证书；第十八章证明线性目标的最优匹配、可行射线和近似值差的精确检查。
