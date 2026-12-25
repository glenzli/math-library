# 项重写理论

本书从具体例子进入项重写理论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [局部汇合何时足以保证唯一正规形](01_introduction_to_term_rewriting_theory.md)
2. [替换次序怎样保证归约停下来](02_rewrite_orderings.md)
3. [怎样给一套不完备的改写规则补上一条规则](03_completion_critical_example.md)
4. [一阶项的合一与最一般代换](04_first_order_unification_and_mgu.md)
5. [用临界对检查局部汇合](05_critical_pairs_and_local_confluence.md)
6. [正交重写与平行归约](06_orthogonal_rewriting_and_parallel_reduction.md)
7. [依赖对与终止性](07_dependency_pairs_and_termination.md)
8. [依赖图的强连通分量与链的删减](08_dependency_graph_components_and_chain_pruning.md)
9. [最内优先终止与正规参数](09_innermost_termination_and_normal_arguments.md)

10. [把括号挪到右边，能不能用来判相等](10_equational_congruence_and_word_normal_forms.md)
11. [交换顺序之后，哪里还能分辨两个词](11_commutativity_multisets_and_quotient_matching.md)
12. [改写右边变成一串线性组合，还能查菱形吗](12_linear_word_reductions_and_diamond_criterion.md)
13. [把微分挪过乘法时，为什么会多出低阶项](13_weyl_normal_ordering_and_polynomial_representation.md)
14. [没有变量的等式，可以只在有限个子项里合并](14_finite_ground_congruence_closure_and_quotient_models.md)
15. [等号与不等号冲突时，怎样找出真正的理由](15_ground_euf_conflict_explanations_and_boolean_satisfiability.md)
16. [哪些可重写的树能用有限状态认出来](16_recognizable_tree_languages_and_linear_redexes.md)
17. [有限饱和怎样读出无变量重写的全部后代](17_ground_rewriting_saturation_and_exact_reachability.md)
18. [多项式解释与精确规则方向](18_polynomial_interpretations_and_exact_orientation_checks.md)
19. [上三角矩阵解释与多项式步数](19_triangular_matrix_interpretations_and_polynomial_derivation_bounds.md)
20. [字典路径序与项树的良基性](20_lexicographic_path_order_and_well_foundedness.md)
21. [嵌套 Ackermann 改写与步数下界](21_nested_ackermann_rewriting_and_derivation_growth.md)
22. [Higman 字嵌入、良拟序与有限禁止模式](22_higman_subsequence_order_and_finite_obstructions.md)
23. [Kruskal 有序树嵌入与有限模式基](23_kruskal_ordered_tree_embeddings_and_finite_bases.md)
24. [Dickson 引理：用坐标反链表示无限多重集模式](24_dickson_multiset_order_and_explicit_antichain_operations.md)
25. [从向上闭的目标倒着计算：多重集改写的有限饱和](25_vector_multiset_rewriting_and_backward_upset_closure.md)
26. [正则项树与有序槽展开](26_regular_term_trees_and_ordered_unfoldings.md)
27. [循环合一与有限图主解](27_cyclic_unification_and_principal_graph_solutions.md)
28. [事情先分给哪棵子树，会改变哪些树能被识别](28_top_down_tree_automata_and_path_closure.md)
29. [用三份根读数，核对换枝后会不会拒绝](29_subtree_exchange_and_triple_state_certificates.md)
30. [把树放进哪一个槽，才能区分两个根状态](30_tree_myhill_nerode_and_hole_depth_minimization.md)
31. [看见环不等于可无限增长，哪些环真能泵高树](31_productive_cycles_and_finite_tree_language_certificates.md)
32. [只确定有限深度，怎样得到一棵真正的无穷项树](32_infinite_ranked_terms_and_prefix_completion.md)
33. [极限看起来已停了，为什么还要记每一步改在多深](33_strong_infinitary_reductions_and_normal_form_limits.md)
34. [大小变化图与参数下降轨迹](34_size_change_graphs_and_thread_descent.md)
35. [幂等闭包与大小变化终止判据](35_idempotent_size_change_closure_and_ramsey_criterion.md)
36. [有限多重集替换的下降：从一次消去到整片替换森林](36_multiset_extension_and_replacement_forests.md)
37. [参数交换不破坏下降：在置换等价类上构造多重集路径序](37_multiset_path_order_on_permutation_classes.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

正交系统不借助终止性即可证明汇合；依赖对则只追踪可能延续的调用来证明终止。第八章用合一模板近似依赖图，以强连通分量及非增解释逐批删对。第九章证明最内依赖链判据，并将最内终止与普通正规化区分。

第十章用有序词给出结合与单位的等式判定，并借助逐条见证核对补完后的规则是否保持原等式；第十一章加入交换和幂等，区别多重集、支持集合与带重复变量的模等式匹配。

第十八章用自然数多项式解释核对包含复制的重写方向；第十九章用上三角矩阵解释将局部下降变为树大小的多项式步数保证。

第二十二章用最短坏序列证明 Higman 引理，并得到有限禁止子序列与识别过程；第二十三章先证明坏树序列的孩子集良拟序，再由字嵌入推出 Kruskal 树定理及有限模式基。

第二十六章按有序槽辨认有限图展开的正则项树；第二十七章用向下饱和读出循环合一的参数化主解，并区分根冲突和仅无有限项解。

第二十八章用带祖先和槽位的路径闭包刻画确定下行树机；第二十九章用可重放的换枝与三状态图检验这项性质，并给出见证高度界。

第三十章用单孔商和固定槽动作最小化自底向上树机；第三十一章先固定可产旁枝，再用有用环证无限、最长路径给有限语言的精确高度。

第三十二章稳定有限前缀并完备化秩项树；第三十三章区分无穷规约的度量连续和深度强收敛，证明左线性正规项集闭并给非线性反例。

第三十四章以有类型的参数比较图追踪跨位置下降；第三十五章用有限饱和和无穷着色证明幂等回路判据，并区分抽象失败与真实不终止。

第三十六章用净差额与逐出现的替换森林证明多重集扩张良基；第三十七章把子项排列视为置换类，逐层证明多重集路径序的严格性、代换与终止。
