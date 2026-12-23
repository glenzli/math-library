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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

正交系统不借助终止性即可证明汇合；依赖对则只追踪可能延续的调用来证明终止。第八章用合一模板近似依赖图，以强连通分量及非增解释逐批删对。第九章证明最内依赖链判据，并将最内终止与普通正规化区分。

第十章用有序词给出结合与单位的等式判定；第十一章加入交换和幂等，区别多重集、支持集合与带重复变量的模等式匹配。
