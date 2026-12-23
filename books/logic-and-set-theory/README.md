# 数学逻辑与集合论

把常用的集合、关系、函数和无限性放在清楚的数学语言中，逐步建立逻辑先修。

当前版本为扩写中的阶段稿。

## 正文

1. [集合、关系与函数](01_sets_relations_and_functions.md)
2. [可数性与 Cantor 对角论证](02_countability_and_cantor.md)
3. [命题逻辑与真值语义](03_propositional_semantics.md)
4. [一阶语言、结构与量词语义](04_first_order_language_and_semantics.md)
5. [一阶公式的替换与变元绑定](05_substitution_and_variable_binding.md)
6. [自然演绎规则与语义可靠性](06_natural_deduction_and_soundness.md)
7. [量词推导与新变元条件](07_quantifier_rules_and_eigenvariables.md)
8. [前束范式与量词移位](08_prenex_normal_forms.md)
9. [从一致性构造模型：Henkin 完备性](09_henkin_completeness.md)
10. [紧致性与可数初等子结构](10_compactness_and_elementary_substructures.md)
11. [初等图、部分型与初等链](11_elementary_diagrams_and_chains.md)
12. [稠密线序与量词消去](12_dense_orders_and_quantifier_elimination.md)
13. [序数与超限递归](13_ordinals_and_transfinite_recursion.md)
14. [基数比较与选择公理](14_cardinal_comparison_and_choice.md)
15. [从空集一层层往上，为什么每个集合都有秩](15_cumulative_hierarchy_and_rank.md)
16. [检查一批集合论公式，怎样找一个够高的层](16_bounded_absoluteness_and_finite_reflection.md)
17. [只取可定义的子集：从有限集进入可构造层](17_constructible_hierarchy_and_finite_definability.md)
18. [谁先出现，谁先排序：可构造层的良序和有限定义树](18_coherent_well_orders_and_finite_definition_trees.md)
19. [走到序数尽头需要多少步：共尾性与闭无界集](19_cofinality_and_club_diagonal_intersections.md)
20. [把每一点往下标记，会不会有一个标记一直出现](20_stationary_sets_pressing_down_and_successor_splitting.md)
21. [泛型滤子与 Cohen 实数](21_generic_filters_and_cohen_reals.md)
22. [迫使名称与原子真值引理](22_forcing_names_and_atomic_truth.md)
23. [从原子迫使到量词：为何见证可以有许多名字](23_forcing_full_truth_and_maximum_principle.md)
24. [泛型扩展为什么仍是 ZFC 模型](24_forcing_extension_zfc_and_cardinal_collapse.md)
25. [可数链条件：加入更多实数，但不压缩基数](25_ccc_preservation_and_many_cohen_reals.md)
26. [可数闭性：不添实数，却能改变连续统的大小](26_countably_closed_forcing_and_ch.md)
27. [不添可数序列，仍能在驻集里穿入闭无界集](27_countable_elementary_hulls_and_club_shooting.md)
28. [主条件保住哪些驻集](28_master_conditions_properness_and_stationary_sets.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与《形式化数学与可检查证明》并读，后续进入模型论、集合论与范畴逻辑。

后续可沿三条主线阅读：

1. 模型论：类型空间、饱和模型、向上 Löwenheim–Skolem 的一般基数口径。
2. 集合论：第十五、十六章从序数和基数进入累积层级、秩、绝对性与有限反射；第十七、十八章构造 $L$ 的各层，用有限定义树求层的基数，再通向内模型与选择公理专题。
3. 证明论：相继式、构造性推导与类型论。

第十九章回到超限集合论主线，定义共尾性、普通与对角的闭无界交；第二十章用这些工具证明驻集的压低与后继基数上的分拆。

第二十一章从外部可数的传递模型构造泛型滤子与 Cohen 实数；第二十二章按名称的秩递归解释扩展，证明原子迫使的真值引理，并明确相对一致性的其他步骤尚需另证。

第二十三章把真值引理推进到量词以及最大原则；第二十四章以名称逐项验证泛型扩展保持 ZFC，最后用有限函数例子区分序数保持和基数保持。

第二十五章用可数链条件保住基数和共尾性，再用 Δ 系统同时加入多枚 Cohen 实数；第二十六章用可数闭性阻止新的序数序列，同时缩小旧实数集合的基数，得到连续统假设的两种模型。

第二十七章以可数初等壳和封顶条件证明闭无界集穿入迫使的可数分配性；第二十八章用主条件刻画适当迫使的驻集保持，并算出此例中哪些旧驻集保留。
