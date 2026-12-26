# 证明论

本书从具体例子进入证明论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [直觉主义蕴涵片段的自然演绎规约](01_introduction_to_proof_theory.md)
2. [同一个前提为什么能用两次](02_sequent_structural_rules.md)
3. [合取前提怎样拆开而不丢失可证性](03_invertible_antecedent_conjunction.md)
4. [原子片段中的切规则消去](04_cut_admissibility_atomic_fragment.md)
5. [合取片段的保高度弱化](05_height_preserving_weakening_small_fragment.md)
6. [保高度收缩与复合切的消去](06_contraction_and_compound_cut.md)
7. [合取与析取：找到证明，或找到反赋值](07_positive_proof_search.md)
8. [从无切树抽取正片段插值式](08_positive_sequent_interpolation.md)
9. [蕴涵自然演绎的强正规化](09_strong_normalization_for_implication.md)
10. [把蕴涵的正规证明搬回相继式，就不必另猜切公式](10_implicational_cut_elimination_through_normal_forms.md)
11. [有限子公式表怎样产出无切树或反模型](11_implicational_saturation_and_countermodels.md)
12. [经典多后件相继式：每次拆开都不必回头](12_classical_multiple_succedent_proof_search.md)
13. [不再提到一个变量：经典命题逻辑的一致插值](13_classical_propositional_forgetting_and_uniform_interpolation.md)
14. [Herbrand 项模型：什么时候只要列出有限多个实例](14_herbrand_term_models_and_finite_witnesses.md)
15. [从闭项反驳回到变量：合一、因子化与归结](15_resolution_unification_and_lifting.md)
16. [怎样拼合两份理论：Robinson 联合一致性](16_robinson_joint_consistency.md)
17. [矛盾中留下哪句话：Craig 插值与 Beth 可定义性](17_craig_interpolation_and_beth_definability.md)
18. [两条规约路径先后不同，为什么仍能碰头](18_parallel_beta_confluence_and_complete_developments.md)
19. [把单纯转发的抽象删掉以后，怎样比较有类型的式](19_eta_commutation_and_canonical_typed_forms.md)
20. [简单类型的约束恢复与主对](20_simple_type_constraint_inference_and_principal_pairs.md)
21. [闭合 let 的独立实例与类型展开](21_closed_let_instances_and_typed_expansion.md)
22. [乘法线性相继式与切消去](22_multiplicative_linear_sequents_and_cut_elimination.md)
23. [线性 λ 项与节点下降](23_linear_lambda_terms_and_size_decreasing_reduction.md)
24. [加法分支为什么可以共用前提而不许复制资源](24_additive_linear_rules_and_cut_elimination.md)
25. [用可选资源束精确计算正线性相继式](25_positive_linear_formulas_and_resource_supports.md)
26. [可重用前提为什么要单独放一边](26_exponentials_and_two_zone_linear_sequents.md)
27. [哪些直觉主义推导要在分支上加叹号](27_intuitionistic_embedding_and_linear_resource_countermodels.md)
28. [把乘法证明画成图：同一组原子怎样接成不同的证明结构](28_multiplicative_proof_structures_and_switching_trees.md)
29. [从切换树找回推导：唯一的 par 怎样决定分割点](29_proof_net_sequentialization_with_at_most_one_par.md)
30. [树边交换与乘法切换的无环依赖](30_switching_trees_and_exchange_dependencies.md)
31. [局部消切与外部原子的路径配对](31_cut_elimination_and_boundary_wiring.md)
32. [单位自由证明网的范畴、复合与张量](32_unit_free_proof_net_category_and_tensor.md)
33. [证明网对偶、边界柯里化与求值](33_boundary_currying_and_multiplicative_duality.md)
34. [有序 Lambek 演算与左右剩余](34_lambek_ordered_contexts_and_residuated_models.md)
35. [有序消切、子公式与有限搜索](35_lambek_cut_elimination_and_finite_proof_search.md)
36. [正规模态逻辑、Löb 公理与有限框架](36_normal_modal_rules_and_loeb_frames.md)
37. [GL 有限型、见证后继与反模型界](37_gl_finite_types_and_countermodel_bounds.md)
38. [守卫替换与方框不动点](38_guarded_modal_substitution_and_box_fixed_points.md)
39. [同时消元与 GL 不动点定理](39_simultaneous_elimination_and_gl_fixed_point_theorem.md)
40. [自然数越算越大，什么量却每次都下降](40_hereditary_bases_and_goodstein_descent.md)
41. [从极限序数往下走，究竟该往哪一级走](41_fundamental_sequences_and_hardy_control.md)
42. [有限类型递归与数值表示](42_finite_type_recursion_and_numeric_representation.md)
43. [系统 T 的可约性与强规范化](43_system_t_reducibility_and_strong_normalization.md)
44. [把公式的编号代回去，怎样得到真正的自指](44_diagonal_lemma_and_rosser_independence.md)
45. [理论若证明“可证就真”，自己必须先证明什么](45_arithmetic_loeb_and_second_incompleteness.md)
46. [给类型也设变量，化简还会保住原来的型吗](46_type_abstraction_erasure_and_subject_reduction.md)
47. [类型可以代入自身，为什么规约还是会停](47_system_f_reducibility_candidates_and_strong_normalization.md)
48. [没有布尔常量和自然数，闭合项还能剩下几种样子](48_system_f_church_data_and_closed_normal_forms.md)
49. [不拆开函数体，能从一个多态型推出多少等式](49_syntactic_relational_parametricity_and_free_theorems.md)
50. [不寻找第一个红项，先求值再读回开项](50_kripke_evaluation_and_readback_of_open_terms.md)
51. [读回形状不够，还要证明它与原开项完全等价](51_nbe_logical_relations_and_beta_eta_decision.md)
52. [单公式 omega 树与标准算术真理](52_omega_formula_trees_and_standard_arithmetic_truth.md)
53. [保留式相继式与递归 omega 搜索](53_persistent_sequents_and_recursive_omega_search.md)
54. [不仅遗忘变量，还要遗忘某些变量的使用方向](54_polarity_sensitive_propositional_interpolation.md)
55. [从归结反证抽取插值电路：证明中的每一步究竟贡献什么](55_resolution_interpolation_and_monotone_circuits.md)
56. [一阶单后件相继式怎样逐步消去切](56_gentzen_cut_elimination_for_single_succedent_sequents.md)
57. [经典一阶消切怎样留下有限见证](57_classical_single_sided_first_order_cut_elimination.md)
58. [经典证明搬进直觉主义以后，结论要改成什么](58_godel_gentzen_negative_translation.md)
59. [什么时候能从直觉主义证明里读出一支和一个见证](59_harrop_disjunction_and_existence_extraction.md)
60. [一棵无切证明到底读了哪些 Horn 实例](60_horn_forward_closures_and_cut_free_certificates.md)
61. [一条全称引理能省下多少证明节点](61_quantified_cuts_and_exponential_horn_proof_size.md)
62. [判断有限个闭等式，只需要记录哪些项](62_finite_congruence_closure_and_ground_equality.md)
63. [等式与 Horn 规则怎样轮流触发](63_ground_horn_equality_and_joint_closure.md)
64. [项可以无限多，哪一步仍能给出有限证据](64_universal_horn_finite_stages_and_term_quotients.md)
65. [有一个对象，什么时候就能写出一个项](65_initial_term_models_and_positive_existential_witnesses.md)
66. [把闭公式拆到文字以后，怎样检查相等的项](66_ground_tableaux_with_congruence_certificates.md)
67. [只在公共常量处重合，两份模型还能拼起来吗](67_constant_diagram_amalgamation_and_interpolation.md)
68. [可以拼合的不只是公共常量，还有它们造出的项](68_common_term_amalgamation_with_functions.md)
69. [无限公共项图，为什么总有有限一层足以分开](69_finite_depth_ground_interpolation.md)
70. [无切树如何逐节点写出极性插值式](70_cut_free_lyndon_interpolants_for_classical_proofs.md)
71. [直觉主义消去蕴涵时，为什么要交换一次左右](71_maehara_interpolation_for_intuitionistic_proofs.md)
72. [插值式从别处借了名字，怎样再把名字绑定起来](72_relational_classical_interpolation_and_names.md)
73. [直觉主义一阶插值中，见证到底来自哪一侧](73_relational_intuitionistic_interpolation_and_quantifiers.md)
74. [只有一元关系且没有等号时，多少对象就足够](74_monadic_types_without_equality.md)
75. [能写下不等号以后，为什么仍只需有限多个代表](75_monadic_equality_and_quantifier_rank.md)
76. [截断类型表不仅能检查模型，还能写成一条公式](76_monadic_counting_profiles_and_rank_normal_forms.md)
77. [有限回合的选点游戏，怎样检验量词能够分辨什么](77_finite_round_games_and_rank_equivalence.md)
78. [有限线序中，多一个元素要问几次才看得见](78_finite_linear_order_games_and_gap_thresholds.md)
79. [把计数句从逐个数，改成向两侧平衡地问](79_balanced_interval_counting_and_rank_optimality.md)
80. [一个大任务分出许多小任务，什么量才真的在下降](80_finite_multiset_ordinal_descent.md)
81. [消切虽然终止，还能估计新证明有多高吗](81_gentzen_cut_height_majorants.md)
82. [有限子公式中，怎样造出直觉主义命题逻辑的全部反模型见证](82_finite_intuitionistic_prime_contexts.md)
83. [把反模型变成树时，哪些分支和层数真的不能省](83_intuitionistic_tree_countermodels_and_height.md)
84. [给直觉主义推导加上一条公理，为什么所有未来世界都可以排成直线](84_godel_dummett_linear_kripke_completeness.md)
85. [线性信息世界可以用多少级真值表示](85_finite_godel_chains_and_sharp_degrees.md)
86. [经典命题证明何时只须给结论添两层否定](86_glivenko_and_stable_conclusions.md)
87. [双重否定究竟把哪些直觉主义真值压成了布尔真值](87_double_negation_nucleus_and_booleanization.md)
88. [用方框把经典的局部真假变成直觉主义的持久信息](88_godel_modal_translation_and_persistence.md)
89. [从一条不能证明的模态公式造出有限自反传递反模型](89_s4_canonical_models_and_transitive_filtration.md)
90. [把一条大公式拆成许多小子句，为什么不必指数地展开](90_definitional_cnf_and_unique_extensions.md)
91. [归结证明的最少叶子，为什么等于找冲突的最少决策分支](91_tree_resolution_and_falsifying_decision_trees.md)
92. [把一个命题字母消掉时，到底要保留哪些归结结果](92_davis_putnam_projection_and_resolution_elimination.md)
93. [变量消元的图宽度，怎样限制归结证明的子句宽度和规模](93_elimination_width_and_resolution_size.md)
94. [把字母图拆成许多小袋，为什么恰好描述最好的消元宽度](94_tree_decompositions_and_exact_elimination_width.md)
95. [沿分解树计算边界赋值，怎样判断整个子句系统可否满足](95_tree_decomposition_satisfiability_tables.md)
96. [当所有子句只有两个文字时，矛盾为何会成为图上的双向路径](96_binary_clause_implication_graphs_and_refutations.md)
97. [哪些布尔关系能够完全由二元子句表示](97_majority_closed_relations_and_binary_clause_definability.md)
98. [Horn 子句为何有最小模型，哪些模型关系又能够由 Horn 子句描述](98_horn_definability_and_least_models.md)
99. [异或关系的反证为什么可以用几条等式相加得到](99_affine_boolean_relations_and_linear_certificates.md)
100. [把子句系统的不相容写成一个多项式等式](100_boolean_quotient_and_polynomial_infeasibility_certificates.md)
101. [子句归结的每一步，能否保持小次数地搬到多项式证明中](101_resolution_simulation_by_boolean_polynomial_calculus.md)
102. [从一个布尔函数的值表，怎样看出最少需要多少代数次数](102_boolean_function_degree_and_finite_differences.md)
103. [一个看起来只有一次的矛盾方程，为什么证书次数仍可能很高](103_degree_bounded_certificates_and_nonintegral_cardinality.md)
104. [一个低次布尔多项式，最少要在多少赋值上非零](104_boolean_polynomial_support_and_sharp_degree.md)
105. [平方和证书的非负性，怎样被低次数的矩条件检验和阻挡](105_sums_of_squares_and_affine_moment_obstructions.md)
106. [只记录少数变量的概率分布，能够替代完整模型吗](106_local_marginals_and_boolean_moment_relaxations.md)
107. [局部概率何时能拼成全局模型，以及多看一个字母为何打破环上的假解](107_tree_gluing_and_signed_cycle_relaxation_gap.md)
108. [为何找不到窄归结反证，可以由一个有限部分赋值策略来证明](108_resolution_width_and_partial_assignment_games.md)
109. [奇偶矛盾在图上移动时，归结证明为什么必须变宽](109_tseitin_parity_and_balanced_cut_width_bounds.md)
110. [同样一棵归结证明树，先计算哪个分支会改变需要保留的节点数](110_tree_proof_memory_and_strahler_number.md)
111. [共享节点若允许删除后重算，能多节省多少存储位置](111_shared_proof_dag_recomputation_tradeoff.md)
112. [为什么归纳、最小反例和严格下降可以承担同样的证明责任](112_induction_schemas_least_number_and_descent.md)
113. [每个可定义集合都有最小元素的算术模型，为何仍可能有无限下降链](113_nonstandard_arithmetic_and_overspill.md)
114. [初始子结构与有界公式的真值绝对性](114_bounded_arithmetic_formulas_and_initial_substructures.md)
115. [受限公式类的归纳、对偶最小化与反向传播](115_formula_class_induction_and_dual_minimization.md)
116. [从逐点存在到统一见证上界：有界汇集](116_bounded_collection_from_one_block_induction.md)
117. [有界量词怎样被归并到一个无界量词块](117_bounded_quantifiers_and_existential_block_normalization.md)
118. [初始子结构能够继承哪些受限算术原理](118_initial_cuts_inherit_bounded_induction_and_collection.md)
119. [共尾有界初等嵌入与前两层量词绝对性](119_cofinal_bounded_elementary_embeddings_and_two_blocks.md)
120. [全汇集与任意有限量词交替层的有界闭包](120_full_collection_and_bounded_closure_of_quantifier_levels.md)
121. [从有界初等到完全初等：共尾嵌入的逐层证明](121_cofinal_elementarity_via_all_finite_quantifier_levels.md)
122. [最小见证函数与算术模型中的初等壳](122_least_witness_skolem_hulls_in_arithmetic.md)
123. [可数递归饱和算术模型的构造](123_countable_recursively_saturated_arithmetic_extensions.md)
124. [可定义闭包与递归饱和给出的外部界](124_definable_closure_and_saturation_bounds.md)
125. [非标准整数的标准二进制迹与递归饱和树路径](125_standard_binary_traces_and_tree_paths_in_saturated_models.md)
126. [标准系统的相对可计算闭包与公式真值列编码](126_standard_systems_relative_computability_and_type_coding.md)
127. [可数递归饱和算术模型的来回构造与分类](127_back_and_forth_classification_of_countable_saturated_arithmetic.md)
128. [有限序列的算术编码与计算记录的存在量词表示](128_beta_sequence_codes_and_sigma_one_computation.md)
129. [统一算术量词层谓词与逐层严格性](129_universal_arithmetic_hierarchy_predicates_and_strictness.md)
130. [可计算归约下的算术层完备性](130_computable_preimages_and_arithmetic_level_completeness.md)
131. [真单块存在句的有限证明与算术真理集的无层界](131_sigma_one_completeness_and_nonarithmetical_truth.md)
132. [反复加入一致性断言的严格证明进程](132_finite_consistency_progressions_and_effective_limits.md)
133. [局部反射、统一反射与一致性的不同强度](133_local_uniform_reflection_and_omega_inconsistency.md)
134. [定义扩张为何增加表达方式而不增加旧语言定理](134_definitional_extensions_and_elimination_of_new_symbols.md)
135. [Skolem 见证扩张与前束存在量词的消去](135_skolemization_equisatisfiability_and_conservative_witness_extensions.md)
136. [可定义商结构的解释与公式翻译](136_definable_quotient_interpretations_and_relative_consistency.md)
137. [从有序自然数半环解释整数环](137_integer_group_completion_as_an_arithmetic_interpretation.md)
138. [商解释的复合、可定义同构与双向解释](138_composition_of_quotient_interpretations_and_biinterpretability.md)
139. [非负半环与离散有序整环的双向解释](139_positive_cone_and_integer_ring_biinterpretation.md)
140. [稠密无端点线性序中的精确量词消去](140_quantifier_elimination_for_dense_linear_orders.md)
141. [非平凡可除有序交换群的线性量词消去](141_quantifier_elimination_in_divisible_ordered_abelian_groups.md)
142. [Presburger 算术：同余条件与整数线性量词消去](142_presburger_congruences_and_effective_quantifier_elimination.md)
143. [Presburger 算术的一元可定义集合与最终周期性](143_presburger_unary_periodicity_and_nondefinability_of_multiplication.md)
144. [Dickson 引理与非负整数线性方程组](144_dickson_lemma_and_nonnegative_linear_diophantine_systems.md)
145. [多维 Presburger 可定义集合与半线性表示](145_presburger_semilinear_sets_and_effective_finite_descriptions.md)
146. [Presburger 可定义函数与剩余类上的最终仿射性](146_presburger_functions_and_eventual_affinity_on_residue_classes.md)
147. [Presburger 可定义选择与多变量线性增长界](147_presburger_definable_choice_and_multivariable_linear_growth.md)
148. [数字自动机与整数线性等式的有界进位](148_digit_automata_and_bounded_carry_for_linear_equations.md)
149. [同步自动机的补零投影与 Presburger 判定](149_synchronous_automata_projection_and_presburger_decision.md)
150. [代数闭域中的参数多项式消元](150_algebraically_closed_fields_and_parametric_polynomial_elimination.md)
151. [代数闭域的量词消去、强极小性与可定义闭包](151_quantifier_elimination_and_definable_closure_in_algebraically_closed_fields.md)
152. [代数闭域中的完全型与多项式素理想](152_algebraically_closed_field_types_and_prime_ideals.md)
153. [从 Dickson 引理到 Hilbert 基础定理与可数型](153_hilbert_basis_via_dickson_and_omega_stability_of_acf.md)
154. [超越基、代数扩张嵌入与代数闭域的范畴性](154_transcendence_bases_and_categoricity_of_algebraically_closed_fields.md)
155. [代数闭域的饱和性与超越次数](155_saturation_and_transcendence_degree_in_algebraically_closed_fields.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第十章用正规自然演绎给直觉主义蕴涵相继式删除切。读过第二至第六章的结构规则和局部归约后，可把第十章的集合前件接到第五十六章，学习完整命题联结词和无等号一阶量词的 Gentzen 型消切，并把无切树搬回显式弱化、收缩与交换的演算。第十一章在有限子公式表上寻找蕴涵片段的无切树或有限 Kripke 反模型。第十二章给经典多后件命题系统的无切搜索和反赋值，第十三章将变量遗忘写成有限代换，得到经典命题语言中的一致插值。

第五十七章把经典多后件写成单侧相继式，证明无等号一阶消切，并从只有存在式的端相继式提取有限见证。第十四、十五章从闭项模型取得无等号全称前提的有限矛盾实例，再用最一般合一、因子化与提升证明一阶归结的反驳完备性。

第十六章用有固定参数的初等图在两种语言之间轮流扩张，证明 Robinson 联合一致性；第十七章将跨语言的矛盾压成一条 Craig 插值句，再用两个谓词副本抽出 Beth 显式定义。

第十八章补上第九章强正规化尚未覆盖的 β 汇合与正规式唯一性；第十九章 证明 β、η 交换及简单类型的短正规式和长代表。

第二十章用有限项合一恢复简单类型，说明如何同时得到主上下文与主结果；第二十一章证明受限闭合 let 的独立实例与类型展开等价。

第二十二章把乘法线性相继式中的切拆成较小的切；第二十三章用线性代入、节点下降和可证性对应连接带类型项。

第二十四章加入加法分支并严格处理两类会复制子证明的切交换；第二十五章把正片段解释为有限资源多重集的支撑，证明支撑包含即是可证性，并指出这一判据在何处停止。

第二十六章分开可重用与线性前提，证明两种指数相继式的可证性等价；第二十七章用指数嵌入直觉主义推导，再以整数加法模型反证未授权的复制、丢弃和提升。

第二十八章把乘法证明的原子匹配画成带切换的图，并证明无切推导总给树；第二十九章在至多一个 par 的情形由切换树反向构造完整推导。

第三十章用一棵基准树与其换边依赖图检查任意多个 par 的切换，不把检验当作一般序列化。第三十一章证明图上局部消切保持切换树，并用外部叶之间的路径判定最终公理匹配。

第三十二章以外部原子路径给出证明网的合成、恒等及张量并排律；第三十三章由重新包装边界证明对偶、柯里化双射、对输入输出的自然性及求值。

第三十四章用两条不同方向的余量不等式解释有序 Lambek 演算并构造代数模型；第三十五章逐项核对主要消切的输入次序，由严格递减的重度证明有限搜索。

第三十六章用最靠后的反例验证 Löb 公理；第三十七章使正方框沿边严格增长，同时为每个假方框补上见证，得到 GL 有限反模型和尺寸界。

第三十八章用生成锥证明有守卫的替换和方框不动点；第三十九章以同时消元证明 de Jongh–Sambin 定理及其同步方程推广。

第四十章以遗传底数的不变量证明 Goodstein 过程终止；第四十一章指定极限序数的基本序列，严格区分下降次数、自然数输出和 Goodstein 借位。

第四十二章把递归下标与结果类型分开，给出一阶原始递归表示及函数值迭代；第四十三章验证递归保持可约性，证明任意化简次序都终止、闭数值的数字读数唯一。

第四十四章用算术对角构造和有限证明编号比较推出 Rosser 型第一不完备；第四十五章用标准可证性导出条件推出 Löb 与第二不完备，并分清标准检查和模型内见证。

第四十六章给 System F 的类型构造与应用分别定型，证明两种代入及保型性；第四十七章遍历规约候选集，用擦除和类型节点下降分别控制两种规约。

第四十八章依显式正规头分类多态布尔和 Church 迭代式；第四十九章在闭合带型项的类上证明关系抽象，固定双边类型与关系槽推出图关系等式。

第五十章按世界求值并读回开项的 η 长形，明确新变量的层号；第五十一章以逻辑关系证明正确性与 βη 判等，并复原已经正规化的输入。

第五十二章以有穷逻辑深度的单公式 omega 树刻画标准自然数真理，并说明递归析取选择的障碍；第五十三章用公平有限队列的保留式相继式构造递归规范树，由真公式下降证明良基性。

第五十四章用真值拼接给经典命题极性插值的两种极端范式；第五十五章沿归结证明图抽取共享布尔电路，并在共同变量极性相反时保持单调门结构。

第五十八章逐条搬运经典一阶规则，说明负翻译在保留经典真值时怎样改变析取和存在后件。第五十九章用 Harrop 前提限制可遇到的左规则，从未翻译的直觉主义结论抽取一支证明和实际见证。

第六十章用确定 Horn 规则的正向闭包核对无切证明真正读取的闭实例；第六十一章以二叉规则族对照无量词切的实例下界与有全称切的线性节点构造。

第六十二章用子项封闭表构造最小同余及同一有限反模型；第六十三章把这个同余与闭 Horn 事实联合起来，逐项检查函数、关系与禁止规则。

第六十四章用有限深度的递增闭包接成全称 Horn 的闭项模型；第六十五章用闭项模型的唯一同态从正存在结论读出见证、析取支及有限实例证据。

第六十六章在闭解析表末端用同余合并验证等号和带相等参数的关系冲突；第六十七章通过公共常量图的有限拼合构造无正元函数闭式的插值。

第六十八章用公共闭项生成的部分对齐带函数的模型并给出深度下界；第六十九章从闭文字紧致性找出有限分离层，构造含未解释函数的闭式插值。

第七十章沿经典无切树构造带正负极性限制的插值式；第七十一章用单后件的分组归纳，在蕴涵左规则中交换前件方向，得到直觉主义的同类构造。

第七十二章在无正元函数的经典一阶证明中抽象掉局部使用的私名；第七十三章分别用单后件的全称和存在规则重建带极性限制的一阶关系句插值。

第七十四章将无等号的一元关系结构压到有限个对象类型上；第七十五章加入等号后，按量词深度保留每类的截断计数，得到有限模型和最小域大小的锐界。

第七十六章将一元截断类型表写成定量公式，给出级数相同的正规形；第七十七章用有限等价代表证明一般有限关系签名的游戏与量词级数等价。

第七十八章精确计算有限线序的有限回合间距门槛；第七十九章用平衡区间分割导出对数量词级数计数式、最优性和有限线序正规形。

第八十章以有限多重集 Cantor 正规形刻画下降及有界分支的步骤预算；第八十一章逐一核对 Gentzen 消切主规则，建立同背景切和整树消切的高度上界。

第八十二章在有限子公式表构造完整直觉主义命题证明搜索与素上下文反模型；第八十三章逐个保留失败蕴涵的见证生成有限树，并证明分支和深度的独立下界。

第八十四章由全语言素理论与有限迹构造 Gödel–Dummett 线性中间逻辑的有限 Kripke 完备性；第八十五章给出有限 Gödel 真值链计算、字母数量控制的判定及其最坏情形精确性。

第八十六章通过完整文字赋值与稳定的分类讨论证明命题 Glivenko 定理及有限前件版本；第八十七章建立 Heyting 代数双否定核、正则布尔化及蕴涵的精确搬运等式。

第八十八章以方框最大持久化及预序取商建立 Gödel 模态翻译真值等价；第八十九章给出 S4 典范完备性、保传递有限过滤，并完成命题直觉主义可证性的模态嵌入。

第九十章给定义式 CNF 的唯一延拓和原语言指数下界；第九十一章建立树形归结与寻找原冲突决策树的精确叶数、高度对应，并计算矛盾传递链的最优代价。

第九十二章证明 Davis–Putnam 消元精确保留剩余字母的可延拓赋值并重建归结证据；第九十三章用消元填边图的团不变量建立共享归结证明宽度和节点规模界。

第九十四章从消元袋与叶袋两方向构造精确的最小消元宽度和树宽等价；第九十五章证明团同袋及分隔集一致性，建立树分解上的满足性边界表与规模界。

第九十六章以文字蕴涵图的强连通分量判定二元 CNF 并提取线性规模树形归结反证；第九十七章证明多数闭包恰刻画二元可定义布尔关系，及其存在投影和局部赋值延拓性质。

第九十八章证明交闭合精确刻画 Horn 可定义性，并用前向闭包取得最小模型与矛盾证据；第九十九章证明三元异或闭合等价于二元域仿射可定义性，建立带来源的线性反证、模型计数和投影闭包。

第一百章在布尔商环建立唯一多线性代表、指示函数及不可满足多项式证书；第一百零一章构造逐归结节点的多项式演算模拟，量化原子句宽度和节点数量给出的次数与证明行数界。

第一百零二章用子集反演和有限差分精确判定布尔函数次数及系数域依赖；第一百零三章从逆函数和低次数对偶泛函两方向证明非整数基数约束的最佳静态证书次数。

第一百零四章建立任意域布尔多项式支撑的精确次数下界；第一百零五章从有限布尔非负函数的平方表示和线性矩泛函得到平方因子次数界及非整数计数的一阶平方和严格阻碍。

第一百零六章建立布尔局部边缘表与非负指示矩松弛的等价；第一百零七章证明树分解上的概率拼接和树宽精确层，求出奇符号环的二阶可行、三阶不可行间隙。

第一百零八章建立部分赋值有限记忆策略与归结宽度的精确对应及候选删减算法；第一百零九章通过图奇偶缺陷沿未赋值路径移动，证明由平衡割控制的归结宽度真实下界。

第一百一十章证明固定二元证明树的最小原子替换存储峰值恰等于 Strahler 数；第一百一十一章定量分析共享依赖图的单次计算与重算缓存权衡，求出各容量下的精确最小计算次数。

第一百一十二章在明确离散序公理上证明普通归纳、完全归纳、最小数及可定义下降模式等价；第一百一十三章从紧致性构造非标准算术模型并证标准段不可定义、溢出欠溢出与外部下降区分。

第一百一十四章证明初始子结构的有界公式绝对性、无界单向传播和非标准幂初始段；第一百一十五章在明确的对偶闭包与四条算术加法条件下证明受限归纳、最小数和反向传播等价。

第一百一十六章从一块无界存在的归纳模式建立有界矩阵及隐藏见证的统一汇集；第一百一十七章构造正负生成类的单块规范形并证明四种受限归纳模式等价，明确避免循环使用汇集。

第一百一十八章证明初始子结构保有界归纳与有界汇集，并精确识别最小公共界的归属；第一百一十九章建立共尾有界初等蕴涵单块初等，结合多坐标汇集与统一反例检测界推进至两块。

第一百二十章从全归纳推出全汇集模式，并证明任意有限前束交替层的同层有界闭包；第一百二十一章从共尾与有界初等逐层反映全部一阶公式，得到全汇集条件下的 Gaifman 共尾初等定理。

第一百二十二章由初等见证判据和全最小数函数构造最小初等 Skolem 壳及真算术标准子模型；第一百二十三章利用初等图、可数壳和两层初等链构造可数递归饱和初等扩张。

第一百二十四章证明定义闭包等于 Skolem 壳，并用递归饱和给有限参数壳统一界；第一百二十五章构造标准二进制迹，证明可计算集合编码、布尔闭包及编码无限二叉树路径，并给可数模型的未实现类型。

第一百二十六章用有限查询记录证明标准系统的 Turing 理想、Scott 集合和有限参数真值列编码；第一百二十七章跨模型传递完整类型，以来回构造分类可数递归饱和算术模型并刻画有限参数固定点。

第一百二十八章由中国剩余构造 Gödel 余数序列码并建立有限寄存器运行的一块存在表示与可判定关系双表示；第一百二十九章用统一有界矩阵求值和末块极性合并构造固定层统一谓词，对角证明算术层级的同层分离和相邻真包含。

第一百三十章建立正负算术层可计算预像闭包及统一谓词配对集合的多对一完备性；第一百三十一章证明标准参数有界求值的有限证明、真单块存在完备性、真算术非算术可定义及非递归可枚举。

第一百三十二章建立严格一致性有限进程与有效可枚举的极限、区分可靠与仅一致的扩张；第一百三十三章区分局部和统一反射，证明与标准可靠性及ω一致性的关系和一致但反射扩张不一致的例子。

第一百三十四章建立谓词及总单值函数定义的唯一模型扩充、保守性与复合项消去；第一百三十五章证明 Skolem 见证扩张和前束式化的等可满足性、依赖约束及原语言后承保持。

第一百三十六章建立可定义商结构的项值图、公式翻译、真值引理及相对一致性；第一百三十七章以可消去非负半环的形式差构造离散有序整环，落实算术对环理论的商解释。

第一百三十八章证明商解释复合的维数与显式同构、相对一致性传递及相互解释与可定义恢复的区分；第一百三十九章建立非负锥和形式差环的双向解释、可定义恢复与 PA/非负环归纳的相互转化。

第一百四十章以有限区间交叉条件证明稠密无端点线性序有效量词消去及初等嵌入；第一百四十一章以线性项、正分母及上下界消去证明非平凡可除有序交换群的原语言量词消去，及整数不可消去反例。

第一百四十二章用系数公倍数、同余缩放和最近标准余数位移证明 Presburger 量词消去；第一百四十三章证明闭句可判定完备、一元集合双尾最终周期的充要刻画及平方乘法不可定义。

第一百四十四章以逐坐标偏序的 Dickson 引理、非零极小齐次解和良基归纳证明非负整数线性方程组的有限平移生成；第一百四十五章通过量词消去、松弛变量、同余商和投影证明 Presburger 可定义集合的半线性刻画及有效有限表示算法。

第一百四十六章由一维生成幺半群尾部、图像单值的斜率一致性证明一元 Presburger 部分函数的分剩余类最终仿射刻画；第一百四十七章建立良序可定义选择、多变量线性增长界、小见证及有限纤维计数上界，并区分可定义计数。

第一百四十八章构造同步低位二进制数字自动机，用有界整数进位不变式精确检查固定线性等式；第一百四十九章建立布尔闭包、子集构造、补零存在投影及 Presburger 自动机判定，并证明数字正则语言的严格额外表达能力。

第一百五十章证明代数闭域的公因子避根判据、分支式参数多项式除法和单变量合取消元；第一百五十一章推出完整量词消去、固定特征的完备性和初等嵌入、强极小性，以及模型论代数闭包与正特征纯不可分可定义闭包的精确刻画。

第一百五十二章以参数多项式零关系、张量积极大理想拼合和分式域构造证明完全型与素理想双射；第一百五十三章以分次字典序良基下降和 Dickson 极小首项指数证明 Hilbert 基础定理、理想升链及代数闭域的 omega 稳定性。

第一百五十四章由代数闭包交换性质证明超越基基数唯一，以代数域嵌入延拓完成代数闭域同构分类和不可数范畴性；第一百五十五章通过参数外的有限超越资源及素理想实现证明代数闭域饱和性与超越次数的精确等价关系。
