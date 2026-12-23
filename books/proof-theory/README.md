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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第十章用正规自然演绎给直觉主义蕴涵相继式删除切，第十一章在有限子公式表上寻找无切树或构造有限 Kripke 反模型。第十二章给经典多后件命题系统的无切搜索和反赋值，第十三章将变量遗忘写成有限代换，得到经典命题语言中的一致插值。这里的结论只适用于已经列明的系统与片段。

第十四、十五章从闭项模型取得无等号全称前提的有限矛盾实例，再用最一般合一、因子化与提升证明一阶归结的反驳完备性。

第十六章用有固定参数的初等图在两种语言之间轮流扩张，证明 Robinson 联合一致性；第十七章将跨语言的矛盾压成一条 Craig 插值句，再用两个谓词副本抽出 Beth 显式定义。

第十八章补上第九章强正规化尚未覆盖的 β 汇合与正规式唯一性；第十九章 证明 β、η 交换及简单类型的短正规式和长代表。

第二十章用有限项合一恢复简单类型，说明如何同时得到主上下文与主结果；第二十一章证明受限闭合 let 的独立实例与类型展开等价。

第二十二章把乘法线性相继式中的切拆成较小的切；第二十三章用线性代入、节点下降和可证性对应连接带类型项。
