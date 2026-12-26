# 计算机科学的数学基础

以有限字母表、递归对象、集合和状态迁移为起点，需要逻辑和离散数学。

当前版本为扩写中的阶段稿。

## 正文

1. [有限字、正规语言与确定有限自动机](01_finite_words_and_automata.md)
2. [正规语言的并、交与积自动机](02_regular_language_operations.md)
3. [非确定自动机与子集构造](03_nondeterministic_automata_and_subset_construction.md)
4. [正则语言的抽引引理](04_pumping_lemma_for_regular_languages.md)
5. [上下文无关文法与推导树](05_context_free_grammars_and_derivation_trees.md)
6. [上下文无关文法的 Chomsky 范式](06_chomsky_normal_form.md)
7. [CYK：逐段填表，找回整棵推导树](07_cyk_membership_and_parse_trees.md)
8. [上下文无关语言的抽引与正则限制](08_context_free_pumping_and_regular_intersection.md)
9. [一个栈为什么恰好读出上下文无关语言](09_pushdown_automata_and_grammar_equivalence.md)
10. [把任意栈运行写成配对括号](10_dyck_languages_and_regular_control.md)
11. [文法有没有产出，产出会不会一直变长](11_context_free_language_emptiness_finiteness_and_witnesses.md)
12. [数推导树，还是数不同的字：文法如何给出代数级数](12_parse_tree_counts_and_algebraic_series.md)
13. [读过的开头能不能忘：剩余语言与最少状态](13_residual_languages_and_myhill_nerode.md)
14. [两个状态真的不同吗：分割细化与最短反例](14_dfa_partition_refinement_and_equivalence_certificates.md)
15. [括号告诉机器何时入栈，非确定选择还能留下多少](15_visibly_pushdown_nested_summaries_and_determinization.md)
16. [两套括号规则不一样，能不能找出一条反例词](16_visibly_pushdown_relative_complement_and_witnesses.md)
17. [无限词的 Büchi 接受与套索](17_buchi_infinite_word_runs_and_lasso_certificates.md)
18. [广义 Büchi、轮询与同步乘积](18_generalized_buchi_and_synchronized_product_intersection.md)
19. [确定 Büchi/co-Büchi、前缀拓扑与语言分离](19_deterministic_buchi_cobuchi_and_prefix_obstructions.md)
20. [co-Büchi 的断点确定化与补语言](20_cobuchi_breakpoint_determinization.md)
21. [确定 Muller 接受与无穷出现集合](21_deterministic_muller_acceptance_and_infinitely_recurring_sets.md)
22. [最近出现记录与确定奇偶自动机](22_latest_appearance_records_and_deterministic_parity.md)
23. [Büchi 运行图拒绝秩与剪枝](23_buchi_run_dag_rejection_ranks_and_pruning.md)
24. [非确定 Büchi 秩补语言构造](24_nondeterministic_buchi_rank_complement_construction.md)
25. [把“存在一组位置”做成一列可以抹掉的标记](25_mso_on_finite_words_and_projection.md)
26. [无限字上没有末位，怎么让逻辑句子认出接受运行](26_mso_on_infinite_words_and_buchi_runs.md)
27. [有限图吸引子与 Büchi 博弈](27_finite_graph_attractors_and_buchi_games.md)
28. [有限奇偶博弈的位置决定性](28_finite_parity_games_and_positional_determinacy.md)
29. [每走一步都能跟上：有限迁移系统的互模拟](29_bisimulation_and_finite_branching_certificates.md)
30. [怎样写出分支不同的证据：模态公式与像有限边界](30_modal_logic_and_image_finite_boundary.md)
31. [用区间代替可达集合，哪一头可以错、哪一头不行](31_interval_abstraction_and_sound_invariants.md)
32. [区间一直变大时，怎样停下来而不丢掉保证](32_interval_widening_narrowing_and_termination.md)
33. [把一个词放在中间，才看全它对状态的影响](33_syntactic_monoids_and_aperiodic_transformations.md)
34. [只靠先后和字母，为什么不能坚持数出奇偶](34_first_order_word_logic_and_aperiodicity.md)
35. [加权自动机与有限等价见证](35_weighted_automata_and_finite_equivalence_witnesses.md)
36. [Hankel 秩与最小加权实现](36_hankel_rank_and_minimal_weighted_realizations.md)
37. [proper 级数的卷积及星号实现](37_proper_series_products_and_rational_automata.md)
38. [带权状态消元与有理递推](38_weighted_state_elimination_and_rational_recurrences.md)
39. [同步词的存在性：为什么只比较两个状态就够了](39_synchronizing_words_and_pair_graph_certificates.md)
40. [最短同步词的精确长度：子集图和循环区间反像](40_power_automata_and_exact_cyclic_reset_lengths.md)
41. [怎样证明一段循环会停在正确的状态](41_operational_semantics_and_loop_correctness.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与计算逻辑、组合数学、形式化数学中的归纳对象和证明阅读连接。

两条主线可分别从文法和程序进入。

1. 下推自动机、与上下文无关文法的等价，以及歧义和确定性的区别。
2. 从第四十一章的命令语法与大步求值进入程序语义，再用不变式和下降量证明循环的正确性。类型系统的后续学习可衔接形式化数学与可检查证明。

第九章构造下推自动机和上下文无关文法的双向转换；第十章将栈配对、有限控制和输出分别交给 Dyck 语言、正则限制与字的同态。

第十一章用有限标记和有用依赖图判定文法的空性、有限性与一侧包含；第十二章建立推导树计数方程，并证明其形式生成级数的代数性。

第十三章回到正则语言，用剩余语言给出最小 DFA；第十四章用有限分割实现最小化并为两机比较给出最短反例或闭合证书。

第十五章用良匹配词的入口—出口摘要确定化可见下推机器；第十六章相对良匹配域取补，并用有限饱和判定包含、重建反例。

第十七章将有限字自动机延伸至无限词，用套索认证非空；第十八章轮询多接受集合，并区分在同一运行上满足与同一时刻满足。

第十九章用前缀拓扑区分确定 Büchi 与 co-Büchi 接受；第二十章用两组状态的断点构造确定化非确定 co-Büchi 机，并解释保持一条无限好后缀的原因。

第二十一章用无限复现集合描述确定 Muller 接受、布尔组合与诱导强连通非空证书；第二十二章证明最近出现记录转为确定奇偶接受的正确性。

第二十三章从有限层宽运行图剪枝证明一般 Büchi 拒绝的有限秩见证；第二十四章以逐层秩猜测及偶秩义务断点检查构造补 Büchi 自动机。

第二十五章以标记列投影证明有限字 MSO 与正则语言对应；第二十六章以合法相对补和无界接受状态证明无限字 MSO 与 Büchi 语言对应。

第二十七章以有限图吸引子与两层秩构造 Büchi 回访胜区；第二十八章递归拼接奇偶博弈的两类吸引子与位置策略。

第二十九章用两向匹配与有限分割找出选择发生差异的最少步数；第三十章把差异写成模态公式，并指出无限分支何时不能由各个有限深度推到整体互模拟。

第三十一章用区间Galois插入区分正确性、逐步最佳近似与复合损失；第三十二章用外推保有限结束，再按前不动点证书安全收紧。

第三十三章用双侧语境刻画句法幺半群和非周期变换；第三十四章固定块内偏移，以有限量词秩博弈证明一阶词语言的非周期必要条件。

第三十五章把路径权重化成域上矩阵积，用可达子空间和短词证书比较两台机器；第三十六章以 Hankel 行秩识别最小表示，由可逆有限子表构造初、终向量和字母转移。

第三十七章用分块切口和末尾重启实现词级数的卷积与 proper 星号；第三十八章按内部状态首末访问唯一分解非空路径，证明加权有理级数表示及一元递推等价。

第三十九章以两点距离图刻画确定自动机的同步词存在性及按秩压缩；第四十章用子集图、单步势下界与循环区间反像证明一个循环族的精确最短长度。

第四十一章用有限执行树表示命令求值，证明不变式保证终止结果，并从自然数下降量构造终止树。

第四十二章用绑定索引、避免捕获的代换和按值小步规则，区分布尔函数语言中的值、堵住项与发散。第四十三章证明有类型的弱化与代换、类型保持及闭项进展，并把类型规则读成可执行的静态检查。

[第四十四章](44_strong_normalization_of_typed_lambda_terms.md)把归约扩展到函数体与条件的各子项，用可归约性证明布尔函数语言的良型开项与闭项都没有无限归约链，并推出闭项按值求值终止。

[第四十五章](45_backward_variable_liveness.md)用覆盖前的有限读取见证定义控制流图上的向后变量活跃性，证明工作表计算的最小解，并区分图走法、实际执行和可见副作用。
