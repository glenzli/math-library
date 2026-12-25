# 组合博弈论

本书从具体例子进入组合博弈论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [组合博弈论的对象与第一个例子](01_introduction_to_combinatorial_game_theory.md)
2. [有限公平组合游戏的异或合成](02_sprague_grundy_finite_sums.md)
3. [游戏的可达图有环时异或公式哪里失效](03_mex_cycle_counterexamples.md)
4. [有限非公平博弈的加法与偏序](04_partizan_games_and_order.md)
5. [二进有理数与最简单的中间值](05_dyadic_numbers_and_simplicity.md)
6. [删去支配选项，绕过可逆选项](06_dominated_and_reversible_options.md)
7. [规范形的唯一性和正无穷小](07_canonical_forms_and_infinitesimals.md)
8. [反常制 Nim 与可替换的局面](08_misere_nim_and_its_outcome_quotient.md)
9. [减法游戏的有限周期与反常制偏移](09_subtraction_games_periodicity_and_misere_shift.md)
10. [开关的两个端点与合局的温度](10_switches_and_pairwise_temperature.md)
11. [有限开关和的交错阈值与降温](11_alternating_switch_sums_and_cooling.md)
12. [Wythoff 博弈与 Beatty 互补](12_wythoff_positions_and_beatty_partitions.md)
13. [放宽对角走法：带宽与一步必胜策略](13_wythoff_move_bandwidth_and_winning_choices.md)
14. [一个动作把长排拆成两截，周期怎样证明](14_take_and_break_kayles_period_certificate.md)
15. [同一串点，删去邻点后为什么会变成另一个游戏](15_node_kayles_on_graphs_paths_and_cycles.md)
16. [绿色 Hackenbush：竖起一条边与并接一条枝不是同一运算](16_green_hackenbush_rooted_trees_and_cycles.md)
17. [蓝红 Hackenbush 路径怎样写出一个二进数](17_blue_red_hackenbush_signed_binary_values.md)
18. [下面一层能掀掉上面，标签怎样改变](18_ordinal_sums_and_complement_mex.md)
19. [必须一起走的几局，为什么由最短的一局决定](19_short_conjunctive_compounds_and_remoteness.md)
20. [巧克力切块：整块先手能赢，但该先切哪一角](20_finite_poset_chomp_and_strategy_stealing.md)
21. [顶行越加越长，双行棋的每个 Grundy 值怎样出现](21_chomp_row_extensions_and_exact_grundy_values.md)
22. [蓝红 Hackenbush 的任意有限图为什么仍是数](22_red_blue_hackenbush_graph_number_theorem.md)
23. [非公平序和：固定底座时，上层的大小不会被改写](23_partizan_ordinal_sums_and_stem_transforms.md)
24. [一枚棋子不回头，为什么最大匹配能告诉谁赢](24_undirected_vertex_geography_and_maximum_matching.md)
25. [树上的棋子局，怎样同时算出每个起点的 Grundy 值](25_rooted_tree_geography_mex_messages_and_sharp_size.md)
26. [银元棋：只数交错空隙就能算出局面值](26_silver_dollar_selected_gaps_and_exact_position_counts.md)
27. [从高位翻到低位：硬币翻转的异或分解](27_triangular_coin_turning_and_odd_weight_nim_values.md)
28. [欧几里得取数游戏的 Grundy 值为何由两个比例的差决定](28_euclid_positive_game_exact_mex_and_golden_ratio.md)
29. [只改变终止规则，为什么要追踪连分数的相同商](29_euclid_zero_terminal_game_continued_fraction_discrepancy.md)
30. [共享的跳过次数为什么只看奇偶](30_global_pass_parity_for_finite_impartial_games.md)
31. [双堆 Nim 的共享跳过与相邻配对](31_two_heap_nim_with_a_shared_pass.md)
32. [Moore Nim：从一列二进制位找出胜着](32_moore_nim_bit_column_invariants.md)
33. [恰动 k 堆：最长排程何时等于 mex](33_exact_k_nim_tetris_function_and_mex.md)
34. [短博弈的停值、热图与降温](34_short_game_stops_and_thermographs.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

入门需要有限集合、归纳法和有向图的路径。第一至三章建立公平博弈的递推与合局。第四至七章建立非公平局面的比较、数值与规范形，二进有理数的博弈表示在第五章构造。

第十章由端点比较开关局面，并证明两个开关合局时先动较热的一局。第十一章以交错和计算任意有限开关和与数的比较，并给出降温规则。读过第四至六章与第十、十一章后，可以直接读第三十四章，从任意短局面的选项递推其热图和冻结值。

第八章分析「无步者胜」的 Nim，给出在所有 Nim 合局中恰可替换的等价类。第九章用有限窗口认定减法游戏的最终周期，并证明改成反常制后单堆败局表的精确偏移。

第十四章给出取拆游戏的有限周期证书并应用于 Kayles；第十五章用闭邻域规则比较路径、环与完全二部图。
