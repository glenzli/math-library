# 统计假设检验

本书从具体例子进入统计假设检验，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [简单假设之间的最有力检验](01_introduction_to_statistical_hypothesis_testing.md)
2. [同时检验时怎样控制至少一次误拒](02_testing_multiple_comparisons.md)
3. [可以容忍少量误报时如何控制错误发现比例](03_fdr_linear_stepup.md)
4. [怎样从可交换性得到真正有限样本的显著性](04_permutation_exact_randomized_p.md)
5. [从假设检验反推置信集](05_confidence_set_test_inversion.md)
6. [一个拒绝阈值怎样照顾所有单侧备择](06_monotone_likelihood_ratio_and_ump.md)
7. [把两组的成功总数固定后再比较](07_conditional_exact_tests_and_similarity.md)
8. [放开参数限制后，似然能多提高多少](08_regular_likelihood_ratio.md)
9. [参数碰到边界时，卡方分布为什么多了一个零点](09_boundary_likelihood_ratio.md)
10. [双侧检验怎样做到两边都好](10_two_sided_unbiased_optimal_tests.md)
11. [得分里有多少只是干扰参数在动](11_efficient_score_and_nuisance_parameters.md)
12. [同时查一串假设，怎样控制至少错报一个](12_bonferroni_holm_and_closed_testing.md)
13. [允许少量误拒时，怎样控制错误发现比例](13_false_discovery_rate_bh_by.md)
14. [一边看一边决定何时停止，还能控制误拒吗](14_anytime_evidence_and_confidence_sequences.md)
15. [多个实验互相牵连时，怎样控制错误发现](15_e_values_and_dependence_robust_fdr.md)
16. [先挑成绩最高的，再问这个成绩有多可信](16_selective_inference_for_gaussian_winners.md)
17. [许多选中条件叠在一起，怎样给被选系数做检验](17_polyhedral_gaussian_pivots_after_selection.md)

18. [一条一条收读数，证据够了能不能提前停](18_sequential_likelihood_ratio_and_overshoot.md)
19. [只看“通过或不通过”，一共花了多少信息](19_sequential_information_lower_bounds.md)
20. [没有发现差异，和已经足够接近，是两个问题](20_equivalence_noninferiority_and_tost.md)
21. [一项研究做出了结果，离“至少复现两次”还有多远](21_partial_conjunction_and_replication_counts.md)

22. [检验一条一条到来，错误发现这本账怎样记](22_online_fdr_lond_and_harmonic_reshaping.md)
23. [检验互相依赖，为什么换一种证据仍能按时报告](23_e_lond_optional_reporting_and_async_tests.md)
24. [保留组内比较，再合并多个精确检验](24_stratified_conditional_exact_odds_tests.md)
25. [逐层收数据，证据什么时候可以上报](25_stratified_conditional_likelihood_e_processes.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章从简单假设的似然比比较走到单侧复合检验，第七章用条件分布消除共同成功率，并区分相似最优与无条件水平控制。第八、九章比较正则内点、单侧边界和多个不等式下的似然比分布。后续可进一步讨论复合双侧备择的最优性与存在干扰参数的渐近检验。

第十章用一阶矩平衡和似然比割线证明双尾无偏最优规则。第十一章在正则多参数指数族中投影掉干扰得分，比较得分、Wald 和似然比的局部平方；奇异、边界参数与非正则推断不含在这一等价结论内。

第十二章处理至少一次误拒，证明 Holm 强控制及其与闭合 Bonferroni 的关系。第十三章处理平均错误发现比例，证明独立 BH，并用依赖反例说明调和修正何时必要。

第十四章用非负超鞅控制可选停止和置信序列；第十五章用 e 值的均值账处理任意依赖下的多重检验，并说明联合停止与事后加权的边界。

第十六章把赢家读数的检验与联合零假设分开，构造精确条件区间；第十七章用相关高斯的独立投影处理多面体选择，并说明 Lasso 项被选后实际检验的投影参数。

第十八章处理两边序贯概率比检验的停止误判、超越量和格点精确例；第十九章比较停止记录与判决的 KL 信息，证明期望条数下界和小误判门槛的一阶最优性。

第二十章由交并原则给等效与非劣检验、两个单侧检验的区间反演与功效设计。第二十一章构造部分合取检验，区分依赖条件，并用嵌套零假设报告可复现效应数量的置信下界。

第二十二章区分在线 LOND 的条件有效与边际有效，给任意依赖的调和修正。第二十三章以 e 值作逐项账本，处理任意报告时点、异步完成和自适应分配证据预算。

第二十四章以逐层条件化消去基础成功率，用多项式卷积计算共同赔率的精确检验，区分逐层上界与相似最优。第二十五章在保留信息顺序时把条件似然比乘成可选停时证据，反演为共同效应下界并说明异质平均零假设的反例。
