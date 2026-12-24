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
26. [整条分布差多少：CvM 与 Anderson–Darling](26_cvm_and_anderson_darling_empirical_bridge.md)
27. [先拟合正态参数，检验的参考分布为何改变](27_fitted_normal_projected_bridge_and_monte_carlo.md)
28. [只比较两组均值，为什么不能光把标签打乱](28_unequal_variance_studentized_permutation.md)
29. [平均处理效应为零，不等于每个人都没有效应](29_weak_null_randomization_and_neyman_variance.md)
30. [先看一组对照分数怎样翻符号，再从大到小选出发现](30_knockoff_signs_and_reverse_stopping_fdr.md)
31. [给每列随机特征造一个可交换的对照，而不克隆它的预测价值](31_model_x_knockoffs_and_gaussian_companions.md)
32. [闭合检验如何给任意发现集合的真发现下界](32_closed_tests_and_simultaneous_true_discovery_bounds.md)
33. [Simes 局部检验与有序候选集合的快速计算](33_simes_local_tests_and_ranked_discovery_shortcuts.md)
34. [秩和检验究竟是在比较什么，并列值又会怎样改变方差](34_rank_sum_ties_and_probability_index_inference.md)
35. [配对差的符号秩检验利用了什么样的对称性](35_signed_rank_conditional_signs_and_walsh_averages.md)
36. [等效检验的交并原则与置信区间](36_equivalence_intersection_union_and_confidence_intervals.md)
37. [对称高斯等效检验的精确校准与最优功效](37_exact_symmetric_gaussian_equivalence_test.md)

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

第二十六、二十七章给连续分布拟合优度检验的两种出发点：简单原假设下的积分统计量、布朗桥谱与端点控制；正态位置—尺度经同批样本拟合后的投影极限和有限样本重拟合校准。

第二十八章沿独立两样本展示未学生化置换的方差错配，给出有限总体中央极限定理的使用条件和每次重算分母的修复。第二十九章切换到有限总体随机实验，证明真实指派方差和弱零假设下学生化置换的保守性，并区分尖锐原假设的有限样本精确性。

第三十章从零分数独立公平符号和逆停时证明 knockoff+ 的有限样本错误发现控制。第三十一章推导 Model-X 的真实零交换与高斯配对抽样，区分条件零假设、有效构造和特征律错定。

第三十二章利用全体真零的单一交集检验，推出任意事后查询集合的同步真发现下界及 Bonferroni 局部计数捷径。第三十三章证明独立真零下 Simes 水平，构造有序候选的精确化简并给任意依赖反例，区分数值增强和概率保证。

第三十四章推导Mann–Whitney概率优势、并列秩和精确标签方差及一般分布两样本投影推断，区分同分布与弱比较原假设。第三十五章以条件公平符号证明符号秩精确检验、并列修正与条件CLT，利用Walsh平均刻画对称性和中位数假设的差异。

第三十六章以交并检验证明等效 TOST 水平，给 Z/Student 区间、精确功效及有限样本保守性。第三十七章直接校准对称高斯容差边界，用折叠正态单调似然比证明符号不变 UMP 和对称替代对的最大最小功效。
