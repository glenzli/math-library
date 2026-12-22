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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章从简单假设的似然比比较走到单侧复合检验，第七章用条件分布消除共同成功率，并区分相似最优与无条件水平控制。第八、九章比较正则内点、单侧边界和多个不等式下的似然比分布。后续可进一步讨论复合双侧备择的最优性与存在干扰参数的渐近检验。

第十章用一阶矩平衡和似然比割线证明双尾无偏最优规则。第十一章在正则多参数指数族中投影掉干扰得分，比较得分、Wald 和似然比的局部平方；奇异、边界参数与非正则推断不含在这一等价结论内。

第十二章处理至少一次误拒，证明 Holm 强控制及其与闭合 Bonferroni 的关系。第十三章处理平均错误发现比例，证明独立 BH，并用依赖反例说明调和修正何时必要。
