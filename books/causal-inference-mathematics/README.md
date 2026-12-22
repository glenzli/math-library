# 因果推断的数学

先处理一个可完全计算的例子，再建立因果推断的数学的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限结构因果模型中的观察和干预](01_causal_inference_mathematics_foundations.md)
2. [有限模型中的后门调整](02_back_door_adjustment_finite_models.md)
3. [没有直接控住混杂时，中介变量还能告诉我们什么](03_frontdoor_finite_identification.md)
4. [条件化为什么反会制造关联](04_collider_selection_bias.md)
5. [把见到的人群重新称重，再补上一项残差](05_weighting_augmented_estimators.md)
6. [同一张观测表，最乐观和最悲观能差多少](06_partial_identification_bounds.md)
7. [随机发出邀请，为什么只能知道一部分人的参与效果](07_binary_instruments_and_local_average_effects.md)
8. [同一张邀请试验表，能支持多少种未观察到的结果](08_instrumental_compatibility_and_sharp_bounds.md)
9. [检验两组变量独立，先找它们的祖先](09_ancestral_moral_graphs_and_independence.md)
10. [选调整变量，先把处理的出边剪掉](10_backdoor_adjustment_by_graph_surgery.md)
11. [看不见混杂时，中间环节何时足以识别总效应](11_front_door_with_latent_confounding.md)
12. [把中间量固定住，还是让它取另一种处理下的值](12_natural_mediation_and_cross_world_limits.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第五章区分分层调整的识别条件和抽样误差，第六章计算缺重叠与反事实获益的尖锐界。第七章引入二元工具变量和局部平均因果效应；第八章从观测概率表构造相容模型、总体效应的尖锐界，以及允许反向者时的可行区间。第九章给祖先道德图的消元与条件独立证明，第十章通过删出边的辅助分布证明一般后门调整。连续工具变量仍可另行发展。

第十一章用潜在混杂的离散结构推导前门总效应，第十二章区分控制、自然与随机中介干预，并以观察相容的两套模型检验跨处理情形的识别条件。
