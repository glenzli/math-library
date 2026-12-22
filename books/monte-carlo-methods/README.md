# 蒙特卡洛数值方法

本书从具体例子进入蒙特卡洛数值方法，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [用成对样本减少积分估计的方差](01_introduction_to_monte_carlo_methods.md)
2. [改变抽样分布如何减少积分方差](02_importance_sampling_variance.md)
3. [已知平均值的辅助变量怎样降低抽样误差](03_control_variates_regression.md)
4. [怎样把有限的样本分给差异很大的层](04_stratified_fixed_allocation.md)
5. [抽样读数偶尔很大，怎样给均值一个概率误差界](05_median_of_means_and_finite_variance.md)
6. [每次都能查误差，不等于随时停都有同一保证](06_time_uniform_confidence_and_stopping.md)
7. [把整张积分网格随机挪一下](07_random_shift_quadrature.md)
8. [少做最贵的模拟，多做大小模型的差](08_multilevel_cost_allocation.md)
9. [相关样本的均值方差与批均值](09_correlated_means_and_batch_variance.md)
10. [共同随机数、反向变量与最佳一维配对](10_common_random_numbers_and_antithetic_pairs.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章证明随机平移网格的谱方差公式并区分重复网格与格内节点。第八章以耦合差和整数分配估算多层蒙特卡洛的精度与成本。第九章计算相关样本的长期方差、有效样本量并证明有限依赖时的批均值一致性；第十章用耦合控制差值或均值的方差。后续可研究更一般的随机化积分规则以及 Markov 链误差估计。
