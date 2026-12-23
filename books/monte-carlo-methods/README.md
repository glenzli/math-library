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
11. [只做随机选中的一层，怎样估计无限层的总和](11_random_single_level_debiasing.md)
12. [算过的粗层不丢掉：随机在哪里停](12_coupled_random_truncation.md)
13. [沿同一条链取平均，哪些波动会被放大](13_reversible_chain_variance_and_poisson_control.md)
14. [每次回到同一个状态，能否重新计算抽样误差](14_regenerative_monte_carlo_errors.md)
15. [用会复制的粒子跟踪看不见的状态](15_bootstrap_particle_filter_and_unbiased_normalizer.md)
16. [粒子滤波每天都不太错，累计似然为什么还会不准](16_particle_error_propagation_and_relative_variance.md)

17. [粒子滤波看着很稳，为什么回头一查祖先只剩几条](17_particle_backward_smoothing_and_genealogy.md)
18. [保留一条旧轨迹，怎样用粒子做出精确的 Gibbs 更新](18_conditional_smc_and_particle_gibbs.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章证明随机平移网格的谱方差公式并区分重复网格与格内节点。第八章以耦合差和整数分配估算多层蒙特卡洛的精度与成本。第九章计算相关样本的长期方差、有效样本量并证明有限依赖时的批均值一致性；第十章用耦合控制差值或均值的方差。后续可研究更一般的随机化积分规则以及 Markov 链误差估计。

第十一章用随机单层加权消除截断偏差，分开二阶矩与计算成本；第十二章用共同路径的随机终止保留粗层，并显式计算跨层交叉项。

对第九章留下的 Markov 链误差估计，第十三章用有限可逆谱与 Poisson 方程计算长期方差，并构造控制变量；第十四章改用独立回返行程，比较按行程计数和固定步数时的标准误。

第十五章以有限状态重抽粒子构造乘积归一化量并证明无偏，区分归一经验概率。第十六章给滤波误差逐步传播与充分稳定条件，再算独立刷新模型的精确似然相对方差。

第十七章比较中性谱系合并与后向重新抽样，给平滑边际误差的几何传播。第十八章用保留谱系的条件 SMC 构造粒子 Gibbs，证明有限粒子数的不变目标及最早坐标的滞留。
