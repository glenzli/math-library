# 更新过程与更新理论

本书从具体例子进入更新过程与更新理论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [离散更新方程与两种寿命](01_introduction_to_renewal_theory.md)
2. [每次更新得到不同收益时长期均值怎么算](02_renewal_reward.md)
3. [从一个随机时刻观察更新过程会等多久](03_residual_life_renewal.md)
4. [离散更新定理与周期相位](04_discrete_renewal_theorem_and_lattice_phases.md)
5. [更新计数与报酬的正态波动](05_renewal_counts_and_reward_fluctuations.md)
6. [为什么最后一轮会改变更新计数的平均](06_renewal_measure_wald_overshoot.md)
7. [抽中一个运行时刻，设备还能工作多久](07_alternating_renewal_availability.md)
8. [很久以后的一个短窗口里会更新几次](08_nonlattice_renewal_limits.md)
9. [抽一个观测时刻，而不是抽一轮周期](09_regenerative_cycle_observations.md)
10. [半马尔可夫段的状态占用和再生奖励](10_semi_markov_time_occupancy.md)
11. [半马尔可夫巡检：年龄、余寿与长度偏置](11_semi_markov_inspection_age_and_residual.md)
12. [等到指定时刻，能否看到同一份巡检分布](12_fixed_time_semi_markov_limit.md)
13. [怎样从平稳时钟启动，怎样判定倒放](13_stationary_semi_markov_clock_and_reversal.md)
14. [每走一站领一份报酬，怎样算出长期波动](14_markov_reward_poisson_equation_and_clt.md)
15. [把跳转次数换成真实时间后，状态占用怎样波动](15_semi_markov_occupation_clt_and_random_clock.md)
16. [更新概率离稳定值还有多远，看哪一个根最先出现](16_finite_support_renewal_exponential_rate.md)
17. [间隔有长尾，更新概率还可能指数回稳吗](17_renewal_exponential_moments_and_abel_bias.md)
18. [有限均值 Pareto 更新的稳定波动](18_pareto_renewal_counts_and_stable_fluctuations.md)
19. [无穷均值更新的逆稳定极限与矩](19_infinite_mean_renewals_and_inverse_stable_limits.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用越界时间与更新测度给出期望更新率和计数偏差界。第七章处理交替更新的指定时刻可用率与平衡起步。第八章区分格点相位与非格点局部更新，并从短窗口极限推出关键更新定理。第九章把这种卷积用于整轮再生记录，区分时间平均与指定时刻极限。第十、十一章用半马尔可夫段的嵌入链求时钟占用，再推导长度偏置下的年龄和余寿。第十二章使用参考状态的非格点时钟回返律，说明何时在指定时刻也能看到同一份巡检分布。第十三章构造整条平稳时钟轨迹，并区分入口链的详细平衡与整份记录的可逆性。后续可讨论更新极限的收敛速率。

第十六章对有限支撑离散间隔用极点求更新概率的尖锐指数速度；第十七章将指数回稳与指数矩作双向刻画，并用 Abel 折扣区分累计误差与指数速度。

第十八章从 Pareto 稳定和反演有限均值的更新波动；第十九章对无穷均值给出逆稳定分布、统一尾界与全部正阶矩。
