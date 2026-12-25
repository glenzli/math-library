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
20. [无穷平均等待下，观测时刻落在长区间的哪里](20_infinite_mean_age_residual_and_arcsine_law.md)
21. [相同的等待长度，为什么在很晚以后显得更短](21_renewal_aging_and_two_time_mark_correlations.md)
22. [只记下每次响铃的时刻，频谱会记住哪些等待规律](22_stationary_renewal_point_spectra.md)
23. [设备开着还是关着，和切换的那一刻是两份频谱](23_alternating_renewal_occupancy_spectra.md)
24. [余寿的分布形状接近，不代表所有事件的概率都接近](24_residual_semigroup_minorization_and_total_variation.md)
25. [余寿可能很长，先等回到一起能切换的范围再尝试对齐](25_renewal_coupling_exponential_moments_and_return_attempts.md)
26. [交替等待没有均值时，时间比例还会不会稳定](26_heavy_alternating_renewal_occupation_limit.md)
27. [同一个幂指数，也可以有很不对称的占用图](27_lamperti_density_and_occupation_asymmetry.md)
28. [平均等待有限，更新次数的平均还会多出一笔长尾偏差](28_heavy_tail_renewal_mean_second_order.md)
29. [长尾更新的均方波动，为何比典型波动尺度还大](29_heavy_tail_renewal_count_variance_and_stable_scale.md)
30. [每次响铃的力度也随机变化，频谱中会添上哪一份波动](30_independent_marked_renewal_covariance_and_noise.md)
31. [每次响铃留下逐渐衰减的记忆，长期波动取决于哪些间隔矩](31_exponential_renewal_shot_noise_and_memory_limits.md)
32. [有界等待时间的更新计数与 Cramér 大偏差反演](32_bounded_renewal_counts_and_cramer_inversion.md)
33. [有界再生周期报酬的指数时钟与联合倾斜](33_bounded_cycle_rewards_and_exponential_clock_tilts.md)
34. [相关周期报酬的折现矩与长期方差](34_dependent_cycle_discounted_reward_moments.md)
35. [平稳观察的折现报酬与长度偏倚](35_stationary_discounted_reward_and_length_bias.md)
36. [独立更新交集、共同格距及同步再生](36_independent_renewal_intersections_and_common_periods.md)
37. [重尾更新交会的临界门槛与等待尾](37_fractional_renewal_intersection_and_critical_tails.md)
38. [更新之间有关联时，怎样精确算折现报酬的矩](38_markov_renewal_discounted_reward_resolvent.md)
39. [把折现率降到零，留下的是每单位时间怎样的波动](39_markov_renewal_small_discount_and_long_run_variance.md)
40. [第四十章　独立尝试做不完就重来，什么时候反而更快](40_fixed_deadline_restart_and_mean_residual_time.md)
41. [第四十一章　截止时间可以抽签或看过去，再重来会更快吗](41_random_and_adaptive_restart_deadlines_and_small_rate_effects.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用越界时间与更新测度给出期望更新率和计数偏差界。第七章处理交替更新的指定时刻可用率与平衡起步。第八章区分格点相位与非格点局部更新，并从短窗口极限推出关键更新定理。第九章把这种卷积用于整轮再生记录，区分时间平均与指定时刻极限。第十、十一章用半马尔可夫段的嵌入链求时钟占用，再推导长度偏置下的年龄和余寿。第十二章使用参考状态的非格点时钟回返律，说明何时在指定时刻也能看到同一份巡检分布。第十三章构造整条平稳时钟轨迹，并区分入口链的详细平衡与整份记录的可逆性。后续可讨论更新极限的收敛速率。

第十六章对有限支撑离散间隔用极点求更新概率的尖锐指数速度；第十七章将指数回稳与指数矩作双向刻画，并用 Abel 折扣区分累计误差与指数速度。

第十八章从 Pareto 稳定和反演有限均值的更新波动；第十九章对无穷均值给出逆稳定分布、统一尾界与全部正阶矩。

第二十四章从平稳首延迟和密度区间建立有界余寿的共同转移，给非格点纯点律的全变差反例。第二十五章用指数漂移控制多次失败和回返，证明无界轻尾的余寿与未来时间表耦合。

第二十六章用双重 Laplace 变换和单调矩去随机时钟证明无穷均值交替占用的稳定比极限，并比较不同尾指数。第二十七章反演稳定比的 Lamperti 密度，给端点首项、均值方差及可辨的尾参数。

第二十八章从尾函数的二进积分与缩放更新测度严格控制端层，得有限均值重尾下的计数偏差首项。第二十九章以阶乘矩卷积与一致比例极限求计数方差精确首项，区分稳定分布的典型尺度与均方尺度。

第三十、三十一章为平稳更新测度加独立标记，以全协方差分开时钟波动与标记噪声；给标记谱、长窗方差和不独立反例，再由更新 Laplace 变换求指数记忆精确矩及长短记忆极限。

第三十二章以有界等待的指数倾斜证明内部单侧 Cramér 指数，反演真实时间计数的速率函数、曲率及端点格点限制。第三十三章构造有界相关周期报酬的联合指数时钟，用有界越界停时证明长期对数矩母函数与倾斜局部概率指数，并核对计数特例。

第三十四章以首段拆分和中心化创新计算相关周期报酬的折现矩、跨折现率协方差及小折现率波动系数。第三十五章通过平稳首段长度偏倚和余寿联合规律，证明折现均值的精确消偏、首段方差分解与同一长时波动系数。

第三十六章证明独立更新交集的再生性及总占用质量判据，求有限均值情况下共同间隔与延迟格相容。第三十七章用分数次更新的精确系数、Beta 积分与单调反演，区分缺陷再相遇、幂尾和临界对数尾。

第三十八章用入口状态矩阵保留半马尔可夫报酬、持续时间和下一状态的联合关系；第三十九章用入口校正鞅差将低折现方差与固定时长累计波动对齐。

第四十章从一次独立尝试的更新式推导固定截止的总耗时及剩余寿命判据。第四十一章比较随机与历史自适应截止，证明在新试次与历史独立时固定截止的均值下确界已足够，并推导指数重开小速率的条件。
