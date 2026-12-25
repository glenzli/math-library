# 最优停止

先处理一个可完全计算的例子，再建立最优停止的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限视野的停止或继续](01_optimal_stopping_foundations.md)
2. [折扣无限时域下的停止值](02_discounted_optimal_stopping.md)
3. [Doob 分解与停止值的鞅对偶](03_doob_decomposition_and_stopping_duality.md)
4. [相对名次与经典秘书问题](04_relative_ranks_and_the_secretary_problem.md)
5. [连续时间能停在哪一刻：用网格逼近](05_continuous_stopping_and_dyadic_approximation.md)
6. [布朗运动的首达与最优停止阈值](06_brownian_first_passage_and_threshold_verification.md)
7. [有界布朗观测的最小凹上包络](07_bounded_brownian_concave_envelope.md)
8. [观察有成本：凹包络与双侧停止阈值](08_brownian_running_cost_and_two_sided_thresholds.md)
9. [独立观测的先知一半界](09_prophet_half_bound_for_independent_observations.md)
10. [全信息择优与纪录阈值](10_full_information_best_choice_thresholds.md)
11. [可以选不止一次时，每个名额值多少](11_multiple_stopping_and_marginal_rights.md)
12. [多次选择的鞅上界：罚在还没看到的那一步](12_martingale_duality_for_multiple_stopping.md)
13. [折扣占用量与线性规划对偶](13_discounted_occupation_and_linear_duality.md)
14. [有限链的消失折扣与首达时间展开](14_irreducible_chains_and_vanishing_discount.md)
15. [后验状态的最优停止与线性上包络](15_belief_state_stopping_and_piecewise_linear_values.md)
16. [贝叶斯二元序贯判断与停止阈值](16_bayesian_binary_sequential_tests_and_thresholds.md)
17. [同分布的候选项，为什么一个分位阈值已不止一半](17_iid_prophet_quantile_and_sharp_two_draws.md)
18. [把到达顺序打乱，怎样让接受阈值随时钟下降](18_random_order_prophet_and_clock_threshold.md)
19. [查看一个候选项要付成本，先打开哪一盒](19_inspection_costs_and_pandora_reservation_values.md)
20. [查看也会带来线索：相关盒子与次数约束](20_dependent_search_and_inspection_budgets.md)
21. [有漂移又要折扣，换一个坐标仍能用弦找停止边界](21_diffusion_harmonic_coordinates_and_concave_majorants.md)
22. [读数越高越容易回落，值得等到哪一条线](22_ou_stopping_threshold_and_discount_comparison.md)
23. [候选项随机到来时，接受门槛怎样随剩余时间变化](23_poisson_arrival_reservation_value_equation.md)
24. [等待很久以后，离最高分还会差多少](24_poisson_selection_upper_endpoint_gap_asymptotics.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第五章由网格推出有界可选停止和停止值的量化近似；第六章计算布朗首达的折扣变换，并用上鞅验证一类连续时间的最优阈值。第七章构造有界布朗观测的凹包络和接触停时；第八章吸收线性时间成本，推出双侧阈值及外边界截断。

第十一章把剩余名额加入停止状态，第十二章把鞅上界推广到按名额计的多次选择。

第十五章把部分观测停止问题写成后验状态递推与有限线性上包络；第十六章在正采样成本下证明二元贝叶斯判断的双阈值及无限视野最优停时。

第十七章对同分布候选用原子随机化校准单阈值，证明有限样本保底并给出两次观察的最优锐常数。第十八章将均匀置换嵌入独立到达时钟，分解基价与超额，得到适用于异分布候选的指数下降阈值。

第十九章用超额抵销证明独立盒子的保留值规则与截顶最大值公式。第二十章用有限隐状态写出相关搜索的后验递推及信息价值，并用同边际反例、单次检查反例分清独立性和无限制检查机会的作用。

第二十一章用两条有界折扣调和鞅构造变换弦与全体停时上界，证明正则有界扩散的贴合条件。第二十二章从均值回归模型的积分求首达折扣，验算全局阈值、严格折扣比较和小折扣极限。

第二十三章从标记 Poisson 候选推导有限截止的剩余时间价值和接受门槛；第二十四章用上端点尾比较在线选择与事后最大值的长时缺口、常数和原子情形。
