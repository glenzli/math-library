# 博弈论的数学基础

以理想化的有限规则与积分表说明双方选择，先修概率、线性代数和凸性。

当前版本为扩写中的阶段稿。

## 正文

1. [有限零和矩阵博弈与混合策略](01_finite_zero_sum_games.md)
2. [均衡集合、线性不等式与值的敏感性](02_equilibrium_polytopes_and_linear_inequalities.md)
3. [最优反应循环与势博弈](03_best_response_cycles_and_potential_games.md)
4. [二乘二双人博弈的混合均衡](04_mixed_equilibria_in_two_by_two_games.md)
5. [有限博弈与 Nash 均衡的存在](05_finite_games_and_nash_existence.md)
6. [相关均衡与私下建议](06_correlated_equilibrium_and_obedience.md)
7. [合作博弈：Shapley 值怎样分配合作所得](07_cooperative_games_and_shapley_value.md)
8. [合作博弈的核心与平衡性](08_cooperative_core_and_balancedness.md)
9. [单参数机制的单调性与支付公式](09_single_parameter_truthfulness_and_payment_identity.md)
10. [Groves 规则、枢轴支付与位置分配](10_groves_pivot_and_position_allocations.md)
11. [两两胜出能排成一列吗：多数循环与单峰偏好](11_majority_cycles_and_single_peaked_preferences.md)
12. [每对方案各自比较，最后由谁决定：Arrow 定理](12_arrow_independence_and_decisive_coalitions.md)
13. [轮到最后一个人时，先前的承诺还算不算数](13_backward_induction_and_subgame_perfection.md)
14. [知道以后还会见面，合作何时撑得住](14_discounted_repeated_games_and_finite_punishment.md)
15. [看见自己的类型之后，怎样判断偏离](15_bayesian_games_and_interim_best_responses.md)
16. [看见一条消息之后，接收者为什么相信](16_signaling_games_and_off_path_beliefs.md)
17. [Blackwell 向量收益的可逼近性](17_blackwell_vector_payoff_approachability.md)
18. [交换后悔与相关均衡学习](18_swap_regret_and_learning_correlated_equilibria.md)
19. [个人改道会停下来，但总成本还能差到多少](19_rosenthal_potential_and_affine_pure_equilibrium_cost.md)
20. [没有一轮恰好均衡，为什么平均成本仍可能受控](20_coarse_correlation_and_no_regret_congestion_cost.md)
21. [哪种策略此刻更有利，整个人群就会走向哪个状态吗](21_replicator_dynamics_and_symmetric_potentials.md)
22. [时均策略逼近零和均衡，眼前状态却仍可能转圈](22_zero_sum_replicator_averages_and_cycles.md)
23. [可合理化：严格混合支配与删除顺序](23_rationalizability_and_strict_mixed_dominance.md)
24. [颤抖手完美性：微小失误怎样筛掉边界均衡](24_trembling_hand_perfection_and_admissibility.md)
25. [开局抽整张计划，能换成临场分别抽签吗](25_perfect_recall_and_kuhn_behavioral_equivalence.md)
26. [不必把纯策略一张张列出，怎样精确解双人零和树](26_zero_sum_sequence_form_and_dual_certificates.md)
27. [没有走到的两处，能各自怎么猜](27_sequential_equilibrium_and_consistent_beliefs.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与概率的有限分布、优化中的凸性和弱对偶、数学决策问题交叉。

第五章从最佳回应推出有限 Nash 存在性，第六章把独立抽样与私下相关建议分开。第七章从排列与公理导出 Shapley 值，第八章用平衡权重判断核心是否为空。第九章从单参数如实约束推导阈值与支付公式，第十章从总评价最大化推出 Groves 规则和位置分配。第十一章从多数循环转向单峰域，第十二章用决定集证明 Arrow 不可能性。

第十五章逐类型检验 Bayesian Nash 均衡；第十六章把策略、消息后的信念与接收者回应放在一起检验。

第十七章将标量极小极大推进到向量收益的 Blackwell 可逼近性；第十八章用平稳动作流量控制交换后悔，并获得相关均衡的有限样本误差界。

第二十一章区分复制子静止点、Nash 均衡与对称势，并在切向严格负定时证明全支持收敛。第二十二章对零和双群体给时均间隙、守恒与周期，并展示向内点均衡回拉怎样改变最后状态。

第二十五章用自己的行动前缀证明 Kuhn 实现等价，并以遗忘反例区分边缘与联合；第二十六章用局部流量和线性对偶精确夹住双人零和树的均衡值。

学完第十六章的信号博弈和第二十五章的完全记忆，可以读第二十七章。该章用同一列扰动计算所有信息集的信念，证明一步偏离判据与有限树上的序贯均衡存在性。
