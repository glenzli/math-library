# 随机控制

本书从具体例子进入随机控制，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [随机控制的对象与第一个例子](01_introduction_to_stochastic_control.md)
2. [没有最后一轮时怎样倒推](02_discounted_infinite_horizon_control.md)
3. [每轮平均花多少，开局又要多付多少](03_average_cost_poisson_equation.md)
4. [没有折扣时，怎样比较两张维护动作表](04_average_bellman_span_contraction.md)
5. [看不见状态时，用后验概率做决策](05_partial_observation_and_belief_state.md)
6. [概率表上画出成本：策略树、剪枝与网格误差](06_policy_trees_alpha_vectors_and_belief_error.md)
7. [不逐轮倒推，怎样用一张流量表找出折扣最优策略](07_discounted_occupations_and_linear_programming.md)
8. [把动作概率拉向一份基准，怎样改写 Bellman 方程](08_relative_entropy_regularized_bellman.md)
9. [有多个长期归宿时，平均成本也要看起点](09_multichain_gain_and_poisson_equation.md)
10. [折扣快到一时，哪张策略表终于不再变](10_blackwell_optimality_in_finite_control.md)
11. [同样的期望成本，为什么愿意多花一点](11_finite_horizon_exponential_risk.md)
12. [长期风险怎样变成偏差与一个增长率](12_risk_sensitive_average_and_positive_bellman.md)
13. [两张不同的起始概率表，为什么会逐步看成同一个样子](13_positive_belief_filter_and_memory_loss.md)
14. [只记最近几次读数，长期多花多少成本](14_belief_average_cost_under_contraction.md)
15. [把连续时间的维护决策放上同一个随机时钟](15_finite_ctmdp_discounted_uniformization.md)
16. [不打折以后，怎样同时得到平均成本和状态偏差](16_finite_ctmdp_average_bias_and_abel_limit.md)
17. [部分观测中的指数风险、带代价信息状态及乘法倒推](17_partial_observation_and_risk_weighted_information_states.md)
18. [风险状态的遗忘与有限记忆策略证书](18_risk_filter_forgetting_and_finite_memory_certificates.md)

19. [资源有限时，怎样给最优策略开一张价格证书](19_constrained_discounted_occupations_and_prices.md)
20. [有几条资源限制，才需要在哪几个状态投硬币](20_sparse_randomization_and_policy_mixtures.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三章用 Poisson 方程分开固定规则的长期平均成本与起点的有限影响。第四章在共同再生条件下，用相对价值迭代找最优平均成本并认证试算表的误差。第五章用后验概率表处理有限部分观测，第六章用成本向量解释精确剪枝，并估计信念网格的误差。第七章从折扣占用的流平衡得到线性规划和差额证书，第八章用相对熵改写 Bellman 更新，区分价值的温度偏差与并列策略的选择。第九章处理正常观测下的多回返类，第十章用折扣价值的有限次比较证明 Blackwell 最优，并从折扣比较推出长期平均最优。第十一章处理指数成本的有限期倒推；第十二章在全正转移下用跨度收缩得到长期风险增长率、偏差与贪心策略证书。第十三、十四章处理一类部分观测的平均成本；部分观测下的风险敏感成本仍需另外处理。

第十三章用对数比例证明同一记录下的滤波遗忘；第十四章耦合可能不同的读数并令折扣趋近一，给平均最优性和有限窗口代价。

第十五章用统一 Poisson 时钟把有限状态连续时间控制换成折现 Bellman 方程，再对所有可预测策略验证最优。第十六章在共同转移质量条件下分开单位时间平均成本与状态偏差，并从折现值分别取出两个极限。

第十九章以占用表处理期望折扣的多资源约束，给 Bellman 价格与互补差额证书；第二十章证明极点随机化的支撑界及同一张表的开局确定策略混合，并区分逐路径约束。
