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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三章用 Poisson 方程分开固定规则的长期平均成本与起点的有限影响。第四章在共同再生条件下，用相对价值迭代找最优平均成本并认证试算表的误差。第五章用后验概率表处理有限部分观测，第六章用成本向量解释精确剪枝，并估计信念网格的误差。第七章从折扣占用的流平衡得到线性规划和差额证书，第八章用相对熵改写 Bellman 更新，区分价值的温度偏差与并列策略的选择。第九章处理正常观测下的多回返类，第十章用折扣价值的有限次比较证明 Blackwell 最优，并从折扣比较推出长期平均最优。部分观测下的平均成本仍需另外处理。
