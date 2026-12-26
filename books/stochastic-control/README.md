# 随机控制

本书从有限状态设备维护建立 Bellman 方程，再处理折现、平均成本、部分观测、资源约束与风险。连续时间模型从有限状态跳转和一维扩散分别进入，线性二次模型及高斯熵桥给出可完整复算的连续状态例子。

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
21. [短期超支可以忘掉，长期平均资源怎样入账](21_constrained_average_occupations_unichain.md)
22. [折扣越来越慢时，刚好用光的额度会卡在哪里](22_vanishing_discount_resource_constraints.md)
23. [有限时段的线性二次调节，可从终点倒推](23_finite_horizon_lq_and_riccati_identity.md)
24. [只见到带噪读数，最优滤波和调节还能分开吗](24_kalman_filter_and_lqg_separation.md)
25. [不收固定开单费时，为什么总能补到一条库存线](25_finite_inventory_convex_base_stock.md)
26. [有了固定开单费，为什么一条线变成两条](26_fixed_setup_inventory_and_k_convexity.md)
27. [只控制总成本的上尾，为什么要记住过去的账](27_static_expected_shortfall_and_precommitment.md)
28. [每一步都重新看尾部，会得到什么策略](28_nested_expected_shortfall_and_rectangular_risk.md)
29. [第二十九章　换一套维护规则，为什么要在新规则走到的地方算账](29_policy_cost_difference_and_discounted_state_visits.md)
30. [第三十章　不用先跑完新规则，怎样证明小步修改确实降成本](30_discounted_visitation_shift_and_certified_policy_steps.md)
31. [第三十一章　转移概率只知道一个范围，怎样倒推最坏情况下的控制](31_rectangular_robust_bellman_and_transition_uncertainty.md)
32. [第三十二章　同一个未知参数控制好几步，不能把每一步都单独挑最坏](32_coupled_transition_regimes_and_rectangularity_gap.md)
33. [第三十三章　收益眼下略低，先试一次有没有价值](33_beta_bernoulli_exploration_and_two_step_value.md)
34. [第三十四章　有了不变的替代收益，折扣试验何时该停](34_discounted_single_arm_retirement_and_index_bounds.md)
35. [第三十五章　只在终点计价，整条马尔可夫路径怎样改变](35_path_relative_entropy_control_and_terminal_doob_transform.md)
36. [第三十六章　保持两端的分布：熵桥为什么只需缩放一张端点表](36_two_marginal_entropy_bridge_and_alternating_scaling.md)
37. [第三十七章　两个高斯端点之间，哪种配对偏离参考过程最少](37_gaussian_endpoint_entropy_bridge_and_cross_covariance.md)
38. [第三十八章　两端都对了，中途还剩多少噪声](38_gaussian_bridge_path_drift_and_zero_noise_limit.md)
39. [环境持续波动时，怎样核验连续反馈最优](39_finite_horizon_diffusion_control_and_hjb_verification.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

有限状态模型需要有限概率、条件期望与线性代数。读完第一、二章后，可以进入[有限状态的连续时间控制](15_finite_ctmdp_discounted_uniformization.md)或[一维扩散的 HJB 验证](39_finite_horizon_diffusion_control_and_hjb_verification.md)。扩散模型所用的 Itô 公式、强解与生成元，可并读[《随机微积分》](https://github.com/glenzli/math-library/blob/main/books/stochastic-calculus/README.md)第七、九、十二章。

第三章用 Poisson 方程分开固定规则的长期平均成本与起点的有限影响。第四章在共同再生条件下，用相对价值迭代找最优平均成本并认证试算表的误差。第五章用后验概率表处理有限部分观测，第六章用成本向量解释精确剪枝，并估计信念网格的误差。第七章从折扣占用的流平衡得到线性规划和差额证书，第八章用相对熵改写 Bellman 更新，区分价值的温度偏差与并列策略的选择。第九章处理正常观测下的多回返类，第十章用折扣价值的有限次比较证明 Blackwell 最优，并从折扣比较推出长期平均最优。第十一章处理指数成本的有限期倒推；第十二章在全正转移下用跨度收缩得到长期风险增长率、偏差与贪心策略证书。

第十三章用对数比例证明同一记录下的滤波遗忘；第十四章耦合可能不同的读数并令折扣趋近一，给平均最优性和有限窗口代价。

第十五章用统一 Poisson 时钟把有限状态连续时间控制换成折现 Bellman 方程，再对所有可预测策略验证最优。第十六章在共同转移质量条件下分开单位时间平均成本与状态偏差，并从折现值分别取出两个极限。

第十七、十八章转向部分观测下的指数风险，用带代价的条件信息状态倒推，并给出有限记忆的代价证书。

第十九章以占用表处理期望折扣的多资源约束，给 Bellman 价格与互补差额证书；第二十章证明极点随机化的支撑界及同一张表的开局确定策略混合，并区分逐路径约束。

第二十一章以鞅流量与单闭类归一化处理逐路径、期望两种长期资源约束，给平均成本价格与随机化计数。第二十二章统一估计定常表与折扣表的距离，用严格平均余量或递减放宽预算作逼近，并给边界预算的折扣不可行反例。

第二十三章从完全平方推出有限时域 Riccati 递推和任意策略的精确代价差，区分风险中性与输入限制。第二十四章在自适应控制下证明卡尔曼误差协方差确定，给出 LQG 分离、部分观测代价与控制影响观测的反例。

第二十五章从有限期库存 Bellman 方程推出凸价值、容量内的补货线与末期分位准则，区分短视和跨期策略。第二十六章证明固定开单费下有向 $K$-凸性闭合与 $(s,S)$ 阈值最优，并给出容量约束的反例。

第二十七章在有限控制树中证明含原子的上尾均值、阈值预承诺与累计成本状态，并构造事后改选反例。第二十八章推导嵌套上尾均值的时间一致倒推与逐阶段矩形概率歧义，给出它和静态尾风险不能普遍排序的实例。

第二十九章沿新规则的访问量分解实际折扣成本，用两状态例指出旧访问平均可反号。第三十章证明状态访问的总变差界、策略替代误差的二次界和保守的小步改进准则。

第三十一章对转移行不确定性建立矩形稳健倒推，计算区间与总变差行的最坏期望并证明折扣收缩。第三十二章用同一未知场景耦合多个转移行，区分外包与真实决策，给出基于可行整表的误差证书。

第三十三章从 Beta–Bernoulli 后验状态算出两期探索阈值和贪心失效；第三十四章将已知替代收益下的折扣试验化为停止问题，计算退场指标与截断误差证书。

第三十五章以路径相对熵的精确差值构造固定起点分布的 Doob 变换；第三十六章建立双边际熵桥、端点表缩放及全正条件下的收敛证明。

第三十七章通过同矩高斯替换和协方差的严格凸优化，求 Brownian 参考的最优高斯端点配对。第三十八章恢复整条高斯熵桥、最优仿射漂移和与高斯二次输运一致的零噪路径极限。

第三十九章用时变 Itô 公式导出扩散控制的 HJB 残差恒等式，区分逐点取等、可测反馈与闭环可行性，并以一维加性噪声的线性二次模型复算最优反馈和实际成本差。

## 有限 Markov 跳变的状态能量与反馈

当模式在控制之前已知，可以用模式依赖的能量函数给反馈作均方证书，进而计算扰动在不同跳变边上造成的稳态能量。

[第四十章　随机跳变时，扰动会在哪些模式留下能量](40_forced_markov_jump_moments.md)

[第四十一章　看到当前模式后，怎样求能稳定的反馈](41_observed_mode_feedback_and_coupled_lmis.md)

到达模式作用的无扰动投影模型见[《多重网格方法》第三十一章](https://github.com/glenzli/math-library/blob/34c981199c5e2b1d61c77145bc79075a89a2524a/books/multigrid-methods/31_markov_projection_schedules_and_conditional_covariance_rates.md)。本段使用出发模式矩阵以及给定跳变边的噪声二阶矩。

## 跳变系统的有限期二次最优控制

若当前模式可见，可以从各到达模式的终端矩阵出发，逐步求出模式相关的最优反馈。加性扰动满足边条件矩约束时，沿同一次倒推还可以算出最优代价中的噪声项。

[第四十二章　当前模式已知，怎样倒推有限期最优反馈](42_finite_horizon_markov_jump_lq.md)

[第四十三章　沿跳变边注入的噪声，怎样进入最优代价](43_markov_jump_lq_disturbance_costs.md)
