# 在线凸优化

本书从具体例子进入在线凸优化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [逐轮选择中的投影更新与后悔界](01_introduction_to_online_convex_optimization.md)
2. [多个预测意见怎样用乘法重分权重](02_regret_multiplicative_weights.md)
3. [每轮损失有曲率时后悔量为何只按对数增长](03_logarithmic_regret_strong_convex.md)
4. [为什么预测概率的对数损失能给常数级比较界](04_expert_mixability_log_loss.md)
5. [不用对数损失，专家集成还能只付一笔初始代价吗](05_brier_loss_exp_concave_aggregation.md)
6. [镜像下降：不必总拿欧氏距离量一步](06_bregman_mirror_descent.md)
7. [让每个坐标按自己的梯度历史走](07_adaptive_diagonal_gradient_bounds.md)
8. [比较对象也在移动，后悔量该怎样算](08_dynamic_regret_and_path_length.md)
9. [如果提前猜到了下一步梯度，怎样只为猜错的部分付费](09_optimistic_updates_and_prediction_error.md)
10. [只在某些轮发言，也能与算法作公平比较](10_sleeping_specialists_and_interval_regret.md)
11. [用少量重新起跑的算法，照顾每一个连续区间](11_dyadic_restarts_and_strongly_adaptive_regret.md)
12. [只看损失值，怎样从球面抽样得到方向](12_ball_smoothing_and_value_feedback.md)
13. [一次查询和两次查询，各要付多少后悔量](13_one_and_two_query_regret.md)
14. [只看见所选方案的损失，怎样给其他方案更新权重](14_finite_bandit_exponential_weights_and_importance.md)
15. [不知道哪一项略好，为什么要付探索代价](15_bandit_information_lower_bound.md)
16. [指数凹损失、在线 Newton 与对数行列式](16_exp_concave_online_newton_and_log_determinant.md)
17. [满矩阵 AdaGrad 和有效梯度秩](17_full_matrix_adagrad_and_effective_gradient_rank.md)
18. [在线到批量的风险与鞅置信界](18_online_to_batch_risk_and_martingale_confidence.md)
19. [强凸风险控制方差及快速风险界](19_curvature_self_bounding_variance_and_fast_risk_rates.md)
20. [不预知比较范围的标量混合势与后悔界](20_parameter_free_scalar_mixture_potential_and_regret.md)
21. [二阶混合势及坐标自适应凸后悔](21_second_order_mixture_potential_and_coordinate_adaptation.md)
22. [延迟反馈并行线程及块下界](22_delayed_feedback_parallel_learners_and_block_lower_bound.md)
23. [到达序梯度更新与累积重叠界](23_arrival_order_gradient_updates_and_overlap_delay_bounds.md)
24. [固定分享与专家切换路径的先验](24_fixed_share_switching_experts_and_path_prior.md)
25. [未知切换数的均匀混合与计数下界](25_unknown_switch_counts_beta_mixture_and_log_loss_lower_bounds.md)

26. [第二十六章　对所有切换次数同时给保证，额外代价的最坏情况下界到底是多少](26_switch_class_redundancy_and_exact_minimax_tradeoffs.md)
27. [第二十七章　切换专家时不只是次数重要，怎样让不同转移模式也自动获得相应的权重](27_dirichlet_markov_path_priors_and_transition_complexity.md)

28. [第二十八章　只比一个固定专家还不够时，怎样把逐类替换的后悔量降为多条普通专家学习](28_internal_and_swap_regret_stationary_reduction.md)
29. [第二十九章　从累积替换收益的正部出发，怎样构造匹配过程并证明有限相关均衡存在](29_regret_matching_and_finite_correlated_equilibrium.md)

30. [第三十章　有限向量博弈的可接近性：将长期平均向量推向一个闭凸集](30_blackwell_convex_set_approachability_and_projection.md)
31. [第三十一章　半空间条件只近似满足时怎样处理误差，以及遗憾向量为什么可被推入负正交体](31_vector_approachability_residual_certificates_and_orthant_regret.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用 Bregman 散度统一欧氏投影与负熵更新，允许一般凸损失；第七章把步幅交给逐坐标梯度平方和，区分实际损失与证明上界。第八章把比较对象改为可移动的路径，并给出上界和分块下界；第九章用乐观双投影把预测误差与路径长度分开记账。

第十二、十三章只允许测量函数值，区分球面和球内平均、一次和两次反馈，再把试探和内缩的代价分开记账。

第十六章用指数凹的方向曲率证明在线 Newton 的对数后悔界；第十七章在一般凸损失下用满矩阵平方根度量追踪真正出现的梯度方向。

第十八章用过去可测的输出与有界鞅差将在线后悔转为期望及高概率总体风险界；第十九章由总体强凸风险控制条件方差，吸收随机误差并得到对数后悔对应的快速风险界。

第二十章证明标量正乘积混合势到任意时域及比较对象的后悔界；第二十一章保留实际反馈平方和，建立二阶分区指数势界及分坐标自适应凸后悔。

第二十二章以轮询或自适应线程处理延迟全梯度，并给出匹配阶数的块下界；第二十三章按实际到达顺序处理梯度，用精确回合重叠数控制累积延迟后悔。

第二十六章从完整类别串的概率质量推出按切换次数分类保证的精确可行域和最小最大额外余量下界；第二十七章按未知 Markov 转移行的 Dirichlet 先验推导路径混合、条件预测、经验转移熵与额外复杂度及隐状态递推。

第二十八章区分固定专家、成对内部与交换后悔，使用行随机矩阵不变分布将标签依赖替换化为普通加权指数学习，并保留行权重的平方代价；第二十九章以累积替换收益正部的流量平衡消去平方势一次项，从有限混合过程的经验联合分布证明相关均衡的线性证书与存在性。

第三十章由有限混合向量表、凸集严格分离和投影半空间证明 Blackwell 闭凸集可接近性充要条件与确定性距离界，并在明确条件抽样模型中证明均方及几乎必然收敛；第三十一章保留逐步半空间容差，证明扩张目标的精确最佳渐近半径，给负正交体遗憾的显式混合选择与平方势距离证书。
