# 鞅论

本书从具体例子进入鞅论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [逐步揭晓的信息与鞅的越界概率](01_introduction_to_martingale_theory.md)
2. [随机何时停下来不改变平均值](02_stopping_time_gambling_free.md)
3. [一条价格路径反复越过区间时有什么约束](03_martingale_upcrossing_finite.md)
4. [路径已经收敛，为什么均值还会跑掉](04_martingale_convergence_uniform_integrability.md)
5. [未来的方差怎样逐步累加](05_square_integrable_martingales.md)
6. [只知道终点的波动，怎样控制途中最大偏移](06_doob_lp_maximal_inequality.md)
7. [把鞅取指数，怎样控制整段路径的越界](07_exponential_supermartingales_and_azuma.md)
8. [走得很宽却很少走：用条件方差重算越界](08_predictable_variance_and_freedman.md)
9. [有界小跳的鞅中心极限定理](09_martingale_clt_for_small_increments.md)
10. [混合正态极限、实现方差和内生反例](10_mixed_normal_limits_and_observed_variation.md)
11. [允许偶尔跳得很大，还能不能得到正态](11_conditional_lindeberg_truncation.md)
12. [不只看终点，整条累积曲线会怎样](12_martingale_functional_clt.md)
13. [平方增量已经很小，途中还能突然偏得很远吗](13_dyadic_square_functions_and_good_lambda_upper.md)
14. [路径一直没走远，还能偷偷攒下很大的平方波动吗](14_reverse_good_lambda_and_predictable_transforms.md)
15. [把信息逐次擦掉，条件平均最终还记得什么](15_reverse_martingales_and_exchangeable_frequencies.md)
16. [可交换的无限读数，何时能看成先抽比例再独立抽样](16_finite_alphabet_definetti_mixture.md)
17. [方差预算还会变，怎样画一条随它走的警戒线](17_freedman_predictable_variance.md)
18. [能不能用实际跳幅，给走过的路径配一根尺度](18_self_normalization_under_conditional_symmetry.md)

19. [每步平均平方不大，大跳还能抬高终点的几阶矩吗](19_martingale_rosenthal_predictable_budget.md)
20. [把实际踩过的步子平方，能不能反推出终点的尺度](20_optional_square_function_and_transform.md)
21. [不另扔硬币，只靠布朗首次出界能生成哪些终点](21_finite_brownian_embeddings_by_interval_exits.md)
22. [同一个终点分布，过程曾经走多高最多能多大](22_call_maximal_bound_and_uniform_embedding.md)
23. [终点只有几个值，最优回撤线是一道楼梯](23_discrete_barycenter_maximal_embedding.md)
24. [把连续分布的尾部均值翻成回撤线](24_continuous_barycenter_and_drawdown.md)
25. [怎样判断两张分布表能不能接成一次保均值的变化](25_finite_convex_order_and_mean_preserving_couplings.md)
26. [中间时刻的分布都一样，路径仍可能记得更早的事](26_multistep_martingale_couplings_and_linear_duality.md)
27. [条件平均虽一直为零，样本平均何时真的趋零](27_martingale_strong_laws_and_predictable_clock.md)
28. [反复观察一条路径，为何最大波动会多一个迭对数](28_martingale_iterated_logarithm_upper_and_simple_walk_sharpness.md)
29. [有限信息树上的鞅表示与局部创新基](29_finite_information_tree_and_martingale_representation.md)
30. [可预测条件投影与不能被驱动表示的正交余项](30_predictable_projection_and_orthogonal_martingale_residuals.md)
31. [在一次矩的端点，熵怎样控制鞅的最大值](31_doob_l_log_l_and_entropy_maximal_bounds.md)
32. [凸函数的跨越余量与离散 Tanaka 局部时](32_discrete_tanaka_convex_remainders_and_local_time.md)
33. [信息扩大下的鞅与可预测补偿](33_filtration_enlargement_and_predictable_compensator.md)
34. [条件随机游走桥的漂移与鞅](34_conditioned_random_walk_bridge_martingales.md)
35. [第三十五章　现在结束就有收益，等下一条信息又值多少](35_snell_envelope_and_finite_optimal_stopping.md)
36. [第三十六章　给事后最优减去一条鞅，怎样得到可核验的停止上界](36_optimal_stopping_martingale_dual_certificates.md)
37. [第三十七章　只知道有限的可交换性，能近似成独立抽样吗](37_finite_exchangeability_urns_and_population_coupling.md)
38. [第三十八章　只看少数颜色，为什么同一张签反复抽到没有那么重要](38_finite_exchangeability_entropy_and_alphabet_bound.md)
39. [第三十九章　抽到红球更容易添红球，红球比例一定会失控吗](39_balanced_two_colour_urn_and_product_martingale.md)
40. [第四十章　比例都趋向同一个数，为什么波动会有三个尺度](40_urn_fluctuation_transition_and_martingale_clt.md)
41. [第四十一章　看过数据再挑方法，也能在任意时刻检查误差吗](41_time_uniform_entropy_change_of_measure.md)
42. [第四十二章　二元风险只看成功次数，怎样少付一点序贯代价](42_beta_mixture_and_uniform_binary_risk_bounds.md)
43. [第四十三章　只在网格上记账，怎样补全整条鞅路径](43_continuous_time_martingale_regularization.md)
44. [第四十四章　时刻由观察决定，还能怎样取条件平均](44_continuous_time_optional_sampling.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第一至四章从条件期望建立离散时间的鞅、取样、上穿和收敛。进入连续时间时，可以读过第二至六章、第十五章后，直接接第四十三、四十四章。研究布朗积分和局部鞅时，可再接《随机微积分》第六至八章。

第五章从鞅差得到可预测二次变差与平方等距，第六章用 Doob 最大不等式控制整段路径。第七章从条件指数矩推导可预测区间宽度的越界界；第八章再用实际的逐轮条件方差作预算，在稀有增量和单侧步长不对称时辨别该用哪条界。第九章用补偿特征函数建立有界小跳的鞅中心极限定理；第十章讨论开局可见的随机尺度、实现方差和内生反例。第十一章通过可预测预算与重新居中，将小跳极限推广到条件 Lindeberg 情形；第十二章用分段方差和 Freedman 界，把终点极限扩展为整条连续插值的极限。

第十三章用二叉鞅的平方预算控制途中越界；第十四章证明反向比较和可预测变换的矩界。

第十五章从逐步丢弃信息得到逆向条件均值与可交换经验频率；第十六章用有限无放回概率的极限给出有限字母上的 de Finetti 混合，并区分无限表示与有限标签对称。

第十七章将固定预算 Freedman 界分层，得到任意时刻可用的随机方差警戒线；第十八章在条件对称下直接用实际平方和作高斯混合自归一化，并给出非对称失败与不连通置信集合。

第十九章从 Taylor 余项推出一般有限实鞅的 Rosenthal 型高阶界，并分清随机可预测方差与单步跳幅；第二十章用实际平方函数与终点平方恒等式，在给定高阶矩范围内证明双向控制并推广可预测变换。

第二十一章用条件均值的区间出界嵌入有限分布与有限鞅，计算总用时并构造最大值不同的嵌入。第二十二章以正部支付给运行最大值作锐上界，再证明均匀终点的线性回撤障碍恰能达到它。

第二十三章将有限离散终点的尾部均值排成布朗出界楼梯，同时实现所有高度的鞅最大值上界，并识别顶点原子。第二十四章对有界区间上的正密度用网格夹证连续回撤公式，再以尾部重心反演恢复终点律、计算最大值生存律。

第二十五章用折线与有限线性不可行证书证明凸序等价于有限支撑鞅耦合。第二十六章拼接多时刻边缘，以相邻表不变但三时刻成本不同的例子解释路径自由度，再证明有限线性上下界的无间隙。

第二十七章用可预测预算局部化与 Kronecker 引理证明确定及方差时钟的鞅强律，给均方不足以保证强律的反例。第二十八章以几何分层和 Freedman 界证明迭对数常数一的上界，并用独立块和 Stirling 中偏差验证对称游走的锐性。

第二十九章构造有限信息树的概率加权创新正交基，证明全局展式、逐层可预测表示及驱动维数下界。第三十章用条件协方差法方程及伪逆得到平方可积鞅的最佳可预测拟合、条件正交余项和终点能量分解，并证明岭正则化的拟合收敛。

第三十一、三十二章从首次越界事件积分与终点熵推导归一化 Doob 端点最大不等式，构造闭鞅可积终点而最大值不可积反例；建立离散正部 Tanaka 跨越余量、可预测补偿与空间积分平方变差，以及整数最近邻随机游走局部时。

第三十三章建立有限过滤浸入的等价条件、初始扩大可预测补偿、增量能量及条件概率密度漂移。第三十四章以无放回端点桥证明精确漂移、归一化偏移鞅、协方差闭式与中前段最大偏移界。

第三十五章构造最小超鞅 Snell 包络，证明最早接触停止取得条件最优。第三十六章把包络写成鞅与可预测下降，给逐路径精确的鞅对偶、可行规则上下界和二阶误差控制。

第三十七章从有限可交换配额得到无放回鞅与身份耦合；第三十八章用条件相对熵和有限总体方差推导依赖字母表大小的近似界。

第三十九章归一化二色固定增量罐的反馈并证明比例强律；第四十章从可预测平方权重得到次临界、临界和保留随机记忆三种比例尺度。

第四十一章把指数加权换测度与混合超鞅相接，允许停时和权重同时由数据选。第四十二章证明二元似然的 Beta 混合代价，推导可同时用于规则集合与任意时刻的风险区间反演。

第四十三章用稠密网格的上穿计数与递减信息极限，给有限时域可积真鞅构造 càdlàg 修正。第四十四章从停时信息和渐进可测性出发，用向上取整及一致可积性证明有界停时的条件取样，并推导停止过程的鞅性质。
