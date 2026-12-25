# 调查抽样

本书从具体例子进入调查抽样，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [不等纳入概率怎样估计总体总量](01_introduction_to_survey_sampling.md)
2. [辅助总体信息怎样降低抽样误差](02_ratio_estimation.md)
3. [只知道总体边际时怎样校准调查权重](03_calibration_weight_projection.md)
4. [分层抽样：分别估计，再分配名额](04_stratified_sampling_and_integer_allocation.md)
5. [先抽群，再抽单位：两阶段设计的方差](05_two_stage_cluster_sampling_and_variance.md)
6. [每隔几项抽一个，为什么还要看排序](06_systematic_random_start.md)
7. [两项从不一起入样，方差还能无偏估吗](07_zero_joint_inclusion_variance.md)
8. [抽中了却没有答，权重还少哪一步](08_nonresponse_propensity_and_design_variance.md)
9. [同层漏答时，什么时候可以用留下的人代表这一层](09_response_cells_and_augmented_totals.md)
10. [大单位多抽几次，怎么算才不让它代表整个总体](10_unequal_probability_with_replacement.md)
11. [样本个数必须固定时，不等概率怎样实现](11_conditional_bernoulli_and_pair_variance.md)
12. [抽样比率的误差里，哪一项真的有偏](12_generalized_difference_and_ratio_linearization.md)
13. [边际已经对齐，回归的斜率还会带来多少误差](13_chi_square_calibration_and_greg.md)
14. [先测一大批便宜指标，再用小样本估昂贵指标](14_two_phase_difference_estimation.md)
15. [预算固定时，便宜测量和昂贵测量各做多少](15_two_phase_allocation_and_pilot_coefficients.md)

16. [删一份样本重算总量，怎样保留原抽样设计](16_stratified_delete_one_replication_variance.md)
17. [有放回地重抽，却要模仿不放回的调查](17_rescaled_bootstrap_and_ratio_replicates.md)
18. [样本个数必须固定，怎样两两挪动而保住每个入样概率](18_pivotal_sampling_and_pairing_variance.md)
19. [既要固定名额，又要让样本的已知总量尽量对齐](19_cube_balancing_flight_and_landing.md)
20. [已经选定每个单位的入样率，怎样不偏爱某种搭配](20_rejective_maximum_entropy_and_marginal_calibration.md)
21. [每一对只少一点同抽机会，为什么总方差还是变了](21_rejective_local_limit_and_hajek_variance.md)
22. [两张名单有重叠，合并估计不能计两次](22_overlapping_sampling_frames_and_deduplication.md)
23. [发现热点再往旁边查：自适应群抽样的网络权重](23_adaptive_cluster_network_inclusion_and_averaging.md)
24. [直接随机追访最初缺答的单位](24_randomized_followup_and_joint_variance.md)
25. [追访补的是预测残差，名额按残差分](25_followup_residuals_and_adaptive_allocation.md)
26. [两遍都没见到的对象，怎样从已知重叠推算](26_two_visit_capture_recapture_and_exact_size_intervals.md)
27. [两遍记录各有盲区，总量还能不能识别](27_hidden_capture_heterogeneity_and_size_sensitivity.md)
28. [固定重叠的轮换面板与两期差值的方差](28_fixed_overlap_rotating_panels_and_change_variance.md)
29. [多期轮换的协方差衰减与重复均值的合并](29_multiwave_panel_covariance_and_gls_means.md)
30. [从一个有限总体的样本怎样估计分布及其中的分位点](30_finite_population_cdf_and_exact_quantile_rank_intervals.md)
31. [无放回样本怎样给整个固定总体分布同时加上置信带](31_without_replacement_uniform_cdf_bands_and_quantile_inversion.md)
32. [独立不等概率抽样的分布估计与最大偏差带](32_unequal_bernoulli_cdf_and_maximal_design_band.md)
33. [分层超几何的最坏分配反演与分位区间](33_stratified_hypergeometric_total_and_quantile_inversion.md)
34. [第三十四章　只知道两套总体边际，怎样逐步补正一张交叉表](34_raking_kl_projections_and_positive_table_convergence.md)
35. [第三十五章　有些格子本来就不能出现，怎样判断两套边际能否放在一起](35_raking_structural_zeros_and_margin_feasibility.md)
36. [第三十六章　每层抽了两个单位，怎样用少量半样本算方差](36_balanced_half_sample_replication_and_design_variance.md)
37. [第三十七章　比例的分母也会动：Fay 重复何时接近线性化](37_fay_replication_ratio_linearization_and_antipodal_error.md)
38. [第三十八章　按权重一次抽一项，为什么可以让独立时钟同时赛跑](38_successive_pps_exponential_races_and_exact_inclusion.md)
39. [第三十九章　不放回样本的最后响钟，何时接近一条确定的纳入阈值](39_successive_pps_threshold_coupling_and_proxy_weights.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章讨论系统抽样的随机起点与周期性，第七章区分无偏和保守的设计方差估计。第八章把单位漏答与设计抽样分开，算出逆应答率校正的精确方差；第九章按应答人数条件化证明同层调权的适用范围，再用固定辅助预测给出精确有限总体增广偏差。

第十章将单次抽取与至少入样一次的概率分开，比较放回次数权重和去重径路。第十一章条件化到固定容量，利用对称多项式计算包含概率，并证明成对差的非负无偏方差估计。

第十二章追踪比率估计分母带来的二阶偏差和有限总体方差；第十三章说明校准的回归系数如何只进入高阶误差，何时能用样本残差计算标准误。

第十四章拆开两相抽样的误差，在不知道总体辅助均值时给出精确差分估计和方差估计；第十五章按成本与变异分配样本量，区分独立预调查选系数与同一小样本同时拟合。

第十六章用分层删一复制权重恢复线性总量的精确设计方差和协方差，说明有限总体修正与单记录层的界限；第十七章用重标度放回复制恢复相同的线性矩，再计算正分母比率的一阶条件方差和非线性余量。

第十八章以两两枢轴更新精确保住样本大小和边际概率，计算负依赖与配对方差。第十九章在多行平衡约束下进行立方体飞行，区分整数可行性与边际可实现性，并给保边际落地的误差界。

第二十章逆向校准固定样本量的最大熵设计并给出精确递推抽样；第二十一章在独立邀请均值的中心展开局部格点律，算出条件设计的协方差修正及投影方差近似。

第二十二章对双抽样框推导重叠拆分、去重后联合纳入及独立伯努利情形的方差比较。第二十三章把自适应扩查写成触发网络，分别以网络纳入和初选网格平均作无偏估计，并把方差改善与追加成本分开。

第二十四、二十五章加入缺答单位的随机追访：先给不建模初访响应的条件无偏与两阶段方差，再用固定辅助预测、独立后续追访、最优预算分配和先导选择保持该设计保证。

第二十六章从定量无放回重捕推导超几何重叠、Chapman 偏差与精确双尾反演。第二十七章区分随机化设计与异质发现模型，给出不可辨实例、分层恢复和未见量的敏感性范围。

第二十八章对固定重叠的两期轮换样本证明边际均匀、跨期协方差和变化差值方差，比较成对与完整样本的估计。第二十八章将轮换写成 Markov 转移并迭代线性入样特征函数，得到精确任意滞后协方差、重复均值渐近方差与最优线性无偏合并，以及完全互补的退化边界。

第三十章给出简单随机无放回有限总体CDF设计协方差、超几何单阈值反演与固定总体分位点的精确秩覆盖。第三十一章以对称多项式平均证明无放回指数矩界，利用补集提高高抽样比例的统一置信带，并反演所有分位点。

第三十二章给不等概率独立入样的 HT 阈值协方差、前缀最大带与归一化误差。第三十三章在分层超几何分配的层内未知量上取最坏尾完成固定阈值反演，并将各层同时带合成总体分位区间。

第三十四章将边际配平写成相对熵投影，证明正表的唯一解与收敛、交叉乘积比不变；第三十五章用邻接容量判定结构零下的边际可行性，并给一个只能以代数速度逼近边界的例子。

第三十六章构造两单位分层设计的平衡重复符号表，区分有放回和不放回方差；第三十七章以比率为例给出 Fay 重复的一阶分母误差界，以及反号配对后的二阶界。

第三十八章用指数赛跑刻画逐次 PPS 设计及精确纳入概率，区别条件 Bernoulli。第三十九章用门槛集中和同钟耦合区分局部独立近似、全体相依，以及近似权重的均值误差。
