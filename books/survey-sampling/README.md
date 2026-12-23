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
