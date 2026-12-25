# 因果推断的数学

先处理一个可完全计算的例子，再建立因果推断的数学的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限结构因果模型中的观察和干预](01_causal_inference_mathematics_foundations.md)
2. [有限模型中的后门调整](02_back_door_adjustment_finite_models.md)
3. [没有直接控住混杂时，中介变量还能告诉我们什么](03_frontdoor_finite_identification.md)
4. [条件化为什么反会制造关联](04_collider_selection_bias.md)
5. [把见到的人群重新称重，再补上一项残差](05_weighting_augmented_estimators.md)
6. [同一张观测表，最乐观和最悲观能差多少](06_partial_identification_bounds.md)
7. [随机发出邀请，为什么只能知道一部分人的参与效果](07_binary_instruments_and_local_average_effects.md)
8. [同一张邀请试验表，能支持多少种未观察到的结果](08_instrumental_compatibility_and_sharp_bounds.md)
9. [检验两组变量独立，先找它们的祖先](09_ancestral_moral_graphs_and_independence.md)
10. [选调整变量，先把处理的出边剪掉](10_backdoor_adjustment_by_graph_surgery.md)
11. [看不见混杂时，中间环节何时足以识别总效应](11_front_door_with_latent_confounding.md)
12. [把中间量固定住，还是让它取另一种处理下的值](12_natural_mediation_and_cross_world_limits.md)
13. [每次只放宽一点邀请，可以看见谁的参与效果](13_continuous_instruments_and_marginal_effects.md)
14. [同样多的人参加，两项政策的结果也可能不同](14_threshold_policies_and_ate_bounds.md)
15. [前一次决策改了状态，后一次决策该怎样比较](15_longitudinal_g_formula_and_policy_weights.md)
16. [两个时间点的模型分别错一点，会怎样影响政策估计](16_stagewise_augmentation_and_double_robustness.md)
17. [邻居参与了实验，怎样知道谁实际上受到了影响](17_interference_exposure_mapping_randomization.md)
18. [先决定每条街装多少，再看给谁装有什么影响](18_two_stage_saturation_and_policy_effects.md)

19. [只在有读数的单位里比较，为什么随机也不够](19_lee_bounds_for_monotone_outcome_observation.md)
20. [同样截掉一份读数，为什么不能跨层借份额](20_stratified_lee_bounds_and_selection_direction.md)
21. [没量到的混杂因素，可以用两支不同的代理仪表补上吗](21_proxy_outcome_bridges_and_finite_completeness.md)
22. [一边用结果桥，一边用行动桥，错一边会怎样](22_proxy_treatment_bridge_and_double_robustness.md)
23. [配好的两台机器，仍可能有不同的被选机会](23_matched_pair_hidden_assignment_sensitivity.md)
24. [同样多的配对，为什么一个检验更经得住偏向](24_design_sensitivity_of_signed_scores.md)
25. [平均处理效应的影响函数与精度界](25_average_treatment_pathwise_derivative_and_efficiency.md)
26. [轮流留出一折：正交分数如何用上全部样本](26_cross_fitted_orthogonal_score_and_variance.md)
27. [处理改了中间状态，还能从另一组借一条中介规则吗](27_conditional_vs_marginal_mediator_policies.md)
28. [两组都要提供信息，估计中介规则该补哪些残差](28_conditional_mediator_policy_influence_function.md)
29. [随机分组能看见两张成绩表，却不能把同一人的两条结果配上](29_individual_effect_distribution_and_sharp_transport_bounds.md)
30. [能按基线分组就先分组，不要把同名分位数当作同一个人](30_stratified_effect_quantiles_and_rank_assumptions.md)
31. [残差回归比较的，是哪一部分单位](31_overlap_weights_and_partialling_out_target.md)
32. [重叠目标随配置规律改变时，残差估计怎样校正](32_overlap_influence_and_cross_fitted_residual_ratio.md)
33. [漏掉一列数据，回归系数到底能动多少](33_omitted_variable_projection_and_partial_r_squared.md)
34. [系数还没归零，检验为什么已经不同了](34_sharp_t_statistic_sensitivity_and_robustness_value.md)
35. [当处理规则在一条界线上突然变化，怎样从两边读数识别局部效应](35_sharp_regression_discontinuity_local_linear_identification.md)
36. [门槛只改变使用概率时，弱断点为何需要不同的比值区间](36_fuzzy_regression_discontinuity_local_compliance_and_fieller.md)
37. [倾向分数的平衡性质与粗化偏差](37_propensity_balancing_scores_and_coarsening_bias.md)
38. [倾向权重的校准与平衡误差证书](38_propensity_weight_calibration_and_balance_certificates.md)
39. [第三十九章　两组原先就不同，怎样用变化量比较一次措施](39_two_period_difference_in_differences_and_parallel_trends.md)
40. [第四十章　不同组在不同日期上线，为什么同一个回归系数可能反号](40_staggered_difference_in_differences_and_negative_weights.md)
41. [第四十一章　历史走势拟合得再好，什么时候能可信地借来未来对照](41_synthetic_control_factor_alignment_and_extrapolation.md)
42. [第四十二章　轮流假装每个单位受处理，什么条件下才是精确检验](42_synthetic_control_placebos_and_random_assignment_inference.md)
43. [第四十三章　工具只轻轻推了一下，能不能不做除法就检验效应](43_anderson_rubin_exact_tests_and_inversion.md)
44. [第四十四章　弱工具为什么会给出柯西尾，又为什么区间会无界](44_weak_instrument_ratios_and_unbounded_confidence.md)
45. [第四十五章　不把所有人强行放进同一组，怎样估计改变分配倾向的效果](45_incremental_propensity_interventions_and_support_limits.md)
46. [第四十六章　干预规则来自现有数据，影响函数为什么要多算一项](46_incremental_policy_influence_function_and_cross_fitting.md)
47. [第四十七章　不必唯一重建隐状态，也可能唯一确定想要的平均值](47_proxy_target_identification_without_full_rank.md)
48. [第四十八章　弱代理不必处处求逆，关键是平均值用到了哪些方向](48_weak_proxy_singular_directions_and_target_regularization.md)
49. [第四十九章　新车间只提供设备档案，怎样估计那里的处理效应](49_transport_from_randomized_trial_and_target_covariates.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第五章区分分层调整的识别条件和抽样误差，第六章计算缺重叠与反事实获益的尖锐界。第七章引入二元工具变量和局部平均因果效应；第八章从观测概率表构造相容模型、总体效应的尖锐界，以及允许反向者时的可行区间。第九章给祖先道德图的消元与条件独立证明，第十章通过删出边的辅助分布证明一般后门调整。

第十一章用潜在混杂的离散结构推导前门总效应，第十二章区分控制、自然与随机中介干预，并以观察相容的两套模型检验跨处理情形的识别条件。

第十三章从二档工具变量发展到共同门槛与边际参与效应；第十四章比较随机门槛政策，并求缺失两端门槛时的尖锐总体效应界。区分了连续区间导数、两档比值、政策加权与总体效应四类结论。

第十五章明确动态政策的逐阶段可交换、支持与路径加权；第十六章证明两阶段增广读数的精确乘积偏差，并给出独立评估时的根号样本量推断条件。

第十七章用有限随机设计建立干扰下的曝露估计，区分边际正性与零联合概率；第十八章比较群间两阶段分配下的自家、邻居和整体方案效果，核对群级随机化对方差的影响。

第十九章在随机分配、单调可见性下构造始终可见群体的 Lee 截尾尖锐界，处理离散截点；第二十章规定层内保留额度及合并权重，证明与标准化汇总界的包含关系，并允许单调方向在预先分层之间改变。

第二十一章从代理秩条件与结果桥识别潜在均值，核对桥非唯一及失秩边界。第二十二章构造行动桥和增广矩，精确写出两支桥都不准时的乘积误差。

第二十三章把组内隐藏分配赔率的限制转化为精确的加权符号尾概率，区分尖锐常数效应和平均效应。第二十四章比较符号、符号秩与固定权重规则的设计敏感度，并在权重独立同分布的情形给出分界处的功效。

第二十五、二十六章扩展第五章的单次分割：从观测律的路径导数推出平均处理效应的影响函数及规则渐近线性精度界，再用整折交叉拟合、乘积误差和可估方差达到相应的一阶极限。

第二十七章在有处理后共同原因时区分按现状态借用与边际重抽两种中介规则，证明支持条件、分解顺序和协方差缺口。第二十八章用有限条件表的路径导数推导四块有效影响函数、借用规则的独立误差来源和有限表推断。

第二十九章以有限运输割推导个体效应分布的点态锐界，区别跳点及多阈值的同时可达性。第三十章保留观测基线，给分层锐界与可达分位端点，并区分分位差、共同秩假设和凸差损失的极端配对。

第三十一章用重叠权重明确配置比较的人群与常斜率残差回归的目标，区分残差方差和总体效果。第三十二章推导重叠目标的典范影响函数、配置概率平方偏差和交叉拟合推断，并比较已知与未知配置规律。

第三十三章以两个条件投影定量分析遗漏列的偏差，证明遗漏块界、等号条件及只给部分 R² 上界时的锐区间。第三十四章分开系数偏差、常规标准误与自由度，计算点稳健值和矩形约束下最不利的 t 统计量，给出最坏结果强度在内部的例子。

第三十五、三十六章明确确定断点的潜在均值连续性识别与局部线性边界偏差方差及联合正态；再建立概率断点的局部服从者效应、共享两跳跃的协方差与弱分母极限/线性对比反演置信集合。

第三十七章以有限协变量模型证明二元倾向平衡充要条件、可辨性及粗化的条件协方差偏差和区间宽度界。第三十八章刻画归一化目标权重唯一性、总变差最坏偏差、有限特征校准与结果残差的增强证书。

[第四十九章](49_transport_from_randomized_trial_and_target_covariates.md)可接在第三十八章后阅读。目标协变量的比例由独立样本提供，源试验的条件效应由随机分配识别。该章说明何时可以把两份数据合在一起估计目标效应，并计算密度比加权与两样本增广量。

第三十九章区分双重差分的反事实趋势和效应，用条件共同趋势识别背景标准化，并给趋势偏差敏感区间。第四十章为交错上线分解批次与日期的正权比较，展示双向固定效应在全部实际效应为正时也能给负系数。

第四十一章将合成对照的历史拟合写为凸包投影，证明哪些未来因子受历史缺口控制，区分跨度缺失、噪声与外推放大。第四十二章按已知分配规律校准安慰剂排名，处理并列、不均匀设计与条件报告，区分精确检验与观察性对照。

第四十三章通过正交投影给出高斯 Anderson–Rubin 的精确有限样本检验；第四十四章对照弱工具比率的柯西与重尾，并把置信集合的无界性归到第一阶段的变化。

第四十五章用增量胜算规则保留原分配支持，识别效应曲线、导数和边界。第四十六章推导条件比值的影响函数，区分已知设计与未知分配规律，并证明交叉拟合的误差和极限。

第四十七章从行空间研究不完备代理下的目标识别，构造观测目标唯一却因果不同的完整分布反例。第四十八章在已知有限矩阵高斯实验中区分目标弱方向，给出最坏线性风险最优正则和带偏差预算的区间。
