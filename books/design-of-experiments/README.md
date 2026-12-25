# 试验设计

本书从具体例子进入试验设计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [四个单位的完全随机分配](01_introduction_to_design_of_experiments.md)
2. [先配对再抽签究竟改变了什么](02_blocked_randomization.md)
3. [两个因素一起改变时怎样辨别交互](03_factorial_randomization_contrasts.md)
4. [Fisher 随机化检验：把所有可能的签再翻一遍](04_fisher_randomization_tests_and_ties.md)
5. [从随机化检验反推出常数效应的区间](05_constant_effect_test_inversion.md)
6. [异质效应下的 Neyman 方差](06_heterogeneous_effects_and_neyman_variance.md)
7. [有限总体正态近似与学生化覆盖](07_finite_population_clt_and_studentized_coverage.md)
8. [调整协变量能省下哪部分抽签波动](08_covariate_adjustment_by_design.md)
9. [分组不够平衡，重新抽一次会怎样](09_rerandomization_balance_and_limit_law.md)
10. [按班抽签时，实验是要代表学生还是代表班级](10_cluster_randomization_and_estimand_weights.md)
11. [同组有人接受处理，没有接受的人会怎样](11_two_stage_randomization_and_spillovers.md)
12. [只做一部分组合，哪些效果会看起来一模一样](12_regular_fractional_factorial_aliasing.md)
13. [把实验翻一面，能拆开哪一组混淆](13_foldover_and_block_confounding.md)
14. [不只问哪个因素有用，还要找往哪里调](14_quadratic_response_surfaces_and_local_optimization.md)
15. [离中心同样远，为什么有些方向估得更准](15_central_composite_design_and_rotatability.md)
16. [整炉换温度、单片换涂层，哪一层才是重复](16_split_plot_randomization_and_contrasts.md)
17. [同一张方差分析表里，为什么要除以两个误差均方](17_split_plot_anova_two_error_strata.md)

18. [去哪儿采下一点，才能让整张响应面更清楚](18_information_and_d_g_equivalence.md)
19. [二次曲线的份额，可以精确分到三个位置](19_quadratic_optimal_design_and_integer_allocation.md)
20. [如果只估一个对比，信息该往哪里放](20_c_optimal_design_and_elfving_geometry.md)
21. [在区间内测，怎样把区间外的预测做准](21_chebyshev_extrapolation_and_contrast_allocation.md)
22. [实验次数不能切开，怎样精确安排单个对比](22_exact_integer_contrast_allocation_and_marginal_gains.md)
23. [两种对比都要准，怎样分给最吃亏的一个](23_minimax_multi_contrast_allocation_and_dual_weights.md)
24. [加权 A 最优设计与逆信息矩阵的迹证书](24_weighted_a_optimality_and_trace_inverse_certificate.md)
25. [E 最优设计的最小特征值、谱证书与二次回归](25_e_optimality_spectral_certificate_and_quadratic_design.md)
26. [同一个单位做两次实验，怎样消掉共同的时段漂移](26_two_period_crossover_randomization_and_drift.md)
27. [先做的处理留下痕迹时，怎样把残留与当期效应分开](27_crossover_carryover_and_four_history_identification.md)
28. [每对只抽一次，怎样估配对试验的抽签方差](28_paired_design_variance_and_effect_heterogeneity.md)
29. [借别的配对调整基线，为什么不偏却可能更吵](29_leave_pair_out_adjustment_and_covariance.md)
30. [第三十章　区组装不下所有处理，怎样知道两个处理还能比较](30_incomplete_block_information_and_effective_resistance.md)
31. [第三十一章　哪种不完全区组最公平：成对平衡与加一组时的取舍](31_balanced_incomplete_blocks_and_pair_update_optimality.md)
32. [各层抽签比例不同，怎样合成全体的处理效应](32_stratified_randomization_and_treatment_quota.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

尖锐零假设的有限样本检验之后，第六章计算异质效应的设计方差，第七章证明有限总体正态近似和学生化区间的渐近覆盖。第八章用固定调整的设计方差及组别斜率估计区分事后调整，第九章用对称接受事件说明事前重随机，并推导截断高斯极限。读完第六章也可接[第三十二章](32_stratified_randomization_and_treatment_quota.md)，从层内效应推出全体效应的权重、精确设计方差和整数名额分配。

第十章分开整群随机下的个人平均与群平均，并在抽签层计算方差。第十一章加入第二层群内抽签，给出覆盖策略下的溢出目标、正性边界和尖锐检验条件。

第十二章用定义词读出规则部分设计的别名和分辨率，第十三章用补全部分与折叠增补拆分效应，并明确哪些项与批次截距无法区分。

第十四章从连续因素的斜率与曲率确定可行的优化候选，第十五章用中心复合设计区分二次曲率、给出预测方差旋转条件，并用重复读数检验失拟。

第十六章分清裂区设计里整炉和单片两次抽签，分别计算主效应和交互对比的方差；第十七章用两个误差空间建立精确的方差分析，并区分相同分母带来的检验依赖。

第十八章由信息矩阵的点方向导数证明 D-最优与 G-最优的等价，并给非最优配置的效率下界；第十九章为单因素二次回归写出全域证书，比较近似份额、三点整数配额与专门估计曲率的分配。

第二十章用 Elfving 正负凸包证明单对比最优设计，纳入秩不足但对比仍可估与已知成本差异。第二十一章用切比雪夫交替证书给任意次数多项式的外推位置、最高次系数份额与实际整数配额损失。

第二十四章从逆信息加权迹的严格凸性证明A最优点敏感性等价证书，并显式求二次回归的加权平方根份额。第二十五章由最小谱的凸对偶及分离定理证明E最优全域证书、二次回归唯一三点配置与参数尺度边界。

第二十六章比较两时段交叉实验的独立抽签、平衡抽签与漂移方差；第二十七章用四种处理历史识别当期和残留效应，给出有限总体的精确对比方差。

第二十八章精确分解配对方差估计中的对效应异质性，说明预先分组何时有益。第二十九章给出留对基线调整的有限样本无偏性和交叉协方差，并用两对的穷举区分调整改善与误差相关。

第三十章将不完全区组的投影信息写成共现图及有效电阻；第三十一章从固定迹证明成对平衡的最优性，并比较单次增补时行列式与指定对比的收益。
