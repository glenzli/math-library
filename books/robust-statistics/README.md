# 稳健统计

本书从具体例子进入稳健统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [少量任意污染怎样移动中位数](01_introduction_to_robust_statistics.md)
2. [截尾均值如何平衡抗污染和中心估计](02_robust_location_trimming.md)
3. [把极端残差截平后中心方程还会有几个解](03_bounded_location_score.md)
4. [多维数据的中位数为什么不能逐坐标独立取](04_geometric_median_optimality.md)
5. [让一个点反复向加权中心移动，为什么会收敛](05_smoothed_geometric_median_descent.md)
6. [污染样本下的 Huber 位置](06_robust_huber_contamination_location.md)
7. [稳健地量一组数据有多散](07_median_absolute_deviation.md)
8. [用两点斜率估计一条稳健的直线](08_theil_sen_regression.md)
9. [残差已经截平，为什么一个远点还能拉偏整条线](09_robust_regression_high_leverage.md)
10. [最小截尾二乘能承受多少整条记录被替换](10_least_trimmed_squares_breakdown.md)
11. [先在小组内取均值，再让多数小组投票](11_block_median_of_means.md)
12. [用稳健的方向方差拼回一张协方差矩阵](12_robust_covariance_from_directional_blocks.md)
13. [污染邻域与尖锐均值模量](13_contamination_neighborhoods_and_sharp_mean_modulus.md)
14. [高斯位置污染半径和样本中位数](14_gaussian_location_under_huber_contamination.md)
15. [截平拉力以后，中心估计还有多大波动](15_huber_asymptotic_linearity_and_influence.md)
16. [坏读数越来越少时，怎样选截平阈值](16_huber_shrinking_contamination_risk.md)
17. [把读数两两平均再取中位数，精度会升到哪里](17_pairwise_location_and_u_quantiles.md)
18. [配对中位数能扛住一个坏读数，却能扛住多少个](18_hodges_lehmann_influence_and_breakdown.md)

19. [只比较两条记录的先后，还能得到相关系数吗](19_kendall_signs_and_gaussian_copula_bridge.md)
20. [两两都估得像样，拼起来却不是一张相关矩阵](20_kendall_matrix_concentration_and_repair.md)

21. [丢掉每条读数的长短，还能估出椭圆形状吗](21_tyler_shape_geodesics_and_iteration.md)
22. [半径没有方差，也能给形状画误差条吗](22_angular_likelihood_and_tyler_limits.md)
23. [少数读数特别大，为什么对数得分仍能找均值](23_catoni_log_score_and_mean_deviations.md)
24. [方差没有报出来时，怎样得到看得见的均值区间](24_paired_kurtosis_pilot_and_unknown_scale.md)
25. [不拟合平均值时，怎样找出一条分位线](25_quantile_regression_check_loss_and_dual.md)
26. [折线损失不能求二阶导，分位线的误差条从哪里来](26_quantile_regression_fixed_design_sandwich_limit.md)
27. [全变差给高斯协方差留下多大的污染歧义](27_gaussian_covariance_contamination_modulus.md)
28. [用各方向绝对投影的中位数恢复协方差](28_robust_gaussian_covariance_from_directional_medians.md)
29. [允许几条读数被替换，怎样给中位数作精确区间](29_exact_median_intervals_under_replacements.md)
30. [即使数据看起来干净，诚实区间为何仍有宽度](30_strong_contamination_median_rates_and_honesty.md)
31. [少量测量值来自任意分布，怎样比较两种总体模型](31_huber_contamination_clipped_likelihood_ratio.md)
32. [对称正态位置比较的最坏误差，每多一次测量能缩小多少](32_symmetric_gaussian_robust_testing_affinity_exponent.md)
33. [截尾均值的温莎化投影、极限分布与影响函数](33_trimmed_mean_winsor_projection_and_influence.md)
34. [有限方差与任意替换下截尾均值的误差界](34_trimmed_mean_finite_variance_replacement_bounds.md)
35. [用成对距离的分位点估计尺度，不必先猜出分布中心](35_pairwise_distance_quantile_scale_and_influence.md)
36. [成对距离尺度何时爆炸或塌缩，为什么四分位点特别稳健](36_pairwise_scale_exact_implosion_explosion_and_quartile.md)
37. [任意替换下的同时分布带与分位秩区间](37_replacement_uniform_cdf_and_quantile_bands.md)
38. [用截断控制任意替换下的一维运输误差](38_trimmed_transport_estimation_under_replacements.md)
39. [第三十九章　点云没有一条天然排序，怎样定义一个多元中间点](39_halfspace_depth_regions_and_finite_centerpoints.md)
40. [第四十章　少数记录被换掉时，半空间中位数会不会跟着跑](40_halfspace_depth_replacement_and_directional_approximation.md)
41. [只看一团最紧的点，协方差能承受多少替换](41_minimum_covariance_determinant_breakdown.md)
42. [椭圆一步比一步紧，为什么还可能选错一团点](42_mcd_concentration_steps_and_gaussian_trimming_scale.md)
43. [第四十三章　只留下每个点的方向，还能认出椭圆的形状吗](43_spatial_sign_covariance_and_elliptical_shape_inversion.md)
44. [第四十四章　不让一个极远的点拽走主轴](44_spatial_sign_pca_under_replacement_and_center_error.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

位置估计之后，第七、八章分别处理尺度与固定设计回归；第九章区分响应残差与设计高杠杆，给有限污染下的局部曲率控制；第十章建立一般位置条件下最小截尾二乘的精确替换阈值。

第十一章用分块均值中位数区分抽样波动与任意替换，并在混合污染模型举出不可识别的均值。第十二章用稳健方向平方均值恢复协方差，区分统计保证、优化代价及未正确居中带来的偏差。第十三、十四章精确刻画混合污染邻域的相交，比较方差类与固定宽度高斯位置的最坏总体误差，并给样本中位数概率界。

第十五章用有界得分展开 Huber 中心的抽样波动，计算单点影响并检查截断点的边界；第十六章把逐渐缩小的污染和抽样波动放在同一尺度，求正态位置下的截平阈值并区分极限风险与实际二阶矩。

第十七章用 U 统计量投影与移动阈值反演，证明不同索引配对中位数的位置极限；第十八章推导污染影响函数和两侧有限替换崩溃点，区分局部稳健与全局排序抗性。

第十九章用象限几何推出 Kendall 秩与高斯 copula 潜在相关的正弦桥，区分 Pearson 尺度和并列；第二十章从不相交配对证明全矩阵浓缩，并控制整行替换、最近相关矩阵修正与稀疏阈值。

第二十一章把椭圆形状与半径分开，证明 Tyler 估计的严格子空间条件与迭代收敛；第二十二章从球角似然及球面四阶矩推出固定维度的渐近分布和局部影响。

第二十三章用对数得分的两条指数包络证明有限方差下的均值偏差界。第二十四章先证明未知且不受控方差下诚实区间的不可能性，再用已知峰度、配对方差先导和独立分样本得到可报告的区间。

第二十五章由分位损失、有限线性规划与对偶得分解释分位回归、并列和高杠杆。第二十六章用 Knight 恒等式及凸函数局部一致性证明固定设计异方差分位回归的三明治极限，并用零密度例说明正态近似的边界。

第二十七、二十八章分别处理居中高斯协方差的两个问题：计算混合污染下精确的总体歧义直径，再为有限样本的任意整行替换给出方向中位数夹逼，并说明怎样把夹逼变成一张正定矩阵。

第二十九章用秩交错和二项计数给出有限替换下中位数区间的精确最坏覆盖与长度边界。第三十章以经验分布界及位置耦合证明两项误差尺度和诚实区间在无替换数据上的长度下界。

第三十一、三十二章从混合污染邻域的相交与分离，构造正规化最不利密度及截断乘积的精确稳健检验；对反射对称正态位置模型直接计算亲和度，并自含证明最坏错误和的精确指数与两个污染边界。

第三十三章以固定温莎化比较和随机截尾边界错位项证明固定比例截尾均值的根号极限、方差一致估计及有界单点影响。第三十四章通过尾数集中、固定截平偏差和 Bernstein 界证明有限方差普通均值对所有允许替换的非渐近误差，再以两点不可分辨构造给污染平方根门槛。

第三十五章研究成对距离分位数尺度的正态归一化、Hoeffding投影与分位CLT及影响函数；第三十六章精确推导互异样本中距离次序尺度的爆炸/塌缩所需替换次数及四分位次序的有限样本和渐近双向崩溃最优性。

第三十七章把任意替换分解为统一的计数误差，给分布带、同时分位反演及单分位二项秩区间；第三十八章区分小概率污染和远距离运输，用矩约束给截断误差、分尾抽样界及污染的有限样本两点下界。

第三十九章从半空间的含边界计数推出凸包交描述和有限中心点。第四十章计算任意替换对深度的统一影响，给出最深点不逃离原凸包的条件，并分离有限方向、抽样与替换误差。

第四十一章刻画最小协方差行列式在有限替换下的爆大与压扁门槛；第四十二章证明 C 步的行列式下降，区分局部稳定、全局最优及高斯中央截断的尺度校准。

第四十三章用空间符号抵消椭圆半径，由严格凸函数证明方向谱的排序与形状反演。第四十四章分离抽样波动、任意替换与中心偏差，并用谱隙把算子误差换成主轴角度误差。
