# 非参数统计

本书从具体例子进入非参数统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [非参数统计的对象与第一个例子](01_introduction_to_nonparametric_statistics.md)
2. [从局部计数到核密度估计](02_kernel_density_bias_variance.md)
3. [从窗口中的读数估计一条回归曲线](03_kernel_regression.md)
4. [用局部直线修正边界偏差](04_local_linear_regression.md)
5. [观测位置随机时，局部曲线为什么会偏](05_random_design_bias_and_pointwise_inference.md)
6. [选带宽时，别让一个点给自己打分](06_leave_one_out_bandwidth_selection.md)
7. [最近邻回归与随机半径](07_nearest_neighbor_regression.md)
8. [最近邻密度、覆盖概率与边界](08_nearest_neighbor_density_and_coverage.md)
9. [正交级数密度、整体风险和非负投影](09_orthogonal_series_density_and_projection.md)
10. [最小二乘密度选型与独立验证](10_least_squares_density_selection_and_holdout.md)
11. [密度边界核与反射修正](11_boundary_kernel_density_and_reflection.md)
12. [Lepski 点态带宽选择](12_lepski_pointwise_bandwidth_selection.md)
13. [不是带宽选坏了：有些密度差异本来就难看见](13_two_point_lower_bounds_and_pointwise_density.md)
14. [每个小格都难猜一点，整条曲线就不可能猜得太准](14_assouad_and_integrated_density_rates.md)
15. [读数上下抖动时，怎样拟合一条不会下降的曲线](15_weighted_isotonic_regression_and_pava.md)
16. [平台的位置不必预先知道，误差也能跟着平台变小](16_isotonic_adaptation_to_constant_blocks.md)
17. [曲线不必穿过每次读数，怎样准确地惩罚弯曲](17_natural_cubic_smoothing_splines.md)
18. [怎么选平滑程度，而不是只看哪条曲线贴得紧](18_smoothing_spline_risk_gcv.md)
19. [频率一项项加进去，为什么整体误差反而会变大](19_gaussian_sequence_sobolev_minimax.md)
20. [不是留或删两种选择，怎样把每个系数缩到合适大小](20_pinsker_linear_shrinkage_and_constants.md)

21. [把仪器噪声从分布里拿掉，哪部分原本就看不见](21_density_deconvolution_identifiability.md)
22. [反卷积时，最高的频率该留下多少](22_fourier_cutoffs_and_deconvolution_rates.md)
23. [给整条经验分布一根误差带，而不是只保一个刻度](23_empirical_cdf_bands_and_exact_ks.md)
24. [从分布误差带反读分位数，何时还能得到一根短区间](24_quantile_inversion_and_order_statistic_intervals.md)
25. [估计能适应粗细，区间为什么不能总跟着缩短](25_honest_density_intervals_and_adaptation_limits.md)
26. [偏差如果能在相邻尺度上看见，就可以给它留位置](26_adaptive_density_intervals_with_detectable_bias.md)
27. [在边界拟合一条直线，怎样恰好消掉曲率偏差](27_local_polynomial_boundary_bias_correction.md)
28. [已经把偏差减掉，置信区间为什么反而太窄](28_bias_corrected_uncertainty_and_equivalent_variance.md)
29. [保序回归怎样从累积和读出立方根极限](29_isotonic_switch_and_chernoff_limit.md)
30. [不用估斜率，也能给单调回归画出置信区间](30_honest_multiscale_isotonic_intervals.md)
31. [微弱信号散在一块里，是否值得整块留下](31_gaussian_block_threshold_and_oracle_bound.md)
32. [不知道光滑阶，也能把平方风险配到合适尺度](32_multiscale_block_threshold_and_sobolev_adaptation.md)
33. [两条加性回归曲线交替更新，为什么有时很慢](33_additive_regression_backfitting_and_maximal_correlation.md)
34. [高斯加性模型里，哪些曲线最难彼此分开](34_gaussian_additive_regression_hermite_modes.md)
35. [局部曲线能估出斜率和曲率，但边界处需要怎样的权重](35_local_polynomial_derivative_equivalent_kernels.md)
36. [导数估计的最优误差阶怎样由曲线光滑度决定](36_fixed_design_derivative_holder_minimax_rates.md)
37. [不同坐标方向的光滑程度不同时，点估计怎样选择尺度](37_anisotropic_holder_pointwise_regression_minimax.md)
38. [加性回归的点估计怎样避免同时在所有方向上找邻居](38_additive_regression_pointwise_rates_and_centered_weights.md)
39. [第三十九章　背景曲线不想设成直线，主系数还能怎样估](39_partially_linear_regression_and_orthogonal_scores.md)
40. [第四十章　背景曲线和主系数从同一批数据学，怎样让误差条可信](40_cross_fitted_partially_linear_inference.md)
41. [先决定怎样分格，再用另一批读数估格内的平均](41_honest_partition_regression_and_exact_cell_risk.md)
42. [用留出数据挑一棵回归树，怎样把比较的代价算进去](42_finite_holdout_regression_and_fast_oracle_bounds.md)
43. [第四十三章　只知道密度单调递减，怎样从经验分布求极大似然](43_grenander_mle_and_pooled_empirical_slopes.md)
44. [第四十四章　经验分布已经很准，为什么密度端点仍可能跳得很高](44_monotone_density_cdf_slope_bands_and_boundary_failure.md)
45. [拟合一条凸曲线，哪些折点真的由数据决定](45_convex_regression_hinges_and_residual_certificates.md)
46. [凸约束没有指定折点，为什么真值像直线时误差会小很多](46_convex_regression_affine_and_piecewise_affine_risk.md)
47. [第四十七章　直方图每细切一层，究竟多知道了什么](47_haar_density_local_counts_and_multiscale_projection.md)
48. [第四十八章　只在读得出信号的格子里细切](48_haar_threshold_density_and_sparse_oracles.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三至六章处理从核回归到随机设计和带宽选择；第七、八章令窗口随样本位置自动开合，分别控制最近邻回归的偏差和密度估计中随机体积的误差。

第九章为正交投影密度给出精确整体风险和非负修正，第十章从无偏留一评分走到独立验证的有限样本选择保证。

第十一章比较核密度在边界的反射修正和单侧零矩；第十二章给出内点的 Lepski 带宽选择及有限网格点态误差界。

第十三章用 Hellinger 两点方法给内点密度估计下界；第十四章用多个局部符号同时给下界，并与直方图对照，得到同一 Hölder 密度类的整体最优风险量级。

第十五章从前缀残差推导加权保序最小二乘、相邻块合并和极大极小公式；第十六章用两侧部分和证明平台风险，并通过阶梯比较说明形状适应。

第十七章把自然三次平滑样条从函数优化化为有限维粗糙度矩阵；第十八章用该矩阵比较固定设计风险、有效自由度、精确留一及广义交叉验证。

第十九章由高斯序列的截断与多位符号先验证明 Sobolev 椭球上的极小极大风险阶；第二十章证明最优线性估计可对角化，求软截断权重、有限噪声的精确方程及渐近常数。

第二十一章把已知独立测量误差下的总体识别与反演稳定性分开，比较孤立零点和整段零频带；第二十二章由截断 Fourier 反卷积的精确积分平方风险，得到常见噪声的风险上界，并给孤立零点下的频带裁切。

第二十三章用逆变换把经验分布的统一偏差化成均匀样本，比较有限网格、DKW 与连续零假设的精确 KS 排序积分。第二十四章反演同时分位带，并从秩的二项规律给固定分位的精确区间及原子/平台边界。

第二十五章把两点总变差方法用于统一覆盖的点值区间，表明即使在平坦密度上也无法无条件缩到较光滑类的长度。第二十六章在相邻尺度能显示偏差时构造有限样本自适应的点态区间，并直接控制平均长度。

第二十七章在单侧固定网格上用多项式精确再现构造局部线性曲率修正，并证明同带宽时它等于局部二次截距。第二十八章给修正权的真正方差、可执行估计和点态覆盖，量化沿用旧标准误带来的覆盖损失。

第二十九章用累积折线的右端极小值证明等距高斯保序回归在正斜率点的立方根极限，算清布朗运动的定标常数。第三十章把单调性变成左右多尺度置信界，区分正斜率、局部平台和边界的可辨精度。

第三十一章从高斯块的已知能量基准推导硬块阈值风险，给假保留预算与孤立尖峰反例。第三十二章按层分块统一控制余项，在二次光滑椭球上给不知道光滑阶的风险上界及单层符号下界。

第三十三章用条件投影与两函数空间的最大相关证明加性最优分解、回代速率，并构造无公共方向但总和不闭的反例。第三十四章在高斯设计中证明 Hermite 完整性和条件平均公式，逐模式解加性正规方程、计算敏感性与交互近似误差。

第三十五、三十六章在固定等距设计中推导局部多项式导数权重、矩再现及 Taylor 偏差方差首项，比较内点与边界斜率；建立 Hölder 导数统一均方风险并由局部扰动两点论证证明极小极大幂次达到。

第三十七章建立均匀随机设计下逐方向Hölder类的矩形带宽风险及局部凸起minimax下界；第三十八章证明独立设计加性回归的中心化权重正交性与单方向最粗糙指数速率，并说明结构误设的偏差。

第三十九章用背景条件投影识别部分线性系数，区分两种正交得分及其误差结构。第四十章用交叉拟合建立平方根渐近线性、异方差区间及训练点记忆的反例。

第四十一章以独立分区和叶均值分解有限样本回归风险；第四十二章利用同一验证读数上的损失差与 Bernstein 界，控制选择有限候选的快风险余项。

第四十三章从递减密度的约束似然推导 Grenander 估计，构造经验分布的最小凹上包络并证明合并斜率最优。第四十四章在同一累计分布置信事件下推出内点斜率区间、误差界与未经修正端点密度的不一致。

第四十五章用铰链表示凸回归的斜率变化，并给出残差二重累积的充要拟合证书。第四十六章用高斯投影能量证明仿射真值的对数量级风险及分段仿射适应，含相应下界和近似结果。

第四十七章把 Haar 小波写成整棵二进直方图的局部计数，算出系数协方差和精确风险。第四十八章用有限样本 Bernstein 阈值证明选择风险界，并比较孤立局部细节与统一网格。
