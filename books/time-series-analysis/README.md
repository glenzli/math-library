# 时间序列分析

本书从具体例子进入时间序列分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [时间序列分析的对象与第一个例子](01_introduction_to_time_series_analysis.md)
2. [有限线性滤波的自协方差](02_finite_filter_covariance.md)
3. [一次扰动在自回归序列里能留下多久](03_ar1_covariance_impulse.md)
4. [相同的 MA(1) 协方差能来自两套参数](04_ma1_invertibility_covariance.md)
5. [把协方差读成频率分布](05_spectral_measure_and_filtering.md)
6. [用过去预测，留下新的扰动](06_linear_prediction_and_wold.md)
7. [自回归和移动平均混在一起时，怎样认出模型](07_arma11_causality_identification.md)
8. [从一段记录估出自协方差](08_sample_autocovariance_yule_walker.md)
9. [周期图：频率漏出来，方差却没有消失](09_periodogram_fejer_and_white_noise.md)
10. [Bartlett 滞后窗与谱估计的一致性](10_bartlett_spectral_estimation_and_consistency.md)
11. [没有回拉时，普通回归为什么不再给正态表](11_unit_root_and_nonstandard_ols.md)
12. [把回拉系数放在离一只有一格的地方](12_local_to_unity_autoregression.md)
13. [原始扰动不服从正态，平滑的谱还能估准吗](13_bartlett_spectra_without_gaussianity.md)
14. [几条临近的频线，究竟给了几次独立观测](14_fourier_limits_for_short_memory.md)
15. [换一个窗，为什么频谱的偏差可以少一阶](15_second_order_lag_windows_and_bias.md)
16. [不断加宽滞后窗以后，怎样给单个频点配误差条](16_gaussian_pointwise_spectral_limits.md)
17. [频谱点很多，怎样给每个峰同一张误差账](17_gaussian_spectral_concentration.md)
18. [从一排网点到整条谱曲线，误差怎样跨过网眼](18_simultaneous_spectral_bands.md)
19. [分数差分、精确协方差与零频长记忆](19_fractional_differencing_and_exact_long_memory.md)
20. [长记忆均值的精确方差、正态极限与截断代价](20_long_memory_mean_limits_and_lag_truncation.md)
21. [再多看一期，究竟有多少旧信息是新的](21_levinson_durbin_and_partial_autocorrelations.md)
22. [只有有限张相关数据，怎样接出一条不乱加细节的频谱](22_stable_ar_maximum_entropy_extension.md)

23. [整条谱取几何平均，为什么就是下一步剩下的误差](23_kolmogorov_szego_prediction_error.md)
24. [知道预测误差以后，怎样把具体预测系数算出来](24_causal_spectral_factors_and_prediction_determinants.md)
25. [逐条剥掉旧信息：有限创新算法](25_finite_innovations_and_banded_covariance.md)
26. [把整段高斯 ARMA 读数写成精确似然](26_exact_gaussian_arma_likelihood_and_profiling.md)
27. [多支传感器的读数，在哪些频率真的提供了信息](27_cross_spectra_and_noncausal_wiener_projection.md)
28. [能等到明天再估昨天，与只能看今天差多少](28_causal_wiener_filter_via_innovations.md)
29. [共同随机趋势怎样在协整差中消失](29_common_trends_and_error_correction.md)
30. [协整斜率收敛得快，为什么显著性检验仍会错](30_cointegrating_regression_and_endogeneity.md)
31. [测量另一条序列的过去，预测究竟能改善多少](31_conditional_granger_risk_and_gaussian_information.md)
32. [隔几步才读一次，原来的预测方向还在吗](32_subsampled_var_and_directional_nonidentifiability.md)
33. [把读数平方之后，原来的长记忆还剩多少](33_hermite_rank_and_memory_transition.md)
34. [平方和的极限什么时候不再是高斯](34_gaussian_square_sums_and_quadratic_limit.md)
35. [均值在哪一天变了：从累积和读出一座随机桥](35_single_mean_change_cusum_and_bridge_scaling.md)
36. [不止一个变点时，哪些分段历史可以提前丢掉](36_multiple_mean_changes_and_exact_pruned_segmentation.md)
37. [在线变点的递推证据、误报时间与检测延迟](37_online_change_likelihood_and_alarm_times.md)
38. [几何变点先验与最优后验告警阈值](38_bayesian_change_posterior_and_stopping_threshold.md)
39. [读数的平方会自己抬高以后的波动，怎样判断这个循环能不能稳定](39_volatility_recurrence_stationarity_and_moment_thresholds.md)
40. [原读数彼此不相关，为什么平方却能告诉我们接下来还会很抖](40_volatility_squares_arma_and_clustering_covariances.md)
41. [第四十一章　跨季节总有高低，究竟是在重复还是在漂移](41_seasonal_unit_roots_and_exact_forecast_covariance.md)
42. [第四十二章　年度平均没有趋势，什么时候季节内部还在漂移](42_real_fourier_seasonal_modes_and_hidden_trends.md)
43. [第四十三章　读数间隔不一样，怎样用同一条连续时间模型预测](43_irregular_ou_transitions_and_gaussian_interpolation.md)
44. [第四十四章　同一小时测得再密，为什么仍难估回复速度](44_ou_fixed_horizon_variation_and_drift_information.md)
45. [第四十五章　给一段有限时间序列挑窗：多少个窗能把能量留在同一频带](45_time_band_concentration_and_discrete_slepian_tapers.md)
46. [第四十六章　多条窗平均以后，漏进来的频率和随机误差各剩多少](46_multitaper_spectral_bias_and_exact_gaussian_variance.md)
47. [第四十七章　把多个滞后的自相关一起看，为什么会得到卡方检验](47_white_noise_autocorrelation_and_portmanteau_statistics.md)
48. [第四十八章　拟合了一阶自回归，残差检验为何不总只少一个自由度](48_fitted_ar1_residual_autocorrelation_and_weighted_chisquare.md)
49. [把一段时间序列接成环，频域似然究竟改了什么](49_whittle_circulant_likelihood_and_boundary_corrections.md)
50. [只近似边界，为什么仍能估对谱参数](50_whittle_consistency_and_gaussian_spectral_information.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五、六章把有限滤波和 AR(1)、MA(1) 接到谱测度与线性预测：先区分频带密度和频率原子，再用闭空间投影识别真正的创新。第七章从 ARMA(1,1) 进入有限阶 ARMA，区分平稳性与因果性，给出严格可逆及最小表示的识别判据，并为第二十六章的精确似然建立因果展开。第八章处理有限记录的协方差误差和 AR(1) 参数估计；继续阅读时可把这些估计送回频率域，考察谱估计中的分辨率与平滑。

第九章由有限记录推出 Fejér 核，精确解释谱线泄漏以及白噪声周期图的随机起伏；第十章用 Bartlett 滞后窗证明高斯情形的一致均方误差界。

第十一、十二章回到时域，用布朗耦合处理无截距的单位根和局部单位根回归。两种情形都用到端点平方恒等式，但局部备择还要追踪整条路径如何改变。

第十三章用独立扰动的四阶矩推广 Bartlett 窗的一致性；第十四章由滤波端点和三角阵中心极限定理给出固定个数的傅里叶格点极限与局部区间。更高阶的平滑和整条谱曲线的同时置信带仍需另行研究。

第十五章补上二阶滞后窗，比较偏差阶、带宽与非负性；第十六章在高斯短记忆条件下推导固定频点的方差常数、偏差位移与置信区间。整条谱曲线的同时置信带并非这些逐点结论。

第十七章从高斯二次型的有限样本尾界得到整组频点的概率误差控制；第十八章加上网格之间的三角多项式界及谱偏差，构造全频段同时置信带，并用同分布的长度有限记录解释为什么需要限制谱的粗糙度。

第二十一章从双向残差推出 Levinson–Durbin 递推及有限相关表的精确正定边界。第二十二章证明稳定 AR 延拓精确匹配已知谱矩，并在可行密度里唯一最大化平均对数谱。

第二十三章证明含奇异谱时无限过去预测误差仍是密度的几何平均；第二十四章用对数谱构造实际创新滤波，区分截断与有限最优，并从偏自相关得到归一化 Toeplitz 行列式的精确乘积。

第二十五章从任意有限观测的正交创新得到带状递推与跳过零方向的预测。第二十六章保留平稳 ARMA 的开头不确定性，先把协方差变带状，再由高斯创新得到整段似然与均值、尺度的解析剖面。

第二十七章建立多通道互谱的双边最小均方投影，证明逐频退化用伪逆及加权闭包处理，区分传递函数和信号可恢复性。第二十八章借可逆的观测创新因子证明因果维纳公式，准确计入未来不可用、允许延迟和多步预测的误差。

第二十九章从协方差的增长率识别共同趋势，并用斜投影显式分解误差修正系统的永久冲击与平稳价差。第三十章证明高斯协整斜率的超一致和混合正态，用同创新构造非标准检验反例，再通过可观察增量给出该模型内的精确修正。

第三十一章把有限历史的条件 Granger 强度化为残差投影与高斯条件互信息，区分同刻相关和干预。第三十二章给出 VAR 的精确下采样、跨步路径与抵消，并构造完全同分布的粗时序不能辨认细尺度预测方向的例子。

第三十三章用 Hermite 秩从同一条高斯记录推出非线性读数的三种方差尺度，区分微弱线性项和真正的秩变换。第三十四章对平方和以协方差谱证明短记忆与临界的高斯极限，并以 Hilbert–Schmidt 核给出长记忆下方差可算、第三矩为正的非高斯极限。

第三十五章用高斯中心累积和与随机桥校准单变点扫描；第三十六章建立多变点惩罚分段和保最优的剪枝，并处理最短段长限制。

第三十七章把候选切点的在线似然聚合为累积和与似然和，证明平均误报时间及固定窗的有限界，并求两档模型的精确误报时间。第三十八章将几何变点先验化为后验递推，用价值函数凹性和停止论证得到无限期最优阈值及其显式区间。

第三十九章分清波动反馈的路径平稳性与方差、四阶矩门槛；第四十章从平方创新的正交性推得精确 ARMA 二阶结构，说明零原值自相关为何仍会伴随波动聚集。

第四十一章区分固定季节均值和保留冲击的季节单位根，给出长短期精确预测协方差及过度差分反例；第四十二章用实 Fourier 对比分离年度平均和季节漂移方向。

第四十三章推导不规则时刻的连续时间高斯转移、桥补点和条件似然。第四十四章量化固定窗口里扩散强度可通过高频增量一致估计，而漂移速度的相对熵有有限极限。

第四十五章用带限二次型和迹过渡界说明离散 Slepian 窗如何选择；第四十六章用谱窗和正态四阶矩区分多窗泄漏、色噪声相关与实序列的非共轭项。

第四十七章证明独立白噪声固定滞后联合卡方极限和已知零均值高斯的有限二阶修正，并给依赖反例。第四十八章计算拟合 AR(1) 后的残差投影协方差，区分完整自由度扣除与加权卡方极限。

第四十九章从循环高斯模型导出 Whittle 目标，用核范数及 AR(1) 精确公式量化边界误差。第五十章在短记忆高斯模型中证明谱参数的一致性与渐近正态，指明频域信息、得分中心化和不规则参数的区别。
