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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五、六章把有限滤波和 AR(1)、MA(1) 接到谱测度与线性预测：先区分频带密度和频率原子，再用闭空间投影识别真正的创新。第七章分开 ARMA(1,1) 的递推记忆和移动平均残留，并在无抵消时识别参数。第八章处理有限记录的协方差误差和 AR(1) 参数估计；继续阅读时可把这些估计送回频率域，考察谱估计中的分辨率与平滑。

第九章由有限记录推出 Fejér 核，精确解释谱线泄漏以及白噪声周期图的随机起伏；第十章用 Bartlett 滞后窗证明高斯情形的一致均方误差界。接下来可进一步研究更高阶平滑、非高斯条件或整条谱曲线的置信带。

第十一、十二章回到时域，用布朗耦合处理无截距的单位根和局部单位根回归。两种情形都用到端点平方恒等式，但局部备择还要追踪整条路径如何改变。
