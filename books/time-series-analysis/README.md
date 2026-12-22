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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五、六章把有限滤波和 AR(1)、MA(1) 接到谱测度与线性预测：先区分频带密度和频率原子，再用闭空间投影识别真正的创新。后续可从这里进入 ARMA 模型的识别，以及由有限观测估计协方差和谱的误差。
