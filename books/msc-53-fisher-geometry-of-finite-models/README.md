# 有限概率模型的 Fisher 几何

同样大小的概率改变量，对稀有结果和常见结果的影响可以很不一样。Fisher 度量从对数概率的变化量定义长度。在有限单纯形上，平方根坐标将这个度量化成球面度量。对指数分布族，同一个度量又是对数配分函数的 Hessian。

本书是 MSC 2020 53B12（统计流形与信息几何）的有限模型入口。先修为有限概率、内积、微分和二阶偏导。所有概率坐标都严格为正。

## 正文

1. [用平方根给概率变化量长度](01_fisher_metric_and_the_simplex.md)从有限分布的得分定义度量，证明内在 Fisher–Rao 距离公式。
2. [对数配分函数如何生成 Hessian 度量](02_exponential_families_and_convex_potentials.md)计算指数族的均值、协方差、自然参数与均值参数，以及相对熵的方向。

每章有五道练习及[完整解答](SOLUTIONS.md)。

## 后续单元

后续可在特定正则条件下处理连续结果空间，并进一步讨论 Markov 映射下的不变性、对偶仿射联络与统计流形的曲率。

许可协议采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
