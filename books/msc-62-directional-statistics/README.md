# 方向数据的统计

风向和罗盘方位越过一周后会回到同一个方向。岩层走向又不同，同一条线的两个反向读数代表同一个观测。本册从单位向量与直线的几何表示出发，建立方向和轴向的平均，再用圆周上的概率模型估计方向与集中程度。

先修为向量内积、有限实对称矩阵的正交对角化，以及基本期望和似然。距离最小化的背景见[Fréchet 均值与圆周例子](https://github.com/glenzli/math-library/blob/3be8e95c624d6bd2b4d1e181528b9cd7f3ae0c9e/books/msc-62-statistics-in-metric-spaces/01_frechet_means_and_examples.md)。本册以圆周和单位球面为入门例，主要对应 [MSC2020 62H11](https://journals.imist.ma/images/mjpaa/MSC2020.pdf#page=166)，并涉及 [62R30](https://journals.imist.ma/images/mjpaa/MSC2020.pdf#page=168)。

## 正文

1. [方位和轴线要怎样平均](01_resultant_vectors_and_axes.md)。从弦长损失建立合成向量，证明轴向平均的特征值判据，分析均值方向不稳定的情形。
2. [圆周上的似然与均匀性检验](02_von_mises_likelihood_and_first_harmonic.md)。证明 von Mises 模型的集中度估计、边界情形与一致性，再刻画基于第一谐波的均匀性检验。

[习题解答](SOLUTIONS.md)

## 阅读路线

前两章先解决测量整体朝向和集中程度的问题。可依次研究球面上的 von Mises–Fisher 模型、轴向的二次指数族、含多个峰的圆周混合分布，以及适合检验高阶谐波和构造置信区域的统计量。研究距离敏感的问题时，可将这里的弦长和投影距离与流形上的测地距离比较。
