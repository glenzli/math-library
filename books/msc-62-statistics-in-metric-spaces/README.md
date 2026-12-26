# 度量空间中的统计

一天内观测到的三个位置可能位于岔路的不同支线上。只要知道路网中任意两点的最短距离，就可以找一个位置，使它到观测点的平方距离平均最小。这个准则同样适用于圆周角度和无法相加的其他观测。空间的几何性质决定了最优位置能不能找到、会不会有多个，以及用样本权重代入后会移动多少。

先修为三角不等式、紧集、有限二阶矩和 Cauchy–Schwarz 不等式。关于度量空间里的紧性，可以先读[有限网与紧集](https://github.com/glenzli/math-library/blob/d625803fc31a9d10d786d07c40118cdc8b92044f/books/msc-60-weak-convergence-in-metric-spaces/02_tightness_and_sequential_prokhorov.md)。本册对应 [MSC2020 62R20](https://journals.imist.ma/images/mjpaa/MSC2020.pdf#page=168)。

## 正文

1. [只知道距离，怎样定一个平均位置](01_frechet_means_and_examples.md)。建立 Fréchet 风险和存在条件，算出岔路与圆周上的位置。
2. [中点不等式怎样控制平均位置](02_midpoint_inequality_and_empirical_means.md)。证明完备空间中的唯一性和方差不等式，再用它们控制有限支持数据的经验平均位置。

[习题解答](SOLUTIONS.md)

## 阅读路线

首两章建立位置统计量。后续可以依次研究一般分布的经验一致性与抽样波动、用距离本身代替平方距离的几何中位数、用局部距离结构刻画方向性变化，再进入度量数据的回归与两样本比较。遇到多个最优位置时，需要先说明比较的是整个最优点集合，还是依照某种规则选定的点。
