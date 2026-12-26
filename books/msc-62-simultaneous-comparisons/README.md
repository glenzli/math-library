# 高斯均值的同时比较

几组实验同时给出了样本均值。比较所有组的均值差时，可以用最大组差校准整组区间。若还要比较几组均值的任意加权对比，就需看另一组由高斯投影决定的极值。本册在正态、独立和共同方差模型中，证明这两类精确覆盖结论。

先修为独立高斯变量、正交投影、卡方和 $F$ 分布。关于高斯投影如何产生独立的拟合和残差，可读[正态投影、精确区间与嵌套模型](https://github.com/glenzli/math-library/blob/63d98ff430ece275884dfeb1864a32fa397cccb0/books/msc-62-linear-models-and-estimable-contrasts/02_gaussian_projection_and_exact_inference.md)。本书对应 MSC2020 62J15。相关用法可参照 NIST 手册中的 [Tukey 方法](https://itl.nist.gov/div898/handbook/prc/section4/prc471.htm)和 [Scheffé 方法](https://itl.nist.gov/div898/handbook/prc/section4/prc472.htm)。

## 正文

1. [用学生化极差同时比较所有组均值差](01_studentized_range_and_pairwise_intervals.md)。证明平衡设计中的联合覆盖公式，写出极差分布的积分与单项检验的联系。
2. [把成对比较推广到所有线性对比](02_scheffe_envelope_and_weighted_contrasts.md)。用加权对比空间的投影给出精确的同时区间，并比较两种覆盖范围。

[习题解答](SOLUTIONS.md)

## 阅读路线

从平衡样本的成对区间与一般对比的投影区间，可以继续研究只与共同基准比较的情形、样本量不平衡的成对检验，以及方差不同或误差相关时联合校准所需的新条件。
