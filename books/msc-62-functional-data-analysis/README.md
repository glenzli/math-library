# 曲线观测与函数数据分析

一整天的温度、一次实验的响应曲线或一段振动记录，都可把整条曲线作为一次观测。样本少时，可以只计算曲线之间的内积来提取共同的波动方式。进入总体模型后，则要区分样本里有限个可见方向与总体上可能出现的无穷多个随机方向。

先修为实 Hilbert 空间的正交投影、有限实对称矩阵的正交对角化和二阶矩。有限维的方差最大化可参见[样本主成分](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/multivariate-statistics/03_principal_components_sample.md)。Hilbert 空间值随机变量可参见[坐标高斯分布与随机级数](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/infinite-dimensional-probability/01_infinite_dimensional_probability_foundations.md)。本册从一般平方可积随机曲线出发，高斯性只在需要它的模型中另行指定。

## 正文

1. [一批曲线的主成分怎样由 Gram 矩阵读出](01_curves_and_sample_components.md)
2. [总体随机曲线的协方差与能量](02_random_curves_and_covariance.md)

[习题解答](SOLUTIONS.md)

## 阅读路线

首两章分别处理样本和总体。后续可从总体协方差的谱继续研究总体主成分、经验方向的估计误差与谱间隙，再把不齐整的观测网格和测量噪声纳入模型。函数回归、配准以及协方差结构本身的比较各有不同的可识别条件，适合在这些基础之后展开。本册对应 MSC 62R10。
