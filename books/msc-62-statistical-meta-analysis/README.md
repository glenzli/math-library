# 统计荟萃分析

几项研究分别报告同一尺度上的效应估计时，研究内精度决定怎样分配合并权重，研究间异质性还会改变对新研究的预测。本书以虚构的仪器校准数据为例，从共同效应的精确高斯推断进入随机效应模型。主题归入 MSC2020 62P10 的荟萃分析。[MSC2020 分类，第 168 页](https://msc2020.org/MSC_2020.pdf#page=168)

## 先修

需要独立随机变量、均值与方差、有限维正交投影及标准正态分位数。第一章给出本书所用加权平方和的投影证明，第二章用有限二阶矩推导异质性矩估计。
[高斯投影与精确推断](https://github.com/glenzli/math-library/blob/63d98ff430ece275884dfeb1864a32fa397cccb0/books/msc-62-linear-models-and-estimable-contrasts/02_gaussian_projection_and_exact_inference.md) · [正态分位数与积分上下界](https://github.com/glenzli/math-library/blob/a74ee9367bb7506b6f96834fdb3b7ebf0bf02fe2/books/msc-62-quantile-tables-and-certified-tails/02_normal_quantiles_with_integral_bounds.md)

## 已写正文

1. [给精度不同的研究分配权重](01_common_effect_and_exact_q.md)。证明反方差合并的最小方差性质，用正交投影给出精确的 $Q$ 分布与独立性。
2. [研究间异质性怎样进入预测](02_random_effects_and_prediction.md)。推导矩估计与截零偏差，分别处理平均效应、潜在新效应和新读数的区间，核对方差代入式的覆盖边界。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　估计得到的方差 | 把研究报告的标准误也视为随机量，比较正态近似的适用条件与小样本平均效应推断。 |
| 04　研究间方差的估计与区间 | 推导高斯随机效应模型的似然和限制似然，比较它们与矩估计的边界，再构造异质性和预测区间。 |
| 05　相关效应与效应尺度 | 处理同一研究报告多个结果所产生的协方差，核对变换尺度时合并对象和预测对象怎样改变。 |
| 06　研究选择与敏感性 | 用明确的选择模型说明哪些研究可能缺失，并检验目标总体和推断对这些假设的敏感度。 |

Cochran 的文章给出合并不同实验估计的经典背景，DerSimonian 和 Laird 的文章发展了随机效应的非迭代矩方法。若希望把总体参数及异质性都纳入先验建模，可另读书库的层级正态部分汇集。
[Cochran，1954](https://doi.org/10.2307/3001666) · [DerSimonian 与 Laird，1986](https://doi.org/10.1016/0197-2456(86)90046-2) · [层级正态与部分汇集](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/bayesian-statistics/05_hierarchical_normal_partial_pooling.md)
