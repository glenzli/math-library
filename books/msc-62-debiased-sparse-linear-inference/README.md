# 稀疏线性回归的去偏推断

在固定设计中，Lasso 可以拟合稀疏系数。若关注某个指定坐标，可以用残差和一个确定方向作一步校正。本书证明初估的兼容性误差界，区分校正中的高斯噪声与剩余偏差，并在已知噪声尺度下给出带余量的有限样本区间。本专题属于 MSC2020 62J07。[MSC2020 分类，第 166 页](https://msc2020.org/MSC_2020.pdf#page=166)

## 先修

需要线性回归的固定设计、矩阵的像与零空间、基本凸优化和高斯线性投影。固定设计教材先讲任意秩的可估对比，再讲非稀疏线性模型中的精确高斯区间。

[固定设计与可估对比](https://github.com/glenzli/math-library/blob/63d98ff430ece275884dfeb1864a32fa397cccb0/books/msc-62-linear-models-and-estimable-contrasts/01_fixed_design_and_estimable_contrasts.md) · [高斯投影与精确推断](https://github.com/glenzli/math-library/blob/63d98ff430ece275884dfeb1864a32fa397cccb0/books/msc-62-linear-models-and-estimable-contrasts/02_gaussian_projection_and_exact_inference.md)

## 已写正文

1. [先收缩的系数怎样校正一次](01_lasso_error_and_one_step_correction.md)。从 Lasso 的基本不等式导出预测和系数误差界，给出坐标修正的精确分解。
2. [给高斯波动和剩余偏差各留多少余量](02_finite_gaussian_intervals_and_direction_constraints.md)。证明单坐标有限覆盖，分析近似方向的方差与约束，并说明秩缺陷时哪些坐标仍可精确校正。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　未知噪声尺度与随机设计 | 研究什么时候能用噪声估计及随机协方差界代替已知的确定常数。 |
| 04　多个坐标的同时推断 | 用共同的高斯噪声结构和各方向余量，推导同时覆盖所需的校准。 |
| 05　其他初估和近似模型 | 比较不同初估的误差范数，检查模型偏离线性或精确稀疏时校正项的变化。 |

一步去偏的研究背景可参照 Javanmard 和 Montanari 的论文。当前两章在确定设计和已知噪声的条件下，把余量显式保留在区间半径内。[Javanmard 与 Montanari，2014，JMLR 15，2869–2909](https://jmlr.org/beta/papers/v15/javanmard14a.html)
