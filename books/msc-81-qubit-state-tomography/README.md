# 单量子位态层析的数学

要从一组测量概率恢复单量子位，首先应知道哪些测量足以确定一个态。随后如果只拿到有限次数的结果，线性反演还可能把虚构频数变成一个有负特征值的矩阵。几何上的 Bloch 球同时描述了完整态空间、遗漏测量方向时的自由度，以及如何为有限样本施加正性约束。

本册使用二维复 Hilbert 空间和独立抽样模型。读者需熟悉 Hermitian 矩阵、向量内积、二项与多项分布。《量子理论的数学》第六章的 POVM 定义和第十七章的 Pauli 矩阵坐标可作先修。本册研究 MSC2020 的 81P18 中的态层析部分。 [分类原表](https://msc2020.org/MSC_2020.pdf#page=197)

## 正文

1. [Bloch 球与三轴概率的逆映射](01_bloch_ball_and_three_axis_inversion.md)
2. [有限样本估计与带权投影](02_finite_sample_estimation_and_weighted_projection.md)
3. [四面体 POVM、可行概率与协方差](03_tetrahedral_povm_and_feasible_probabilities.md)

[习题解答](SOLUTIONS.md)

## 来源

- Jaroslav Řeháček、Berthold-Georg Englert 与 Dagomir Kaszlikowski，*Minimal qubit tomography*。可对照第一章的三轴统计与第三章的四面体测量。 [论文](https://doi.org/10.1103/PhysRevA.70.052321)
- Mădălin Guță、Jonas Kahn、Richard Kueng 与 Joel A. Tropp，*Fast state tomography with optimal error bounds*。可对照第二章的有限样本线性反演与正性约束下的平方损失。 [论文](https://tropp.caltech.edu/papers/GKKT18-Fast-State.pdf)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
