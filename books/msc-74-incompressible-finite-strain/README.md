# 不可压弹性的有限变形与切线刚度

想象一小块理想橡胶，拉长后横截面会变小。若体积完全保持，不能独立指定三个方向的伸长率。研究这类有限变形时，材料给出的弹性能与体积约束产生的压力共同决定应力。即使已经求出某个形态的应力，继续作小幅变形时仍要区分能量的普通二阶导数与沿约束曲面的二阶导数。

本书聚焦均匀材料点的矩阵模型，推导不可压新胡克（neo-Hookean）和 Mooney–Rivlin 弹性的应力、压力、简单伸长与剪切，并求有限变形附近的约束切线二次型。只需熟悉矩阵求导、线性代数、二次型及 Taylor 展开；三维连续体变分和空间边界值问题不在此册的结论范围内。

## 正文

1. [橡胶被拉长时，压力从哪里来](01_incompressible_stretch_and_constrained_stress.md)：保体积切空间，约束应力及两种材料模型的可分辨性。
2. [在已经变形的材料上再加一点变形](02_incremental_curvature_about_a_finite_deformation.md)：约束 Hessian、压力产生的二阶项、秩一切向变化。

[习题解答](SOLUTIONS.md)与正文题目逐题配对。

## 分类与文献

- [MSC2020 74B20、74B15，分类原表](https://msc2020.org/MSC_2020.pdf#page=184)：分别对应非线性弹性与在有限变形状态附近线性化的方程。第一章给材料点本构基础，第二章处理约束切线能量。
- 关于转动不变性、有限应变以及多凸弱极限的一般理论，可先读《数学弹性力学》第十、十一章。本册不重复该书的变分存在定理，而计算保体积材料的应力与增量。
- M. Mooney, [A Theory of Large Elastic Deformation](https://doi.org/10.1063/1.1712836), 1940；R. S. Rivlin, [Large Elastic Deformations of Isotropic Materials IV. Further Developments of the General Theory](https://doi.org/10.1098/rsta.1948.0024), 1948。本册的数学命题和算例在正文从明确的储能函数自行证明，不假定模型符合任一现实试件。
