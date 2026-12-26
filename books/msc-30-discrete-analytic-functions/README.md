# 方格上的离散解析函数

在网格上只给出了各顶点的函数值，仍可以要求不同方向的变化满足一个复方程。在方格中令两条对角线上的差商相等，会得到精确的闭边积分，并让黑、白两种颜色各自服从对角调和方程。将这两项结论放在一起，还能从一种颜色的调和函数恢复另一种颜色上的共轭数据。

## 正文

1. [同一个方格的两条对角线怎样共享差商](01_diagonal_cr_and_discrete_primitives.md)。证明对角 Cauchy–Riemann 方程等价于闭边积分，并在全方格与无孔格面区域上构造原函数。
2. [黑格上的调和数据怎样在白格上找到共轭](02_checkerboard_harmonic_conjugates.md)。导出对角 Laplace 方程，证明有限区域的极大值结论，再用相交的两张网格恢复离散共轭。

[习题解答](SOLUTIONS.md)包括差商手算、有孔区域的周期、归一化原函数、棋盘反例和共轭恢复。

## 先修与出处

需要复数与一元复分析中的 Cauchy 积分公式。第一章使用 Jordan 曲线定理对简单方格多边形的分离结论，即补集有一个有界内部和一个无界外部，并用它辨认需要填满的格面。可参见 Munkres, *Topology*, 第 2 版，定理 63.4。[Jordan 曲线定理出处](https://math.ucr.edu/~res/math205B-2018/Munkres%20-%20Topology.pdf#page=407)

对角差商与离散线积分的理论源于 Duffin 的菱形格势论。本册采用方格情形，对应 MSC2020 30G25。[Duffin, “Potential theory on a rhombic lattice”](https://doi.org/10.1016/S0021-9800(68)80072-9)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
