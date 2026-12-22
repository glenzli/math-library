# 有限元数学

本书从具体例子进入有限元数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [有限元数学的对象与第一个例子](01_introduction_to_finite_element_mathematics.md)
2. [一维有限元单元矩阵与组装](02_linear_fem_local_assembly.md)
3. [能量误差和平均平方误差为何有两种量级](03_duality_fem_error.md)
4. [网格缩一半，显式扩散时间步该缩多少](04_courant_element_diffusion.md)
5. [隐式扩散为什么大步也不会算出负温度](05_backward_euler_lumped_positivity.md)
6. [一维有限元残差指示量](06_fem_poisson_indicator_1d.md)
7. [三角形线性单元与局部矩阵](07_triangle_element_matrices.md)
8. [平面组装、能量误差和离散比较](08_planar_assembly_and_comparison.md)
9. [二维三角网格上，怎样从现有解看出哪里没算准](09_planar_residual_reliability_and_efficiency.md)
10. [把有限元格子切到最需要的地方，误差为什么会收缩](10_bulk_marking_and_adaptive_contraction.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七、八章从一维区间走到二维三角剖分：先算一个单元的矩阵，再组装多边形上的弱方程，区分能量误差和离散最大值原理。

第九章建立二维残差估计的可靠性与效率，第十章在明确的批量标记与细化条件下证明误差和估计器共同收缩。
