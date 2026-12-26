# 椭圆方程约束优化

给定分布力，先在能量空间里解出固定端点的位移，再比较跟踪误差与控制成本。弱状态方程、有界自伴状态算子与强凸代价给出可实现的唯一最优控制。伴随方程把位移偏差传回控制空间，使逐点盒约束可以用变分不等式和投影处理。

先修是 Lebesgue 积分、绝对连续函数、实 Hilbert 空间与 Riesz 表示。书系《泛函分析》第六章给出了本文调用的 Hilbert 空间 Riesz 定理。模型选在一维固定区间上，允许有界非负零阶系数。格林核与正弦状态用于完全可算的例子。

有限元部分从分段仿射空间推导状态算子的 $L^2$ 二阶误差，再用同一盒约束证明离散最优控制的二阶收敛。一个单内点网格算例标出落在单元内部的饱和边界。

## 正文

1. [先解出状态，再寻找最便宜的分布力](01_weak_elliptic_state_and_optimal_control.md)
2. [一条伴随方程怎样给出每处的用力上限](02_adjoint_derivative_and_box_constraints.md)
3. [用同一张网格传递载荷时，误差怎样进入代价](03_galerkin_state_operator_and_quadratic_error.md)
4. [状态用网格表示，控制在哪些点达到上限](04_variational_discretization_of_box_controls.md)

[习题解答](SOLUTIONS.md)
