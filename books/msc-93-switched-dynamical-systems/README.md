# 离散切换动力系统

同一个离散状态可以按若干条固定规律更新。只用其中一条规律时，状态可能回到平衡点。什么时候更换规律也会影响扰动是否衰减。理解这个问题需要计算按时间排列的矩阵乘积，再分辨哪些估计对所有次序同时有效，哪些估计依赖于切换频率。

前三章研究有限维、实系数、无外部输入的离散线性更新。模式共用同一状态空间和零平衡点，切换时接续同一个状态。这里的切换约束施加在模式序列上，因此可以逐条核验轨迹和全部有限时间区间的估计。读者需要线性代数中的矩阵范数、实对称二次型与复 Jordan 形，以及初等数列。可以从[《控制理论的数学基础》第一章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/mathematical-control/01_linear_state_models_and_reachability.md)的状态更新接入，第四章的[单模衰减与 Lyapunov 方程](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/mathematical-control/04_linear_stability_and_lyapunov_equations.md)则提供连续系统的先修例子。

1. [两个会衰减的模式交替时为何增长](01_discrete_switching_and_product_growth.md) 从一步更新确定乘积的次序，再用有限长度内的最大增益判定任意切换。
2. [一把公共范数怎样度量所有模式](02_common_norms_and_quadratic_lyapunov_functions.md) 从整条轨迹构造公共范数，量出公共二次型判据的适用范围。
3. [切换有代价时如何计入停留时间](03_multiple_lyapunov_functions_and_average_dwell_time.md) 逐模式选 Lyapunov 函数，用区间内的切换次数控制比较代价。

每章有五道习题，完整推导见[习题解答](SOLUTIONS.md)。

## 连续时间续读

当模式的更新发生在实时间上，还需要跟踪两次切换之间的流，以及使用不同 Lyapunov 函数给同一个状态计量时产生的代价。

4. [连续变化的状态怎样跨过切换时刻](04_continuous_switching_and_decay.md) 从分段指数流出发，分别累计连续衰减和端点换尺。
5. [沿允许的模式边分摊切换代价](05_mode_graphs_and_dwell_costs.md) 把完整停留对应到有向边，用环代价推出任意初始时刻的统一衰减。
