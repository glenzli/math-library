# 控制理论的数学基础

使用离散时间的有限维线性状态方程，读者需矩阵运算、线性子空间和 ODE 入门。

当前版本为扩写中的阶段稿。

## 正文

1. [离散线性状态与有限步可达性](01_linear_state_models_and_reachability.md)
2. [有限维线性模型的输出与可观测性](02_output_and_finite_observation.md)
3. [从一步变成一段时间：状态转移与可达 Gram 矩阵](03_continuous_linear_evolution_and_reachability_gramian.md)
4. [怎样为衰减找一把尺：Lyapunov 方程](04_linear_stability_and_lyapunov_equations.md)
5. [调温时，眼前多花一点是否值得](05_finite_horizon_quadratic_control.md)
6. [没有最后一轮，能否一直用同一条反馈](06_stationary_riccati_and_infinite_horizon.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与线性代数、动力系统、微分方程和优化变分中的对应定理交叉阅读。

第三章将有限步的状态递推延伸到连续时间的矩阵指数与 Gram 矩阵，第四章证明 Lyapunov 方程判据。第五章从有限期二次代价配方得到时变反馈，第六章通过单调有界的 Riccati 极限构造固定的最优反馈。后续可在这些基础上讨论输入约束和有限信息。
