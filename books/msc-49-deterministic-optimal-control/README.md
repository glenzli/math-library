# 连续时间确定性最优控制

控制是一条可以随时间改变的动作曲线。动作驱动常微分方程，过程开销和终端误差一起决定成本。一条路可在中途交接给另一位驾驶员，这让值函数能逐段倒推。当短段成本可微时，倒推给出 Hamilton–Jacobi–Bellman 方程，也给出逐条轨迹核验的成本恒等式。

读者需要欧氏空间的范数和点积、常微分方程的积分写法、Lebesgue 积分与绝对连续函数的微积分基本定理。关于绝对连续与几乎处处导数，可参阅书系《测度与积分》第十八章。这里的有界、对状态一致 Lipschitz 的受控方程用逐次逼近从头构造。其余证明调用实分析中的紧性、连续函数在紧集上的一致连续性，以及绝对连续路径的链式法则。

## 正文

1. [把一段最优行程从中间剪开](01_controlled_trajectories_and_dynamic_programming.md)
2. [用一条微分不等式核验整段行程](02_hjb_equation_and_feedback_verification.md)
3. [在值函数的折角上怎样检验方程](03_viscosity_solution_and_comparison.md)
4. [只改一小段动作，终点的变化从哪里来](04_adjoint_and_pontryagin_minimum_principle.md)
5. [多少次换挡足以逼近连续控制](05_time_discretization_and_euler_bellman.md)
6. [车停在两个格点之间，下一步怎样计价](06_state_grids_and_monotone_interpolation.md)
7. [什么时候最低成本确实能取到](07_existence_by_weak_compactness_and_convexity.md)
8. [按时间混合的动作能逼近什么](08_finite_action_relaxation_and_chattering.md)

[习题解答](SOLUTIONS.md)
