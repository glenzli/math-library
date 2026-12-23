# 微分方程与科学计算

由变化率和初值构造演化曲线，再研究误差、稳定性与空间变量。开读需熟悉一元微积分；线性系统需要线性代数。

当前版本为扩写中的阶段稿。

## 正文

1. [初值问题与积分方程](01_initial_value_and_integral_equations.md)
2. [局部存在唯一性](02_local_existence_and_uniqueness.md)
3. [线性常微分方程系统](03_linear_ode_systems.md)
4. [自治方程、相线与平衡](04_phase_lines_and_equilibria.md)
5. [显式 Euler 法与全局误差](05_forward_euler_error.md)
6. [时间离散的稳定性与测试方程](06_linear_stability_of_time_stepping.md)
7. [显式中点法与二阶误差](07_midpoint_time_stepping_and_error.md)
8. [线性振子、能量与相图](08_linear_oscillators_and_energy.md)
9. [ODE 积分形式中的求积误差](09_quadrature_on_ode_integral_forms.md)
10. [刚性与隐式 Euler 方法](10_backward_euler_for_stiff_equations.md)
11. [线性多步法的零稳定性与收敛](11_linear_multistep_zero_stability.md)
12. [θ 格式与 BDF2 的刚性阻尼](12_a_stable_theta_and_bdf2_methods.md)
13. [BDF2 二步能量与收敛](13_bdf2_dissipative_energy_and_convergence.md)
14. [三次取斜率，哪四个等式才能给三阶](14_explicit_runge_kutta_order_three_conditions.md)
15. [两份答案差一点，能说明下一步走多远吗](15_bogacki_shampine_pair_and_local_error_control.md)
16. [局部解能走多远，计算轨道的误差又怎样保证](16_maximal_ode_continuation_and_defect_stability.md)
17. [能量一直下降，最后究竟能停在哪里](17_lyapunov_sublevels_and_lasalle_invariance.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

配合数学分析的极限和完备性、线性代数的矩阵性质，并在后续接优化与变分方法。

第十二章把 A 稳定与刚性远端阻尼分开；第十三章用二步能量证明耗散 BDF2 的稳定性与二阶误差。第十四章逐项推出三阶显式 Runge–Kutta 的条件；第十五章计算嵌入三二阶差值，说明自适应试步的用途和边界。后续章节仍依学科主线安排如下。

1. 线性系统与相图
2. 稳定性与 Lyapunov 方法
3. Euler 与 Runge–Kutta 的一致性和误差
4. 热方程、波方程与边值问题
5. 续册：非线性动力系统、PDE、科学计算

第十六章由紧集延拓与 Grönwall 界验证试算区间；第十七章从 Lyapunov 子水平集推进到 LaSalle 不变集与局部指数稳定。
