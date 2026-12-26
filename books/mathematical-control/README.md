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
7. [Luenberger 观测器与可检测性](07_luenberger_observers_and_detectability.md)
8. [观测反馈与分离原理](08_observer_feedback_and_separation_principle.md)
9. [扰动绕过一圈，什么时候越绕越小](09_causal_feedback_and_small_gain.md)
10. [两边交换的能量，为什么不该算两次](10_passive_coupling_and_energy_balance.md)
11. [连续可控的系统，为什么采样后可能推不动](11_zero_order_hold_sampling_and_controllability_alias.md)
12. [怎样给阶梯输入的能量除上正确的步长](12_held_input_gramian_and_energy_convergence.md)
13. [从过去输入到将来读数：Hankel 奇异值和平衡实现](13_input_output_hankel_and_balanced_realizations.md)
14. [平衡截断的保持稳定与能量误差界](14_balanced_truncation_stability_and_energy_bound.md)
15. [输出有直通项时，怎样用一个矩阵验证无源](15_feedthrough_passivity_and_positive_real_certificate.md)
16. [按储能的尺子投影，降阶后才不会凭空生能](16_energy_metric_projection_for_passive_systems.md)
17. [持续参考信号与输出调节方程](17_output_regulator_equations_and_persistent_reference_modes.md)
18. [积分跟踪的零频秩与鲁棒平衡](18_integral_tracking_zero_frequency_and_robust_equilibria.md)

[第十九章　正弦温度设定与共振内模](19_sinusoidal_temperature_reference_and_resonant_internal_model.md)

[第二十章　多频温度设定与内模维数](20_finitely_many_input_frequencies_and_internal_model_dimension.md)

[第二十一章　温度读数最终升高，为什么中途可能非往下走一趟不可](21_positive_real_zero_step_undershoot_and_settling_bound.md)

[第二十二章　若能提前看到目标，正实零点能用多长的预见换回跟踪](22_bounded_stable_inversion_preview_and_tracking_error.md)

[第二十三章　一个频段的扰动压下去，另一个频段要不要付代价](23_bode_sensitivity_integral_and_high_frequency_balance.md)

[第二十四章　为什么右半平面的零点不让放大随便挪到高频](24_poisson_sensitivity_weight_and_nonminimum_phase_tradeoff.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与线性代数、动力系统、微分方程和优化变分中的对应定理交叉阅读。

第三章将有限步的状态递推延伸到连续时间的矩阵指数与 Gram 矩阵，第四章证明 Lyapunov 方程判据。第五章从有限期二次代价配方得到时变反馈，第六章通过单调有界的 Riccati 极限构造固定的最优反馈。第七、八章把输出估计接回反馈：构造可检测观测器，证明分离原理并量化误差暂态。后续可讨论受限输入和噪声下的估计。

第二十一章用正实零点的指数加权面积约束证明阶跃必有反向段，并估计稳定时间；第二十二章求有界逆、有限预见的最坏输入误差及准确输出误差。

第二十三章从有理根因子的对数面积推导 Bode 灵敏度积分及高频改正；第二十四章用半平面 Poisson 权重把正实环路零点翻译成指定频带的必要峰值下界。

## 非线性系统的受扰状态

这一段从单系统的 Lyapunov 门槛进入有向级联。第一段状态自身的稳定性以受到的信号为条件，进入下一段后，就需要在任意初始时刻重估这种条件。

[第二十五章　非线性状态怎样随扰动的幅度收缩](25_input_to_state_stability_and_lyapunov_estimates.md)

[第二十六章　上游的扰动怎样传到后一级状态](26_cascades_and_fading_inputs.md)

自治系统的双曲线性化与 LaSalle 不变原理可接续《动力系统》的[双曲汇章](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/dynamical-systems/05_linearization_at_hyperbolic_sinks.md)和[耗散与不变原理章](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/dynamical-systems/06_energy_dissipation_and_lasalle.md)。

## 带硬约束的滚动控制

有限时域计划反复重算时，终端条件既能延长计划，也能控制累计代价。有界扰动下，可把标称计划与误差反馈一起放进原约束。

[第二十七章　滚动重算时，怎样让下一次优化仍有解](27_receding_horizon_feasibility_and_stability.md)

[第二十八章　有界扰动下，怎样给滚动计划留出一条管束](28_tube_mpc_and_robust_tightening.md)

## 几何控制的子空间方法

调节和稳定可以先从状态的传播方向出发。受控不变子空间给出能靠同一反馈留住的状态，扰动解耦则考察哪些传播方向始终不能被输出读到。

[第二十九章　怎样用反馈把状态留在线性子空间](29_controlled_invariant_subspaces.md)

[第三十章　怎样让扰动始终留在输出看不见的方向](30_disturbance_decoupling_and_internal_stability.md)

## 未知输入与状态估计

[第三十一章　不知道外部输入，怎样仍让状态估计追上来](31_unknown_input_state_observers.md)从误差方程求消项秩条件，再用改造后的状态矩阵判定固定结构的观测器能否收敛。
