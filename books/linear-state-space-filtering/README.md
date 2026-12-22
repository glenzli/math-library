# 线性状态空间与滤波

本书从具体例子进入线性状态空间与滤波，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [两次有误差的温度读数怎样合并](01_introduction_to_linear_state_space_filtering.md)
2. [高斯条件分布与矩阵 Kalman 滤波](02_gaussian_conditioning_and_matrix_kalman_filter.md)
3. [用后来的读数重估过去：固定区间平滑](03_fixed_interval_gaussian_smoothing.md)
4. [同一支温度计，连续读几次能分清哪些状态](04_finite_window_observability.md)
5. [滤波误差什么时候会稳定下来](05_scalar_kalman_steady_state.md)
6. [每个方向都有读数时，协方差如何稳定](06_full_observation_matrix_riccati.md)
7. [噪声估计稍微偏一点，稳态方差会变多少](07_steady_covariance_sensitivity_lyapunov.md)
8. [部分观测的可检测性与协方差上界](08_detectability_and_covariance_bounds.md)
9. [部分观测 Riccati 的稳态与收敛](09_partial_observation_riccati_convergence.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四、五章区分窗口内的可观测性和滤波方差的稳态。第六章证明全观测的矩阵 Riccati 迭代收敛，第七章将稳态噪声敏感性化为离散 Lyapunov 方程。第八章用一个稳定的固定增益控制部分观测的预测方差；第九章给出正定噪声下稳态存在的充要条件，并证明唯一性和全初值收敛。过程噪声奇异时须另查可稳定性等条件。
