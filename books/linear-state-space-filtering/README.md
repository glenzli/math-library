# 线性状态空间与滤波

本书从具体例子进入线性状态空间与滤波，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [两次有误差的温度读数怎样合并](01_introduction_to_linear_state_space_filtering.md)
2. [高斯条件分布与矩阵 Kalman 滤波](02_gaussian_conditioning_and_matrix_kalman_filter.md)
3. [用后来的读数重估过去：固定区间平滑](03_fixed_interval_gaussian_smoothing.md)
4. [同一支温度计，连续读几次能分清哪些状态](04_finite_window_observability.md)
5. [滤波误差什么时候会稳定下来](05_scalar_kalman_steady_state.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四、五章区分窗口内的可观测性和滤波方差的稳态。下一步可以讨论多维系统的可检测性、矩阵 Riccati 方程和参数误差的影响。
