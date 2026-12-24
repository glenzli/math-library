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
10. [把所有时刻一次写进去，为什么不必解大而密的矩阵](10_gaussian_trajectory_block_precision_and_elimination.md)
11. [只要轨迹的误差条，为什么不用把整个逆矩阵算出来](11_selected_covariances_and_marginal_likelihood.md)
12. [把整段读数平滑以后，怎样分摊两种噪声](12_gaussian_em_for_noise_covariances.md)
13. [读数里的两种噪声，什么时候根本分不清](13_noise_separation_and_weak_identification.md)
14. [QR 平方根滤波及创新因子](14_qr_square_root_filter_and_innovation_factor.md)
15. [退化读数的支撑检验、零空间条件化与密度](15_degenerate_observations_and_nullspace_conditioning.md)
16. [更正今天的一条读数，为什么很久以前几乎不变](16_smoothing_covariance_decay_and_local_data_sensitivity.md)
17. [观测变稀或变弱时，局域性怎样消失](17_exact_scalar_smoothing_kernel_and_massless_limit.md)
18. [读数隔了几步，要用几步的滤波更新](18_irregular_observations_and_gap_riccati.md)
19. [偶尔的一段失联，为何能拖高平均方差](19_bernoulli_observations_and_moment_thresholds.md)
20. [缺测会连成串时，平均收到几成读数为什么不够](20_markov_observation_gaps_and_matrix_moment_thresholds.md)
21. [从随机时刻看仪器，为什么总容易撞见一个很长的空档](21_equilibrium_renewal_age_and_filtering_moments.md)
22. [同一阵扰动既改传感器读数，又改下一步状态](22_process_sensor_cross_covariance_in_innovations.md)
23. [传感器误差有记忆，差分为什么还要保留相关项](23_colored_sensor_noise_and_differenced_observations.md)
24. [连续变化的温度由一段积分读数测量时，怎样得到精确的离散模型](24_continuous_diffusion_exact_interval_observation_model.md)
25. [连续读数下的高斯条件均值，为什么由创新布朗运动驱动](25_scalar_kalman_bucy_innovations_and_riccati_limit.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四、五章区分窗口内的可观测性和滤波方差的稳态。第六章证明全观测的矩阵 Riccati 迭代收敛，第七章将稳态噪声敏感性化为离散 Lyapunov 方程。第八章用一个稳定的固定增益控制部分观测的预测方差；第九章给出正定噪声下稳态存在的充要条件，并证明唯一性和全初值收敛。过程噪声奇异时须另查可稳定性等条件。

第十章从整轨迹后验推导块三对角精度和有序消元；第十一章只求所需协方差块，并用同一分解计算读数边际似然。

第十二章用平滑均值、方差与相邻协方差估计两类噪声，证明 EM 的观测似然单调性；第十三章分开标量总体辨识与有限样本弱辨识，给出可计算的两分布距离上界。

第十八章按实际空档长度推标量滤波，区分测量前后并证明观测次数控制相对方差遗忘。第十九章让到达独立随机，区分方差矩的严格门槛、平稳尾指数与路径上反复出现的长空档。

第二十章以失联子矩阵的谱半径判定相关观测的方差矩；第二十一章从更新间隔的长度偏置推导平衡年龄与重尾条件。

第二十二章区分当前更新与下一步预测中的过程—测量交叉协方差，给等价的独立噪声递推和似然。第二十三章用保留初值的观测差分精确滤除有色传感器误差，处理同模态不可观测和接近退化时的稳态方差发散。

第二十四、二十五章从连续温度扩散和积分读数的基础独立噪声推导精确离散交叉协方差和区间更新；再以联合高斯正交证明连续 Kalman–Bucy 条件律、创新 Brownian 运动、有限窗离散方差收敛及稳态根。
