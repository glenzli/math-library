# 气体动理学

本书从具体例子进入气体动理学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [各向同性分子速度与压强](01_introduction_to_kinetic_theory_of_gases.md)
2. [什么条件选出了 Maxwell 速度分布](02_maxwell_law_and_entropy.md)
3. [弹性碰撞守住了什么，又耗散了什么](03_elastic_collisions_and_boltzmann_h_theorem.md)
4. [分子的速度分布怎样变成流体方程](04_local_moments_and_euler_closure.md)
5. [一个简化的碰撞项怎样只放松不守恒的部分](05_bgk_relaxation_and_conserved_projection.md)
6. [双速输运怎样给出电报方程](06_two_velocity_transport_and_telegraph.md)
7. [从双速输运到扩散：通量何时跟得上](07_diffusion_limit_and_flux_initial_layer.md)
8. [多种速度轮流出现，为什么不同方向会扩散得不一样](08_reversible_velocity_chains_and_diffusion_tensor.md)
9. [多速模型怎样走到扩散方程，初始速度又去了哪里](09_multivelocity_diffusion_limit_and_initial_layer.md)
10. [碰撞不直接消去密度，为何密度波纹终会消失](10_periodic_hypocoercivity_and_modified_energy.md)
11. [进出各测一边，热方程该用什么边界条件](11_two_velocity_inflow_and_diffusion_boundaries.md)
12. [撞墙后反回一部分，热方程的边界条件怎样变](12_partial_reflection_and_robin_diffusion.md)
13. [一颗粒子反复撞墙，平均要多久才被吸收](13_two_velocity_absorption_and_exit_observables.md)
14. [会换向的粒子怎样留下原子和连续密度](14_two_velocity_random_flight_bessel_green_function.md)
15. [一条异常快的轨迹，要付出怎样的概率代价](15_ballistic_large_deviations_and_diffusive_limit.md)
16. [两边换向速率不相同，扩散中心会移到哪里](16_asymmetric_switching_drift_and_speed_rate.md)
17. [罕见的平均速度，在哪条换向链上会变得平常](17_doob_transform_for_rare_flight_speeds.md)
18. [在固定能量球面上随机转动，哪些矩可以精确求出](18_kac_energy_sphere_pair_rotation_and_exact_moment_relaxation.md)
19. [能量固定的高维球面，为什么少数坐标趋于独立高斯](19_energy_sphere_marginals_gaussian_limit_and_finite_correlations.md)
20. [均匀能量球面的经验多项式中心极限](20_energy_sphere_empirical_polynomial_central_limit.md)
21. [总和与能量双约束的经验涨落投影](21_joint_momentum_energy_constraints_and_projected_fluctuations.md)
22. [能量球面的增长维边际及高斯近似的比例极限](22_growing_sphere_marginal_total_variation_and_macroscopic_limit.md)
23. [分块能量的 Dirichlet 分布与向量涨落](23_partitioned_sphere_energy_dirichlet_and_vector_fluctuations.md)
24. [分到过多能量的宏观块，要付出多大概率代价](24_sphere_block_energy_large_deviations.md)
25. [越过稀有阈值之后，超出的能量通常有多少](25_rare_block_energy_conditioning_and_endpoint_fluctuations.md)
26. [Gaussian 连续速度、秩一色散与临界波数](26_gaussian_bgk_rank_one_dispersion_and_critical_wavenumber.md)
27. [阈值两侧的密度更新与谱投影](27_gaussian_bgk_density_renewal_and_projection_divergence.md)
28. [第二十八章　没有碰撞，密度条纹为什么也能渐渐消失](28_free_transport_phase_mixing_and_reversible_rephasing.md)
29. [第二十九章　一点速度扩散，为什么能那么快抹掉空间上的不均匀](29_kinetic_velocity_diffusion_sharp_enhanced_decay.md)
30. [速度有摩擦也有随机扰动时，空间模到底能衰减多快](30_kinetic_ornstein_uhlenbeck_joint_kernel_and_sharp_norm.md)
31. [本征值看似很快，为什么非正规速度模仍能慢慢衰减](31_kinetic_ou_hermite_spectrum_and_nonnormal_projections.md)
32. [第三十二章　许多随机碰撞之后，如何把一个速度分布一步步构造出来](32_kac_collision_wild_series_and_exact_moment_relaxation.md)
33. [第三十三章　完整速度分布如何趋向高斯，而不只是几个矩趋对](33_kac_fourier_metric_contractivity_and_gaussian_limit.md)
34. [第三十四章　速度扩散回到 Maxwell 分布时，相对熵为什么也按指数衰减](34_gaussian_velocity_entropy_and_log_sobolev.md)
35. [第三十五章　不同速度方向耦合之后，怎样找出最慢的熵收缩方向](35_gaussian_channel_entropy_contraction_and_nonnormal_ou.md)

36. [第三十六章　Gaussian 扩散不仅让范数变小，还能让函数具有更高阶的可积性](36_gaussian_mehler_hypercontractivity_log_sobolev.md)
37. [第三十七章　各向异性的 Gaussian 通道把函数送进多高阶的可积空间](37_gaussian_channel_sharp_lp_lq_and_hermite_rank.md)

38. [第三十八章　比较两个 Gaussian 速度分布，最少的平均平方位移怎样从协方差读出](38_gaussian_wasserstein_covariance_and_displacement_geodesics.md)
39. [第三十九章　线性速度松弛在二阶运输距离下收缩多快，为什么换一种加权距离可能更合适](39_gaussian_ou_wasserstein_sharp_contraction_and_weighted_metrics.md)

40. [第四十章　相对熵为何能控制到 Gaussian 的二阶距离：一维单调运输的精确余项](40_gaussian_one_dimensional_transport_entropy_quantile_proof.md)
41. [第四十一章　多维 Gaussian 的运输—熵不等式如何从一维拼接：条件分位数耦合与 Lipschitz 集中](41_gaussian_transport_entropy_tensorization_and_lipschitz_concentration.md)

42. [第四十二章　没有平滑密度的 Gaussian 运输—熵精确余项：单调映射的奇异导数](42_gaussian_quantile_transport_singular_derivative_exact_deficit.md)
43. [第四十三章　多维 Gaussian 运输—熵不等式的全部等号情形](43_gaussian_transport_entropy_full_equality_tensorization.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

从壁面压强读到分布的动能矩，再从 Maxwell 分布的刻画读到齐次碰撞的守恒和熵耗散。第四章加入空间输运，计算局部通量及 Maxwell 闭合；第五章用 BGK 模型把守恒与松弛写成平衡附近的速度投影。第六、七章用只保留质量的双速模型分清有限速输运、短时通量松弛和扩散极限。第八章从可逆速度链和时间相关推出各向异性扩散张量，第九章证明多速度的周域扩散极限并分离初始层。第十章用修正能量证明有限速度周期模型的均匀平衡衰减；第十一章由双速入射数据得到稳态外推长度和瞬态扩散误差。

第二十章由球面归一化的高斯坐标推导经验多项式中心极限；第二十一章处理总和与能量双约束下的经验涨落投影。第二十二章区分增长维边际的高斯近似与固定比例极限；第二十三章计算分块能量的联合密度与协方差。

第二十四章证明宏观分块能量的大偏差，比较组总量与组内分配的成本；第二十五章区分稀有阈值后的指数余量与组内的中心极限波动。

第二十六章计算 Gaussian 连续速度下的密度慢模和临界波数；第二十七章用更新方程求阈值两侧的密度衰减，并比较它与速度谱投影的稳定性。

第二十八章区分自由输运的弱相混合、强范数守恒和可逆相位重合；第二十九章加入速度扩散，用 Fourier 与联立高斯转移核求锐的增强耗散。

第三十章计算动理 OU 联合高斯核、精确模范数及相关信号；第三十一章给 Hermite 奇异值、复平移生成元谱和非正规首投影。

第三十二章对空间均匀一维 Kac 概率碰撞方程构造 Wild 级数、随机树和四阶六阶精确矩演化；第三十三章在共同能量的概率测度上证明 Fourier 距离收缩、高斯平衡极限及四阶距离的尖锐指数。

第三十四章从速度 OU 半群证明 Gaussian 对数 Sobolev 与尖锐相对熵衰减；第三十五章推广到保持 Gaussian 的线性随机通道，给出非对称漂移下最坏熵收缩的奇异值公式与退化耗散的短时三阶损失。

第三十六章由随时间变化的范数导数与对数 Sobolev 得到 Mehler 超收缩的尖锐门槛；第三十七章推广至各向异性 Gaussian 通道，求完整的 Lp–Lq 有界条件与 Hermite 低阶消去后的范数收缩。

第三十八章由白化交叉协方差的奇异值迹证明 Gaussian 二阶概率运输公式、唯一最优仿射映射及等速路径；第三十九章证明共同噪声的精确运输倍率、OU不变协方差白化及Lyapunov加权收缩，并在Gaussian族内证明熵—运输尖锐比较。

第四十章从一维 Gaussian 分位数运输及分部积分证明相对熵的精确非负余项和任意有限熵目标的锐二阶运输界；第四十一章借助条件熵链式分解与逐坐标分位数耦合完成无维数损失张量化，并导出 Lipschitz 指数矩、尾概率和方差保证。

第四十二章在一般有限熵条件下证明单调分位耦合最优、分布导数分部积分与含奇异项的精确运输—熵余项；第四十三章用条件熵链式法则、坐标排列与全方差完整刻画多维及一般协方差 Gaussian 的全部等号方向。
