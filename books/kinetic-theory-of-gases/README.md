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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

从壁面压强读到分布的动能矩，再从 Maxwell 分布的刻画读到齐次碰撞的守恒和熵耗散。第四章加入空间输运，计算局部通量及 Maxwell 闭合；第五章用 BGK 模型把守恒与松弛写成平衡附近的速度投影。第六、七章用只保留质量的双速模型分清有限速输运、短时通量松弛和扩散极限。第八章从可逆速度链和时间相关推出各向异性扩散张量，第九章证明多速度的周域扩散极限并分离初始层。第十章用修正能量证明有限速度周期模型的均匀平衡衰减；第十一章由双速入射数据得到稳态外推长度和瞬态扩散误差。

第二十章用相对熵数据处理证明投影测量熵界及互无偏基取等情形；第二十一章证明总和与能量双约束的经验涨落投影，并比较纯纠缠与经典记录。
