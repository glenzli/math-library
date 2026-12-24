# 流体力学的数学基础

以二维光滑流为模型，先从无黏流动出发，再进入周期重建与黏性耗散；先修偏导数、线性代数、微分方程和初等积分。

当前版本为扩写中的阶段稿。

## 正文

1. [速度场与质量连续性方程](01_velocity_fields_and_mass_conservation.md)
2. [二维散度、流函数与涡量](02_stream_functions_and_vorticity.md)
3. [平面不可压 Euler 流的涡量输运](03_vorticity_transport_incompressible_euler.md)
4. [在周期平面上，由涡量找回速度和压力](04_periodic_velocity_and_pressure_reconstruction.md)
5. [黏性怎样改变速度和涡量的能量账](05_viscous_energy_and_enstrophy_decay.md)
6. [想推动一小块流体，力是从哪里传进去的](06_newtonian_stress_and_momentum_balance.md)
7. [壁面不漏水，为什么还没有说完边界条件](07_wall_conditions_and_viscous_power.md)
8. [截下有限个波，怎样构造真正的二维黏性流](08_galerkin_construction_of_periodic_viscous_flow.md)
9. [两份初态相同的流，为什么不会走散](09_uniqueness_and_energy_of_periodic_viscous_flow.md)
10. [从只有有限动能的初值出发](10_energy_class_and_positive_time_smoothing.md)
11. [持续添力时，流会稳定到什么程度](11_forced_periodic_flow_and_small_force_stability.md)
12. [把黏性关小，什么时候会回到 Euler 流](12_periodic_inviscid_limit_by_relative_energy.md)
13. [涡量只要有界，粒子为什么仍不会走岔](13_bounded_vorticity_and_unique_particle_paths.md)
14. [有界涡量下的周期 Euler 自洽流构造](14_periodic_euler_existence_for_bounded_vorticity.md)
15. [弱输运与自洽流的 Yudovich 唯一性](15_yudovich_uniqueness_via_transport_and_flow_stability.md)
16. [平面点涡动力学与守恒量](16_planar_point_vortices_and_conserved_quantities.md)
17. [同号单涡团的集中估计](17_single_vortex_blob_concentration.md)
18. [分开的涡团怎样同时跟住点涡](18_separated_vortex_blobs_and_the_point_vortex_limit.md)
19. [涡团的质心为什么比最外层粒子更像点涡](19_vortex_centroid_quadrupoles_and_second_order_accuracy.md)
20. [线性 Couette 的无黏阻尼与 Orr 瞬态](20_linear_couette_inviscid_damping_and_orr_mixing.md)
21. [Couette 增强耗散与精确半群](21_couette_enhanced_dissipation_and_exact_semigroup.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与偏微分方程、向量场和外微分、经典力学的守恒及泛函分析接续。

第六章从随流区域的力与动量平衡推导牛顿流体方程；第七章比较无滑移、自由滑移与有摩擦的滑移，并把壁面功率算进能量账。第八章用傅里叶截断构造二维周期黏性流；第九章恢复能量等式和压力，并证明这一正则类内的唯一性。第十章放宽到有限动能初值，给出能量类唯一性和正时间的涡量上界；第十一章处理受迫吸收界、定常解的存在及小体力下的收缩。壁面上的存在性需另行讨论。

第十四章闭合涡量输运与速度重建，构造周期二维 Euler 的有界涡量解；第十五章用输运交换子和平均流距离估计，证明弱解唯一性与固定时窗稳定性。

第十六章由平面点涡方程推出守恒量及同号全局轨道；第十七章通过自诱发项成对抵消，证明同号单涡团的集中估计。

第十八章在分离假设下估计涡团的同步点涡逼近；第十九章量出质心的二阶误差和形状对平均速度的四极修正。

第二十章在线性 Couette 剪切中分清涡量搬运、速度两阶阻尼与瞬态放大；第二十一章沿频率特征计算精确黏性半群，得到增强耗散时标及受迫响应界。
