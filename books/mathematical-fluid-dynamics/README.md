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
22. [不断推一个有剪切的流，稳态响应能有多大](22_couette_resolvent_and_sharp_forced_response.md)
23. [剪切会反向时，搅动过的时间还算不算](23_time_dependent_shear_variance_and_uniform_dissipation.md)

24. [一般平行剪切会不会放大一条波，曲率和速度范围能排除什么](24_rayleigh_shear_instability_and_howard_semicircle.md)
25. [剪切层两侧各有一道涡量变化，为什么只有一段波数能长大](25_piecewise_linear_mixing_layer_edge_modes_and_exact_cutoff.md)
26. [管道里各层流速不同，为什么一团染料后来仍能用扩散来描述](26_taylor_aris_dispersion_covariance_and_channel_cell_problem.md)
27. [刚入水时染料团越拉越长，过久了为何收敛到扩散尺度](27_reflecting_channel_martingale_clt_and_early_time_shear_spread.md)
28. [波峰本来更快，为什么有一类浅水波可以不变形](28_shallow_water_kdv_balance_and_exact_solitary_pulses.md)
29. [给孤立波加一个小扰动，为什么只要找得到它的新位置](29_kdv_solitary_wave_constrained_energy_and_orbital_stability.md)
30. [快的孤立波追上慢波，两列波还能按原样分开吗](30_kdv_hirota_two_soliton_collision_and_phase_shifts.md)
31. [两支波重叠时，还能从谱上把它们分开吗](31_kdv_lax_spectrum_and_darboux_reflectionless_wells.md)
32. [第三十二章　一条从负值过渡到正值的波，怎样变成一座孤立峰](32_miura_transform_signs_and_kink_to_soliton.md)
33. [第三十三章　周期势反求 Miura 变量，为什么一般有两种答案](33_periodic_miura_inverse_via_positive_floquet_solutions.md)
34. [第三十四章　水面一圈圈地变形，为什么谱带的边界还在原处](34_periodic_kdv_floquet_monodromy_and_isospectral_flow.md)
35. [第三十五章　为什么这一条周期浅水波只打开一个有限谱隙](35_cnoidal_kdv_lame_one_gap_and_commuting_operator.md)
36. [三点涡的三角形怎样变形，哪些量能只用边长表示](36_three_point_vortices_side_length_reduction_and_integrals.md)
37. [三角形保持形状却在有限时刻缩成一点，守恒量为什么不禁止它](37_three_vortex_selfsimilar_collapse_and_logarithmic_rotation.md)
38. [第三十八章　二维理想周期流的两个守恒量为何能锁住最低谱壳](38_periodic_euler_gravest_shell_energy_enstrophy_stability.md)
39. [第三十九章　加入黏性后，最低谱壳为什么可能成为长时间流态的首项](39_periodic_viscous_flow_gravest_shell_asymptotic.md)
40. [第四十章　将二维 Euler 方程只保留有限个 Fourier 模态，哪些守恒结构仍然完整](40_finite_euler_galerkin_conservation_and_liouville_measure.md)
41. [第四十一章　有限 Euler 统计平衡为什么可以是 Gaussian，低谱壳何时吸收绝大部分能量](41_euler_energy_enstrophy_gaussian_invariant_and_gravest_shell.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与偏微分方程、向量场和外微分、经典力学的守恒及泛函分析接续。

第六章从随流区域的力与动量平衡推导牛顿流体方程；第七章比较无滑移、自由滑移与有摩擦的滑移，并把壁面功率算进能量账。第八章用傅里叶截断构造二维周期黏性流；第九章恢复能量等式和压力，并证明这一正则类内的唯一性。第十章放宽到有限动能初值，给出能量类唯一性和正时间的涡量上界；第十一章处理受迫吸收界、定常解的存在及小体力下的收缩。壁面上的存在性需另行讨论。

第十四章闭合涡量输运与速度重建，构造周期二维 Euler 的有界涡量解；第十五章用输运交换子和平均流距离估计，证明弱解唯一性与固定时窗稳定性。

第十六章由平面点涡方程推出守恒量及同号全局轨道；第十七章通过自诱发项成对抵消，证明同号单涡团的集中估计。

第十八章在分离假设下估计涡团的同步点涡逼近；第十九章量出质心的二阶误差和形状对平均速度的四极修正。

第二十章在线性 Couette 剪切中分清涡量搬运、速度两阶阻尼与瞬态放大；第二十一章沿频率特征计算精确黏性半群，得到增强耗散时标及受迫响应界。

第二十二章用半群积分给出单模态逆算子，以频域伸缩证明受迫响应上下界相配；第二十三章用累计剪切的区间方差，分清周期反向、持续漂移和晚时刻启动下的耗散时标。

第二十四章从 Rayleigh 方程证明曲率必要条件和 Howard 半圆；第二十五章以连续分段线性混合层求出精确增长波数带与两端渐近。

第二十六章从速度协方差与截面方程求 Taylor–Aris 弥散；第二十七章用反射扩散的鞅校正证明长期过程极限，并量化短时与有限时方差。

第二十八章由浅水简单波和线性自由面色散核对 KdV 的两个系数，精确求约化孤立波；第二十九章使用约束二次变分和两个守恒量证明轨道稳定性。

第三十章用广田双线性配对构造双孤子，读出高速波前移、低速波后移的精确相移；第三十一章用 Lax 表述与两次 Darboux 分解，在重叠期间仍识别两个离散谱标签，并算出无反射的复透射振幅。

第三十二章用 Miura 恒等式把扭结行波变成孤立波，并核对符号与背景；第三十三章用正周期基态和 Floquet 乘子解出平滑周期势的 Miura 逆像与平均约束。

第三十四章用单周期矩阵的共轭演化证明光滑周期 KdV 保持全部谱带；第三十五章用对易算子和双周期点的局部展开精确求余弦椭圆行波的单隙谱。

第三十六章回到纯平面点涡，证明三涡的平方边长与不变量约化；第三十七章算相似收缩的精确判据、尺度与对数转角。

第三十八章以二维 Euler 能量–涡量平方谱差证明最低谱壳稳态集合距离稳定性；第三十九章建立无体力周期黏性流的第二谱壳耗散界及缩放最低壳首项。

第四十章证明有限 Fourier Galerkin Euler 的动能、涡量平方守恒和相空间 Liouville 体积保持；第四十一章构造二次不变量的 Gaussian 不变概率律，求模态矩和固定截断低壳主导极限。
