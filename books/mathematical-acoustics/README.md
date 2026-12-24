# 数学声学

本书从具体例子进入数学声学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [开管与闭管的基频为什么不同](01_introduction_to_mathematical_acoustics.md)
2. [声管初值与驻波展开](02_acoustic_pipe_initial_values_and_modes.md)
3. [声阻抗、界面散射与透射](03_impedance_scattering_and_transmission.md)
4. [截面改变后，声管还按半波和四分之一波振动吗](04_variable_area_pipes_and_webster_modes.md)
5. [回声何时衰减，管口何时只改相位](05_passive_pipe_terminations_and_echo_decay.md)
6. [把两段声管接起来：传递矩阵与驻波](06_pipe_transfer_matrices_and_coupled_modes.md)
7. [重复的声管接头，为什么会选出通带和间隙](07_periodic_pipe_cells_and_bloch_bands.md)
8. [短瓶颈和大空腔怎样选出一个音高](08_helmholtz_resonators_and_neck_cavity_modes.md)
9. [一只旁接共振腔为什么能挡住一个音](09_side_branch_scattering_and_local_resonance_gaps.md)

10. [矩形房间里，有多少种驻波低于同一个音高](10_rectangular_room_modes_and_counting.md)
11. [为什么有的房间模态测不到](11_room_mode_forcing_and_observation.md)
12. [两处共振之间，为什么能有一个不响的频率](12_collocated_antiresonance_and_pole_zero_interlacing.md)
13. [只看极点、反共振或矩，能不能把模态权重找回来](13_modal_weights_from_zeros_and_spectral_moments.md)
14. [只在一处加阻尼，为什么不能分别衰减每个振型](14_mixed_modal_damping_and_passive_admittance.md)
15. [停下激励以后，哪种余振始终不会消失](15_undamped_subspaces_and_slow_ringdown.md)
16. [矩形硬壁房间的镜像声源与脉冲波核](16_rectangular_room_image_sources_and_wave_kernel.md)
17. [镜像回声的到达计数与加权长时平均](17_echo_arrival_counts_and_weighted_time_averages.md)
18. [壁面余弦通量、平均自由程与标记撞壁计数](18_cosine_wall_flux_and_mean_acoustic_free_paths.md)
19. [混响衰减、Sabine 与 Eyring 时间及球室反例](19_reverberation_decay_models_and_spherical_counterexample.md)
20. [不是矩形的房间，怎样数高频驻波](20_room_mode_bracketing_and_volume_laws.md)
21. [热迹怎样分辨硬墙、软墙与棱角](21_signed_surface_terms_and_rectangular_heat_traces.md)
22. [Robin 端点、相位量子化与波数平移](22_robin_end_conditions_and_exact_phase_quantization.md)
23. [Robin 热迹与面积加权的墙响应](23_robin_heat_traces_and_weighted_wall_corrections.md)
24. [声管允许振动，却不让每一种横向图案走远](24_waveguide_cutoffs_and_modal_power.md)
25. [一个衰减区没有行波，为什么夹在中间仍能透声](25_waveguide_mode_matching_and_evanescent_slab.md)
26. [同一只扬声器，为什么正面与侧面听起来不同](26_baffled_apertures_and_far_field_directivity.md)
27. [圆形振膜摇动的空气，哪些把功率带走](27_circular_piston_radiation_impedance.md)
28. [窄缝里的空气并不一起走，黏性怎样改写轴向阻抗](28_viscous_slit_admittance_and_wall_layer.md)
29. [窄缝里的声速和衰减，为什么不能只改一个黏度参数](29_thermoviscous_slit_compressibility_and_dispersion.md)
30. [换一个截面，哪些横向模态会进入管道阻抗](30_cross_sectional_resolvent_and_hydraulic_moments.md)
31. [圆管能精确算，薄壁层却先看周长](31_circular_duct_and_thermoviscous_perimeter_law.md)
32. [矩形声管的角点，会在阻抗里留下什么](32_rectangular_heat_content_and_acoustic_corner_term.md)
33. [压力脉冲过后，截面还记得多久](33_causal_pipe_admittance_and_passive_reduced_memory.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

先从均匀声管的边界条件和固有频率入手，再用 Fourier 展开求解给定初值。第三章讨论流体界面的压力和能流如何匹配。第四章在变截面管中改用体积流量，计算基本模态及小形变造成的频移；第五章把管端的耗散与储能分开，解释回声和端部附加长度。

第六章用组装传递矩阵计算多段管的驻波和入口负载；第七章从单胞元的矩阵迹区分周期通带、间隙和边缘，并与有限管的能量分配对照。第八章从颈腔振荡推出亥姆霍兹频率及两段分布修正，第九章把共振腔旁接到主线，区分反射、耗散和共振间隙。

第十章从硬壁矩形模态建立格点计数；第十一章区分声场、输入投影与观察量，并计算线性阻尼后的单模态峰值。

第十四章从功率配对建立非均匀阻尼下的无源导纳，区分端口零值与内部振型；第十五章给出余振不消失的精确判据，算出弱耦合引起的二阶衰减。

第二十章用 Dirichlet/Neumann 拼格夹逼非矩形房间的高频计数；第二十一章从一维高斯和导出长方房间热迹的墙面、棱线与角点贡献。

第二十二章把有限 Robin 端点转成可编号的相位，并比较低模和高频平移；第二十三章由可分离热迹确定墙参数的面积加权修正与边界极限顺序。
