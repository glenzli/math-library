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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

先从均匀声管的边界条件和固有频率入手，再用 Fourier 展开求解给定初值。第三章讨论流体界面的压力和能流如何匹配。第四章在变截面管中改用体积流量，计算基本模态及小形变造成的频移；第五章把管端的耗散与储能分开，解释回声和端部附加长度。

第六章用组装传递矩阵计算多段管的驻波和入口负载；第七章从单胞元的矩阵迹区分周期通带、间隙和边缘，并与有限管的能量分配对照。第八章从颈腔振荡推出亥姆霍兹频率及两段分布修正，第九章把共振腔旁接到主线，区分反射、耗散和共振间隙。

第十章从硬壁矩形模态建立格点计数；第十一章区分声场、输入投影与观察量，并计算线性阻尼后的单模态峰值。

第十四章从功率配对建立非均匀阻尼下的无源导纳，区分端口零值与内部振型；第十五章给出余振不消失的精确判据，算出弱耦合引起的二阶衰减。
