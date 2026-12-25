# 天体力学的数学基础

需要经典力学中的 Newton 方程、线性代数、ODE 和能量守恒。

当前版本为扩写中的阶段稿。

## 正文

1. [二体模型与质心化简](01_two_body_center_of_mass_reduction.md)
2. [中心力运动的平面性与面积率](02_central_force_planar_motion_and_areal_rate.md)
3. [反平方引力为什么给出圆锥曲线](03_inverse_square_orbits_and_conics.md)
4. [椭圆上走到哪一刻：Kepler 方程](04_elliptic_time_and_keplers_equation.md)
5. [跟着两颗主星旋转：Jacobi 常量与平衡点](05_rotating_three_body_jacobi_and_equilibria.md)
6. [平衡点附近会不会走散：线性稳定性的质量门槛](06_lagrange_points_linear_stability.md)
7. [不用追踪整条椭圆，怎样从作用量读出两个频率](07_radial_actions_and_kepler_frequencies.md)
8. [走完一个径向周期，近心点为什么没回原来的方向](08_apsidal_precession_in_central_potentials.md)
9. [近心点藏在初始速度的哪个方向](09_eccentricity_vectors_and_hodographs.md)
10. [在平方根坐标中穿过 Kepler 奇点](10_levi_civita_kepler_regularization.md)
11. [把半长轴和近心方向放进同一组正则坐标](11_planar_delaunay_one_form_and_angles.md)
12. [圆轨道没有近心点，却可以有光滑的正则坐标](12_circular_poincare_coordinates_and_smooth_kepler_map.md)
13. [在 Kepler 椭圆上平均，为什么不能均匀取偏近点角](13_kepler_time_averages_and_inverse_radial_moments.md)
14. [近心点的一阶进动，怎样从平均势读出](14_first_order_apsidal_shift_from_averaged_central_perturbations.md)
15. [中心构型与固定惯量的形状极值](15_central_configurations_and_fixed_inertia_shapes.md)
16. [Kepler 同形运动与径向碰撞尺度](16_kepler_homographic_orbits_and_radial_collapse.md)
17. [把天体排成一列，每种顺序有几个中心构型](17_ordered_collinear_central_configurations_and_euler_polynomial.md)
18. [把总碰撞放到边界上，形状方程还能继续读](18_radial_blowup_and_collision_shape_dynamics.md)
19. [中心构型旁边的扰动，究竟向内还是向外发展](19_collision_restpoint_shape_hessians_and_equilateral_modes.md)
20. [共线碰撞的形状方向并不等价，转动还要另外剔除](20_collinear_collision_modes_and_angular_momentum_reduction.md)
21. [把三体的完整形状铺在球上，直接读出三条边的引力势](21_equal_mass_shape_sphere_and_exact_potential.md)
22. [形状球上的三处通道，在同一个势值一起打通](22_shape_potential_sublevel_topology_and_euler_necks.md)
23. [在固定角动量下，哪些大小和形状还能同时出现](23_nonzero_momentum_amended_potential_and_hill_regions.md)
24. [没有总角动量，三角形也能在一次形变循环后转过角度](24_mechanical_connection_and_reconstructed_shape_phase.md)
25. [天体只经过近点一次时，怎样给开放轨道配上时钟](25_parabolic_and_hyperbolic_kepler_time.md)
26. [椭圆变成双曲线的门槛上，经过同一方向的时间是否突变](26_near_parabolic_time_of_flight_uniform_anomaly_expansion.md)

27. [若每个圆轨道旁边的轨道都闭合，中心力还能怎样变](27_bertrand_closed_orbits_and_near_circle_power_law.md)
28. [近圆频率是有理数还不够，哪两种中心力能挡住振幅修正](28_bertrand_nonlinear_apsidal_period_and_two_closed_forces.md)
29. [外侧天体像一个缓慢作用的圆环，为什么能把内侧椭圆拉长](29_hierarchical_three_body_double_average_and_quadrupole.md)
30. [倾斜到什么程度，近圆小行星的轨道才会被拉成细椭圆](30_lidov_kozai_critical_inclination_and_eccentricity_envelope.md)
31. [相对论近心进动与 Lidov–Kozai 失稳抑制](31_relativistic_precession_and_lidov_kozai_suppression.md)
32. [非圆中心与四极相岛的临界尺度](32_relativistic_kozai_centers_and_critical_scaling.md)
33. [第三十三章　不是点质量的引力场，为何也能保留开普勒的径向周期律](33_isochrone_potential_exact_radial_action_and_period.md)
34. [第三十四章　径向时钟一样，为什么轨道却不一定回到原点](34_isochrone_anomaly_apsidal_advances_and_frequency_twist.md)
35. [第三十五章　开普勒反函数的傅里叶系数为什么恰好是 Bessel 函数](35_kepler_inverse_fourier_bessel_and_analytic_decay.md)
36. [第三十六章　指数衰减消失时，反函数为何仍然有一致收敛的级数](36_kepler_inverse_cubic_endpoint_and_spectral_limit.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与经典力学、动力系统、数值分析和微分方程并读。

从质心换元和面积率出发，第三章确定理想 Kepler 轨道的形状，第四章把椭圆上的位置和时刻对应起来。

第五章把平面圆形限制性三体写到旋转系，第六章区分五个平衡点的线性稳定性。第七、八章回到中心势，用径向作用量读出周期与转角，再比较可解的摄动和一般中心势的近圆极限。第九章由偏心率向量确定近心方向、速度矢端圆和瞬时扰动；第十章通过 Levi–Civita 变换建立 Kepler 轨道在径向碰撞时的正则化与物理时间边界。

第十五章证明中心构型的定惯量变分条件与三体非共线分类；第十六章把同形运动化为 Kepler 轨道并算出径向碰撞的幂次。

第二十五章给开放的抛物、双曲轨道配上近点时钟；第二十六章用同一半角坐标比较抛物门槛两侧的用时和角度。

第二十七章从闭合所需的有理角周期推出幂律力；第二十八章给出首个非线性角周期修正，证明稳定吸引类的 Bertrand 判别并核对两种例外的精确轨道。

第二十九章由内外两圈平均求自然天体的四极摄动，再用空间 Delaunay 一形式区分角动量大小和法向分量；第三十章用偏心量正则坐标求 Lidov–Kozai 临界倾角、分界偏心率与非圆中心。

第三十一章在自然三重体系的四极平均中加入弱场近心进动，求圆失稳阈值和最大偏心率；第三十二章推出非圆中心、小摆动及相岛收拢的临界尺度。

第三十三章精确求 Hénon 等时势的径向作用量、平滑质量剖面和能量周期律；第三十四章求近点推进、轨道闭合与频率图的可逆性。

第三十五章从反函数的 Fourier 系数推出 Bessel 展开、平方平均和复积分指数界；第三十六章用三次尖点刻画端点正则性、统一振荡积分界及 Airy 过渡。
