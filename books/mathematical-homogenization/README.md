# 数学均匀化

先处理一个可完全计算的例子，再建立数学均匀化的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [一维层状介质及有效系数](01_mathematical_homogenization_foundations.md)
2. [二维分层介质为何出现各向异性](02_layered_periodic_steady_conduction.md)
3. [周期电阻网怎样从微观电流算出宏观导率](03_periodic_discrete_cell_corrector.md)
4. [连续周期胞中的变分正确子与通量界](04_continuous_periodic_cell_and_dual_energy.md)
5. [从单胞到整块介质：振荡检验函数](05_periodic_elliptic_limit_and_oscillating_tests.md)

6. [周期展开与双尺度紧性](06_periodic_unfolding_and_two_scale_compactness.md)
7. [双尺度梯度分解与强正确子](07_two_scale_gradient_decomposition_and_strong_correctors.md)
8. [通量势与 Dirichlet 边界条带](08_flux_corrector_and_dirichlet_boundary_strip.md)
9. [用对偶法得到温度的平方积分误差率](09_duality_and_l2_homogenization_rate.md)
10. [一维非周期通量与正确子](10_one_dimensional_nonperiodic_flux_homogenization.md)
11. [随机分层均匀化与有限层波动](11_random_layer_homogenization_and_fluctuations.md)
12. [稳态温度接近，冷却过程什么时候也接近](12_heat_semigroups_from_elliptic_inverse_operators.md)
13. [过了初始瞬间，热方程的误差怎样按时间衰减](13_quantitative_heat_and_step_source_responses.md)
14. [各向异性层的有效系数，不能沿每个坐标各取一次平均](14_anisotropic_laminate_block_formula_and_coupling.md)
15. [把通量转九十度，棋盘的有效导率就能算出来](15_planar_flux_duality_and_self_dual_checkerboards.md)
16. [两相极化与 Hashin–Shtrikman 界](16_two_phase_polarization_and_hashin_shtrikman_bounds.md)
17. [中性包覆球与准确的有效导热系数](17_neutral_coated_balls_and_exact_effective_conductivity.md)
18. [材料差异很小时，哪一阶开始看见纹理](18_weak_contrast_expansion_and_corrector_resolvent.md)
19. [两张材料图的相关函数完全相同，有效导率还会不同吗](19_fourier_angular_moments_and_equal_covariance_counterexample.md)
20. [材料不再按比例导通，分层的算术平均和调和平均还剩什么](20_power_law_laminates_and_tangent_response.md)
21. [把周期通量转九十度，非线性胞问题还能互相核对吗](21_planar_nonlinear_flux_duality_and_conjugation.md)
22. [快时间周期热扩散与 Fourier 时钟](22_fast_time_periodic_heat_and_fourier_clock.md)
23. [非交换耗散矩阵的时间平均与顺序效应](23_noncommuting_dissipative_matrix_averaging_and_order.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第六章展开周期小胞、证明双尺度紧性；第七章由梯度分解得到胞方程与全局强正确子。第八、九章在光滑周期系数和边界下用反对称通量势控制内部残差，用边界条带与对偶法分别得到能量和平方积分误差率。第十、十一章转向一维非周期与随机层，利用显式通量证明弱星均匀化、梯度正确子和有限层表观系数波动。

第十二章从稳态逆算子出发重建瞬态冷却与初层；第十三章进一步估计起始温度及持续热源的误差。

第十六章用极化场和梯度投影求两相导热迹的上下界；第十七章逐球匹配温度与通量，构造取到两个界的周期材料。

第二十二章用共同 Fourier 模态证明快时间周期热扩散的算术平均并分析高频初层；第二十三章证明非交换耗散矩阵的定量平均与单周期顺序差。
