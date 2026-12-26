# 数值延拓与分岔

本书从具体例子进入数值延拓与分岔，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [折点处把参数也当未知量](01_introduction_to_numerical_continuation_and_bifurcation.md)
2. [同样的平衡曲线为什么会交换稳定性](02_bifurcation_stability.md)
3. [什么时候平衡点旁边会长出一个小周期轨道](03_hopf_radial_normal_form.md)
4. [绕一圈以后离周期轨道是更近还是更远](04_planar_limit_cycle_return_map.md)
5. [折叠点与伪弧长延拓](05_saddle_node_continuation_arclength.md)
6. [平凡支还在，怎样找到另一条支](06_simple_kernel_branch_switching.md)
7. [反射对称从哪里长出叉形](07_reflection_symmetry_and_pitchfork.md)
8. [求一圈回到原点：打靶、相位与周期导数](08_periodic_shooting_phase_and_period_sensitivity.md)
9. [把长周期分段：多段打靶的线性系统](09_multiple_shooting_and_monodromy_elimination.md)
10. [两条周期轨道怎样在一个折点相遇](10_fold_of_cycles_and_augmented_return_equations.md)
11. [第一次返回不复原，第二次为什么会复原](11_scalar_flip_and_period_doubling.md)
12. [两个折点在参数平面相见：标量尖点](12_two_parameter_scalar_cusp_and_augmented_solver.md)
13. [三次项失效时，新生的两条周期轨道怎样折叠](13_generalized_hopf_radial_model_and_cycle_fold.md)
14. [一对乘子穿过单位圆，固定点旁能长出什么](14_cubic_map_invariant_circle_and_resonance.md)
15. [圆上每步转得不一样，平均转速为何仍存在](15_circle_rotation_numbers_and_frequency_locking.md)
16. [有理锁频舌的相位曲线与共振平均](16_rational_resonance_tongues_and_fourier_averages.md)
17. [锁频边缘的离散瓶颈与平方根律](17_locking_edge_bottlenecks_and_rotation_scaling.md)
18. [给锁频相位一点噪声，怎样从定常密度读出转速](18_noisy_phase_stationary_current_and_mobility.md)
19. [噪声穿过二次瓶颈时，转速为何出现三分之一次方](19_diffusive_bottleneck_and_crossover_scaling.md)
20. [双反射模态竞争与混合振幅分岔](20_two_mode_reflection_competition_and_mixed_branches.md)
21. [竞争振幅的全局吸引及对称分界线](21_competition_amplitude_global_convergence_and_separatrix.md)
22. [后验收缩半径根证书](22_a_posteriori_contraction_radius_root_certificates.md)
23. [参数预测管与折叠增广认证](23_parametric_predictor_tubes_and_validated_fold_charts.md)
24. [平衡点已经验到了，怎样证明附近的扰动真的会退回去](24_quadratic_lyapunov_stability_with_jacobian_enclosures.md)
25. [绕周期轨道一圈之后，如何用残差证明乘子在单位圆内](25_monodromy_residuals_and_discrete_lyapunov_certificates.md)

26. [第二十六章　知道返回矩阵算得多准，怎样认证落在单位圆内外的乘子个数](26_contour_multiplier_counts_and_singular_value_certificates.md)
27. [第二十七章　已经核准谱簇的重数，怎样认证稳定与不稳定子空间的位置](27_riesz_projector_residual_and_invariant_subspace_bounds.md)

28. [第二十八章　对称矩阵的单重特征值沿参数移动时，怎样直接读出速度与曲率](28_simple_symmetric_eigenvalue_derivatives_and_curvature.md)
29. [第二十九章　多个特征值在参数起点重合时，如何先看重空间内的分裂再计算二阶耦合](29_degenerate_symmetric_eigenspace_first_second_order_splitting.md)

30. [第三十章　两个独立参数怎样让对称矩阵的二重谱交叉形成圆锥](30_two_parameter_symmetric_conical_crossing.md)
31. [第三十一章　绕重谱点走一圈时，实特征向量为何可能变号](31_real_eigenline_loop_sign_and_overlap_certificate.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

先用第五章认识折点处沿支延拓，再用第六章区分真正的分支切换；第七章加入反射对称和线性谱条件。

第八章把轨道的相位条件与横向回归乘子分开，并给出周期灵敏度；第九章推导多段匹配的精确消元，区分缩短局部传播和改善整个数值系统。第十章通过截面返回增广方程定位周期轨道折叠；第十一章从两次复合证明标量翻转，并区分平面自治流和可发生倍周期的映射。

第二十章从双反射三次振幅模型导出混合支、局部稳定性和平方根分支参数化；第二十一章证明正象限共存全局吸引及对称强竞争的精确分界。

第二十二章建立后验收缩半径与根位置、导数逆的验证证书；第二十三章用统一参数管及增广折叠图验证整段解支，并区分重叠与同根证书。

第二十四章以带 Jacobian 包围的二次型判断平衡点局部稳定；第二十五章用变分方程残差、离散 Lyapunov 余量和相位区分验证返回映射的乘子。

第二十六章利用连续轮廓最小奇异值、有限角度采样及矩阵同伦认证非正规返回矩阵的代数乘子计数；第二十七章构造 Riesz 投影，以残差和轮廓逆界控制整个广义谱簇的不变空间间隙与沿参数的投影变化。

第二十八章从归一特征方程及正交补逆求实对称单重特征对的一阶导数、二阶曲率与谱隙证书；第二十九章以正交共轭消去孤立重空间的首阶外部块，并在首阶仍简并时得到有效二阶矩阵、谱簇分裂以及外部泄漏界。

第三十章用局部正交标架精确缩约孤立二重谱簇，通过两个无迹坐标的横截条件给圆锥正规形与统一谱隙；第三十一章以连续抬角、绕数及半角证明实特征线闭路径的符号翻转，并以投影差界认证离散重叠符号。
