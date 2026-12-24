# 形状优化

先处理一个可完全计算的例子，再建立形状优化的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [等周问题的第一个离散模型](01_shape_optimization_foundations.md)
2. [面积约束下的平面曲线一阶变分](02_first_variation_under_area_constraint.md)
3. [改变边界而不一样地挪动内部会发生什么](03_simple_area_shape_sensitivity.md)
4. [等周不等式与 Fourier 亏量](04_fourier_isoperimetry_and_deficit.md)
5. [把竖直截线移到中间，再找最优凸体](05_steiner_symmetrization_and_convex_existence.md)
6. [同面积的域，为什么圆盘的第一 Dirichlet 特征值最小](06_faber_krahn_via_level_set_rearrangement.md)
7. [第一 Dirichlet 特征值的 Hadamard 变分公式](07_hadamard_variation_of_first_dirichlet_eigenvalue.md)
8. [同面积下，圆盘为何最大化扭转刚度](08_torsional_rigidity_and_saint_venant.md)
9. [把边界挪一点，扭转刚度会怎样变](09_torsion_shape_derivative_and_area_constraint.md)
10. [第二 Dirichlet 特征值为何偏爱两只圆盘](10_nodal_domains_and_krahn_szego.md)
11. [自由边界下，圆盘怎样把首个非零频率推到最大](11_neumann_disk_and_szego_weinberger.md)
12. [频率写在边界上：圆盘与圆环的 Steklov 模态](12_steklov_spectrum_and_annular_modes.md)
13. [同周长的单连通区域，圆盘为何把第一个 Steklov 值推到最大](13_weinstock_inequality_and_conformal_centering.md)
14. [只知道低频表，怎样限制下一个谱隙](14_dirichlet_coordinate_commutators_and_spectral_gaps.md)
15. [不用知道鼓面形状，怎样约束累计谱表](15_yang_inequality_and_universal_riesz_growth.md)
16. [重 Dirichlet 特征值的 Hadamard 矩阵](16_hadamard_matrix_for_dirichlet_clusters.md)
17. [面积约束下的谱簇迹与圆盘模态分裂](17_constrained_spectral_clusters_and_disk_modes.md)
18. [Steklov 的质量在边界上，域导数要多算哪一项](18_hadamard_steklov_boundary_mass_and_clusters.md)
19. [圆盘的重频率只看边界的哪一个 Fourier 模](19_steklov_disk_fourier_splitting_and_perimeter_normalization.md)
20. [不解网格：怎样从共形映射的系数算出扭转刚度](20_conformal_coefficients_and_exact_torsion.md)
21. [圆盘真的变形了，二阶亏量会记住哪一种波纹](21_torsion_disk_second_variation_and_fourier_modes.md)
22. [圆环的扭转刚度、等面积亏量与小孔尺度](22_annular_torsion_exact_formula_and_equal_area_deficit.md)
23. [平面小孔的相对容量与扭转刚度损失](23_small_dirichlet_hole_capacity_and_torsion_loss.md)
24. [矩形的精确扭转泛函与薄条两端修正](24_rectangular_torsion_fourier_end_correction_and_thin_limit.md)
25. [变宽薄域的截面变分上界与端点误差](25_variable_thin_strip_torsion_and_variational_endpoint_error.md)
26. [首 Dirichlet 特征值的小孔容量首项](26_dirichlet_ground_state_and_small_hole_capacity.md)
27. [靠近的双圆孔怎样共享对数能量](27_colliding_planar_holes_and_capacity_coefficients.md)
28. [扭转问题的边界通量处处一样，为什么域必是球](28_serrin_torsion_rigidity_by_p_function.md)
29. [边界通量略有起伏时，内部离球的 Hessian 还有多远](29_quantitative_torsion_hessian_deficit_from_boundary_flux.md)
30. [边界从固定变成有弹性，扭转刚度怎样分出一串谱项](30_robin_torsion_and_steklov_boundary_resolvent.md)
31. [给小孔也加 Robin 条件，何时能看见 Dirichlet 的对数损失](31_annular_robin_torsion_and_small_hole_crossover.md)

32. [只量离边界多远，也能造出扭转刚度的下界](32_distance_web_torsion_and_inner_perimeter_lower_bound.md)
33. [只知道内切半径，哪些扭转刚度界仍然精确到常数](33_torsion_inradius_bounds_and_tangential_polygon_profiles.md)

34. [自由边界刚刚加上一点约束，最低频率由什么决定](34_robin_first_eigenvalue_neumann_perturbation.md)
35. [持续增大 Robin 边界的代价，最低频率为何逐渐接近固定边界](35_robin_spectral_parameter_concavity_and_dirichlet_limit.md)

36. [当 Robin 边界开始吸引，两个端点和一个尖角能产生多低的特征值](36_attractive_robin_interval_splitting_and_corner_modes.md)
37. [光滑边界的强吸引模式，为什么下一项读的是最大曲率](37_attractive_robin_smooth_boundary_curvature_asymptotics.md)

38. [把 Robin 边界移一点，边界上的弹性项也要怎样变](38_robin_hadamard_shape_derivative_and_scaling.md)
39. [圆盘边界出现波纹时，Robin 首特征值的二阶代价是多少](39_robin_disk_constrained_hessian_and_angular_multipliers.md)

40. [圆盘的首 Dirichlet 特征值在等面积变化下怎样产生精确的 Fourier 二阶代价](40_dirichlet_disk_constrained_hessian_and_bessel_multipliers.md)
41. [把最低特征值乘上扭转刚度的平方根，高频的二阶罚分为什么几乎相消](41_scale_invariant_eigenvalue_torsion_product_and_hessian_cancellation.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第 4 章用等速 Fourier 系数给出连续等周不等式及亏量估计；第 5 章用 Steiner 对称化和支撑函数证明凸体最优解的存在、唯一性。第 6 章用水平集圆重排得到首 Dirichlet 特征值的 Faber–Krahn 不等式，第 7 章给出首特征值的 Hadamard 导数。第 8 章从 Poisson 方程的层通量得到 Saint-Venant 不等式，第 9 章计算扭转刚度的域导数和等面积驻点。后续可研究定量谱稳定性，以及一般有限周长集合上的最优形状。

第十章用正负振型证明第二 Dirichlet 特征值的双圆盘下界；第十一章通过圆盘角向试探函数与径向交换证明第一非零 Neumann 特征值的圆盘上界。

第十二、十三章从边界 Rayleigh 商计算圆盘与圆环的 Steklov 模态，使用共形居中证明 Weinstock 不等式及等号，并算出圆环何时超过单连通上界。

第十四章用坐标乘法的两条和式证明 Dirichlet 普适谱隙；第十五章保留每项到阈值的距离，得到 Yang 界、带方差的下一项上界以及 Riesz 谱和的单调性。

第十八章把 Steklov 边界质量纳入 Hadamard 簇矩阵；第十九章由圆盘 Fourier 系数读出双簇分裂与周长归一。

第二十六章用谱隙和去点密度证明首 Dirichlet 特征值的容量首项；第二十七章区分两孔各自的内环与共同的外环，给出间距为半径分数幂时的对数系数。

第二十八章从次调和量和 Pohozaev 恒等式证明常通量的 Serrin 刚性；第二十九章保留边界通量亏量，控制内部 Hessian 偏差并用椭圆显式验算。

第三十二章将距离边界的轮廓变分做出精确最佳解并推出凸域周长下界；第三十三章借距离凹性、内层面积与比较超解得到尖锐内切半径双边界，并计算外切多边形中距离近似的局限。

第三十四章以均值零 Neumann 解和参数分支计算 Robin 首特征值的二阶展开；第三十五章证明其严格单调、严格凹、导数边界质量及向 Dirichlet 谱的强约束极限。

第三十六章精确计算吸引型 Robin 区间两端的指数分裂、矩形及无限楔角的底部能量；第三十七章结合曲边权重的平方完成、IMS 截断与局部试探函数，严格得到固定光滑区域强吸引首特征值的最大曲率改正。

第三十八章从移动边界能量与归一化导数推导固定 Robin 系数的 Hadamard 公式及特征函数边值方程；第三十九章按角模比较径向边界乘子，求圆盘精确等面积二阶形式，证明去掉平移后的严格正性及高频曲率代价。

第四十、四十一章从 Dirichlet 边界二阶展开得到圆盘首谱约束 Hessian 的精确 Bessel 权重，再与扭转刚度二阶式组合证明尺度不变谱积的 Riccati 比较、高频领先消去及 L² 正定性。
