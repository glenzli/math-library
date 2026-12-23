# 偏微分方程

从一维热扩散的物理图景建立偏导数、边界条件与解的假设。需一元微积分和 ODE，多元分析陆续补足。

当前版本为扩写中的阶段稿。

## 正文

1. [热方程、初值与边界](01_heat_equation_and_boundaries.md)
2. [热方程的最大值原理](02_heat_maximum_principle.md)
3. [一维波动方程与能量](03_wave_equation_and_energy.md)
4. [Laplace 方程与调和函数的平均值](04_laplace_equation_and_harmonic_means.md)
5. [Poisson 方程与 Dirichlet 能量](05_elliptic_dirichlet_energy.md)
6. [一维弱 Dirichlet 问题](06_weak_dirichlet_problem_on_an_interval.md)
7. [圆周热方程的模态衰减](07_periodic_heat_modes_and_smoothing.md)
8. [弱导数与 Sobolev 空间](08_weak_derivatives_and_sobolev_spaces.md)
9. [Sobolev 嵌入与 Poincaré 不等式](09_sobolev_and_poincare_inequalities.md)
10. [立方体上的边界迹与紧性](10_traces_and_compactness_on_the_cube.md)
11. [Lax–Milgram 定理与高维椭圆弱解](11_lax_milgram_and_weak_elliptic_problems.md)
12. [Neumann 与 Robin 弱边界](12_weak_neumann_and_robin_boundary_conditions.md)
13. [椭圆紧逆与极小极大](13_compact_elliptic_resolvent_and_minmax.md)
14. [可以先平移，不能先求两次导：差商与局部能量](14_difference_quotients_and_local_energy_estimates.md)
15. [弱解真的多了一阶导：椭圆内点的二阶正则性](15_interior_elliptic_h2_and_poisson_bootstrapping.md)
16. [在平边上先做切向差商，再由方程找回法向导数](16_flat_dirichlet_boundary_tangential_differences.md)
17. [把曲边拉平以后，为什么一个凹角仍会漏掉二阶正则性](17_curved_boundary_h2_and_reentrant_corner.md)
18. [Burgers 特征、弱守恒与跳跃](18_burgers_characteristics_and_weak_jumps.md)
19. [Burgers 熵解与局部收缩](19_burgers_entropy_shocks_and_local_l1_contraction.md)
20. [一个点源的总量，怎样由小球上的外流决定](20_laplace_fundamental_solution_and_newton_potential.md)
21. [把源放进球里，怎样让边界恰好归零](21_ball_green_function_poisson_kernel_and_harnack.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

使用《微分方程与科学计算》的初值问题和《数学分析》《测度与积分》《泛函分析》的先修，避免重复 ODE。

下一批章节依学科主线安排如下。

第十二章处理立方体上的 Neumann 与 Robin 弱边界，第十三章用紧逆解释离散谱和特征值的极小极大原理。

第十四章用有限差商识别弱导数并建立局部能量估计；第十五章证明椭圆弱解的内点二阶正则性与 Poisson 方程的高阶提升。

1. 更一般的椭圆边界正则性
2. Green 函数与谱展开的点态条件
3. 非线性 PDE 及可核验现代研究

第十六、十七章把二阶估计推到平坦及 $C^{1,1}$ 的 Dirichlet 边界；内凹角反例给出了二阶可积性失败的明确尺度。

第十八章从 Burgers 特征线的交叉进入弱守恒、跳跃与稀疏扇；第十九章用熵不等式和局部 L¹ 收缩选出唯一 Riemann 解，并验算黏性过渡层。

第二十章从单位小球通量核对 Laplace 基本解与全空间 Newton 势；第二十一章通过反演构造球的 Green 核，推得 Poisson 表示、边界恢复与正调和函数的显式比较。
