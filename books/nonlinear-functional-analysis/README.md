# 非线性泛函分析

本书从具体例子进入非线性泛函分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [闭有界球上为什么还要附加紧性](01_introduction_to_nonlinear_functional_analysis.md)
2. [同一映射反复迭代为何稳定到唯一解](02_banach_contraction.md)
3. [规则改变一点，不动点跟着改变多少](03_contraction_parametric_dependence.md)
4. [每个坐标速度不同，怎样换一种尺保证迭代收敛](04_weighted_norm_affine_jacobi.md)
5. [非扩张映射的平均迭代](05_nonexpansive_average_asymptotic_regularity.md)
6. [无限维平均迭代、弱极限与残差](06_hilbert_weak_convergence_and_demiclosedness.md)
7. [Halpern 锚定迭代与强收敛](07_halpern_iteration_and_strong_convergence.md)
8. [Sperner、Brouwer 与一般 Schauder 不动点](08_sperner_brouwer_and_schauder.md)
9. [Schaefer 先验界与非线性积分方程](09_schaefer_bounds_and_integral_equations.md)

10. [局部逆到底能保证多大一块目标区域](10_quantitative_banach_local_inverse.md)
11. [每一点都能局部倒推，为什么全局仍会绕回去](11_global_inverse_from_uniform_contraction.md)
12. [最小值没有取到，还能找到近似静止的点吗](12_ekeland_variational_principle_and_approximate_critical_points.md)
13. [最低的一条过山路线，为什么会给出另一个驻点](13_mountain_pass_and_palais_smale_compactness.md)
14. [两点同在单位球里，中点能离边界多远](14_uniform_convexity_and_lp_power_bounds.md)
15. [距离快到最小值时，点为什么也必须靠近](15_metric_projections_and_weak_to_strong_geometry.md)
16. [极大单调图、Minty 满射与坚定非扩张预解式](16_maximal_monotonicity_and_minty_resolvents.md)
17. [近端点法的弱收敛、可和误差和强单调速率](17_proximal_point_weak_convergence_and_inexact_steps.md)
18. [只知道非线性算子不逆向，怎样解任意给定的方程](18_browder_minty_and_monotone_galerkin.md)
19. [弱解存在以后，怎样知道近似解的斜率也会靠近](19_p_laplacian_stability_and_strong_galerkin.md)
20. [从正则零点的符号构造 Brouwer 度](20_brouwer_degree_by_signed_regular_zeros.md)
21. [有限维逼近怎样定义 Leray–Schauder 度](21_leray_schauder_degree_by_finite_dimensional_reduction.md)
22. [单核约化与局部分岔](22_simple_kernel_reduction_and_local_bifurcation.md)
23. [奇对称、叉形分岔与 Dirichlet 模态](23_odd_symmetry_pitchfork_and_dirichlet_modes.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章证明第一章所用 Brouwer 定理并把 Schauder 推广到 Banach 空间的闭凸集；第九章把先验有界性转成 Schaefer 存在结论，用于非线性积分方程和连续向量场的初值问题。

第十章给出 Banach 局部逆的目标半径、导数与残量界；第十一章比较统一收缩与强单调下的全局逆、以及只有局部逆的反例。

第十四章估计实 Lp 的一致凸性模和两类最优幂；第十五章用中点亏量证明距离投影、近似误差与弱强收敛，并给出非 Hilbert 投影不扩张失效的例子。

第十八章用有限维 Galerkin 方程、强制界与 Minty 比较证明单值 Browder–Minty 定理；第十九章逐项核对 p-Laplace 假设并由通量幂次下界得到稳定性及离散强收敛。

第二十章用正则零点的行列式符号构造 Brouwer 度；第二十一章通过紧像的有限维逼近构造 Leray–Schauder 度，并用一族移动投影说明为何同伦需要联合紧性。

第二十二章用值域与核分解将单核分岔归约到标量横截；第二十三章从奇对称三次投影判断开口，并计算 Dirichlet 正弦模态修正。
