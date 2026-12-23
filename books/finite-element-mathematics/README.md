# 有限元数学

本书从具体例子进入有限元数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [有限元数学的对象与第一个例子](01_introduction_to_finite_element_mathematics.md)
2. [一维有限元单元矩阵与组装](02_linear_fem_local_assembly.md)
3. [能量误差和平均平方误差为何有两种量级](03_duality_fem_error.md)
4. [网格缩一半，显式扩散时间步该缩多少](04_courant_element_diffusion.md)
5. [隐式扩散为什么大步也不会算出负温度](05_backward_euler_lumped_positivity.md)
6. [一维有限元残差指示量](06_fem_poisson_indicator_1d.md)
7. [三角形线性单元与局部矩阵](07_triangle_element_matrices.md)
8. [平面组装、能量误差和离散比较](08_planar_assembly_and_comparison.md)
9. [二维三角网格上，怎样从现有解看出哪里没算准](09_planar_residual_reliability_and_efficiency.md)
10. [把有限元格子切到最需要的地方，误差为什么会收缩](10_bulk_marking_and_adaptive_contraction.md)

11. [先满足约束，再让误差能量最小：混合方程的鞍点](11_mixed_saddle_point_systems_and_discrete_inf_sup.md)
12. [一条公共边只记一份通量：最低阶 Raviart–Thomas 元](12_raviart_thomas_fluxes_and_cell_conservation.md)
13. [只把势变量放在边中点，也能还原混合通量](13_crouzeix_raviart_and_rt_flux_reconstruction.md)
14. [一个守恒通量怎样给出真正的误差上界](14_equilibrated_flux_and_hypercircle_error_bounds.md)
15. [对称内罚 DG 与罚系数强制性](15_symmetric_interior_penalty_dg_and_coercivity.md)
16. [DG 能量误差与对偶一致性](16_dg_energy_duality_and_adjoint_consistency.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七、八章从一维区间走到二维三角剖分：先算一个单元的矩阵，再组装多边形上的弱方程，区分能量误差和离散最大值原理。

第九章建立二维残差估计的可靠性与效率，第十章在明确的批量标记与细化条件下证明误差和估计器共同收缩。

第十一章分开证明混合鞍点在约束上的极小性与离散稳定条件，第十二章以三角形边通量为自由度，实现守恒的最低阶 Raviart–Thomas 离散。

第十五章构造对称内罚 DG，核对一致性、显式罚参数与局部通量守恒；第十六章由缩放迹和对偶一致性建立能量及 L² 误差界。
