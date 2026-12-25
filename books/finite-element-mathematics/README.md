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
17. [先逐格解通量，只把边界势留到全局](17_hybrid_rt0_skeleton_and_local_schur_complement.md)
18. [没有固定势的分区，先得核对总通量](18_floating_neumann_components_and_subdomain_condensation.md)
19. [不删边界自由度，怎样仍把位移贴到给定边值上](19_symmetric_nitsche_dirichlet_and_dual_error.md)
20. [边界从给定温度变成给定通量，离散式怎样平稳过渡](20_parameter_robust_robin_nitsche_and_boundary_limits.md)
21. [凹角奇性与准一致网格的能量误差](21_reentrant_corner_and_quasiuniform_fe_error.md)
22. [分级网格的临界对数与误差双边界](22_radial_grading_and_sharp_energy_error.md)
23. [重叠 Schwarz 的能量分解与条带模态](23_overlapping_schwarz_energy_and_strip_modes.md)
24. [非重叠 Robin 传输与有限频带优化](24_robin_transmission_and_optimized_schwarz.md)

25. [保形有限元的极小极大特征值与二次误差](25_conforming_eigenvalue_minmax_and_ritz_error.md)
26. [集中质量矩阵与均匀弦的精确离散谱](26_mass_lumping_and_uniform_string_spectrum.md)

27. [投影误差常数与保形特征值严格夹逼](27_projection_constants_and_certified_eigenvalue_lower_bounds.md)
28. [平衡通量、谱定位与首谱间隙精化](28_equilibrated_eigen_residuals_and_gap_enclosures.md)

29. [特征值簇残差、投影角与重数证书](29_eigenvalue_cluster_residuals_and_certified_multiplicity.md)
30. [谱簇极分解对齐与二次 Ritz 谱误差](30_cluster_polar_alignment_and_quadratic_ritz_errors.md)

31. [提高多项式次数后，端点与导数的逆估计会变坏多少](31_legendre_endpoint_trace_and_sharp_p_inverse_scales.md)
32. [矩形高阶不连续单元的惩罚参数，如何同时随长度和次数变化](32_tensor_product_trace_and_hp_sipdg_penalties.md)

33. [积分 Legendre 投影怎样同时保留两个端点](33_integrated_legendre_projection_and_endpoint_preservation.md)
34. [加权 Legendre 尾项界与一维 hp Ritz 逼近](34_weighted_legendre_tail_and_hp_ritz_approximation.md)
35. [求积点就是插值点时，集中质量究竟改了哪个模态](35_gauss_lobatto_quadrature_and_top_legendre_mode.md)
36. [不组装完整矩阵，怎样补回高阶单元丢掉的质量](36_rank_one_exact_mass_and_tensor_product_spectrum.md)

37. [第三十七章　节点质量虽不精确，为什么离散导数仍然能分部积分](37_lobatto_summation_by_parts_and_periodic_assembly.md)
38. [第三十八章　乘积超过插值次数以后，怎样重新获得半离散能量恒等式](38_skew_split_forms_and_polynomial_aliasing.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七、八章从一维区间走到二维三角剖分：先算一个单元的矩阵，再组装多边形上的弱方程，区分能量误差和离散最大值原理。

第九章建立二维残差估计的可靠性与效率，第十章在明确的批量标记与细化条件下证明误差和估计器共同收缩。

第十一章分开证明混合鞍点在约束上的极小性与离散稳定条件，第十二章以三角形边通量为自由度，实现守恒的最低阶 Raviart–Thomas 离散。

第十五章构造对称内罚 DG，核对一致性、显式罚参数与局部通量守恒；第十六章由缩放迹和对偶一致性建立能量及 L² 误差界。

第十七章将最低阶混合通量凝聚到边势骨架；第十八章处理浮动 Neumann 分支、边界相容与二次分区凝聚。

第十九章以边界逆迹稳定对称 Nitsche 法并取得对偶误差；第二十章从 Robin 残差统一构造两类边界端点之间的稳定弱施加。

第二十一章把凹角的齐次模态变成准一致网格的能量误差上下界；第二十二章用分级尺寸恢复一阶，并区分临界对数和单元数成本。

第二十三章以稳定分解证明重叠 Schwarz 收缩，再从条带精确算界面频谱；第二十四章核对 Robin 传输的法向符号，推导有限频带参数、全谱瓶颈及精确传输。

第二十五章由紧自伴 Poisson 解算子的谱与保形极小极大原理建立特征值单调上界，并用 Ritz 能量投影证明目标谱空间的二次误差；第二十六章比较精确与集中质量，在均匀弦上推导双侧谱及平均后的四阶色散抵消。

第二十七章从全空间能量投影常数证明任意有效编号的保形谱下界，计算不等距一维线性元的最优常数；第二十八章以平衡通量控制连续对偶残差，区分编号未定的谱定位与已验证首谱间隙下的残差平方夹逼。

第二十九章将通量残差推广到能量归一的谱簇，通过簇外间隔和投影单射核验重数及连续编号；第三十章用极分解对齐等维精确/近似空间，获得簇内倒数谱、原特征值及整簇迹的二次误差界。

第三十一章由 Legendre 端点再生核及导数展开证明单端迹最优常数和次数平方导数逆估计的锐阶。

第三十二章从矩形法向张量积迹推导高阶SIPDG无量纲充分罚参数，并用一维单边模型验证次数/长度尺度不可降低。

第三十三章以导数Legendre投影和反导数公式保留两个端点、获得尖锐阶数收益；第三十四章证明加权高阶正交与阶乘比hp误差，并将一维拼接投影认作常系数Poisson Ritz解。

第三十五章推导 Lobatto 正求积权和唯一被改动的 Legendre 模态；第三十六章给一维精确质量的秩一修正，以及张量积单元的精确相对谱。

第三十七章从 Lobatto 乘积求积精确性建立分部求和、周期组装和离散线性输运不变量；第三十八章解释多项式混叠，并通过斜分裂证明变系数线性能量与标量平方通量的质量、能量恒等式。
