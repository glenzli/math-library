# 有限体积法的数学

从一维通量守恒与局部黎曼题入手，建立单调格式的误差、总变差和离散熵估计。

当前版本为扩写中的阶段稿。

## 正文

1. [一维守恒流量与迎风单元更新](01_introduction_to_finite_volume_mathematics.md)
2. [有激波时怎样从小黎曼题取通量](02_godunov_scalar_flux.md)
3. [两组单元初值之间的误差为何不会放大](03_monotone_scalar_flux_contraction.md)
4. [为什么总变差不会因单调推进而增大](04_finite_volume_tv_and_translates.md)
5. [单调通量如何传递离散熵](05_discrete_entropy_inequality.md)
6. [从单元平均到周期熵解](06_compactness_and_entropy_convergence.md)
7. [有限区间里，流入边界的量怎么记账](07_inflow_boundary_and_l1_stability.md)
8. [用限斜率重构，让前缘少糊一点](08_minmod_reconstruction_and_tvd.md)

9. [单元不等宽时，误差应该怎样加权](09_nonuniform_upwind_and_weighted_stability.md)
10. [怎样把单步稳定性带给高阶时间推进](10_ssp_runge_kutta_and_invariant_sets.md)
11. [扩散量也要在两格之间对上：正交网格的两点通量](11_orthogonal_diffusion_fluxes_and_boundary_balance.md)
12. [扩散是守恒的，浓度却可能算成负的](12_diffusive_time_steps_positivity_and_energy.md)
13. [一个格面上，为什么不能把平流和扩散各算一半](13_exponential_fitted_flux_and_upwind_limits.md)
14. [浓度未必变得均匀，怎样证明它走向正确平衡](14_gibbs_equilibrium_and_discrete_relative_entropy.md)
15. [可逆扩散的路径、谱隙与瓶颈](15_reversible_diffusion_path_bounds_and_bottlenecks.md)
16. [平方根密度、熵速率与隐式收敛](16_sqrt_density_entropy_rates_and_implicit_decay.md)
17. [网格也在移动时，为什么一定要让通量知道格面速度](17_moving_cell_geometric_conservation_and_ale_fluxes.md)
18. [重新切格时，怎样不改总量，又知道混合抹掉了多少起伏](18_overlap_remapping_and_convex_entropy_loss.md)
19. [不让湖自己流动：浅水方程的水静力重构](19_hydrostatic_reconstruction_and_lake_at_rest_invariance.md)
20. [把水位放在格心，把流量放在格面：小波的离散能量](20_staggered_wet_linearization_and_discrete_wave_energy.md)
21. [非负 Cartesian 扩散模板与张量方向锥](21_positive_cartesian_diffusion_stencils_and_tensor_cones.md)
22. [有理方向宽模板与单调一致扩散](22_rational_direction_wide_stencils_and_consistent_diffusion.md)
23. [扩散方向处处不同，怎样让两格共享同一股通量](23_variable_tensor_positive_midpoint_fluxes.md)
24. [隐式扩散不会过冲，为什么仍可能有永远不衰减的模式](24_implicit_variable_diffusion_comparison_and_parity_modes.md)

25. [第二十五章　当扩散通量不是未知量的线性函数时，隐式一步是否仍然保正且不放大误差](25_nonlinear_diffusion_implicit_resolvent_and_comparison.md)
26. [第二十六章　扩散系数在零处退化，为什么有限连通网格上的偏差仍可指数下降](26_porous_medium_discrete_chain_rule_and_variance_decay.md)

27. [第二十七章　只有两个网格点，为什么相对熵的最快统一衰减常数仍不总等于两倍谱隙](27_two_point_modified_log_sobolev_sharp_and_asymmetric.md)
28. [第二十八章　把许多独立方向组成乘积图，为什么熵衰减常数不需要再除以维数](28_tensorized_entropy_dissipation_product_graphs.md)

29. [第二十九章　相对熵之外的平方函数熵：两点与乘积图上的 Gross 对数 Sobolev 不等式](29_gross_log_sobolev_two_point_and_tensorization.md)
30. [第三十章　扩散能把低阶范数压进高阶范数：Boolean 立方体上的锐超收缩](30_cube_hypercontractivity_and_low_degree_polynomial_norms.md)

31. [第三十一章　立方体上的扩散谱怎样解释单坐标差分、方差和随机翻转后的相关性](31_boolean_walsh_coordinate_influence_and_noise_covariance.md)
32. [第三十二章　超收缩怎样把分散的小坐标影响累积为全局方差的必要下界](32_boolean_hypercontractive_variance_kkl_and_block_example.md)

33. [第三十三章　总影响较小的 Boolean 函数可以用多少个坐标近似](33_boolean_junta_approximation_from_total_influence.md)
34. [第三十四章　Boolean 立方体的一次谱质量接近一时，为什么函数接近常数或单坐标](34_boolean_degree_one_stability_and_poincare_deficit.md)

35. [第三十五章　布尔超立方体中给定点数的集合，最少能有多少条跨边界的棱](35_boolean_cube_edge_isoperimetry_and_binary_initial_segments.md)
36. [第三十六章　立方体的精确边界曲线为何长出无限折线：Takagi 函数与二进制尺度](36_boolean_cube_normalized_edge_profile_and_takagi_function.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第六章把变差、时间估计与熵条件接起来，证明周期问题上的收敛。第七章在有限区间的常速输运上处理入口通量和 $L^1$ 收敛；第八章以周期 minmod 重构区分单轨总变差、两解收缩与局部精度。非线性边界熵条件与系统情形仍需进一步工具。

第九章处理非均匀周期网格的加权稳定性与局部误差；第十章证明二、三级 SSP 时间法的凸性继承并分别核算时间阶数。

第十一章由双曲守恒转入正交网格扩散，按面组装通量、处理混合边界；第十二章核对显隐热推进的保正、能量与均值衰减。

第十五章从路径负荷与跨界通量估计扩散谱隙；第十六章以平方根密度控制连续和隐式近似的熵下降。

第十七章让格面速度进入移动网格通量与离散几何守恒；第十八章用交叠再映射核对守恒、凸熵和二次混合损失。

第十九章用水静力重构把底坡压力与守恒通量配平；第二十章把全湿小波交错排列，核对空间与时间上的离散能量。

第二十一章给出常系数扩散的非负九点方向锥与保守能量；第二十二章证明任意二维正定张量的非负有理方向表示，并建立周期网格有限时间收敛界。

第二十三章为变系数张量构造共同的非负方向清单和共享中点通量；第二十四章验证隐式比较、误差和偶奇子网的独立影响。

第二十五章对非线性扩散势构造逆变量的凸隐式解，证明单元加权比较、L1 收缩和一般凸熵不等式；第二十六章用锐离散链式差、正均值的协方差界与图谱隙证明退化幂通量的连续及隐式平方偏差指数收缩。

第二十七章精确化简两点可逆扩散熵耗散为双向相对熵，证明平衡对称时锐常数为两倍谱隙、偏权时严格降低且在非平衡点达到；第二十八章从条件熵凸性与切片分解证明乘积图的最优熵耗散常数为最慢坐标常数，适用于相关初态和隐式推进。

第二十九章区分平方熵 Gross 对数 Sobolev 与修正熵耗散不等式，证明对称两点的锐常数及其乘积图张量化；第三十章由离散幂差、变化指数范数微分推导立方体锐超收缩关系及低次数 Walsh 多项式范数界。

第三十一章把立方体坐标差分、影响量、方差和独立噪声的协方差统一为 Walsh 展开，并证明方差的精确坐标噪声积分；第三十二章由 Gross 超收缩与一二范数插值导出 Talagrand 型对数方差界、KKL 型最大影响界，并以独立分块 AND–OR 函数证明对数阶的匹配量级。

第三十三章用高次数影响尾与低次数超收缩估计建立显式 Friedgut 型少坐标近似，并用条件平均完成最优 Boolean 取整；第三十四章从一次值域刚性及低次范数比较证明 FKN 型稳定性和 Poincaré 亏损的近等号定量刻画，区分未加权谱尾与次数加权亏损。

第三十五章证明布尔立方体熵型边等周不等式及子立方体等号刻画，再由二进制数位和归纳给任意顶点数的精确最优边界；第三十六章以最高位分解推出归一化边界的 Takagi 函数展开、连续及有限维最大值和二进制尖点。
