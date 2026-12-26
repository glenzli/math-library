# 变分不等式

本书从具体例子进入变分不等式，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [单侧障碍下的取等与互补](01_introduction_to_variational_inequalities.md)
2. [把不等式变成投影的不动点](02_metric_projection_and_strong_monotonicity.md)
3. [为什么要先看一步，再从原处更新](03_extragradient_and_ergodic_gap.md)
4. [一段障碍怎样托起整条弦](04_one_dimensional_obstacle_and_concave_envelope.md)
5. [只在节点检查障碍，节点之间会怎样](05_nodal_obstacle_discretization.md)
6. [障碍托住一张膜时，反力到底在哪里](06_multidimensional_obstacle_and_reaction.md)
7. [允许膜稍微穿过障碍，最多会穿进去多少](07_obstacle_penalty_and_uniform_bounds.md)
8. [接触区的反力可以逐点算出来](08_contact_density_and_pointwise_reaction.md)
9. [刚离开障碍，为什么上升是二次的](09_quadratic_growth_and_nondegeneracy.md)

10. [哪些离散节点碰到了障碍，怎么凭数值判断](10_discrete_obstacle_active_sets_and_stability.md)
11. [不知道精确接触名单，也可以证明误差不大](11_obstacle_primal_dual_gap_and_certificates.md)
12. [刚好贴住又没有反力的节点，会朝哪边走](12_critical_cones_and_directional_obstacle_response.md)
13. [互补方程有折角，为什么 Newton 仍能一步到位](13_minimum_residual_and_safeguarded_newton.md)
14. [为什么第二次投影只需落到一个半空间](14_halfspace_extragradient_and_weak_convergence.md)
15. [不知道 Lipschitz 常数时，怎样让试探自己决定步长](15_backtracking_extragradient_for_continuous_maps.md)
16. [把外梯度的尺换成 Bregman 距离，哪一步仍能相消](16_bregman_mirror_prox_and_entropy_game_gaps.md)
17. [两次带噪查询，为什么还要给最坏对手另记一本账](17_stochastic_mirror_prox_and_uniform_gap_certificates.md)
18. [障碍边界的 Weiss 单调能量与二次放大](18_obstacle_weiss_monotonicity_and_homogeneous_blowups.md)
19. [平面轮廓与多项式放大极限的唯一性](19_obstacle_monneau_uniqueness_and_planar_models.md)
20. [Moreau 扫掠过程与追赶投影](20_moreau_sweeping_process_and_projection_catching_up.md)
21. [标量 play、stop 与迟滞回线面积](21_scalar_play_stop_and_hysteresis_loop_area.md)
22. [向量 play 与 stop：支撑函数耗散和球形约束下的直线加载](22_vector_play_stop_support_dissipation_and_ball_loading.md)
23. [圆形输入让球面 stop 持续转动：周期相位与耗散的锐阈值](23_ball_stop_circular_periodic_response_and_contraction.md)
24. [标量 play 的嵌套回返记忆、擦除与初值遗忘](24_scalar_play_nested_reversal_wiping_and_return_point_memory.md)
25. [正 stop 谱叠加：凹加载曲线与闭回线耗散谱](25_positive_stop_superposition_loading_curves_and_work_spectra.md)
26. [把连续的迟滞阈值换成有限档，为什么误差不必随转折次数涨](26_stop_threshold_lipschitz_and_transport_discretization.md)
27. [只看一次加载不够，有限次嵌套反转能把阈值谱看清多少](27_nested_reversals_and_exact_stop_spectrum_observability.md)

28. [第二十八章　一次增量能量最小化为何等于在另一把尺上作凸投影](28_rate_independent_incremental_minimization_and_weighted_projection.md)
29. [第二十九章　什么时候“始终稳定并且能量账守恒”就等价于局部迟滞演化](29_global_stability_energy_balance_and_rate_independence.md)

30. [第三十章　当移动凸约束连续却没有普通速度时，怎样用总变差作为扫掠过程的时钟](30_continuous_bv_sweeping_arc_length_and_set_stability.md)
31. [第三十一章　当移动凸约束突然跳跃，如何用投影规则定义与逼近有界变差扫掠解](31_cadlag_bv_sweeping_step_projection_and_jump_rule.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第二章从闭凸投影建立强单调问题的存在性与误差估计；第三章通过外梯度处理无强单调性的情形。第四、五章处理一维障碍与节点离散。第六、七章引入多维弱障碍解、反力和惩罚误差；第八、九章给出接触区的反力密度和自由边界的二次增长与非退化。离散残量和主动集是后续主题。

第十章从离散互补式检查主动集并给出扰动半径；第十一章把可行位移与反力组成平方间隙和误差证书。

第十八章从固定球上的形变导出 Weiss 单调公式，证明放大极限二次齐次；第十九章分类平面轮廓，以 Monneau 距离固定奇异轮廓的矩阵，并得到接触集密度结论。

第二十章比较两套追赶投影网格，证明移动凸约束下的扫掠过程及一致误差界；第二十一章计算标量 play、stop 的剪裁、储能和稳定回线功。

第二十六章以阈值的统一 Lipschitz 界控制 stop 谱离散化；第二十七章用有限嵌套反转构造阈值试验，从而辨认全历史输出距离。

第二十八章把各向异性二次储能和支撑函数耗散的增量最小化精确改写为对偶加权投影，并给出含附加二次项的离散功平衡；第二十九章证明凸储能绝对连续模型的全局稳定及耗散能量账与局部法向演化等价，并用度量变换和时间重参数建立速率无关性。

第三十章用连续集合路径的累计 Hausdorff 变差作时钟，构造连续 BV 扫掠解、总变差及投影网格误差证书；第三十一章建立阶梯扫掠的集合扰动平方距离界，以保变差一致逼近构造 càdlàg BV 投影跳跃解，并严格核验跳跃规则和历史惯例。

## 有限维线性互补

32. [从归零的坐标判定线性互补的解](32_linear_complementarity_and_p_matrices.md)

第三十二章把离散间隙和反力写成任意实矩阵的线性互补问题，用支撑核验有限候选，并以正主子式判定每个右端何时都有唯一解。
