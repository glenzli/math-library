# 优化与变分方法

先辨认极值、可行集和凸性，再从平方误差理解变分和能量。需高中代数、一元微积分及欧氏空间基础。

当前版本为扩写中的阶段稿。

## 正文

1. [极值问题与凸性](01_convexity_and_minimization.md)
2. [投影、最小二乘与二次能量](02_projections_and_least_squares.md)
3. [凸共轭与弱对偶](03_convex_conjugates_and_duality.md)
4. [等式约束与 Lagrange 乘子](04_constraints_and_multipliers.md)
5. [光滑凸函数的梯度下降](05_gradient_descent_for_smooth_convex_functions.md)
6. [变分问题的一阶变分](06_euler_lagrange_first_variation.md)
7. [凸次梯度与最优性](07_convex_subgradients_and_optimality.md)
8. [强凸性与二次增长](08_strong_convexity_and_quadratic_growth.md)
9. [近端映射与牢固非扩张性](09_proximal_maps_and_firm_nonexpansiveness.md)
10. [投影梯度下降的收敛界](10_projected_gradient_convergence.md)
11. [光滑拟合与不光滑规则怎样分两步做](11_proximal_gradient_and_composite_objectives.md)
12. [一份额外的动量怎样换来平方速度](12_accelerated_proximal_gradient_and_restarts.md)
13. [把不等式稍微放宽，为什么能找到正确的乘子](13_slater_separation_and_convex_kkt_certificates.md)
14. [增广 Lagrange 法为什么是在对偶上走近端步](14_augmented_lagrangian_as_dual_proximal_iteration.md)
15. [用紧性与下半连续证明极小曲线存在](15_one_dimensional_direct_method_for_gradient_energies.md)
16. [双阱能量的斜率混合与精确弛豫](16_double_well_relaxation_via_slope_mixing.md)
17. [能量的图会移动，极小值应该跟哪种极限走](17_gamma_convergence_and_equi_coercive_minima.md)
18. [快慢材料轮流排开，为什么取倒数再平均](18_one_dimensional_periodic_homogenization.md)
19. [一个球怎样给非凸二次式提供全局证书](19_quadratic_trust_region_global_certificate.md)
20. [乘子降到谱的端点时，还差多少半径](20_trust_region_secular_equation_and_hard_case.md)
21. [三次正则模型的全局证书与谱端点](21_cubic_regularization_global_certificate_and_hard_case.md)
22. [三次 Newton 步如何同时检查梯度和负曲率](22_cubic_newton_second_order_complexity_and_inexact_steps.md)
23. [能量的极限允许弱收敛，近端点为什么会强收敛](23_mosco_convergence_and_strong_proximal_response.md)
24. [从近端点的响应倒推整份能量，还缺哪个常数](24_attouch_converse_and_moreau_normalization.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)
25. [Ekeland 变分原理与近驻点](25_ekeland_variational_principle_and_small_slopes.md)
26. [山路形变与 Palais–Smale 紧性](26_mountain_pass_deformation_and_palais_smale.md)
27. [梯度不等式与连续有限长度](27_gradient_inequality_continuous_finite_length_and_rates.md)
28. [充分下降及相对误差的离散有限长度](28_descent_relative_error_and_discrete_gradient_inequality.md)
29. [线性约束只差一点时，离可行集合真的只有一点吗](29_polyhedral_hoffman_error_bounds_from_active_cones.md)
30. [可行性残差能罚到完全可行，平坦的最优解集也能线性收敛](30_exact_penalties_and_quadratic_growth_in_polyhedral_least_squares.md)

31. [第三十一章　解不唯一时，二次增长怎样变成可检验的次梯度与近端残差误差界](31_convex_quadratic_growth_subgradient_and_proximal_error_bounds.md)
32. [第三十二章　二次增长如何穿过 Moreau 包络，并使近端迭代线性收敛](32_moreau_envelope_growth_transfer_and_proximal_linear_convergence.md)

33. [第三十三章　通过扰动值函数建立 Fenchel 对偶：为什么相对内部能保证精确乘子](33_fenchel_perturbation_value_relative_interior_duality.md)
34. [第三十四章　对偶为何有时缺一块：值函数闭包、二次共轭与乘子不取到](34_value_epigraph_biconjugate_gap_and_dual_attainment.md)

35. [第三十五章　凸函数走到无穷远时是否仍有下降方向：后退函数与子水平集有界性](35_convex_recession_functions_and_level_boundedness.md)
36. [第三十六章　两个凸函数的下确界卷积何时闭且可达到：消去变量的后退方向判据](36_infimal_convolution_vertical_recession_and_closedness.md)

37. [第三十七章　凸函数与尺度变量如何共同保持凸性：闭透视函数及零尺度的后退边界](37_closed_convex_perspective_recession_and_epigraph_cone.md)
38. [第三十八章　从透视函数的对偶集合读出次梯度与近端点：支撑最优面和欧氏投影](38_perspective_support_subgradients_and_proximal_projection.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与《数学分析》《线性代数》《微分方程与科学计算》配合，后续推进控制和数学物理。

第十一章将投影梯度推广到光滑与非光滑的复合目标；第十二章给出加速的平方势函数、非单调反例和二次增长下的固定重启。其后的章节依学科主线安排如下。

1. 凸对偶与约束最优性
2. 变分问题和 Euler–Lagrange 方程
3. Hilbert 空间能量方法
4. 最优控制与反问题
5. 数学物理中的耗散、守恒与变分模型

第十五章用位置紧性和凸斜率能量的弱下半连续性证明直接法；第十六章通过可核实的斜率混合，找到一维双阱能量的精确弱弛豫。

第十七章用下界、恢复序列与共同紧性刻画变分极限；第十八章用可核验的周期通量和微观斜率算出一维有效导热系数。

第二十一章推导三次正则模型的移位谱证书、自洽步长与最优值敏感性；第二十二章用同一个步长控制真实目标下降、梯度和负曲率，并给出近似求解的容错预算。

第二十三章用弱下界和强恢复刻画 Mosco 收敛，解释近端点为何强收敛；第二十四章借助 Moreau 包络，把一个尺度的近端响应和一个高度基准变回能量的完整变分极限。

第二十五章以闭的下降集合证明 Ekeland 原理，区分近极小、近驻点和完备性；第二十六章以能量带形变构造山路近临界点，再单独处理 Palais–Smale 紧性。

第二十七章以幂次梯度不等式控制梯度流有限长度及三类时间速率；第二十八章结合充分下降与相对误差证明离散迭代有限长度、驻点收敛和能量及位置速率。

第二十九章由活跃法向锥给多面体 Hoffman 距离界；第三十章推导精确罚、非严格凸最小二乘的解集二次增长及近端几何收敛。

第三十一章在一般真闭凸函数全局假设下证明二次增长、次梯度误差界和近端残差误差界等价及常数转换；第三十二章严格证明 Moreau 包络光滑、锐增长常数传递、近端迭代的距离与目标线性收敛和完整序列收敛，并由包络梯度证书解释其下降过程。

第三十三章从有限维扰动值函数构造相对内部次梯度，严格证明 Fenchel–Rockafellar 强对偶及次梯度证书；第三十四章将对偶识别为值函数二次共轭，完整证明上图闭包公式并给原取得、对偶取得及正间隙的反例。

第三十五章由闭凸集后退射线、上图后退锥和共轭域支撑证明后退函数基点无关及子水平集紧性判据；第三十六章用严格正的竖直后退函数排除消元逃逸，证明下确界卷积精确取得、下半连续及共轭和公式，并分别展示取得与闭性失败的反例。

第三十七章用后退函数精确补全闭凸透视的零尺度边界，证明支撑表示与上图锥化闭包；第三十八章由支撑最优面刻画透视次梯度，证明近端点的对偶投影公式并给范数、二次除尺度函数的完整算例。

## 线性规划中心路径

39. [留在可行域内部，怎样知道离最优还差多少](39_linear_program_log_barrier_central_path.md)
40. [怎样走 Newton 步而不越过零坐标](40_feasible_newton_for_linear_program_barriers.md)

这两章把等式切空间上的一阶条件用于对数障碍。先用正坐标和原对偶方程读出中心间隙，再用保可行的回溯 Newton 法求解固定参数的障碍问题。
